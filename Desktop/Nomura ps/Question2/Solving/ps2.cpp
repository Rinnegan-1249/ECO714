// Interest Rate Curve Construction System
// Nomura Problem Statement — Q1, Q2.1, Q2.2, Q3
// Compile: clang++ -std=c++17 -Wall -Wextra ps2.cpp -o ps2

#include <vector>
#include <string>
#include <string_view>
#include <memory>
#include <functional>
#include <stdexcept>
#include <cmath>
#include <algorithm>
#include <numeric>
#include <fstream>
#include <sstream>
#include <iostream>
#include <map>
#include <unordered_map>
#include <array>
#include <iomanip>
#include <filesystem>
#include <cctype>

// ═══════════════════════════════════════════════════════════════════════════
// SECTION 1 — Constants and Utilities
// ═══════════════════════════════════════════════════════════════════════════

inline constexpr double DAYS_PER_WEEK  = 7.0;
inline constexpr double DAYS_PER_MONTH = 30.0;
inline constexpr double DAYS_PER_YEAR  = 360.0;
inline constexpr double MIN_DF         = 1e-15;   // guard against log(0)
inline constexpr double BRENT_TOL      = 1e-12;
inline constexpr int    BRENT_MAX_ITER = 200;

// Custom exception hierarchy
struct CurveException     : std::runtime_error { using std::runtime_error::runtime_error; };
struct BootstrapException : CurveException      { using CurveException::CurveException; };
struct ParseException     : CurveException      { using CurveException::CurveException; };

// ── MaturityParser ──────────────────────────────────────────────────────────
// Converts maturity strings ("1D","2W","3M","5Y") and freq strings
// ("1m","3m","6m","12m") to days. Uses string_view for zero-copy parsing.
class MaturityParser {
public:
    [[nodiscard]] static double to_days(std::string_view s) {
        if (s.empty()) throw ParseException("Empty maturity string");
        char suffix = std::toupper(static_cast<unsigned char>(s.back()));
        double n = parse_number(s.substr(0, s.size() - 1));
        switch (suffix) {
            case 'D': return n;
            case 'W': return n * DAYS_PER_WEEK;
            case 'M': return n * DAYS_PER_MONTH;
            case 'Y': return n * DAYS_PER_YEAR;
            default:  throw ParseException(std::string("Unknown maturity suffix: ") + suffix);
        }
    }

    // Frequency strings: "1m","3m","6m","12m" — lowercase 'm' means months here
    [[nodiscard]] static double freq_to_days(std::string_view s) {
        if (s.empty()) throw ParseException("Empty frequency string");
        if (std::tolower(static_cast<unsigned char>(s.back())) == 'm') {
            double n = parse_number(s.substr(0, s.size() - 1));
            return n * DAYS_PER_MONTH;
        }
        throw ParseException(std::string("Unknown frequency string: ") + std::string(s));
    }

private:
    static double parse_number(std::string_view sv) {
        if (sv.empty()) throw ParseException("No numeric part in maturity");
        double val = 0.0;
        for (char c : sv) {
            if (!std::isdigit(static_cast<unsigned char>(c)))
                throw ParseException("Non-digit in numeric part of maturity");
            val = val * 10.0 + (c - '0');
        }
        return val;
    }
};

// ── DayCount ────────────────────────────────────────────────────────────────
struct DayCount {
    [[nodiscard]] static double dcf(double t1_days, double t2_days) noexcept {
        return (t2_days - t1_days) / DAYS_PER_YEAR;
    }
};

// ── Brent's root-finder ─────────────────────────────────────────────────────
// Finds x in [a,b] such that f(x) = 0. Throws BootstrapException on failure.
template<typename F>
double brent(F&& f, double a, double b) {
    double fa = f(a), fb = f(b);
    if (fa * fb > 0.0)
        throw BootstrapException("Brent: root not bracketed in [" +
            std::to_string(a) + ", " + std::to_string(b) + "]");
    if (std::fabs(fa) < BRENT_TOL) return a;
    if (std::fabs(fb) < BRENT_TOL) return b;
    double c = a, fc = fa, d = b - a, e = d;
    for (int i = 0; i < BRENT_MAX_ITER; ++i) {
        if (fb * fc > 0.0) { c = a; fc = fa; d = e = b - a; }
        if (std::fabs(fc) < std::fabs(fb)) {
            a = b; b = c; c = a; fa = fb; fb = fc; fc = fa;
        }
        double tol = 2.0 * BRENT_TOL * std::fabs(b) + 0.5 * BRENT_TOL;
        double xm = 0.5 * (c - b);
        if (std::fabs(xm) <= tol || std::fabs(fb) < BRENT_TOL) return b;
        if (std::fabs(e) >= tol && std::fabs(fa) > std::fabs(fb)) {
            double s = fb / fa, p, q;
            if (a == c) { p = 2.0 * xm * s; q = 1.0 - s; }
            else {
                double r = fb / fc; q = fa / fc;
                p = s * (2.0 * xm * q * (q - r) - (b - a) * (r - 1.0));
                q = (q - 1.0) * (r - 1.0) * (s - 1.0);
            }
            if (p > 0.0) q = -q; else p = -p;
            if (2.0 * p < std::min(3.0 * xm * q - std::fabs(tol * q), std::fabs(e * q))) {
                e = d; d = p / q;
            } else { d = xm; e = d; }
        } else { d = xm; e = d; }
        a = b; fa = fb;
        b += (std::fabs(d) > tol) ? d : (xm > 0.0 ? tol : -tol);
        fb = f(b);
    }
    throw BootstrapException("Brent: failed to converge after " +
        std::to_string(BRENT_MAX_ITER) + " iterations");
}

// Guard: node times must be strictly increasing (used in all interpolator fits).
static void validate_strictly_increasing(const std::vector<double>& times,
                                         const std::string& who) {
    if (times.empty()) throw CurveException(who + ": empty times");
    for (std::size_t i = 1; i < times.size(); ++i)
        if (times[i] <= times[i-1])
            throw CurveException(who + ": times must be strictly increasing");
}

// ═══════════════════════════════════════════════════════════════════════════
// SECTION 2 — Interpolator Hierarchy  [Strategy Pattern]
// ═══════════════════════════════════════════════════════════════════════════

class Interpolator {
public:
    virtual ~Interpolator() = default;
    virtual void fit(const std::vector<double>& times,
                     const std::vector<double>& log_dfs) = 0;
    [[nodiscard]] virtual double eval(double t) const = 0;
    // Returns d(log_df(t)) / d(log_df[k]) for each node k.
    // Sparse: most entries are zero; only 2–4 are nonzero.
    [[nodiscard]] virtual std::vector<double> gradient(double t) const = 0;
    [[nodiscard]] virtual std::string name() const = 0;

protected:
    std::vector<double> times_;
    std::vector<double> log_dfs_;

    // Find index i such that times_[i] <= t < times_[i+1].
    // Returns times_.size()-1 if t >= last node (right extrapolation).
    [[nodiscard]] std::size_t lower_idx(double t) const {
        if (times_.empty()) throw CurveException("Interpolator not fitted");
        auto it = std::upper_bound(times_.begin(), times_.end(), t);
        if (it == times_.begin()) return 0;              // left extrapolation
        if (it == times_.end())   return times_.size() - 2; // right extrap
        return static_cast<std::size_t>(it - times_.begin()) - 1;
    }
};

// ── LinearInterpolator ───────────────────────────────────────────────────────
// Linear interpolation on log(DF). Extrapolation: flat slope extension.
class LinearInterpolator final : public Interpolator {
public:
    void fit(const std::vector<double>& times,
             const std::vector<double>& log_dfs) override {
        if (times.size() != log_dfs.size() || times.empty())
            throw CurveException("LinearInterpolator: size mismatch or empty");
        validate_strictly_increasing(times, "LinearInterpolator");
        times_    = times;
        log_dfs_  = log_dfs;
    }

    [[nodiscard]] double eval(double t) const override {
        if (times_.size() == 1) return log_dfs_[0];
        std::size_t i = lower_idx(t);
        if (t <= times_.front()) return log_dfs_.front();
        if (t >= times_.back())  return log_dfs_.back();
        double dt = times_[i+1] - times_[i];
        double w  = (t - times_[i]) / dt;
        return (1.0 - w) * log_dfs_[i] + w * log_dfs_[i+1];
    }

    [[nodiscard]] std::vector<double> gradient(double t) const override {
        std::size_t N = times_.size();
        std::vector<double> g(N, 0.0);
        if (N == 1) { g[0] = 1.0; return g; }
        if (t <= times_.front()) { g[0] = 1.0; return g; }
        if (t >= times_.back())  { g[N-1] = 1.0; return g; }
        std::size_t i = lower_idx(t);
        double dt = times_[i+1] - times_[i];
        g[i]   = (times_[i+1] - t) / dt;
        g[i+1] = (t - times_[i])   / dt;
        return g;
    }

    [[nodiscard]] std::string name() const override { return "Linear"; }
};

// ── AQInterpolator ───────────────────────────────────────────────────────────
// Averaged Quadratic interpolation on log(DF).
// For interval [t_i, t_{i+1}], averages two quadratics:
//   Q_L: through (t_{i-1}, v_{i-1}), (t_i, v_i), (t_{i+1}, v_{i+1})
//   Q_R: through (t_i, v_i), (t_{i+1}, v_{i+1}), (t_{i+2}, v_{i+2})
// First interval falls back to linear (no left triplet).
// Last interval only uses Q_L (no right triplet).
class AQInterpolator final : public Interpolator {
public:
    void fit(const std::vector<double>& times,
             const std::vector<double>& log_dfs) override {
        if (times.size() != log_dfs.size() || times.empty())
            throw CurveException("AQInterpolator: size mismatch or empty");
        validate_strictly_increasing(times, "AQInterpolator");
        times_   = times;
        log_dfs_ = log_dfs;
    }

    [[nodiscard]] double eval(double t) const override {
        if (times_.size() == 1) return log_dfs_[0];
        if (t <= times_.front()) return log_dfs_.front();
        if (t >= times_.back())  return log_dfs_.back();
        std::size_t i = lower_idx(t);
        return avg_quad_eval(i, t);
    }

    [[nodiscard]] std::vector<double> gradient(double t) const override {
        std::size_t N = times_.size();
        std::vector<double> g(N, 0.0);
        if (N == 1) { g[0] = 1.0; return g; }
        if (t <= times_.front()) { g[0] = 1.0; return g; }
        if (t >= times_.back())  { g[N-1] = 1.0; return g; }
        std::size_t i = lower_idx(t);
        return avg_quad_grad(i, t);
    }

    [[nodiscard]] std::string name() const override { return "AveragedQuadratic"; }

private:
    // Evaluate a Lagrange quadratic through (x0,y0),(x1,y1),(x2,y2) at t.
    static double lagrange_quad(double t,
                                 double x0, double y0,
                                 double x1, double y1,
                                 double x2, double y2) {
        double L0 = (t-x1)*(t-x2)/((x0-x1)*(x0-x2));
        double L1 = (t-x0)*(t-x2)/((x1-x0)*(x1-x2));
        double L2 = (t-x0)*(t-x1)/((x2-x0)*(x2-x1));
        return y0*L0 + y1*L1 + y2*L2;
    }

    // Gradient of Lagrange quadratic through (x0,_),(x1,_),(x2,_) at t.
    // Returns (dQ/dy0, dQ/dy1, dQ/dy2) = (L0, L1, L2).
    static std::array<double,3> lagrange_quad_grad(double t,
                                                    double x0, double x1, double x2) {
        return {
            (t-x1)*(t-x2)/((x0-x1)*(x0-x2)),
            (t-x0)*(t-x2)/((x1-x0)*(x1-x2)),
            (t-x0)*(t-x1)/((x2-x0)*(x2-x1))
        };
    }

    // For interval i in [0, N-2], compute the averaged quadratic value at t.
    double avg_quad_eval(std::size_t i, double t) const {
        std::size_t N = times_.size();
        bool has_left  = (i > 0);
        bool has_right = (i + 2 < N);

        if (!has_left && !has_right) {
            // Only 2 nodes — pure linear
            double dt = times_[1] - times_[0];
            double w  = (t - times_[0]) / dt;
            return (1.0-w)*log_dfs_[0] + w*log_dfs_[1];
        }
        if (!has_left) {
            // First interval: linear fallback
            double dt = times_[i+1] - times_[i];
            double w  = (t - times_[i]) / dt;
            return (1.0-w)*log_dfs_[i] + w*log_dfs_[i+1];
        }
        if (!has_right) {
            // Last interval: only Q_L
            return lagrange_quad(t,
                times_[i-1], log_dfs_[i-1],
                times_[i],   log_dfs_[i],
                times_[i+1], log_dfs_[i+1]);
        }
        // Interior: distance-weighted average of Q_L and Q_R
        double qL = lagrange_quad(t,
            times_[i-1], log_dfs_[i-1],
            times_[i],   log_dfs_[i],
            times_[i+1], log_dfs_[i+1]);
        double qR = lagrange_quad(t,
            times_[i],   log_dfs_[i],
            times_[i+1], log_dfs_[i+1],
            times_[i+2], log_dfs_[i+2]);
        double dt = times_[i+1] - times_[i];
        double wL = (times_[i+1] - t) / dt;
        double wR = (t - times_[i]) / dt;
        return wL * qL + wR * qR;
    }

    // Gradient of avg_quad_eval w.r.t. each node's log_df.
    std::vector<double> avg_quad_grad(std::size_t i, double t) const {
        std::size_t N = times_.size();
        std::vector<double> g(N, 0.0);
        bool has_left  = (i > 0);
        bool has_right = (i + 2 < N);

        if (!has_left && !has_right) {
            double dt = times_[1] - times_[0];
            double w  = (t - times_[0]) / dt;
            g[0] = 1.0 - w; g[1] = w;
            return g;
        }
        if (!has_left) {
            double dt = times_[i+1] - times_[i];
            double w  = (t - times_[i]) / dt;
            g[i]   = 1.0 - w;
            g[i+1] = w;
            return g;
        }
        if (!has_right) {
            auto [l0,l1,l2] = lagrange_quad_grad(t, times_[i-1], times_[i], times_[i+1]);
            g[i-1] += l0; g[i] += l1; g[i+1] += l2;
            return g;
        }
        // Distance-weighted average of Q_L and Q_R gradients
        auto [lL0,lL1,lL2] = lagrange_quad_grad(t, times_[i-1], times_[i], times_[i+1]);
        auto [lR0,lR1,lR2] = lagrange_quad_grad(t, times_[i],   times_[i+1], times_[i+2]);
        double dt = times_[i+1] - times_[i];
        double wL = (times_[i+1] - t) / dt;
        double wR = (t - times_[i]) / dt;
        g[i-1] += wL * lL0;
        g[i]   += wL * lL1 + wR * lR0;
        g[i+1] += wL * lL2 + wR * lR1;
        g[i+2] += wR * lR2;
        return g;
    }
};

// ── CubicSplineInterpolator ──────────────────────────────────────────────────
// Natural cubic spline on log(DF): S''(t_0)=S''(t_N)=0.
// Adding this class required only: implement Interpolator + register in CurveSystem.
// No changes to CashInstrument, SwapCalibInstrument, CurveBootstrapper,
// SwapPricer, or RiskEngine — demonstrating Strategy / Open-Closed principle.
class CubicSplineInterpolator final : public Interpolator {
public:
    void fit(const std::vector<double>& times,
             const std::vector<double>& log_dfs) override {
        if (times.size() != log_dfs.size() || times.empty())
            throw CurveException("CubicSplineInterpolator: size mismatch or empty");
        validate_strictly_increasing(times, "CubicSplineInterpolator");
        times_   = times;
        log_dfs_ = log_dfs;
        std::size_t n = times_.size();
        h_.resize(n > 1 ? n-1 : 0);
        for (std::size_t i = 0; i+1 < n; ++i)
            h_[i] = times_[i+1] - times_[i];
        recompute_bcd();
    }

    [[nodiscard]] double eval(double t) const override {
        if (times_.size() == 1) return log_dfs_[0];
        if (t <= times_.front()) return log_dfs_.front();
        if (t >= times_.back())  return log_dfs_.back();
        std::size_t i = lower_idx(t);
        double u = t - times_[i];
        return log_dfs_[i] + b_[i]*u + c_[i]*u*u + d_[i]*u*u*u;
    }

    // d(log_df(t))/d(log_df[k]) — exact analytical gradient exploiting spline linearity.
    // S(t) is linear in the node values y_i, so g[k] = eval(t) with y = e_k.
    [[nodiscard]] std::vector<double> gradient(double t) const override {
        std::size_t N = times_.size();
        std::vector<double> g(N, 0.0);
        if (N == 1) { g[0] = 1.0; return g; }
        if (t <= times_.front()) { g[0] = 1.0; return g; }
        if (t >= times_.back())  { g[N-1] = 1.0; return g; }
        std::size_t i = lower_idx(t);
        double u = t - times_[i];
        for (std::size_t k = 0; k < N; ++k) {
            std::vector<double> ey(N, 0.0);
            ey[k] = 1.0;
            auto ck = solve_for_c(ey);
            double bk = (ey[i+1]-ey[i])/h_[i] - h_[i]*(2.0*ck[i]+ck[i+1])/3.0;
            double dk = (ck[i+1]-ck[i])/(3.0*h_[i]);
            g[k] = ey[i] + bk*u + ck[i]*u*u + dk*u*u*u;
        }
        return g;
    }

    [[nodiscard]] std::string name() const override { return "CubicSpline"; }

private:
    std::vector<double> h_, b_, c_, d_;

    // Thomas algorithm for natural cubic spline interior second derivatives.
    // Returns full c[0..N-1] with c[0]=c[N-1]=0.
    [[nodiscard]] std::vector<double> solve_for_c(const std::vector<double>& y) const {
        std::size_t N = y.size();
        std::vector<double> c(N, 0.0);
        if (N <= 2) return c;
        std::size_t m = N - 2;  // interior unknowns
        std::vector<double> diag(m), rhs(m);
        for (std::size_t j = 0; j < m; ++j) {
            diag[j] = 2.0 * (h_[j] + h_[j+1]);
            rhs[j]  = 3.0 * ((y[j+2]-y[j+1])/h_[j+1] - (y[j+1]-y[j])/h_[j]);
        }
        // Forward sweep
        std::vector<double> cd = diag, cr = rhs;
        for (std::size_t j = 1; j < m; ++j) {
            double f = h_[j] / cd[j-1];      // lower[j-1] = h_[j]
            cd[j] -= f * h_[j];              // upper[j-1] = h_[j] (symmetric)
            cr[j] -= f * cr[j-1];
        }
        // Back substitution
        std::vector<double> sol(m);
        sol[m-1] = cr[m-1] / cd[m-1];
        for (int j = static_cast<int>(m)-2; j >= 0; --j)
            sol[j] = (cr[j] - h_[j+1] * sol[j+1]) / cd[j];
        for (std::size_t j = 0; j < m; ++j) c[j+1] = sol[j];
        return c;
    }

    void recompute_bcd() {
        c_ = solve_for_c(log_dfs_);
        std::size_t n = times_.size();
        b_.resize(n > 1 ? n-1 : 0);
        d_.resize(n > 1 ? n-1 : 0);
        for (std::size_t i = 0; i+1 < n; ++i) {
            b_[i] = (log_dfs_[i+1]-log_dfs_[i])/h_[i] - h_[i]*(2.0*c_[i]+c_[i+1])/3.0;
            d_[i] = (c_[i+1]-c_[i])/(3.0*h_[i]);
        }
    }
};

// ═══════════════════════════════════════════════════════════════════════════
// SECTION 3 — DiscountCurve
// ═══════════════════════════════════════════════════════════════════════════

class DiscountCurve {
public:
    explicit DiscountCurve(std::unique_ptr<Interpolator> interp)
        : interp_(std::move(interp)) {}

    void add_node(double t_days, double df_val) {
        if (t_days <= 0.0)
            throw CurveException("DiscountCurve::add_node: node time must be positive");
        if (!times_.empty() && t_days <= times_.back())
            throw CurveException("DiscountCurve::add_node: node times must be strictly increasing");
        if (!(df_val > 0.0))
            throw CurveException("DiscountCurve::add_node: discount factor must be positive");
        double log_df = std::log(df_val);
        times_.push_back(t_days);
        log_dfs_.push_back(log_df);
        interp_->fit(times_, log_dfs_);
    }

    [[nodiscard]] double df(double t) const {
        if (std::fabs(t) < 1e-12) return 1.0;
        if (t < 0.0) throw CurveException("DiscountCurve::df: negative time");
        return std::exp(interp_->eval(t));
    }

    [[nodiscard]] double forward_rate(double t1, double t2) const {
        double tau = DayCount::dcf(t1, t2);
        if (tau <= 0.0) throw CurveException("forward_rate: t2 must be > t1");
        return (df(t1) / df(t2) - 1.0) / tau;
    }

    // d(df(t)) / d(log_df[k]) = df(t) * d(log_df(t))/d(log_df[k])
    // Returns the full gradient vector (length = number of nodes).
    // DF(0)=1 is a constant — its gradient w.r.t. any node is zero.
    [[nodiscard]] std::vector<double> df_gradient_wrt_log_dfs(double t) const {
        if (std::fabs(t) < 1e-12)
            return std::vector<double>(times_.size(), 0.0);
        auto g = interp_->gradient(t);
        double df_t = df(t);
        for (auto& v : g) v *= df_t;
        return g;
    }

    // Raw interpolation gradient: d(log_df(t)) / d(log_df[k])
    // DF(0)=1 is a constant, so log_df(0)=0 regardless of nodes.
    [[nodiscard]] std::vector<double> log_df_gradient(double t) const {
        if (std::fabs(t) < 1e-12)
            return std::vector<double>(times_.size(), 0.0);
        return interp_->gradient(t);
    }

    [[nodiscard]] const std::vector<double>& times()    const { return times_; }
    [[nodiscard]] const std::vector<double>& log_dfs()  const { return log_dfs_; }
    [[nodiscard]] std::size_t                num_nodes() const { return times_.size(); }
    [[nodiscard]] const std::string&         interp_name() const {
        static thread_local std::string n;
        n = interp_->name();
        return n;
    }

private:
    std::unique_ptr<Interpolator> interp_;
    std::vector<double> times_;
    std::vector<double> log_dfs_;
};

// ═══════════════════════════════════════════════════════════════════════════
// SECTION 4 — Instrument Hierarchy  [Template Method / Strategy]
// ═══════════════════════════════════════════════════════════════════════════

class Instrument {
public:
    virtual ~Instrument() = default;
    [[nodiscard]] virtual double maturity_days()  const = 0;
    [[nodiscard]] virtual double pv(const DiscountCurve& curve) const = 0;
    [[nodiscard]] virtual double dpv_d_df_maturity(const DiscountCurve& curve) const = 0;
    [[nodiscard]] virtual std::vector<double> dpv_d_earlier_rates(
        const DiscountCurve& curve,
        const std::vector<double>& earlier_df_vals,
        const std::vector<std::vector<double>>& earlier_bj_rows) const = 0;
    [[nodiscard]] virtual double market_quote() const = 0;
    [[nodiscard]] virtual std::string type()    const = 0;

    // Closed-form bootstrap support (default: false → use Brent's method).
    // Instruments that can express df directly (cash, ZCBs) set this to true
    // so CurveBootstrapper skips Brent and uses the closed-form formulas below.
    [[nodiscard]] virtual bool   has_closed_form_df()  const { return false; }
    [[nodiscard]] virtual double closed_form_df()       const {
        throw CurveException("closed_form_df: not supported by " + type());
    }
    // d(df[k])/d(own_quote) — diagonal of bootstrap Jacobian for closed-form nodes.
    [[nodiscard]] virtual double ddf_d_own_quote() const {
        throw CurveException("ddf_d_own_quote: not supported by " + type());
    }
    // d(PV)/d(own_quote) — used for diagonal of bootstrap Jacobian in Brent nodes.
    [[nodiscard]] virtual double dpv_d_own_quote(const DiscountCurve&) const {
        throw CurveException("dpv_d_own_quote: not supported by " + type());
    }
};

// ── CashInstrument ───────────────────────────────────────────────────────────
// Simple deposit: lend N today, receive N*(1 + r*T/360) at maturity.
// PV = 0 iff df(T) = 1/(1 + r*T/360).
class CashInstrument final : public Instrument {
public:
    CashInstrument(double maturity_days, double rate_pct)
        : maturity_days_(maturity_days), rate_(rate_pct / 100.0) {}

    [[nodiscard]] double maturity_days() const override { return maturity_days_; }
    [[nodiscard]] double market_quote()  const override { return rate_; }
    [[nodiscard]] std::string type()     const override { return "cash"; }

    [[nodiscard]] bool   has_closed_form_df()  const override { return true; }
    [[nodiscard]] double closed_form_df()       const override { return df_from_rate(rate_, maturity_days_); }
    [[nodiscard]] double ddf_d_own_quote()      const override { return ddf_dr(rate_, maturity_days_); }

    // Closed-form DF from cash rate — no curve needed.
    [[nodiscard]] static double df_from_rate(double rate, double T) {
        return 1.0 / (1.0 + rate * DayCount::dcf(0.0, T));
    }

    // dDF/dr (closed-form)
    [[nodiscard]] static double ddf_dr(double rate, double T) {
        double tau = DayCount::dcf(0.0, T);
        double denom = 1.0 + rate * tau;
        return -tau / (denom * denom);
    }

    // PV residual: df(T) - 1/(1+r*T/360). Zero at bootstrap solution.
    [[nodiscard]] double pv(const DiscountCurve& curve) const override {
        return curve.df(maturity_days_) - df_from_rate(rate_, maturity_days_);
    }

    [[nodiscard]] double dpv_d_df_maturity(const DiscountCurve&) const override {
        return 1.0;  // d/d(df(T)) [df(T) - const] = 1
    }

    [[nodiscard]] std::vector<double> dpv_d_earlier_rates(
        const DiscountCurve&,
        const std::vector<double>&,
        const std::vector<std::vector<double>>&) const override {
        return {};  // cash node has no dependence on earlier rates through the curve
    }

private:
    double maturity_days_;
    double rate_;
};

// ── SwapCalibInstrument ───────────────────────────────────────────────────────
// Semi-annual (6m/6m) calibration swap.
// For maturities <= 6M: single exchange at maturity, par rate = cash rate.
class SwapCalibInstrument final : public Instrument {
public:
    SwapCalibInstrument(double maturity_days, double par_rate_pct)
        : maturity_days_(maturity_days), par_rate_(par_rate_pct / 100.0) {}

    [[nodiscard]] double maturity_days() const override { return maturity_days_; }
    [[nodiscard]] double market_quote()  const override { return par_rate_; }
    [[nodiscard]] std::string type()     const override { return "swap_calib"; }

    // Payment dates at semi-annual intervals (every 180 days).
    [[nodiscard]] std::vector<double> payment_dates() const {
        std::vector<double> dates;
        double step = 180.0;  // 6 months = 180 days
        if (maturity_days_ <= step) {
            // Sub-6M: single payment at maturity
            dates.push_back(maturity_days_);
        } else {
            for (double t = step; t < maturity_days_ - 1e-8; t += step)
                dates.push_back(t);
            dates.push_back(maturity_days_);
        }
        return dates;
    }

    // PV of the swap from par-rate payer perspective (should be 0 at par).
    // PV = -N * sum_i [f * tau_i * df(t_i)]  +  N * [df(t_float_0) - df(T)]
    // With N=1, t_float_0 = 0 so df(0) = 1.
    [[nodiscard]] double pv(const DiscountCurve& curve) const override {
        auto dates = payment_dates();
        double fixed_pv = 0.0;
        double prev_t = 0.0;
        for (double t : dates) {
            double tau = DayCount::dcf(prev_t, t);
            fixed_pv += par_rate_ * tau * curve.df(t);
            prev_t = t;
        }
        // Floating leg = df(0) - df(T) = 1 - df(T)
        double float_pv = 1.0 - curve.df(maturity_days_);
        // Payer: pays fixed, receives float
        return float_pv - fixed_pv;
    }

    // Full dPV/d(DF_T) including indirect terms from intermediate coupon interpolation.
    // PV = (1 - DF_T) - par * sum_j [tau_j * DF(t_j)]
    //
    // Direct: d(1 - DF_T)/d(DF_T)            = -1
    //         d(-par * tau_last * DF_T)/d(DF_T) = -par * tau_last
    //
    // Indirect: for each intermediate coupon date t (between prev node and T):
    //   DF(t) = exp(interp(y, t)) where y_T = log(DF_T) is the last node.
    //   d(DF(t))/d(DF_T) = DF(t) * alpha_T(t) / DF_T
    //   where alpha_T(t) = d(log_df(t))/d(log_df_T) from interpolator gradient.
    [[nodiscard]] double dpv_d_df_maturity(const DiscountCurve& curve) const override {
        auto dates = payment_dates();
        double prev_t   = dates.size() > 1 ? dates[dates.size()-2] : 0.0;
        double tau_last = DayCount::dcf(prev_t, maturity_days_);

        // Direct terms
        double result = -(1.0 + par_rate_ * tau_last);

        // Indirect: intermediate coupons that depend on DF_T via interpolation.
        // The current node T is always the LAST node in the curve at bootstrap time.
        std::size_t k_T = curve.num_nodes() - 1;
        double df_T     = curve.df(maturity_days_);

        double prev = 0.0;
        for (std::size_t i = 0; i + 1 < dates.size(); ++i) {  // exclude terminal date
            double t   = dates[i];
            double tau = DayCount::dcf(prev, t);
            auto   g   = curve.log_df_gradient(t);
            if (k_T < g.size() && std::fabs(g[k_T]) > 1e-16) {
                double df_t = curve.df(t);
                result += (-par_rate_ * tau) * df_t * g[k_T] / df_T;
            }
            prev = t;
        }
        return result;
    }

    // dPV/d(rate[j]) = dPV/d(df[k]) * d(df[k])/d(rate[j]) for k < this node,
    // contributed through intermediate payment DFs.
    // This is the off-diagonal part of the bootstrap Jacobian row for this swap node.
    [[nodiscard]] std::vector<double> dpv_d_earlier_rates(
        const DiscountCurve& curve,
        const std::vector<double>& earlier_df_vals,
        const std::vector<std::vector<double>>& earlier_bj_rows) const override {
        std::size_t n_earlier = earlier_bj_rows.size();
        if (n_earlier == 0) return {};
        std::vector<double> result(n_earlier, 0.0);

        auto dates = payment_dates();
        double prev_t = 0.0;
        for (std::size_t pi = 0; pi + 1 < dates.size(); ++pi) {
            double t   = dates[pi];
            double tau = DayCount::dcf(prev_t, t);
            // d(PV)/d(df(t)) = -par_rate_ * tau  (only fixed leg coupon contribution)
            double dpv_ddf_t = -par_rate_ * tau;
            // d(df(t))/d(log_df[k]) * (1/df[k]) = d(df(t))/d(df[k]) via interp
            // We need d(df(t))/d(rate[j]) = sum_k d(df(t))/d(log_df[k]) * (1/df[k]) * d(df[k])/d(rate[j])
            // But d(df[k])/d(rate[j]) = earlier_bj_rows[k][j]
            // And d(df(t))/d(log_df[k]) = df(t) * log_df_gradient(t)[k]
            auto log_g = curve.log_df_gradient(t);  // length = total nodes in curve so far
            double df_t = curve.df(t);
            // Only sum over earlier nodes (k < n_earlier)
            for (std::size_t k = 0; k < std::min(n_earlier, log_g.size()); ++k) {
                double d_df_t_d_log_dfk = df_t * log_g[k];
                double d_log_dfk_d_dfk  = 1.0 / std::max(std::fabs(earlier_df_vals[k]), MIN_DF);
                double d_dft_d_dfk      = d_df_t_d_log_dfk * d_log_dfk_d_dfk;
                for (std::size_t j = 0; j <= k; ++j)
                    result[j] += dpv_ddf_t * d_dft_d_dfk * earlier_bj_rows[k][j];
            }
            prev_t = t;
        }
        return result;
    }

    // d(PV)/d(par_rate) = -annuity — for bootstrap Jacobian diagonal of this swap node.
    [[nodiscard]] double dpv_d_own_quote(const DiscountCurve& curve) const override {
        auto dates = payment_dates();
        double dpv = 0.0, prev = 0.0;
        for (double t : dates) {
            dpv -= DayCount::dcf(prev, t) * curve.df(t);
            prev = t;
        }
        return dpv;
    }

private:
    double maturity_days_;
    double par_rate_;
};

// ── ZeroCouponPriceInstrument ────────────────────────────────────────────────
// Market quote: clean price per 100 notional (e.g. 95.123).
// Calibration: df(T) = price/100 directly — closed-form, no Brent needed.
// Demonstrates Q3 extensibility: adding this instrument required only this class
// plus one factory registration. No changes to bootstrapper, pricer, or risk engine.
class ZeroCouponPriceInstrument final : public Instrument {
public:
    ZeroCouponPriceInstrument(double maturity_days, double price_per_100)
        : maturity_days_(maturity_days), df_(price_per_100 / 100.0) {}

    [[nodiscard]] double maturity_days() const override { return maturity_days_; }
    [[nodiscard]] double market_quote()  const override { return df_ * 100.0; }
    [[nodiscard]] std::string type()     const override { return "zcb"; }

    [[nodiscard]] bool   has_closed_form_df()  const override { return true; }
    [[nodiscard]] double closed_form_df()       const override { return df_; }
    [[nodiscard]] double ddf_d_own_quote()      const override { return 0.01; } // d(df)/d(price_per_100) = 1/100

    [[nodiscard]] double pv(const DiscountCurve& curve) const override {
        return curve.df(maturity_days_) - df_;
    }
    [[nodiscard]] double dpv_d_df_maturity(const DiscountCurve&) const override { return 1.0; }
    [[nodiscard]] std::vector<double> dpv_d_earlier_rates(
        const DiscountCurve&, const std::vector<double>&,
        const std::vector<std::vector<double>>&) const override { return {}; }

private:
    double maturity_days_;
    double df_;
};

// ═══════════════════════════════════════════════════════════════════════════
// SECTION 5 — CurveBootstrapper  [Builder Pattern]
// ═══════════════════════════════════════════════════════════════════════════

struct BootstrapResult {
    std::unique_ptr<DiscountCurve> curve;
    // bootstrap_jacobian[k][j] = d(df[k]) / d(rate[j])   (k >= j, lower triangular)
    std::vector<std::vector<double>> bootstrap_jacobian;
    std::vector<double> bootstrapped_dfs;  // df values at each node
};

class CurveBootstrapper {
public:
    CurveBootstrapper& with_instruments(std::vector<std::unique_ptr<Instrument>> instrs) {
        instruments_ = std::move(instrs);
        std::sort(instruments_.begin(), instruments_.end(),
            [](const auto& a, const auto& b) {
                return a->maturity_days() < b->maturity_days();
            });
        return *this;
    }

    // Accept a factory function instead of a raw unique_ptr so we can clone cheaply.
    // This removes the OCP-violating name-dispatch that was previously in clone_interp():
    // adding CubicSpline now requires zero changes here.
    CurveBootstrapper& with_interpolator(std::function<std::unique_ptr<Interpolator>()> factory) {
        interp_factory_ = std::move(factory);
        return *this;
    }

    [[nodiscard]] BootstrapResult build() const {
        if (!interp_factory_) throw BootstrapException("No interpolator factory set");
        if (instruments_.empty()) throw BootstrapException("No instruments provided");

        BootstrapResult res;
        res.curve = std::make_unique<DiscountCurve>(interp_factory_());
        std::size_t N = instruments_.size();
        res.bootstrap_jacobian.resize(N, std::vector<double>(N, 0.0));
        res.bootstrapped_dfs.resize(N, 0.0);

        for (std::size_t k = 0; k < N; ++k) {
            const auto& instr = *instruments_[k];
            double T = instr.maturity_days();
            double df_k;

            if (instr.has_closed_form_df()) {
                // Cash, ZCBs, and any other closed-form instrument.
                // No type-name switch needed — the virtual dispatch handles it.
                df_k = instr.closed_form_df();
                res.curve->add_node(T, df_k);
                res.bootstrapped_dfs[k] = df_k;
                res.bootstrap_jacobian[k][k] = instr.ddf_d_own_quote();
                // Off-diagonal: 0 — closed-form nodes have no path through earlier DFs.
            } else {
                // Generic Brent solve for instruments whose DF is defined implicitly.
                // Each evaluation builds a TEMPORARY augmented curve with all existing
                // nodes PLUS the trial node at T, so intermediate coupon DFs
                // (e.g. DF(540) when bootstrapping 2Y swap) interpolate correctly.
                auto residual = [&](double df_guess) -> double {
                    auto tmp = make_temp_curve(*res.curve, T, df_guess);
                    return instr.pv(tmp);
                };
                double df_lo = 1e-8;
                double df_hi = k > 0 ? res.bootstrapped_dfs[k-1] : 1.0;
                while (residual(df_hi) * residual(df_lo) > 0.0 && df_hi < 1.0)
                    df_hi = std::min(df_hi * 2.0, 1.0 - 1e-10);
                df_k = brent(residual, df_lo, df_hi);
                res.curve->add_node(T, df_k);
                res.bootstrapped_dfs[k] = df_k;

                double denom     = instr.dpv_d_df_maturity(*res.curve);
                double dpv_d_own = instr.dpv_d_own_quote(*res.curve);
                res.bootstrap_jacobian[k][k] = -dpv_d_own / denom;

                auto earlier_rows = std::vector<std::vector<double>>(
                    res.bootstrap_jacobian.begin(),
                    res.bootstrap_jacobian.begin() + k);
                auto earlier_dfs  = std::vector<double>(
                    res.bootstrapped_dfs.begin(),
                    res.bootstrapped_dfs.begin() + k);
                auto offdiag = instr.dpv_d_earlier_rates(*res.curve, earlier_dfs, earlier_rows);
                for (std::size_t j = 0; j < offdiag.size() && j < k; ++j)
                    res.bootstrap_jacobian[k][j] = -offdiag[j] / denom;
            }
        }
        return res;
    }

private:
    std::vector<std::unique_ptr<Instrument>> instruments_;
    std::function<std::unique_ptr<Interpolator>()> interp_factory_;

    [[nodiscard]] DiscountCurve make_temp_curve(const DiscountCurve& base,
                                                 double extra_t, double extra_df) const {
        DiscountCurve tmp(interp_factory_());
        const auto& ts  = base.times();
        const auto& lds = base.log_dfs();
        for (std::size_t i = 0; i < ts.size(); ++i)
            tmp.add_node(ts[i], std::exp(lds[i]));
        tmp.add_node(extra_t, extra_df);
        return tmp;
    }
};

// ═══════════════════════════════════════════════════════════════════════════
// SECTION 6 — SwapPricer
// ═══════════════════════════════════════════════════════════════════════════

struct SwapSpec {
    double notional;
    double fixed_rate_pct;     // in %
    double maturity_days;
    double fixed_leg_freq_days;
    double float_leg_freq_days;
};

class SwapPricer {
public:
    // PV from fixed-rate payer perspective:
    //   PV = N * [1 - DF(T) - K * sum_j tau_j * DF(t_j)]
    // where K = fixed_rate in decimal, DF(0) = 1 exactly.
    [[nodiscard]] static double pv(const SwapSpec& s, const DiscountCurve& curve) {
        validate(s);
        double K = s.fixed_rate_pct / 100.0;
        double N = s.notional;
        auto fixed_dates = leg_dates(s.maturity_days, s.fixed_leg_freq_days);

        double annuity = 0.0;
        double prev = 0.0;
        for (double t : fixed_dates) {
            annuity += DayCount::dcf(prev, t) * curve.df(t);
            prev = t;
        }

        // Floating leg: no-spread floating telescopes to DF(0) - DF(T) = 1 - DF(T).
        // DF(0) is exactly 1 by definition; we do not query the interpolator at t=0.
        return N * ((1.0 - curve.df(s.maturity_days)) - K * annuity);
    }

    // Par swap rate (decimal): K* such that PV = 0.
    //   K* = (1 - DF(T)) / annuity
    // Returns a decimal, e.g. 0.04719.
    [[nodiscard]] static double par_swap_rate(const SwapSpec& s, const DiscountCurve& curve) {
        validate(s);
        auto fixed_dates = leg_dates(s.maturity_days, s.fixed_leg_freq_days);
        double annuity = 0.0;
        double prev = 0.0;
        for (double t : fixed_dates) {
            annuity += DayCount::dcf(prev, t) * curve.df(t);
            prev = t;
        }
        if (std::fabs(annuity) < 1e-15)
            throw CurveException("par_swap_rate: zero annuity");
        return (1.0 - curve.df(s.maturity_days)) / annuity;
    }

    // dPV/dDF(t) for each payment time t.
    // PV = N * [1 - DF(T) - K * sum_j tau_j * DF(t_j)]
    // => dPV/dDF(t_j) = -N * K * tau_j      (fixed coupon dates)
    // => dPV/dDF(T)  += -N                   (floating leg)
    // Maturity T appears in both: total = -N * K * tau_last - N.
    [[nodiscard]] static std::vector<std::pair<double,double>>
    pricing_gradient(const SwapSpec& s) {
        validate(s);
        double K = s.fixed_rate_pct / 100.0;
        double N = s.notional;

        std::map<double, double> grad_map;
        auto fixed_dates = leg_dates(s.maturity_days, s.fixed_leg_freq_days);

        double prev = 0.0;
        for (double t : fixed_dates) {
            double tau = DayCount::dcf(prev, t);
            grad_map[t] += -N * K * tau;
            prev = t;
        }
        // DF(0) = 1 is a constant — no gradient term. Only DF(T) from float leg:
        grad_map[s.maturity_days] += -N;

        return {grad_map.begin(), grad_map.end()};
    }

private:
    static void validate(const SwapSpec& s) {
        if (s.notional <= 0.0)
            throw CurveException("SwapSpec: notional must be > 0");
        if (s.maturity_days <= 0.0)
            throw CurveException("SwapSpec: maturity_days must be > 0");
        if (s.fixed_leg_freq_days <= 0.0)
            throw CurveException("SwapSpec: fixed_leg_freq_days must be > 0");
        if (s.float_leg_freq_days <= 0.0)
            throw CurveException("SwapSpec: float_leg_freq_days must be > 0");
    }

    static std::vector<double> leg_dates(double maturity_days, double freq_days) {
        std::vector<double> dates;
        if (maturity_days <= freq_days) {
            dates.push_back(maturity_days);
        } else {
            for (double t = freq_days; t < maturity_days - 1e-8; t += freq_days)
                dates.push_back(t);
            dates.push_back(maturity_days);
        }
        return dates;
    }
};

// ── FixedCashflowInstrument ──────────────────────────────────────────────────
// Generic pricing instrument with arbitrary dated cashflows.
// PV = sum_i cf_i * DF(t_i).  dPV/dDF(t_i) = cf_i.
// Demonstrates Q3 extensibility: uses the same RiskEngine::compute as swaps
// without modifying CurveBootstrapper, SwapPricer, or any calibration class.
class FixedCashflowInstrument {
public:
    struct Cashflow { double t; double amount; };

    explicit FixedCashflowInstrument(std::vector<Cashflow> cfs)
        : cashflows_(std::move(cfs)) {}

    [[nodiscard]] double pv(const DiscountCurve& curve) const {
        double total = 0.0;
        for (auto& [t, cf] : cashflows_)
            total += cf * curve.df(t);
        return total;
    }

    // Returns (t, dPV/dDF(t)) pairs — plugs directly into RiskEngine::compute.
    [[nodiscard]] std::vector<std::pair<double,double>> pricing_gradient() const {
        std::vector<std::pair<double,double>> g;
        g.reserve(cashflows_.size());
        for (auto& [t, cf] : cashflows_)
            g.emplace_back(t, cf);
        return g;
    }

private:
    std::vector<Cashflow> cashflows_;
};

// ═══════════════════════════════════════════════════════════════════════════
// SECTION 7 — RiskEngine  (Analytical — 3-Jacobian chain rule)
// ═══════════════════════════════════════════════════════════════════════════

class RiskEngine {
public:
    // Generic overload: takes explicit pricing gradient vector (t, dPV/dDF(t)).
    // Works for SwapPricer, FixedCashflowInstrument, or any future instrument.
    // ρ[j] = sum_t [ (dPV/dDF(t)) * (dDF(t)/dDF[k]) * B[k][j] ]
    //      = P × I × B   (see CLAUDE.md for derivation)
    [[nodiscard]] static std::vector<double> compute(
        const std::vector<std::pair<double,double>>& pricing_grad,
        const DiscountCurve& curve,
        const std::vector<std::vector<double>>& bootstrap_jacobian,
        const std::vector<double>& bootstrapped_dfs)
    {
        std::size_t N = bootstrap_jacobian.size();
        std::vector<double> rho(N, 0.0);
        for (auto& [t, dpv_ddf_t] : pricing_grad) {
            auto alpha = curve.log_df_gradient(t);
            for (std::size_t k = 0; k < std::min(alpha.size(), N); ++k) {
                if (std::fabs(alpha[k]) < 1e-16) continue;
                double df_k  = std::max(bootstrapped_dfs[k], MIN_DF);
                double df_t  = curve.df(t);
                double d_dft_d_dfk = df_t * alpha[k] / df_k;
                for (std::size_t j = 0; j <= k; ++j)
                    rho[j] += dpv_ddf_t * d_dft_d_dfk * bootstrap_jacobian[k][j];
            }
        }
        return rho;
    }

    // Convenience overload for SwapSpec — delegates to generic overload.
    [[nodiscard]] static std::vector<double> compute(
        const SwapSpec& swap,
        const DiscountCurve& curve,
        const std::vector<std::vector<double>>& bootstrap_jacobian,
        const std::vector<double>& bootstrapped_dfs)
    {
        return compute(SwapPricer::pricing_gradient(swap), curve, bootstrap_jacobian, bootstrapped_dfs);
    }
};

// ═══════════════════════════════════════════════════════════════════════════
// SECTION 8 — Factories  [Factory Pattern]
// ═══════════════════════════════════════════════════════════════════════════

class InterpolatorFactory {
    using FactoryFn = std::function<std::unique_ptr<Interpolator>()>;
    std::unordered_map<std::string, FactoryFn> registry_;
public:
    void register_type(std::string id, FactoryFn fn) {
        registry_[std::move(id)] = std::move(fn);
    }
    [[nodiscard]] std::unique_ptr<Interpolator> create(std::string_view id) const {
        return create_factory(id)();
    }
    // Returns the factory function itself — used by CurveBootstrapper for cheap cloning.
    [[nodiscard]] FactoryFn create_factory(std::string_view id) const {
        auto it = registry_.find(std::string(id));
        if (it == registry_.end())
            throw CurveException("Unknown interpolator: " + std::string(id));
        return it->second;
    }
};

class InstrumentFactory {
    using FactoryFn = std::function<std::unique_ptr<Instrument>(double /*maturity*/, double /*quote*/)>;
    std::unordered_map<std::string, FactoryFn> registry_;
public:
    void register_type(std::string id, FactoryFn fn) {
        registry_[std::move(id)] = std::move(fn);
    }
    [[nodiscard]] std::unique_ptr<Instrument> create(std::string_view id,
                                                       double maturity, double quote) const {
        auto it = registry_.find(std::string(id));
        if (it == registry_.end())
            throw CurveException("Unknown instrument: " + std::string(id));
        return it->second(maturity, quote);
    }
};

// ═══════════════════════════════════════════════════════════════════════════
// SECTION 9 — CurveSystem  [Facade Pattern — Q3]
// ═══════════════════════════════════════════════════════════════════════════

class CurveSystem {
public:
    CurveSystem() {
        // Built-in types registered here. Adding a new interpolator or instrument
        // requires only: implement the interface + add one line below.
        // No changes to CurveBootstrapper, SwapPricer, or RiskEngine.
        interp_factory_.register_type("linear",
            [] { return std::make_unique<LinearInterpolator>(); });
        interp_factory_.register_type("aq",
            [] { return std::make_unique<AQInterpolator>(); });
        interp_factory_.register_type("cubic_spline",
            [] { return std::make_unique<CubicSplineInterpolator>(); });

        instr_factory_.register_type("cash",
            [](double mat, double q) { return std::make_unique<CashInstrument>(mat, q); });
        instr_factory_.register_type("swap_calib",
            [](double mat, double q) { return std::make_unique<SwapCalibInstrument>(mat, q); });
        instr_factory_.register_type("zcb",
            [](double mat, double q) { return std::make_unique<ZeroCouponPriceInstrument>(mat, q); });
    }

    // Extensibility hooks — open to new types without modifying existing code.
    void register_interpolator(std::string id,
                                std::function<std::unique_ptr<Interpolator>()> fn) {
        interp_factory_.register_type(std::move(id), std::move(fn));
    }
    void register_instrument(std::string id,
                              std::function<std::unique_ptr<Instrument>(double, double)> fn) {
        instr_factory_.register_type(std::move(id), std::move(fn));
    }

    [[nodiscard]] BootstrapResult calibrate(
        std::string_view instr_type,
        std::string_view interp_type,
        const std::vector<std::pair<double,double>>& maturity_quote_pairs) const
    {
        std::vector<std::unique_ptr<Instrument>> instrs;
        for (auto [mat, q] : maturity_quote_pairs)
            instrs.push_back(instr_factory_.create(instr_type, mat, q));
        CurveBootstrapper bootstrapper;
        bootstrapper.with_instruments(std::move(instrs))
                    .with_interpolator(interp_factory_.create_factory(interp_type));
        return bootstrapper.build();
    }

    [[nodiscard]] double pv(const SwapSpec& s, const DiscountCurve& c) const {
        return SwapPricer::pv(s, c);
    }
    [[nodiscard]] double par(const SwapSpec& s, const DiscountCurve& c) const {
        return SwapPricer::par_swap_rate(s, c);
    }
    [[nodiscard]] std::vector<double> risk(
        const SwapSpec& s, const DiscountCurve& c,
        const std::vector<std::vector<double>>& bj,
        const std::vector<double>& dfs) const {
        return RiskEngine::compute(s, c, bj, dfs);
    }

private:
    InterpolatorFactory interp_factory_;
    InstrumentFactory   instr_factory_;
};

// ═══════════════════════════════════════════════════════════════════════════
// SECTION 10 — CSV I/O
// ═══════════════════════════════════════════════════════════════════════════

struct InputData {
    std::size_t n;
    std::vector<double> cash_maturities;   // days
    std::vector<double> cash_rates;        // %
    std::vector<double> swap_maturities;   // days
    std::vector<double> swap_rates;        // %
    double query_t;                        // days for Q1
    SwapSpec new_swap;
};

// Strip leading/trailing whitespace, carriage returns, and UTF-8 BOM
static std::string trim(std::string s) {
    // Strip UTF-8 BOM (EF BB BF)
    if (s.size() >= 3 &&
        static_cast<unsigned char>(s[0]) == 0xEF &&
        static_cast<unsigned char>(s[1]) == 0xBB &&
        static_cast<unsigned char>(s[2]) == 0xBF)
        s.erase(0, 3);
    auto not_ws = [](unsigned char c){ return !std::isspace(c) && c != '\r'; };
    s.erase(s.begin(), std::find_if(s.begin(), s.end(), not_ws));
    s.erase(std::find_if(s.rbegin(), s.rend(), not_ws).base(), s.end());
    return s;
}

[[nodiscard]] InputData read_input(const std::filesystem::path& path) {
    std::ifstream f(path);
    if (!f) throw ParseException("Cannot open input: " + path.string());
    InputData d{};
    std::string line;

    // Row 1: n
    std::getline(f, line);
    {
        std::istringstream ss(line);
        std::string tok;
        std::getline(ss, tok, ',');
        d.n = static_cast<std::size_t>(std::stoul(trim(tok)));
    }

    // Next n rows: maturity, cash_rate, swap_rate
    for (std::size_t i = 0; i < d.n; ++i) {
        std::getline(f, line);
        std::istringstream ss(line);
        std::string mat_str, cash_str, swap_str;
        std::getline(ss, mat_str, ',');
        std::getline(ss, cash_str, ',');
        std::getline(ss, swap_str, ',');
        double mat = MaturityParser::to_days(trim(mat_str));
        d.cash_maturities.push_back(mat);
        d.cash_rates.push_back(std::stod(trim(cash_str)));
        d.swap_maturities.push_back(mat);
        d.swap_rates.push_back(std::stod(trim(swap_str)));
    }

    // Query t for Q1
    std::getline(f, line);
    {
        std::istringstream ss(line);
        std::string tok;
        std::getline(ss, tok, ',');
        d.query_t = std::stod(trim(tok));
    }

    // New swap spec
    std::getline(f, line);
    {
        std::istringstream ss(line);
        std::string rate_s, mat_s, ff_s, flo_s;
        std::getline(ss, rate_s, ',');
        std::getline(ss, mat_s,  ',');
        std::getline(ss, ff_s,   ',');
        std::getline(ss, flo_s,  ',');
        d.new_swap.notional             = 100.0;
        d.new_swap.fixed_rate_pct       = std::stod(trim(rate_s));
        d.new_swap.maturity_days        = MaturityParser::to_days(trim(mat_s));
        d.new_swap.fixed_leg_freq_days  = MaturityParser::freq_to_days(trim(ff_s));
        d.new_swap.float_leg_freq_days  = MaturityParser::freq_to_days(trim(flo_s));
    }
    return d;
}

void write_output(const std::filesystem::path& path,
                  const std::array<double,4>& q1,
                  const std::array<double,4>& q2_pv,
                  const std::array<double,4>& q2_par,
                  const std::vector<std::array<double,4>>& q2_risk) {
    std::ofstream f(path);
    if (!f) throw CurveException("Cannot open output: " + path.string());
    f << std::fixed << std::setprecision(10);

    // Row 1: Q1 discount factors
    f << q1[0] << "," << q1[1] << "," << q1[2] << "," << q1[3] << "\n";
    // Row 2: Q2.1 PV
    f << q2_pv[0] << "," << q2_pv[1] << "," << q2_pv[2] << "," << q2_pv[3] << "\n";
    // Row 3: Q2.1 Par Swap Rate
    f << q2_par[0] << "," << q2_par[1] << "," << q2_par[2] << "," << q2_par[3] << "\n";
    // Rows 4-17: Q2.2 Risk vectors
    for (auto& row : q2_risk)
        f << row[0] << "," << row[1] << "," << row[2] << "," << row[3] << "\n";
}


// ═══════════════════════════════════════════════════════════════════════════
// SECTION 12 — main()
// ═══════════════════════════════════════════════════════════════════════════

int main(int argc, char* argv[]) {
    std::string input_path  = "Input.csv";
    std::string output_path = "Output.csv";
    if (argc >= 2) input_path  = argv[1];
    if (argc >= 3) output_path = argv[2];

    try {
        InputData d = read_input(input_path);
        CurveSystem sys;

        std::vector<std::pair<double,double>> cash_mq, swap_mq;
        for (std::size_t i = 0; i < d.n; ++i) {
            cash_mq.emplace_back(d.cash_maturities[i], d.cash_rates[i]);
            swap_mq.emplace_back(d.swap_maturities[i], d.swap_rates[i]);
        }

        auto r_cash_lin = sys.calibrate("cash",       "linear", cash_mq);
        auto r_cash_aq  = sys.calibrate("cash",       "aq",     cash_mq);
        auto r_swap_lin = sys.calibrate("swap_calib", "linear", swap_mq);
        auto r_swap_aq  = sys.calibrate("swap_calib", "aq",     swap_mq);

        double qt = d.query_t;
        std::array<double,4> q1 = {
            r_cash_lin.curve->df(qt),
            r_cash_aq.curve->df(qt),
            r_swap_lin.curve->df(qt),
            r_swap_aq.curve->df(qt)
        };

        const SwapSpec& sw = d.new_swap;
        std::array<double,4> q2_pv = {
            sys.pv(sw, *r_cash_lin.curve),
            sys.pv(sw, *r_cash_aq.curve),
            sys.pv(sw, *r_swap_lin.curve),
            sys.pv(sw, *r_swap_aq.curve)
        };
        std::array<double,4> q2_par = {
            sys.par(sw, *r_cash_lin.curve),
            sys.par(sw, *r_cash_aq.curve),
            sys.par(sw, *r_swap_lin.curve),
            sys.par(sw, *r_swap_aq.curve)
        };

        auto rho_cash_lin = sys.risk(sw, *r_cash_lin.curve,
                                     r_cash_lin.bootstrap_jacobian,
                                     r_cash_lin.bootstrapped_dfs);
        auto rho_cash_aq  = sys.risk(sw, *r_cash_aq.curve,
                                     r_cash_aq.bootstrap_jacobian,
                                     r_cash_aq.bootstrapped_dfs);
        auto rho_swap_lin = sys.risk(sw, *r_swap_lin.curve,
                                     r_swap_lin.bootstrap_jacobian,
                                     r_swap_lin.bootstrapped_dfs);
        auto rho_swap_aq  = sys.risk(sw, *r_swap_aq.curve,
                                     r_swap_aq.bootstrap_jacobian,
                                     r_swap_aq.bootstrapped_dfs);

        std::vector<std::array<double,4>> q2_risk(d.n);
        for (std::size_t i = 0; i < d.n; ++i) {
            q2_risk[i] = {
                i < rho_cash_lin.size() ? rho_cash_lin[i] : 0.0,
                i < rho_cash_aq.size()  ? rho_cash_aq[i]  : 0.0,
                i < rho_swap_lin.size() ? rho_swap_lin[i] : 0.0,
                i < rho_swap_aq.size()  ? rho_swap_aq[i]  : 0.0
            };
        }

        write_output(output_path, q1, q2_pv, q2_par, q2_risk);

    } catch (const CurveException& e) {
        std::cerr << "[CurveError] " << e.what() << "\n";
        return 1;
    } catch (const std::exception& e) {
        std::cerr << "[Error] " << e.what() << "\n";
        return 1;
    }
    return 0;
}
