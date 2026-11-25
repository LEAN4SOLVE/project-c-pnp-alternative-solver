// Independent replay of rust/sandbox_fable3.rs and the §78 bsetPin decoder.
// Compile with: c++ -O3 -std=c++17 -ffp-contract=off replay_decoder_census.cpp -o replay
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>

using State = std::vector<double>;
struct Literal { int variable; double sign; };
using Clause = std::array<Literal, 3>;
using Formula = std::vector<Clause>;

struct Rng {
    std::uint64_t state;
    int below(int limit) {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        return static_cast<int>(state % static_cast<unsigned>(limit));
    }
    double sign() { return below(2) == 0 ? 1.0 : -1.0; }
};

Formula planted(int n, int m, Rng& rng) {
    State hidden(n);
    for (double& v : hidden) v = rng.sign();
    Formula result;
    result.reserve(m);
    while (static_cast<int>(result.size()) < m) {
        Clause c{};
        for (auto& lit : c) lit.variable = rng.below(n);
        if (c[0].variable == c[1].variable || c[0].variable == c[2].variable ||
            c[1].variable == c[2].variable) continue;
        bool satisfied = false;
        for (auto& lit : c) {
            lit.sign = rng.sign();
            satisfied |= (lit.sign == hidden[lit.variable]);
        }
        if (!satisfied) {
            auto& lit = c[rng.below(3)];
            lit.sign = hidden[lit.variable];
        }
        result.push_back(c);
    }
    return result;
}

double factor(const Literal& lit, const State& x) {
    return (1.0 - lit.sign * x[lit.variable]) * 0.5;
}

double energy(const Formula& formula, const State& x, State* clauses = nullptr) {
    double total = 0;
    for (std::size_t j = 0; j < formula.size(); ++j) {
        const auto& c = formula[j];
        const double value = factor(c[0], x) * factor(c[1], x) * factor(c[2], x);
        if (clauses) (*clauses)[j] = value;
        total += value;
    }
    return total;
}

bool satisfies(const Formula& formula, const State& vertex) {
    for (const auto& c : formula) {
        bool sat = false;
        for (const auto& lit : c) sat |= (lit.sign == vertex[lit.variable]);
        if (!sat) return false;
    }
    return true;
}

State conditional_decode(const Formula& formula, State x) {
    for (double& coordinate : x) {
        coordinate = 1.0;
        const double e_plus = energy(formula, x);
        coordinate = -1.0;
        if (e_plus <= energy(formula, x)) coordinate = 1.0;
    }
    return x;
}

struct Counts {
    int runs = 0, hits = 0, conditional = 0, sign = 0;
    int epochs = 0, rising = 0;
    long double signed_drop = 0, endpoint_drop = 0;
};

void replay(const Formula& formula, int n, int mode, Counts& counts) {
    ++counts.runs;
    const std::size_t m = formula.size();
    const double h = 1.0 / (1.0 + std::sqrt(static_cast<double>(m)));
    const double base = std::pow(static_cast<double>(m), 8);
    State x(n, 0.0), gradient(n), weight(m, 1.0), memory(m, 1.0), clauses(m);
    double e = energy(formula, x, &clauses);
    const double initial = e;
    for (int epoch = 0; epoch < 4000; ++epoch) {
        if (e < 1.0) {
            ++counts.hits;
            counts.conditional += satisfies(formula, conditional_decode(formula, x));
            for (double& v : x) v = v >= 0.0 ? 1.0 : -1.0;
            counts.sign += satisfies(formula, x);
            break;
        }
        if (mode == 1) {
            const double maximum = *std::max_element(clauses.begin(), clauses.end());
            double sum = 0.0;
            for (std::size_t j = 0; j < m; ++j) {
                weight[j] = std::pow(base, clauses[j] - maximum);
                sum += weight[j];
            }
            for (double& w : weight) w /= sum;
        } else if (mode == 2) {
            double sum = 0.0;
            for (std::size_t j = 0; j < m; ++j) {
                const double next = (1.0 - h * 0.3 * 0.1) * memory[j] +
                                    h * 0.3 * (clauses[j] + 0.1);
                memory[j] = std::min(next, static_cast<double>(n * n));
                sum += memory[j];
            }
            for (std::size_t j = 0; j < m; ++j) weight[j] = memory[j] * (m / sum);
        }
        std::fill(gradient.begin(), gradient.end(), 0.0);
        for (std::size_t j = 0; j < m; ++j) {
            const auto& c = formula[j];
            const double a = factor(c[0], x), b = factor(c[1], x), d = factor(c[2], x);
            gradient[c[0].variable] += weight[j] * (-0.5 * c[0].sign) * (b * d);
            gradient[c[1].variable] += weight[j] * (-0.5 * c[1].sign) * (a * d);
            gradient[c[2].variable] += weight[j] * (-0.5 * c[2].sign) * (a * b);
        }
        for (int i = 0; i < n; ++i) x[i] = std::clamp(x[i] - h * gradient[i], -1.0, 1.0);
        const double next = energy(formula, x, &clauses);
        const long double drop = static_cast<long double>(e) - next;
        ++counts.epochs;
        counts.rising += (drop < 0);
        counts.signed_drop += drop;
        e = next;
        if (std::abs(drop) < 1e-12) break;  // Original census's stall rule.
    }
    counts.endpoint_drop += static_cast<long double>(initial) - e;
}

int main() {
    Counts total;
    std::cout << "mode runs first_hits conditional_witnesses sign_witnesses\n";
    for (int mode = 0; mode < 3; ++mode) {
        Counts c;
        for (double ratio : {3.0, 4.0, 4.26}) {
            for (int n : {20, 40, 80, 160, 320}) {
                const int m = static_cast<int>(std::round(ratio * n));
                Rng rng{UINT64_C(0x9E3779B97F4A7C15) ^ (static_cast<std::uint64_t>(n) << 20)
                        ^ static_cast<std::uint64_t>(ratio * 100.0)};
                for (int seed = 0; seed < 8; ++seed) replay(planted(n, m, rng), n, mode, c);
            }
        }
        total.runs += c.runs;
        total.hits += c.hits;
        total.conditional += c.conditional;
        total.sign += c.sign;
        std::cout << "G" << mode + 1 << " " << c.runs << " " << c.hits << " "
                  << c.conditional << " " << c.sign << std::endl;
        // All executed epochs contribute, including the final step before a stall.
        std::cout << "  epochs " << c.epochs << ", energy rises " << c.rising
                  << ", signed mean drop per executed epoch " << c.signed_drop / c.epochs << "\n";
        if (std::abs(c.signed_drop - c.endpoint_drop) > 1e-9L) {
            std::cerr << "Signed energy changes disagree with the sum of endpoint drops.\n";
            return 1;
        }
    }
    std::cout << "all " << total.runs << " " << total.hits << " " << total.conditional
              << " " << total.sign << "\n";
    return (total.runs == 360 && total.hits == 115 && total.conditional == 115 &&
            total.sign == 73) ? 0 : 1;
}
