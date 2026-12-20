// qdist-check r4: independent checker for QDCERT 2 certificates (CERT-SPEC-r4: b2 block, range replay + attestation merge).
// Written from the specification text only; shares no source file with the searcher.
// ISO C++20, standard library only.
//
//   qdist_check selftest
//   qdist_check verify <code.qdcode> <cert.qdcert> full
//   qdist_check verify <code.qdcode> <cert.qdcert> spot <K> <seed>
//
// Output: canonical key/value lines (section 11), last line "verdict ...". Exit 0 accept, 1 reject, 2 usage.

#include <algorithm>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>

namespace qc {

// ======================= hashing (independent SHA-256) =======================
class Digest256 {
  public:
    Digest256() { init(); }
    void init() {
        static const uint32_t iv[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                                       0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};
        std::memcpy(st_, iv, sizeof(st_));
        fill_ = 0;
        nbytes_ = 0;
    }
    void feed(const void *data, size_t len) {
        const unsigned char *c = static_cast<const unsigned char *>(data);
        nbytes_ += len;
        for (size_t i = 0; i < len; i++) {
            blk_[fill_++] = c[i];
            if (fill_ == 64) { compress(blk_); fill_ = 0; }
        }
    }
    void feed(const std::string &s) { feed(s.data(), s.size()); }
    std::string finish_raw() {
        uint64_t bitlen = nbytes_ * 8ULL;
        std::vector<unsigned char> tail(blk_, blk_ + fill_);
        tail.push_back(0x80);
        while (tail.size() % 64 != 56) tail.push_back(0);
        for (int s = 56; s >= 0; s -= 8) tail.push_back(static_cast<unsigned char>((bitlen >> s) & 0xff));
        for (size_t o = 0; o < tail.size(); o += 64) compress(&tail[o]);
        std::string out(32, '\0');
        for (int i = 0; i < 8; i++)
            for (int b = 0; b < 4; b++) out[static_cast<size_t>(4 * i + b)] = static_cast<char>((st_[i] >> (24 - 8 * b)) & 0xff);
        init();
        return out;
    }

  private:
    uint32_t st_[8];
    unsigned char blk_[64] = {};
    size_t fill_ = 0;
    uint64_t nbytes_ = 0;
    static uint32_t ror(uint32_t v, unsigned s) { return (v >> s) | (v << (32u - s)); }
    void compress(const unsigned char *blk) {
        static const uint32_t rc[64] = {
            0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
            0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
            0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
            0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
            0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
            0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
            0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
            0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};
        uint32_t W[64];
        for (int t = 0; t < 64; t++) {
            if (t < 16) {
                W[t] = 0;
                for (int b = 0; b < 4; b++) W[t] = (W[t] << 8) | blk[4 * t + b];
            } else {
                uint32_t a = W[t - 15], b = W[t - 2];
                W[t] = W[t - 16] + (ror(a, 7) ^ ror(a, 18) ^ (a >> 3)) + W[t - 7] + (ror(b, 17) ^ ror(b, 19) ^ (b >> 10));
            }
        }
        uint32_t v[8];
        std::memcpy(v, st_, sizeof(v));
        for (int t = 0; t < 64; t++) {
            uint32_t T1 = v[7] + (ror(v[4], 6) ^ ror(v[4], 11) ^ ror(v[4], 25)) + ((v[4] & v[5]) ^ ((~v[4]) & v[6])) + rc[t] + W[t];
            uint32_t T2 = (ror(v[0], 2) ^ ror(v[0], 13) ^ ror(v[0], 22)) + ((v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]));
            for (int i = 7; i > 0; i--) v[i] = v[i - 1];
            v[4] += T1;
            v[0] = T1 + T2;
        }
        for (int i = 0; i < 8; i++) st_[i] += v[i];
    }
};

std::string hexify(const std::string &raw) {
    const char *d = "0123456789abcdef";
    std::string h;
    for (unsigned char c : raw) { h += d[c >> 4]; h += d[c & 15]; }
    return h;
}
std::string sha256_raw(const std::string &s) { Digest256 d; d.feed(s); return d.finish_raw(); }
std::string sha256_hex(const std::string &s) { return hexify(sha256_raw(s)); }

std::string merkle(const std::vector<std::string> &L, size_t a, size_t b) {
    if (b - a == 1) return sha256_raw(std::string(1, '\0') + L[a]);
    size_t k = 1;
    while ((k << 1) < b - a) k <<= 1;
    return sha256_raw(std::string(1, '\1') + merkle(L, a, a + k) + merkle(L, a + k, b));
}

// ======================= exceptions-free rejection =======================
struct Reject { std::string why; };

// ======================= prime field =======================
struct GF {
    int p;
    int inverse(int a) const { for (int b = 1; b < p; b++) if ((a * b) % p == 1) return b; return 0; }
    int norm(int a) const { a %= p; return a < 0 ? a + p : a; }
};

typedef std::vector<int> Row;

struct Problem {
    GF f{2};
    int n = 0, m = 0;
    std::vector<Row> gens;
    std::string raw;
};

// Echelon form for membership tests (rows over F_p of length 2n)
struct Echelon {
    std::vector<Row> rows;
    std::vector<int> lead;
    GF f{2};
    void build(const std::vector<Row> &in, const GF &F) {
        f = F;
        rows.clear(); lead.clear();
        for (const Row &r0 : in) insert(r0);
    }
    Row reduce(Row v) const {
        for (size_t i = 0; i < rows.size(); i++) {
            int c = v[static_cast<size_t>(lead[i])];
            if (!c) continue;
            for (size_t j = 0; j < v.size(); j++) v[j] = f.norm(v[j] - c * rows[i][j]);
        }
        return v;
    }
    bool insert(const Row &r0) {
        Row v = reduce(r0);
        size_t piv = 0;
        while (piv < v.size() && v[piv] == 0) piv++;
        if (piv == v.size()) return false;
        int iv = f.inverse(v[piv]);
        for (int &x : v) x = f.norm(x * iv);
        for (size_t i = 0; i < rows.size(); i++) {
            int c = rows[i][piv];
            if (c) for (size_t j = 0; j < v.size(); j++) rows[i][j] = f.norm(rows[i][j] - c * v[j]);
        }
        rows.push_back(v);
        lead.push_back(static_cast<int>(piv));
        return true;
    }
    bool contains(const Row &v) const {
        Row r = reduce(v);
        return std::all_of(r.begin(), r.end(), [](int x) { return x == 0; });
    }
};

int pauli_weight(const Row &v, int n) {
    int w = 0;
    for (int q = 0; q < n; q++) w += (v[static_cast<size_t>(q)] != 0 || v[static_cast<size_t>(n + q)] != 0) ? 1 : 0;
    return w;
}

// syn_r = sum_q h.x[q] v.z[q] - h.z[q] v.x[q]
std::vector<int> syn_of(const Problem &P, const Row &v) {
    std::vector<int> s(static_cast<size_t>(P.m), 0);
    for (int r = 0; r < P.m; r++) {
        long acc = 0;
        const Row &h = P.gens[static_cast<size_t>(r)];
        for (int q = 0; q < P.n; q++)
            acc += static_cast<long>(h[static_cast<size_t>(q)]) * v[static_cast<size_t>(P.n + q)] -
                   static_cast<long>(h[static_cast<size_t>(P.n + q)]) * v[static_cast<size_t>(q)];
        s[static_cast<size_t>(r)] = P.f.norm(static_cast<int>(acc % P.f.p));
    }
    return s;
}

// The p^2-1 labels in CERT-SPEC section 1 order
std::vector<std::pair<int, int>> label_order(const GF &F) {
    std::vector<std::pair<int, int>> proj;
    proj.emplace_back(0, 1);
    proj.emplace_back(1, 0);
    for (int z = 1; z < F.p; z++) proj.emplace_back(1, z);
    std::vector<std::pair<int, int>> out = proj;
    for (const auto &l : proj)
        for (int s = 2; s < F.p; s++) out.emplace_back(F.norm(l.first * s), F.norm(l.second * s));
    return out;
}

// ======================= strict line parsing =======================
std::vector<std::string> split_ws(const std::string &line) {
    std::vector<std::string> t;
    std::string cur;
    for (char c : line) {
        if (c == ' ') { if (cur.empty()) throw Reject{"format_double_space"}; t.push_back(cur); cur.clear(); }
        else cur += c;
    }
    if (cur.empty()) throw Reject{"format_trailing_space"};
    t.push_back(cur);
    return t;
}
long long to_int(const std::string &s) {
    if (s.empty() || s.size() > 18) throw Reject{"format_int"};
    for (char c : s) if (c < '0' || c > '9') throw Reject{"format_int"};
    if (s.size() > 1 && s[0] == '0') throw Reject{"format_int_leading_zero"};
    return std::stoll(s);
}
void expect(const std::vector<std::string> &t, size_t i, const char *kw) {
    if (i >= t.size() || t[i] != kw) throw Reject{std::string("format_expect_") + kw};
}
bool is_hex64(const std::string &s) {
    if (s.size() != 64) return false;
    for (char c : s) if (!((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f'))) return false;
    return true;
}

std::vector<std::string> split_lines(const std::string &raw) {
    std::vector<std::string> L;
    std::string cur;
    for (char c : raw) {
        if (c == '\r') throw Reject{"format_cr"};
        if (c == '\n') { L.push_back(cur); cur.clear(); } else cur += c;
    }
    if (!cur.empty()) throw Reject{"format_no_final_lf"};
    return L;
}

Problem load_code(const std::string &path) {
    std::ifstream in(path, std::ios::binary);
    if (!in) throw Reject{"io_code"};
    std::ostringstream ss; ss << in.rdbuf();
    Problem P; P.raw = ss.str();
    auto L = split_lines(P.raw);
    if (L.size() < 2 || L[0] != "QDCODE 1") throw Reject{"code_magic"};
    auto h = split_ws(L[1]);
    if (h.size() != 3) throw Reject{"code_header"};
    P.f.p = static_cast<int>(to_int(h[0])); P.n = static_cast<int>(to_int(h[1])); P.m = static_cast<int>(to_int(h[2]));
    if (P.f.p != 2 && P.f.p != 3 && P.f.p != 5) throw Reject{"code_field"};
    if (P.n < 1 || P.n > 256 || P.m < 1 || P.m > 256) throw Reject{"code_dims"};
    if (L.size() != static_cast<size_t>(P.m) + 2) throw Reject{"code_rowcount"};
    for (int r = 0; r < P.m; r++) {
        auto t = split_ws(L[static_cast<size_t>(r) + 2]);
        if (t.size() != static_cast<size_t>(2 * P.n)) throw Reject{"code_rowlen"};
        Row row;
        for (auto &x : t) { long long v = to_int(x); if (v >= P.f.p) throw Reject{"code_entry"}; row.push_back(static_cast<int>(v)); }
        P.gens.push_back(row);
    }
    return P;
}

Row parse_vec(const std::vector<std::string> &t, size_t from, const Problem &P) {
    if (from + static_cast<size_t>(2 * P.n) > t.size()) throw Reject{"format_vec_short"};
    Row v;
    for (size_t i = from; i < from + static_cast<size_t>(2 * P.n); i++) {
        long long x = to_int(t[i]);
        if (x >= P.f.p) throw Reject{"format_vec_entry"};
        v.push_back(static_cast<int>(x));
    }
    return v;
}

// ======================= replay engine (CERT-SPEC 5) =======================
typedef std::bitset<256> Mask;

struct SiteOp { int site; int x; int z; std::vector<std::pair<int, int>> eff; };

struct Repr { Row vec; int wt; int scale; };

class Replayer {
  public:
    Replayer(const Problem &P, const Echelon &S) : P_(P), S_(S) {
        auto labs = label_order(P.f);
        A_ = static_cast<int>(labs.size());
        perCheck_.assign(static_cast<size_t>(P.m), {});
        for (int q = 0; q < P.n; q++)
            for (int a = 0; a < A_; a++) {
                SiteOp o{q, labs[static_cast<size_t>(a)].first, labs[static_cast<size_t>(a)].second, {}};
                for (int r = 0; r < P.m; r++) {
                    const Row &h = P.gens[static_cast<size_t>(r)];
                    int v = P.f.norm(h[static_cast<size_t>(q)] * o.z - h[static_cast<size_t>(P.n + q)] * o.x);
                    if (v) { o.eff.emplace_back(r, v); perCheck_[static_cast<size_t>(r)].push_back(static_cast<int>(ops_.size())); }
                }
                maxEff_ = std::max(maxEff_, static_cast<int>(o.eff.size()));
                ops_.push_back(o);
            }
        neigh_.assign(static_cast<size_t>(P.m), Mask());
        for (int q = 0; q < P.n; q++) {
            Mask touch;
            for (int r = 0; r < P.m; r++) {
                const Row &h = P.gens[static_cast<size_t>(r)];
                if (h[static_cast<size_t>(q)] || h[static_cast<size_t>(P.n + q)]) touch.set(static_cast<size_t>(r));
            }
            for (int r = 0; r < P.m; r++) if (touch.test(static_cast<size_t>(r))) neigh_[static_cast<size_t>(r)] |= touch;
        }
        for (int r = 0; r < P.m; r++) neigh_[static_cast<size_t>(r)].set(static_cast<size_t>(r));
        synd_.assign(static_cast<size_t>(P.m), 0);
        taken_.assign(static_cast<size_t>(P.n), false);
        banned_.assign(ops_.size(), false);
        partial_.assign(static_cast<size_t>(2 * P.n), 0);
    }

    // B2 (5.1). Throws Reject on violation.
    void prepare_b2() {
        int lines = P_.f.p + 1;
        auto consider = [&](const Row &e, int wt, int o1, int o2) {
            std::vector<int> s(static_cast<size_t>(P_.m), 0);
            for (int o : {o1, o2}) {
                if (o < 0) continue;
                for (const auto &ef : ops_[static_cast<size_t>(o)].eff)
                    s[static_cast<size_t>(ef.first)] = P_.f.norm(s[static_cast<size_t>(ef.first)] + ef.second);
            }
            size_t j = 0;
            while (j < s.size() && s[j] == 0) j++;
            if (j == s.size()) { if (!S_.contains(e)) throw Reject{"b2_low_weight_logical"}; return; }
            int sc = P_.f.inverse(s[j]);
            std::string key;
            for (int x : s) key += static_cast<char>(P_.f.norm(x * sc));
            auto it = cls_.find(key);
            if (it == cls_.end()) { cls_[key] = Repr{e, wt, s[j]}; return; }
            int lam = P_.f.norm(s[j] * P_.f.inverse(it->second.scale));
            Row d(e.size());
            for (size_t i = 0; i < e.size(); i++) d[i] = P_.f.norm(e[i] - lam * it->second.vec[i]);
            if (!S_.contains(d)) throw Reject{"b2_low_weight_logical"};
            if (wt < it->second.wt) it->second = Repr{e, wt, s[j]};
        };
        for (int q = 0; q < P_.n; q++)
            for (int a = 0; a < lines; a++) {
                Row e(static_cast<size_t>(2 * P_.n), 0);
                const SiteOp &o = ops_[static_cast<size_t>(q * A_ + a)];
                e[static_cast<size_t>(q)] = o.x; e[static_cast<size_t>(P_.n + q)] = o.z;
                consider(e, 1, q * A_ + a, -1);
            }
        for (int q1 = 0; q1 < P_.n; q1++)
            for (int a1 = 0; a1 < lines; a1++)
                for (int q2 = q1 + 1; q2 < P_.n; q2++)
                    for (int a2 = 0; a2 < A_; a2++) {
                        Row e(static_cast<size_t>(2 * P_.n), 0);
                        const SiteOp &o1 = ops_[static_cast<size_t>(q1 * A_ + a1)];
                        const SiteOp &o2 = ops_[static_cast<size_t>(q2 * A_ + a2)];
                        e[static_cast<size_t>(q1)] = o1.x; e[static_cast<size_t>(P_.n + q1)] = o1.z;
                        e[static_cast<size_t>(q2)] = o2.x; e[static_cast<size_t>(P_.n + q2)] = o2.z;
                        consider(e, 2, q1 * A_ + a1, q2 * A_ + a2);
                    }
    }

    struct RootState { std::vector<int> elig; bool zero; };

    // Set up root (5.2/5.3): leaves engine state at the root.
    RootState enter_root(int rootSite, int line) {
        std::fill(taken_.begin(), taken_.end(), false);
        std::fill(banned_.begin(), banned_.end(), false);
        std::fill(partial_.begin(), partial_.end(), 0);
        std::fill(synd_.begin(), synd_.end(), 0);
        viol_.reset();
        for (int q = 0; q < rootSite; q++) taken_[static_cast<size_t>(q)] = true;
        rootOp_ = rootSite * A_ + line;
        place(rootOp_);
        RootState rs;
        rs.zero = viol_.none();
        if (!rs.zero) {
            int ck = choose_check();
            rs.elig = eligible_at(ck);
        }
        return rs;
    }

    // Replay cell j at the current root (engine must be at the root state). Returns node count; fills tr.
    uint64_t replay_cell(const std::vector<int> &elig, int j, int D, uint32_t ri, std::string &trHex) {
        Digest256 h;
        h.feed("QDTR1", 5);
        unsigned char hdr[8];
        for (int b = 0; b < 4; b++) hdr[b] = static_cast<unsigned char>((ri >> (24 - 8 * b)) & 0xff);
        for (int b = 0; b < 4; b++) hdr[4 + b] = static_cast<unsigned char>((static_cast<uint32_t>(j) >> (24 - 8 * b)) & 0xff);
        h.feed(hdr, 8);
        for (int t = 0; t < j; t++) banned_[static_cast<size_t>(elig[static_cast<size_t>(t)])] = true;
        count_ = 0;
        hasher_ = &h;
        int o = elig[static_cast<size_t>(j)];
        shift(o, +1);
        if (static_cast<int>(viol_.count()) <= maxEff_ * (D - 2) && !packing_over(D - 2)) {
            assign_site(o, true);
            explore(D - 2, o);
            assign_site(o, false);
        }
        shift(o, -1);
        for (int t = 0; t < j; t++) banned_[static_cast<size_t>(elig[static_cast<size_t>(t)])] = false;
        hasher_ = nullptr;
        trHex = hexify(h.finish_raw());
        return count_;
    }

    bool hit() const { return hit_; }

  private:
    const Problem &P_;
    const Echelon &S_;
    int A_ = 0, maxEff_ = 0, rootOp_ = 0;
    std::vector<SiteOp> ops_;
    std::vector<std::vector<int>> perCheck_;
    std::vector<Mask> neigh_;
    std::map<std::string, Repr> cls_;
    std::vector<int> synd_;
    Mask viol_;
    std::vector<bool> taken_, banned_;
    Row partial_;
    uint64_t count_ = 0;
    Digest256 *hasher_ = nullptr;
    bool hit_ = false;

    void shift(int o, int sign) {
        for (const auto &e : ops_[static_cast<size_t>(o)].eff) {
            int &cell = synd_[static_cast<size_t>(e.first)];
            cell = P_.f.norm(cell + sign * e.second);
            viol_.set(static_cast<size_t>(e.first), cell != 0);
        }
    }
    void assign_site(int o, bool on) {
        const SiteOp &s = ops_[static_cast<size_t>(o)];
        taken_[static_cast<size_t>(s.site)] = on;
        partial_[static_cast<size_t>(s.site)] = on ? s.x : 0;
        partial_[static_cast<size_t>(P_.n + s.site)] = on ? s.z : 0;
    }
    void place(int o) { shift(o, +1); assign_site(o, true); }

    bool packing_over(int limit) const {
        Mask rest = viol_;
        int k = 0;
        for (size_t i = 0; i < static_cast<size_t>(P_.m); i++) {
            if (!rest.test(i)) continue;
            if (++k > limit) return true;
            rest &= ~neigh_[i];
        }
        return false;
    }
    int live_count(int ck) const {
        int c = 0;
        for (int o : perCheck_[static_cast<size_t>(ck)])
            if (!taken_[static_cast<size_t>(ops_[static_cast<size_t>(o)].site)] && !banned_[static_cast<size_t>(o)]) c++;
        return c;
    }
    int choose_check() const {
        int arg = -1, best = 1 << 30;
        for (int r = 0; r < P_.m; r++) {
            if (!viol_.test(static_cast<size_t>(r))) continue;
            int c = live_count(r);
            if (c <= 1) return r;
            if (c < best) { best = c; arg = r; }
        }
        return arg;
    }
    std::vector<int> eligible_at(int ck) const {
        std::vector<int> e;
        if (ck < 0) return e;
        for (int o : perCheck_[static_cast<size_t>(ck)])
            if (!taken_[static_cast<size_t>(ops_[static_cast<size_t>(o)].site)] && !banned_[static_cast<size_t>(o)]) e.push_back(o);
        return e;
    }
    void complete(int left) {
        size_t j = 0;
        while (j < synd_.size() && synd_[j] == 0) j++;
        int sc = P_.f.inverse(synd_[j]);
        std::string key;
        for (int x : synd_) key += static_cast<char>(P_.f.norm(x * sc));
        auto it = cls_.find(key);
        if (it == cls_.end() || it->second.wt > left) return;
        int mu = P_.f.norm(-synd_[j] * P_.f.inverse(it->second.scale));
        Row c = partial_;
        for (size_t i = 0; i < c.size(); i++) c[i] = P_.f.norm(c[i] + mu * it->second.vec[i]);
        if (!S_.contains(c)) hit_ = true;
    }
    void explore(int left, int via) {
        count_++;
        unsigned char rec[3] = {static_cast<unsigned char>(left), static_cast<unsigned char>((via >> 8) & 0xff),
                                static_cast<unsigned char>(via & 0xff)};
        hasher_->feed(rec, 3);
        if (viol_.none()) { if (!S_.contains(partial_)) hit_ = true; return; }
        if (left <= 2) { complete(left); return; }
        std::vector<int> E = eligible_at(choose_check());
        for (int o : E) {
            shift(o, +1);
            if (static_cast<int>(viol_.count()) <= maxEff_ * (left - 1) && !packing_over(left - 1)) {
                assign_site(o, true);
                explore(left - 1, o);
                assign_site(o, false);
            }
            shift(o, -1);
            banned_[static_cast<size_t>(o)] = true;
            if (hit_) break;
        }
        for (int o : E) banned_[static_cast<size_t>(o)] = false;
    }
};

// ======================= checks =======================
struct Report { std::vector<std::string> lines; void add(const std::string &s) { lines.push_back(s); } };

unsigned long long choose(int n, int k) {
    if (k < 0 || k > n) return 0;
    unsigned long long r = 1;
    for (int i = 0; i < k; i++) r = r * static_cast<unsigned long long>(n - i) / static_cast<unsigned long long>(i + 1);
    return r;
}

void check_pure(const Problem &P, int t, unsigned long long ballClaim, const std::string &digClaim, Report &R) {
    auto labs = label_order(P.f);
    int A = static_cast<int>(labs.size());
    unsigned long long N = 0;
    for (int w = 0; w <= t; w++) { unsigned long long c = choose(P.n, w); for (int i = 0; i < w; i++) c *= static_cast<unsigned long long>(A); N += c; }
    if (N != ballClaim) throw Reject{"pure_ball_count"};
    std::vector<std::vector<int>> colSyn;
    for (int q = 0; q < P.n; q++)
        for (int a = 0; a < A; a++) {
            Row e(static_cast<size_t>(2 * P.n), 0);
            e[static_cast<size_t>(q)] = labs[static_cast<size_t>(a)].first;
            e[static_cast<size_t>(P.n + q)] = labs[static_cast<size_t>(a)].second;
            colSyn.push_back(syn_of(P, e));
        }
    std::vector<std::string> all;
    all.reserve(N);
    // odometer over (sites ascending, labels)
    for (int w = 0; w <= t; w++) {
        if (w == 0) { all.push_back(std::string(static_cast<size_t>(P.m), '\0')); continue; }
        std::vector<int> site(static_cast<size_t>(w)), lab(static_cast<size_t>(w), 0);
        for (int i = 0; i < w; i++) site[static_cast<size_t>(i)] = i;
        while (true) {
            std::vector<int> s(static_cast<size_t>(P.m), 0);
            for (int i = 0; i < w; i++) {
                const auto &cs = colSyn[static_cast<size_t>(site[static_cast<size_t>(i)] * A + lab[static_cast<size_t>(i)])];
                for (int r = 0; r < P.m; r++) s[static_cast<size_t>(r)] += cs[static_cast<size_t>(r)];
            }
            std::string k(static_cast<size_t>(P.m), '\0');
            for (int r = 0; r < P.m; r++) k[static_cast<size_t>(r)] = static_cast<char>(s[static_cast<size_t>(r)] % P.f.p);
            all.push_back(k);
            int i = w - 1;
            while (i >= 0 && lab[static_cast<size_t>(i)] == A - 1) { lab[static_cast<size_t>(i)] = 0; i--; }
            if (i >= 0) { lab[static_cast<size_t>(i)]++; continue; }
            int j = w - 1;
            while (j >= 0 && site[static_cast<size_t>(j)] == P.n - w + j) j--;
            if (j < 0) break;
            site[static_cast<size_t>(j)]++;
            for (int u = j + 1; u < w; u++) site[static_cast<size_t>(u)] = site[static_cast<size_t>(u - 1)] + 1;
        }
    }
    if (all.size() != N) throw Reject{"pure_enum"};
    std::sort(all.begin(), all.end());
    for (size_t i = 1; i < all.size(); i++) if (all[i] == all[i - 1]) throw Reject{"pure_not_injective"};
    Digest256 d;
    for (const auto &s : all) d.feed(s);
    if (hexify(d.finish_raw()) != digClaim) throw Reject{"pure_digest"};
    R.add("pure ok t " + std::to_string(t) + " ball " + std::to_string(N) + " lower " + std::to_string(2 * t + 1));
}

void check_logical(const Problem &P, const Echelon &S, int w, const Row &v, Report &R) {
    if (pauli_weight(v, P.n) != w) throw Reject{"logical_weight"};
    auto s = syn_of(P, v);
    for (int x : s) if (x) throw Reject{"logical_not_commuting"};
    if (S.contains(v)) throw Reject{"logical_in_stabilizer"};
    R.add("logical ok weight " + std::to_string(w));
    R.add("obligation witness verified yes (commutes with every row, not in S, weight recomputed)");
}

void check_nonlccss(const Problem &P, const Echelon &S, int q, const std::vector<std::pair<Row, Row>> &pr, Report &R) {
    if (q < 0 || q >= P.n) throw Reject{"nonlccss_site"};
    std::vector<std::pair<int, int>> labs;
    for (const auto &uv : pr) {
        const Row &u = uv.first, &v = uv.second;
        if (!S.contains(u) || !S.contains(v)) throw Reject{"nonlccss_not_in_stabilizer"};
        int ux = u[static_cast<size_t>(q)], uz = u[static_cast<size_t>(P.n + q)];
        int vx = v[static_cast<size_t>(q)], vz = v[static_cast<size_t>(P.n + q)];
        if ((ux == 0 && uz == 0) || (vx == 0 && vz == 0)) throw Reject{"nonlccss_blank_label"};
        for (int j = 0; j < P.n; j++) {
            if (j == q) continue;
            bool uon = u[static_cast<size_t>(j)] || u[static_cast<size_t>(P.n + j)];
            bool von = v[static_cast<size_t>(j)] || v[static_cast<size_t>(P.n + j)];
            if (uon && von) throw Reject{"nonlccss_not_apart"};
        }
        labs.emplace_back(ux, uz);
    }
    for (size_t a = 0; a < 3; a++)
        for (size_t b = a + 1; b < 3; b++)
            if (P.f.norm(labs[a].first * labs[b].second - labs[a].second * labs[b].first) == 0) throw Reject{"nonlccss_parallel_labels"};
    R.add("nonlccss ok site " + std::to_string(q));
}


std::string group_hash(const Problem &P, const Echelon &S) {
    std::vector<size_t> ord(S.rows.size());
    for (size_t i = 0; i < ord.size(); i++) ord[i] = i;
    std::sort(ord.begin(), ord.end(), [&](size_t a, size_t b) { return S.lead[a] < S.lead[b]; });
    std::string g = "QDGROUP1 " + std::to_string(P.f.p) + " " + std::to_string(P.n) + " " + std::to_string(S.rows.size()) + "\n";
    for (size_t i : ord) {
        const Row &rw = S.rows[i];
        for (size_t j = 0; j < rw.size(); j++) { if (j) g += ' '; g += static_cast<char>('0' + rw[j]); }
        g += '\n';
    }
    return sha256_hex(g);
}

void check_symmetry(const Problem &P, const Echelon &S, int b) {
    if (b <= 1) return;
    for (const Row &h : P.gens) {
        Row g(h.size(), 0);
        for (int q = 0; q < P.n; q++) {
            int pq = (q / b) * b + ((q % b) + 1) % b;
            g[static_cast<size_t>(pq)] = h[static_cast<size_t>(q)];
            g[static_cast<size_t>(P.n + pq)] = h[static_cast<size_t>(P.n + q)];
        }
        if (!S.contains(g)) throw Reject{"sym_not_automorphism"};
    }
}

std::string read_file(const std::string &path, const char *why) {
    std::ifstream in(path, std::ios::binary);
    if (!in) throw Reject{why};
    std::ostringstream ss; ss << in.rdbuf();
    return ss.str();
}

// CERT-SPEC-r4 5A: replay one QDCELLS part and attest it
int run_replay(const std::string &codePath, const std::string &partPath) {
    Report R;
    R.add("qdist-check 1 attest");
    try {
        Problem P = load_code(codePath);
        auto L = split_lines(read_file(partPath, "io_part"));
        if (L.size() < 6 || L[0] != "QDCELLS 1" || L.back() != "end") throw Reject{"part_format"};
        for (int i = 0; i < P.m; i++) {
            auto s = syn_of(P, P.gens[static_cast<size_t>(i)]);
            for (int x : s) if (x) throw Reject{"code_not_isotropic"};
        }
        Echelon S; S.build(P.gens, P.f);
        std::string codeSha = sha256_hex(P.raw), gh = group_hash(P, S);
        if (L[1] != "code_sha256 " + codeSha) throw Reject{"code_hash_mismatch"};
        if (L[2] != "group_sha256 " + gh) throw Reject{"group_hash_mismatch"};
        auto h = split_ws(L[3]);
        size_t i = 0;
        expect(h, i++, "bnb"); expect(h, i++, "D");
        int D = static_cast<int>(to_int(h.at(i++)));
        expect(h, i++, "sym");
        int b = 1; std::string symTxt = "none";
        if (i < h.size() && h[i] == "none") { i++; }
        else if (i < h.size() && h[i] == "block") { i++; b = static_cast<int>(to_int(h.at(i++))); symTxt = "block " + std::to_string(b); }
        else throw Reject{"format_sym"};
        if (h.size() != i + 4) throw Reject{"format_part_header"};
        expect(h, i, "roots"); expect(h, i + 2, "cells");
        long long nRoots = to_int(h[i + 1]), nCells = to_int(h[i + 3]);
        if (D < 5 || b < 1 || P.n % b != 0 || symTxt == "block 1") throw Reject{"part_params"};
        auto rg = split_ws(L[4]);
        if (rg.size() != 6) throw Reject{"format_range"};
        expect(rg, 0, "range"); expect(rg, 3, "cells");
        long long rlo = to_int(rg[1]), rhi = to_int(rg[2]), clo = to_int(rg[4]), chi = to_int(rg[5]);
        check_symmetry(P, S, b);
        Replayer E(P, S);
        E.prepare_b2();
        int nb = P.n / b, lines = P.f.p + 1;
        if (nRoots != static_cast<long long>(nb) * lines) throw Reject{"bnb_root_count"};
        if (rlo < 0 || rhi > nRoots || rlo >= rhi) throw Reject{"part_range"};
        std::vector<std::vector<int>> eligs;
        long long allCells = 0, offset = 0;
        for (int ri = 0; ri < nRoots; ri++) {
            auto st = E.enter_root((ri / lines) * b, ri % lines);
            if (st.zero) throw Reject{"bnb_root_zero"};
            if (ri < rlo) offset += static_cast<long long>(st.elig.size());
            allCells += static_cast<long long>(st.elig.size());
            eligs.push_back(st.elig);
        }
        if (allCells != nCells || offset != clo) throw Reject{"part_cell_offsets"};
        size_t at = 5;
        std::string body;
        for (long long ri = rlo; ri < rhi; ri++) {
            if (at >= L.size()) throw Reject{"format_eof"};
            std::string want = "root " + std::to_string(ri) + " blk " + std::to_string(ri / lines) + " line " +
                               std::to_string(ri % lines) + " nbr " + std::to_string(eligs[static_cast<size_t>(ri)].size());
            if (L[at] != want) throw Reject{"part_root_line"};
            body += L[at++] + "\n";
        }
        long long ci = clo;
        unsigned long long nodes = 0;
        for (long long ri = rlo; ri < rhi; ri++) {
            auto st = E.enter_root(static_cast<int>((ri / lines) * b), static_cast<int>(ri % lines));
            for (int j = 0; j < static_cast<int>(st.elig.size()); j++) {
                if (at >= L.size()) throw Reject{"format_eof"};
                auto cl = split_ws(L[at]);
                if (cl.size() != 10) throw Reject{"format_cell"};
                expect(cl, 0, "cell"); expect(cl, 2, "root"); expect(cl, 4, "br"); expect(cl, 6, "nodes"); expect(cl, 8, "tr");
                if (to_int(cl[1]) != ci || to_int(cl[3]) != ri || to_int(cl[5]) != j) throw Reject{"bnb_cell_coverage"};
                std::string trHex;
                unsigned long long nn = E.replay_cell(st.elig, j, D, static_cast<uint32_t>(ri), trHex);
                if (E.hit()) throw Reject{"bnb_logical_found"};
                if (nn != static_cast<unsigned long long>(to_int(cl[7]))) throw Reject{"bnb_cell_nodes_mismatch_" + std::to_string(ci)};
                if (trHex != cl[9]) throw Reject{"bnb_cell_transcript_mismatch_" + std::to_string(ci)};
                nodes += nn;
                body += L[at++] + "\n";
                ci++;
            }
        }
        if (ci != chi || at != L.size() - 1) throw Reject{"part_trailer"};
        R.add("code_sha256 " + codeSha);
        R.add("group_sha256 " + gh);
        R.add("bnb D " + std::to_string(D) + " sym " + symTxt + " roots " + std::to_string(nRoots) + " cells " + std::to_string(nCells));
        R.add("range " + std::to_string(rlo) + " " + std::to_string(rhi) + " cells " + std::to_string(clo) + " " + std::to_string(chi));
        R.add("replayed_cells " + std::to_string(chi - clo) + " replayed_nodes " + std::to_string(nodes));
        R.add("digest " + sha256_hex(body));
        R.add("verdict ATTEST_OK");
        for (auto &l : R.lines) std::cout << l << "\n";
        return 0;
    } catch (const Reject &rj) {
        R.add("verdict REJECT " + rj.why);
        for (auto &l : R.lines) std::cout << l << "\n";
        return 1;
    } catch (const std::exception &) {
        R.add("verdict REJECT format_exception");
        for (auto &l : R.lines) std::cout << l << "\n";
        return 1;
    }
}

int run_verify(const std::string &codePath, const std::string &certPath, bool full, int K, unsigned long long seed,
               const std::vector<std::string> &attest) {
    Report R;
    R.add("qdist-check 1");
    try {
        Problem P = load_code(codePath);
        std::ifstream in(certPath, std::ios::binary);
        if (!in) throw Reject{"io_cert"};
        std::ostringstream ss; ss << in.rdbuf();
        auto L = split_lines(ss.str());
        size_t at = 0;
        auto next = [&]() -> std::vector<std::string> { if (at >= L.size()) throw Reject{"format_eof"}; return split_ws(L[at++]); };
        auto peek = [&]() -> std::string { if (at >= L.size()) throw Reject{"format_eof"}; return L[at].substr(0, L[at].find(' ')); };

        if (L.empty() || L[0] != "QDCERT 2") throw Reject{"cert_magic"};
        at = 1;
        auto t = next(); expect(t, 0, "code_sha256");
        if (t.size() != 2 || !is_hex64(t[1])) throw Reject{"format_code_sha"};
        std::string codeSha = sha256_hex(P.raw);
        R.add("code_sha256 " + codeSha);
        if (t[1] != codeSha) throw Reject{"code_hash_mismatch"};
        t = next(); expect(t, 0, "group_sha256");
        if (t.size() != 2 || !is_hex64(t[1])) throw Reject{"format_group_sha"};
        std::string groupClaim = t[1];

        t = next();
        if (t.size() != 8) throw Reject{"format_field"};
        expect(t, 0, "field"); expect(t, 2, "n"); expect(t, 4, "rows"); expect(t, 6, "rank");
        if (to_int(t[1]) != P.f.p || to_int(t[3]) != P.n || to_int(t[5]) != P.m) throw Reject{"field_mismatch"};
        // isotropy
        for (int i = 0; i < P.m; i++) {
            auto s = syn_of(P, P.gens[static_cast<size_t>(i)]);
            for (int x : s) if (x) throw Reject{"code_not_isotropic"};
        }
        Echelon S; S.build(P.gens, P.f);
        int rank = static_cast<int>(S.rows.size());
        if (to_int(t[7]) != rank) throw Reject{"rank_mismatch"};
        {
            // canonical RREF: rows sorted by pivot column (section 2A)
            std::vector<size_t> ord(S.rows.size());
            for (size_t i = 0; i < ord.size(); i++) ord[i] = i;
            std::sort(ord.begin(), ord.end(), [&](size_t a, size_t b) { return S.lead[a] < S.lead[b]; });
            std::string g = "QDGROUP1 " + std::to_string(P.f.p) + " " + std::to_string(P.n) + " " + std::to_string(rank) + "\n";
            for (size_t i : ord) {
                const Row &rw = S.rows[i];
                for (size_t j = 0; j < rw.size(); j++) { if (j) g += ' '; g += static_cast<char>('0' + rw[j]); }
                g += '\n';
            }
            std::string gh = sha256_hex(g);
            if (gh != groupClaim) throw Reject{"group_hash_mismatch"};
            R.add("group_sha256 " + gh);
        }
        R.add("field " + std::to_string(P.f.p) + " n " + std::to_string(P.n) + " rows " + std::to_string(P.m) +
              " rank " + std::to_string(rank) + " k " + std::to_string(P.n - rank) + " isotropic yes");

        t = next();
        if (t.size() != 5) throw Reject{"format_claim"};
        expect(t, 0, "claim"); expect(t, 1, "lower"); expect(t, 3, "upper");
        long long claimL = to_int(t[2]);
        long long claimU = (t[4] == "none") ? -1 : to_int(t[4]);

        long long proven = 1, upper = -1;
        bool spotUsed = false;
        if (peek() == "pure") {
            t = next();
            if (t.size() != 7) throw Reject{"format_pure"};
            expect(t, 1, "t"); expect(t, 3, "ball"); expect(t, 5, "digest");
            int tt = static_cast<int>(to_int(t[2]));
            if (tt < 1 || tt > 4) throw Reject{"pure_t_range"};
            if (!is_hex64(t[6])) throw Reject{"format_digest"};
            check_pure(P, tt, static_cast<unsigned long long>(to_int(t[4])), t[6], R);
            proven = std::max(proven, static_cast<long long>(2 * tt + 1));
        }
        if (peek() == "b2") {
            // CERT-SPEC-r4 4A: B2 alone gives d >= 5 (every weight <= 4 element of C-perp lies in S)
            t = next();
            if (t.size() != 3) throw Reject{"format_b2"};
            expect(t, 1, "D");
            if (to_int(t[2]) != 4) throw Reject{"b2_D"};
            Replayer E2(P, S);
            E2.prepare_b2();
            R.add("b2 ok lower 5");
            R.add("obligation b2_precondition verified yes (B2 => no logical of weight <= 4)");
            proven = std::max(proven, static_cast<long long>(5));
        }
        if (peek() == "bnb") {
            t = next();
            // bnb D <D> sym none|block <b> roots <R> cells <C> total_nodes <T> merkle <h>
            size_t i = 0;
            expect(t, i++, "bnb"); expect(t, i++, "D");
            int D = static_cast<int>(to_int(t.at(i++)));
            expect(t, i++, "sym");
            int b = 1;
            std::string symTxt = "none";
            if (i < t.size() && t[i] == "none") { i++; }
            else if (i < t.size() && t[i] == "block") { i++; b = static_cast<int>(to_int(t.at(i++))); symTxt = "block " + std::to_string(b); }
            else throw Reject{"format_sym"};
            if (t.size() != i + 8) throw Reject{"format_bnb"};
            expect(t, i, "roots"); expect(t, i + 2, "cells"); expect(t, i + 4, "total_nodes"); expect(t, i + 6, "merkle");
            long long nRoots = to_int(t[i + 1]), nCells = to_int(t[i + 3]), totalClaim = to_int(t[i + 5]);
            std::string merkleClaim = t[i + 7];
            if (!is_hex64(merkleClaim)) throw Reject{"format_merkle"};
            if (D < 5) throw Reject{"bnb_D_small"};
            if (b < 1 || P.n % b != 0) throw Reject{"bnb_block"};
            if (symTxt == "block 1") throw Reject{"format_sym_block1"};
            // symmetry (5.2)
            if (b > 1) {
                for (const Row &h : P.gens) {
                    Row g(h.size(), 0);
                    for (int q = 0; q < P.n; q++) {
                        int pq = (q / b) * b + ((q % b) + 1) % b;
                        g[static_cast<size_t>(pq)] = h[static_cast<size_t>(q)];
                        g[static_cast<size_t>(P.n + pq)] = h[static_cast<size_t>(P.n + q)];
                    }
                    if (!S.contains(g)) throw Reject{"sym_not_automorphism"};
                }
            }
            Replayer E(P, S);
            E.prepare_b2();
            int nb = P.n / b, lines = P.f.p + 1;
            if (nRoots != static_cast<long long>(nb) * lines) throw Reject{"bnb_root_count"};
            std::vector<std::string> leaves;
            struct Cl { int ri, j; unsigned long long nodes; std::string tr; };
            std::vector<std::vector<int>> eligs;
            std::vector<int> rootSite, rootLine;
            for (int ri = 0; ri < nRoots; ri++) {
                auto rl = next();
                leaves.push_back(L[at - 1]);
                if (rl.size() != 8) throw Reject{"format_root"};
                expect(rl, 0, "root"); expect(rl, 2, "blk"); expect(rl, 4, "line"); expect(rl, 6, "nbr");
                int wantBlk = ri / lines, wantLine = ri % lines;
                if (to_int(rl[1]) != ri || to_int(rl[3]) != wantBlk || to_int(rl[5]) != wantLine) throw Reject{"bnb_root_order"};
                auto st = E.enter_root(wantBlk * b, wantLine);
                if (st.zero) throw Reject{"bnb_root_zero"};
                if (to_int(rl[7]) != static_cast<long long>(st.elig.size())) throw Reject{"bnb_nbr_mismatch"};
                eligs.push_back(st.elig);
                rootSite.push_back(wantBlk * b);
                rootLine.push_back(wantLine);
            }
            long long expectCells = 0;
            for (auto &e : eligs) expectCells += static_cast<long long>(e.size());
            if (nCells != expectCells) throw Reject{"bnb_cell_count"};
            std::vector<Cl> cells;
            unsigned long long sumNodes = 0;
            {
                int ri = 0, j = 0;
                for (long long ci = 0; ci < nCells; ci++) {
                    while (ri < nRoots && j >= static_cast<int>(eligs[static_cast<size_t>(ri)].size())) { ri++; j = 0; }
                    auto cl = next();
                    leaves.push_back(L[at - 1]);
                    if (cl.size() != 10) throw Reject{"format_cell"};
                    expect(cl, 0, "cell"); expect(cl, 2, "root"); expect(cl, 4, "br"); expect(cl, 6, "nodes"); expect(cl, 8, "tr");
                    if (to_int(cl[1]) != ci || to_int(cl[3]) != ri || to_int(cl[5]) != j) throw Reject{"bnb_cell_coverage"};
                    if (!is_hex64(cl[9])) throw Reject{"format_tr"};
                    unsigned long long nn = static_cast<unsigned long long>(to_int(cl[7]));
                    sumNodes += nn;
                    cells.push_back({ri, j, nn, cl[9]});
                    j++;
                }
            }
            if (static_cast<unsigned long long>(nRoots) + sumNodes != static_cast<unsigned long long>(totalClaim)) throw Reject{"bnb_total_arith"};
            std::string mroot = merkle(leaves, 0, leaves.size());
            if (hexify(mroot) != merkleClaim) throw Reject{"bnb_merkle_mismatch"};
            // choose cells to replay
            std::vector<size_t> pick;
            bool attested = false;
            if (!attest.empty()) {
                // CERT-SPEC-r4 5A: per-range checker attestations replace local replay
                struct Att { long long rlo, rhi, clo, chi; std::string digest; };
                std::vector<Att> atts;
                std::string hdr = "bnb D " + std::to_string(D) + " sym " + symTxt + " roots " + std::to_string(nRoots) + " cells " + std::to_string(nCells);
                for (const auto &af : attest) {
                    auto A = split_lines(read_file(af, "io_attest"));
                    if (A.size() != 8 || A[0] != "qdist-check 1 attest" || A[7] != "verdict ATTEST_OK") throw Reject{"attest_format"};
                    if (A[1] != "code_sha256 " + codeSha || A[2] != "group_sha256 " + groupClaim || A[3] != hdr) throw Reject{"attest_mismatch"};
                    auto rg = split_ws(A[4]);
                    if (rg.size() != 6 || rg[0] != "range" || rg[3] != "cells") throw Reject{"attest_format"};
                    auto dg = split_ws(A[6]);
                    if (dg.size() != 2 || dg[0] != "digest" || !is_hex64(dg[1])) throw Reject{"attest_format"};
                    atts.push_back({to_int(rg[1]), to_int(rg[2]), to_int(rg[4]), to_int(rg[5]), dg[1]});
                }
                std::sort(atts.begin(), atts.end(), [](const Att &x, const Att &y) { return x.rlo < y.rlo; });
                long long nr = 0, nc = 0;
                for (const auto &a : atts) {
                    if (a.rlo != nr || a.clo != nc || a.rhi <= a.rlo || a.rhi > nRoots || a.chi < a.clo || a.chi > nCells) throw Reject{"attest_coverage"};
                    std::string body;
                    for (long long ri = a.rlo; ri < a.rhi; ri++) body += leaves[static_cast<size_t>(ri)] + "\n";
                    for (long long c = a.clo; c < a.chi; c++) body += leaves[static_cast<size_t>(nRoots + c)] + "\n";
                    if (sha256_hex(body) != a.digest) throw Reject{"attest_digest_mismatch"};
                    nr = a.rhi; nc = a.chi;
                }
                if (nr != nRoots || nc != nCells) throw Reject{"attest_coverage"};
                attested = true;
                full = true;   // every cell replayed, by attestation
            }
            if (attested) {
                for (size_t c = 0; c < cells.size(); c++) pick.push_back(c);
            } else if (full) {
                for (size_t c = 0; c < cells.size(); c++) pick.push_back(c);
            } else {
                size_t want = std::min(static_cast<size_t>(K), cells.size());
                std::set<size_t> seen;
                for (uint32_t ctr = 0; seen.size() < want; ctr++) {
                    std::string msg = "QDSPOT1" + mroot;
                    for (int s = 56; s >= 0; s -= 8) msg += static_cast<char>((seed >> s) & 0xff);
                    for (int s = 24; s >= 0; s -= 8) msg += static_cast<char>((ctr >> s) & 0xff);
                    std::string hsh = sha256_raw(msg);
                    unsigned long long x = 0;
                    for (int k = 0; k < 8; k++) x = (x << 8) | static_cast<unsigned char>(hsh[static_cast<size_t>(k)]);
                    size_t c = static_cast<size_t>(x % cells.size());
                    if (seen.insert(c).second) pick.push_back(c);
                }
                std::sort(pick.begin(), pick.end());
                spotUsed = true;
            }
            unsigned long long replayedNodes = 0;
            int curRoot = -1;
            std::vector<int> curElig;
            for (size_t c : pick) {
                if (attested) { replayedNodes += cells[c].nodes; continue; }
                const Cl &cl = cells[c];
                if (cl.ri != curRoot) {
                    auto st = E.enter_root(rootSite[static_cast<size_t>(cl.ri)], rootLine[static_cast<size_t>(cl.ri)]);
                    curElig = st.elig;
                    curRoot = cl.ri;
                }
                std::string trHex;
                unsigned long long nn = E.replay_cell(curElig, cl.j, D, static_cast<uint32_t>(cl.ri), trHex);
                if (E.hit()) throw Reject{"bnb_logical_found"};
                if (nn != cl.nodes) throw Reject{"bnb_cell_nodes_mismatch_" + std::to_string(c)};
                if (trHex != cl.tr) throw Reject{"bnb_cell_transcript_mismatch_" + std::to_string(c)};
                replayedNodes += nn;
            }
            R.add("bnb ok D " + std::to_string(D) + " sym " + symTxt + " roots " + std::to_string(nRoots) + " cells " +
                  std::to_string(nCells) + " replayed " + std::to_string(pick.size()) + " replayed_nodes " +
                  std::to_string(replayedNodes) + " total_nodes " + std::to_string(totalClaim) +
                  (full ? " total_nodes_verified yes" : " total_nodes_verified no") + " lower " + std::to_string(D + 1));
            // Soundness obligations (CERT-SPEC-r2 section 6A): integrity is NOT completeness.
            R.add("obligation integrity merkle_root recomputed yes (proves the listed cells are the committed ones; says nothing about completeness)");
            R.add("obligation coverage roots " + std::to_string(nRoots) + " cells " + std::to_string(nCells) +
                  " recomputed_from_code yes (root set and every branch list re-derived by the checker)");
            R.add(std::string("obligation symmetry ") + (b > 1 ? "automorphism_verified yes" : "none_needed"));
            R.add("obligation b2_precondition verified yes");
            R.add("obligation pruning rederived_cells " + std::to_string(pick.size()) + " of " + std::to_string(nCells) +
                  (full ? " complete yes" : " complete no") + (attested ?
                  " (recomputed by the checker engine in " + std::to_string(attest.size()) + " range attestations; their authenticity rests on their receipts)" :
                  " (each prune and branch recomputed by the checker engine)"));
            R.add("obligation pruning_rule_soundness lean_checked_relative_to_A1_A3 (QBnb.search_sound; outside-Lean steps per CERT-SPEC-r4 section 7)");
            if (!full)
                R.add("note spot: " + std::to_string(nCells - static_cast<long long>(pick.size())) +
                      " cells not replayed are accepted on the prover commitment; lower bound is probabilistic, not certified");
            proven = std::max(proven, static_cast<long long>(D + 1));
        }
        if (peek() == "logical") {
            t = next();
            if (t.size() != static_cast<size_t>(4 + 2 * P.n)) throw Reject{"format_logical"};
            expect(t, 1, "weight"); expect(t, 3, "vec");
            int w = static_cast<int>(to_int(t[2]));
            check_logical(P, S, w, parse_vec(t, 4, P), R);
            upper = w;
        }
        if (peek() == "nonlccss") {
            t = next();
            if (t.size() != 3) throw Reject{"format_nonlccss"};
            expect(t, 1, "site");
            int q = static_cast<int>(to_int(t[2]));
            std::vector<std::pair<Row, Row>> pr;
            for (int i = 0; i < 3; i++) {
                auto pl = next();
                if (pl.size() != static_cast<size_t>(4 + 4 * P.n)) throw Reject{"format_pair"};
                expect(pl, 0, "pair"); expect(pl, 2, "u"); expect(pl, static_cast<size_t>(3 + 2 * P.n), "v");
                if (to_int(pl[1]) != i) throw Reject{"format_pair_index"};
                pr.emplace_back(parse_vec(pl, 3, P), parse_vec(pl, static_cast<size_t>(4 + 2 * P.n), P));
            }
            check_nonlccss(P, S, q, pr, R);
        }
        if (at != L.size() - 1 || L[at] != "end") throw Reject{"format_trailer"};
        if (P.n - rank < 1 && (proven > 1 || upper >= 0)) throw Reject{"k_zero_with_distance_claim"};
        if (claimL != proven) throw Reject{"claim_lower_not_canonical"};
        if (claimU != upper) throw Reject{"claim_upper_not_canonical"};
        if (upper >= 0 && upper < proven) throw Reject{"claim_inconsistent"};
        R.add("claim lower " + std::to_string(proven) + " upper " + (upper < 0 ? std::string("none") : std::to_string(upper)) +
              ((upper == proven) ? " exact yes" : " exact no"));
        R.add(spotUsed ? "verdict ACCEPT_SPOT" : (attest.empty() ? "verdict ACCEPT_FULL" : "verdict ACCEPT_FULL_ATTESTED"));
        for (auto &l : R.lines) std::cout << l << "\n";
        return 0;
    } catch (const Reject &rj) {
        R.add("verdict REJECT " + rj.why);
        for (auto &l : R.lines) std::cout << l << "\n";
        return 1;
    } catch (const std::exception &) {
        R.add("verdict REJECT format_exception");
        for (auto &l : R.lines) std::cout << l << "\n";
        return 1;
    }
}

int selftest() {
    if (sha256_hex("abc") != "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") return 1;
    if (sha256_hex("") != "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855") return 1;
    if (sha256_hex(std::string(1000, 'a')) != "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3") return 1;
    for (int p : {2, 3, 5}) {
        GF F{p};
        if (static_cast<int>(label_order(F).size()) != p * p - 1) return 1;
        for (int a = 1; a < p; a++) if ((a * F.inverse(a)) % p != 1) return 1;
    }
    std::cout << "qdist_check selftest ok\n";
    return 0;
}

}  // namespace qc

int main(int argc, char **argv) {
    std::vector<std::string> a(argv + 1, argv + argc);
    if (a.size() == 1 && a[0] == "selftest") return qc::selftest();
    if (a.size() == 4 && a[0] == "verify" && a[3] == "full") return qc::run_verify(a[1], a[2], true, 0, 0, {});
    if (a.size() >= 5 && a[0] == "verify" && a[3] == "attest")
        return qc::run_verify(a[1], a[2], false, 0, 0, std::vector<std::string>(a.begin() + 4, a.end()));
    if (a.size() == 3 && a[0] == "replay") return qc::run_replay(a[1], a[2]);
    if (a.size() == 6 && a[0] == "verify" && a[3] == "spot") {
        int K = std::atoi(a[4].c_str());
        unsigned long long seed = std::strtoull(a[5].c_str(), nullptr, 10);
        if (K < 1) { std::cerr << "usage\n"; return 2; }
        return qc::run_verify(a[1], a[2], false, K, seed, {});
    }
    std::cerr << "usage: qdist_check selftest | verify <code> <cert> full | verify <code> <cert> spot <K> <seed> | verify <code> <cert> attest <att...> | replay <code> <part>\n";
    return 2;
}
