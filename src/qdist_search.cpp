// qdist-search r1: certificate-emitting minimum-distance search for prime-field stabilizer codes.
// Implements CERT-SPEC-r3 (QDCERT 2). ISO C++20, standard library only.
// v2: option found=<path> writes the logical found by a failed exclusion (QDVEC 1) for a counter-witness check.
// v3 (CERT-SPEC-r4): option b2=1 (lower bound 5 from B2 alone); modes `cells` (one root range of a sharded tree)
// and `assemble` (merge QDCELLS parts into one certificate, byte-identical to a monolithic emit).
// The search rules (section 5.3) are a refactor of the lab r3/r4 GF(p) packing branch-and-bound,
// with exact (non-hash) canonical-syndrome keys and per-cell transcripts added.
//
// Usage:
//   qdist_search selftest
//   qdist_search emit <code.qdcode> <out.qdcert> [pure=<t>] [bnb=<D>] [sym=none|block:<b>]
//                [witness=file:<path>|find:<D>] [nonlccss=1] [node_limit=<N>]
//   qdist_search layer <code.qdcode> <D> <sym>        (prints total_nodes only; for node-count layers)

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

namespace {

// ---------------- SHA-256 (FIPS 180-4) ----------------
struct Sha256 {
    std::array<uint32_t, 8> h{};
    std::array<uint8_t, 64> buf{};
    size_t blen = 0;
    uint64_t total = 0;
    static constexpr std::array<uint32_t, 64> K = {
        0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u, 0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
        0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u, 0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
        0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu, 0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
        0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u, 0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
        0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u, 0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
        0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u, 0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
        0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u, 0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
        0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u, 0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u};
    Sha256() { reset(); }
    void reset() {
        h = {0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au, 0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u};
        blen = 0; total = 0;
    }
    static uint32_t rotr(uint32_t x, int r) { return (x >> r) | (x << (32 - r)); }
    void block(const uint8_t *p) {
        std::array<uint32_t, 64> w{};
        for (int i = 0; i < 16; i++)
            w[i] = (uint32_t(p[4 * i]) << 24) | (uint32_t(p[4 * i + 1]) << 16) | (uint32_t(p[4 * i + 2]) << 8) | uint32_t(p[4 * i + 3]);
        for (int i = 16; i < 64; i++) {
            uint32_t s0 = rotr(w[i - 15], 7) ^ rotr(w[i - 15], 18) ^ (w[i - 15] >> 3);
            uint32_t s1 = rotr(w[i - 2], 17) ^ rotr(w[i - 2], 19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16] + s0 + w[i - 7] + s1;
        }
        uint32_t a = h[0], b = h[1], c = h[2], d = h[3], e = h[4], f = h[5], g = h[6], hh = h[7];
        for (int i = 0; i < 64; i++) {
            uint32_t S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
            uint32_t ch = (e & f) ^ (~e & g);
            uint32_t t1 = hh + S1 + ch + K[i] + w[i];
            uint32_t S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
            uint32_t mj = (a & b) ^ (a & c) ^ (b & c);
            uint32_t t2 = S0 + mj;
            hh = g; g = f; f = e; e = d + t1; d = c; c = b; b = a; a = t1 + t2;
        }
        h[0] += a; h[1] += b; h[2] += c; h[3] += d; h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
    }
    void update(const uint8_t *p, size_t len) {
        total += len;
        while (len > 0) {
            size_t take = std::min(len, size_t(64) - blen);
            std::memcpy(buf.data() + blen, p, take);
            blen += take; p += take; len -= take;
            if (blen == 64) { block(buf.data()); blen = 0; }
        }
    }
    void update(const std::string &s) { update(reinterpret_cast<const uint8_t *>(s.data()), s.size()); }
    std::array<uint8_t, 32> digest() {
        uint64_t bits = total * 8;
        uint8_t pad = 0x80;
        update(&pad, 1);
        uint8_t z = 0;
        while (blen != 56) update(&z, 1);
        std::array<uint8_t, 8> lb{};
        for (int i = 0; i < 8; i++) lb[i] = uint8_t(bits >> (56 - 8 * i));
        update(lb.data(), 8);
        std::array<uint8_t, 32> out{};
        for (int i = 0; i < 8; i++) {
            out[4 * i] = uint8_t(h[i] >> 24); out[4 * i + 1] = uint8_t(h[i] >> 16);
            out[4 * i + 2] = uint8_t(h[i] >> 8); out[4 * i + 3] = uint8_t(h[i]);
        }
        return out;
    }
};

std::string to_hex(const std::array<uint8_t, 32> &d) {
    static const char *hx = "0123456789abcdef";
    std::string s;
    for (uint8_t b : d) { s.push_back(hx[b >> 4]); s.push_back(hx[b & 15]); }
    return s;
}
std::string sha_hex(const std::string &s) { Sha256 x; x.update(s); return to_hex(x.digest()); }

// RFC 6962 Merkle tree hash over leaf strings
std::array<uint8_t, 32> mth(const std::vector<std::string> &leaves, size_t lo, size_t hi) {
    Sha256 x;
    if (hi - lo == 1) {
        uint8_t z = 0; x.update(&z, 1); x.update(leaves[lo]); return x.digest();
    }
    size_t k = 1;
    while (k * 2 < hi - lo) k *= 2;
    auto L = mth(leaves, lo, lo + k), R = mth(leaves, lo + k, hi);
    uint8_t one = 1; x.update(&one, 1); x.update(L.data(), 32); x.update(R.data(), 32);
    return x.digest();
}

[[noreturn]] void die(const std::string &msg, int code = 2) {
    std::cerr << "qdist_search: " << msg << "\n";
    std::exit(code);
}

// ---------------- Field + code ----------------
constexpr int MAX_N = 256;
constexpr int MAX_M = 256;
constexpr int MW = 4;

struct Field {
    int p = 2;
    std::array<uint8_t, 8> inv{}, neg{};
    explicit Field(int pp) : p(pp) {
        if (p != 2 && p != 3 && p != 5) die("unsupported field");
        for (int a = 0; a < p; a++) neg[a] = uint8_t((p - a) % p);
        for (int a = 1; a < p; a++) for (int b = 1; b < p; b++) if ((a * b) % p == 1) inv[a] = uint8_t(b);
    }
    uint8_t add(uint8_t a, uint8_t b) const { int s = a + b; return uint8_t(s >= p ? s - p : s); }
    uint8_t sub(uint8_t a, uint8_t b) const { int s = a - b; return uint8_t(s < 0 ? s + p : s); }
    uint8_t mul(uint8_t a, uint8_t b) const { return uint8_t((a * b) % p); }
};

using Vec = std::vector<uint8_t>;

struct Code {
    int p = 0, n = 0, m = 0;
    std::vector<Vec> H;
    std::string file_bytes;
};

Code read_code(const std::string &path) {
    std::ifstream in(path, std::ios::binary);
    if (!in) die("cannot open code " + path);
    std::stringstream ss; ss << in.rdbuf();
    Code c; c.file_bytes = ss.str();
    std::istringstream is(c.file_bytes);
    std::string magic, ver;
    is >> magic >> ver;
    if (magic != "QDCODE" || ver != "1") die("bad code magic");
    is >> c.p >> c.n >> c.m;
    if (c.n <= 0 || c.n > MAX_N || c.m <= 0 || c.m > MAX_M) die("bad code dims");
    c.H.assign(c.m, Vec(2 * c.n, 0));
    for (int i = 0; i < c.m; i++)
        for (int j = 0; j < 2 * c.n; j++) {
            int v; if (!(is >> v) || v < 0 || v >= c.p) die("bad code entry");
            c.H[i][j] = uint8_t(v);
        }
    return c;
}

struct Rref { std::vector<Vec> basis; std::vector<int> pivs; };

Rref rref(const std::vector<Vec> &rows, int ncols, const Field &F) {
    std::vector<Vec> mat = rows;
    int nr = int(mat.size()), r = 0;
    std::vector<int> pivs;
    for (int c = 0; c < ncols && r < nr; c++) {
        int pv = -1;
        for (int i = r; i < nr; i++) if (mat[i][c]) { pv = i; break; }
        if (pv < 0) continue;
        std::swap(mat[r], mat[pv]);
        uint8_t sc = F.inv[mat[r][c]];
        for (int j = c; j < ncols; j++) mat[r][j] = F.mul(mat[r][j], sc);
        for (int i = 0; i < nr; i++) {
            if (i == r || !mat[i][c]) continue;
            uint8_t f = mat[i][c];
            for (int j = c; j < ncols; j++) if (mat[r][j]) mat[i][j] = F.sub(mat[i][j], F.mul(f, mat[r][j]));
        }
        pivs.push_back(c); r++;
    }
    mat.resize(r);
    return {mat, pivs};
}

bool in_span(const Rref &rr, const Vec &v, const Field &F) {
    Vec cur = v;
    for (size_t i = 0; i < rr.pivs.size(); i++) {
        uint8_t f = cur[rr.pivs[i]];
        if (!f) continue;
        for (size_t j = rr.pivs[i]; j < cur.size(); j++)
            if (rr.basis[i][j]) cur[j] = F.sub(cur[j], F.mul(f, rr.basis[i][j]));
    }
    for (uint8_t x : cur) if (x) return false;
    return true;
}

int weight(const Vec &v, int n) {
    int w = 0;
    for (int q = 0; q < n; q++) if (v[q] || v[n + q]) w++;
    return w;
}

// syn(v)_r = sum_q h.x[q] v.z[q] - h.z[q] v.x[q]
Vec syndrome(const Code &c, const Vec &v, const Field &F) {
    Vec s(c.m, 0);
    for (int r = 0; r < c.m; r++) {
        int acc = 0;
        for (int q = 0; q < c.n; q++) acc += int(c.H[r][q]) * v[c.n + q] - int(c.H[r][c.n + q]) * v[q];
        s[r] = uint8_t(((acc % F.p) + F.p) % F.p);
    }
    return s;
}

bool isotropic(const Code &c, const Field &F) {
    for (int i = 0; i < c.m; i++) {
        Vec s = syndrome(c, c.H[i], F);
        for (uint8_t x : s) if (x) return false;
    }
    return true;
}

// ---------------- Site ops (CERT-SPEC 1) ----------------
std::vector<std::pair<uint8_t, uint8_t>> site_labels(const Field &F) {
    std::vector<std::pair<uint8_t, uint8_t>> lines, all;
    lines.push_back({0, 1});
    for (int z = 0; z < F.p; z++) lines.push_back({1, uint8_t(z)});
    all = lines;
    for (auto [lx, lz] : lines)
        for (int sc = 2; sc < F.p; sc++) all.push_back({F.mul(lx, uint8_t(sc)), F.mul(lz, uint8_t(sc))});
    return all;
}

// ---------------- Syndrome state ----------------
struct Syn {
    std::array<uint8_t, MAX_M> v{};
    std::array<uint64_t, MW> nz{};
    bool zero() const { return (nz[0] | nz[1] | nz[2] | nz[3]) == 0; }
    int pop() const { int c = 0; for (auto w : nz) c += __builtin_popcountll(w); return c; }
    void set(int i, uint8_t x) {
        v[i] = x;
        uint64_t b = 1ULL << (i & 63);
        if (x) nz[i >> 6] |= b; else nz[i >> 6] &= ~b;
    }
};

struct Op { int q; uint8_t x, z; std::vector<std::pair<uint8_t, uint8_t>> syn; };

struct CompEntry { Vec e; int wt; uint8_t lead; };

struct Engine {
    const Code &C;
    Field F;
    int n, m, ops_per_site = 0, maxw = 0;
    Rref srr;
    std::vector<Op> ops;
    std::vector<std::vector<int>> check_ops;
    std::array<std::array<uint64_t, MW>, MAX_M> adj{};
    std::unordered_map<std::string, CompEntry> table;  // exact canonical syndrome key
    std::vector<uint8_t> used, blocked;
    Vec cur;
    uint64_t nodes = 0, node_limit = ~0ULL;
    bool found = false, limit_hit = false;
    Vec found_vec;
    // transcript
    bool record = false;
    Sha256 tr;

    explicit Engine(const Code &c) : C(c), F(c.p), n(c.n), m(c.m) {
        srr = rref(C.H, 2 * n, F);
        auto labs = site_labels(F);
        ops_per_site = int(labs.size());
        check_ops.assign(m, {});
        for (int q = 0; q < n; q++)
            for (auto [lx, lz] : labs) {
                Op o{q, lx, lz, {}};
                int oi = int(ops.size());
                for (int r = 0; r < m; r++) {
                    int v = (int(C.H[r][q]) * lz - int(C.H[r][n + q]) * lx) % F.p;
                    if (v < 0) v += F.p;
                    if (v) { o.syn.push_back({uint8_t(r), uint8_t(v)}); check_ops[r].push_back(oi); }
                }
                maxw = std::max(maxw, int(o.syn.size()));
                ops.push_back(std::move(o));
            }
        std::vector<std::vector<int>> site_checks(n);
        for (int r = 0; r < m; r++) {
            adj[r][r >> 6] |= 1ULL << (r & 63);
            for (int q = 0; q < n; q++) if (C.H[r][q] || C.H[r][n + q]) site_checks[q].push_back(r);
        }
        for (int q = 0; q < n; q++)
            for (int a : site_checks[q]) for (int b : site_checks[q]) adj[a][b >> 6] |= 1ULL << (b & 63);
        used.assign(n, 0);
        blocked.assign(ops.size(), 0);
        cur.assign(2 * n, 0);
    }

    void apply(Syn &s, int oi) const { for (auto [ck, v] : ops[oi].syn) s.set(ck, F.add(s.v[ck], v)); }
    void unapply(Syn &s, int oi) const { for (auto [ck, v] : ops[oi].syn) s.set(ck, F.sub(s.v[ck], v)); }

    bool packing_exceeds(const Syn &s, int limit) const {
        auto rem = s.nz;
        int pk = 0;
        for (int w = 0; w < MW; w++)
            while (rem[w]) {
                int ck = (w << 6) + __builtin_ctzll(rem[w]);
                if (++pk > limit) return true;
                for (int u = w; u < MW; u++) rem[u] &= ~adj[ck][u];
            }
        return false;
    }

    int mrv(const Syn &s) const {
        int best = -1, bc = 1 << 30;
        for (int w = 0; w < MW; w++) {
            uint64_t bits = s.nz[w];
            while (bits) {
                int ck = (w << 6) + __builtin_ctzll(bits);
                bits &= bits - 1;
                int cnt = 0;
                for (int oi : check_ops[ck]) if (!used[ops[oi].q] && !blocked[oi]) cnt++;
                if (cnt < bc) { bc = cnt; best = ck; if (cnt <= 1) return best; }
            }
        }
        return best;
    }

    std::vector<int> eligible(int ck) const {
        std::vector<int> e;
        for (int oi : check_ops[ck]) if (!used[ops[oi].q] && !blocked[oi]) e.push_back(oi);
        return e;
    }

    static std::pair<std::string, uint8_t> canon(const Vec &s, const Field &F) {
        int j = 0;
        while (j < int(s.size()) && !s[j]) j++;
        uint8_t lead = s[j], sc = F.inv[lead];
        std::string k(s.size(), '\0');
        for (size_t i = 0; i < s.size(); i++) k[i] = char(F.mul(s[i], sc));
        return {k, lead};
    }
    Vec synvec(const Syn &s) const { return Vec(s.v.begin(), s.v.begin() + m); }

    void set_site(int q, uint8_t x, uint8_t z) { cur[q] = x; cur[n + q] = z; }

    // B2 (CERT-SPEC 5.1). Returns false (and sets found_vec) on a weight<=4 logical.
    bool build_b2() {
        auto try_vec = [&](const Vec &e, int wt, int o1, int o2) -> bool {
            Vec s(m, 0);
            for (int o : {o1, o2}) {
                if (o < 0) continue;
                for (auto [ck, v] : ops[o].syn) s[ck] = F.add(s[ck], v);
            }
            bool z = std::all_of(s.begin(), s.end(), [](uint8_t x) { return x == 0; });
            if (z) { if (!in_span(srr, e, F)) { found_vec = e; return false; } return true; }
            auto [k, lead] = canon(s, F);
            auto it = table.find(k);
            if (it == table.end()) { table.emplace(k, CompEntry{e, wt, lead}); return true; }
            uint8_t lam = F.mul(lead, F.inv[it->second.lead]);
            Vec d = e;
            for (int i = 0; i < 2 * n; i++) d[i] = F.sub(d[i], F.mul(lam, it->second.e[i]));
            if (!in_span(srr, d, F)) { found_vec = d; return false; }
            return true;
        };
        int lines = F.p + 1;
        for (int q = 0; q < n; q++)
            for (int a = 0; a < lines; a++) {
                Vec e(2 * n, 0); e[q] = ops[q * ops_per_site + a].x; e[n + q] = ops[q * ops_per_site + a].z;
                if (!try_vec(e, 1, q * ops_per_site + a, -1)) return false;
            }
        for (int q1 = 0; q1 < n; q1++)
            for (int a1 = 0; a1 < lines; a1++)
                for (int q2 = q1 + 1; q2 < n; q2++)
                    for (int a2 = 0; a2 < ops_per_site; a2++) {
                        Vec e(2 * n, 0);
                        const Op &o1 = ops[q1 * ops_per_site + a1], &o2 = ops[q2 * ops_per_site + a2];
                        e[q1] = o1.x; e[n + q1] = o1.z; e[q2] = o2.x; e[n + q2] = o2.z;
                        if (!try_vec(e, 2, q1 * ops_per_site + a1, q2 * ops_per_site + a2)) return false;
                    }
        return true;
    }

    void completion(const Syn &s, int left) {
        auto [k, lead] = canon(synvec(s), F);
        auto it = table.find(k);
        if (it == table.end() || it->second.wt > left) return;
        uint8_t mu = F.neg[F.mul(lead, F.inv[it->second.lead])];
        Vec c = cur;
        for (int i = 0; i < 2 * n; i++) c[i] = F.add(c[i], F.mul(mu, it->second.e[i]));
        if (!in_span(srr, c, F)) { found = true; found_vec = c; }
    }

    void node(Syn &s, int left, int oin) {
        nodes++;
        if (nodes > node_limit) { limit_hit = true; return; }
        if (record) {
            uint8_t rec[3] = {uint8_t(left), uint8_t(oin >> 8), uint8_t(oin & 255)};
            tr.update(rec, 3);
        }
        if (s.zero()) {
            if (!in_span(srr, cur, F)) { found = true; found_vec = cur; }
            return;
        }
        if (left <= 2) { completion(s, left); return; }
        int ck = mrv(s);
        if (ck < 0) return;
        std::vector<int> E = eligible(ck);
        for (int oi : E) {
            const Op &o = ops[oi];
            apply(s, oi);
            if (s.pop() <= maxw * (left - 1) && !packing_exceeds(s, left - 1)) {
                used[o.q] = 1; set_site(o.q, o.x, o.z);
                node(s, left - 1, oi);
                set_site(o.q, 0, 0); used[o.q] = 0;
            }
            unapply(s, oi);
            blocked[oi] = 1;
            if (found || limit_hit) break;
        }
        for (int oi : E) blocked[oi] = 0;
    }
};

struct RootRec { int blk, line, nbr; };
struct CellRec { int ri, br; uint64_t nodes; std::string tr; };

struct BnbResult {
    std::vector<RootRec> roots;
    std::vector<CellRec> cells;
    uint64_t total = 0;
    bool ok = false;
    std::string fail;
    Vec found_vec;
};

// Runs the CERT-SPEC 5.2-5.4 partitioned search. find_only: stop at the earliest logical found, no transcripts.
BnbResult run_bnb(const Code &C, int D, int blk_size, uint64_t node_limit, bool find_only, int ri_lo = 0, int ri_hi = 1 << 30) {
    BnbResult R;
    Engine E(C);
    E.node_limit = node_limit;
    if (!E.build_b2()) { R.fail = "b2_logical"; R.found_vec = E.found_vec; return R; }
    if (C.n % blk_size) { R.fail = "block_divides"; return R; }
    int nb = C.n / blk_size, lines = E.F.p + 1;
    for (int blk = 0; blk < nb; blk++)
        for (int li = 0; li < lines; li++) {
            std::fill(E.used.begin(), E.used.end(), 0);
            std::fill(E.blocked.begin(), E.blocked.end(), 0);
            std::fill(E.cur.begin(), E.cur.end(), 0);
            int rq = blk * blk_size;
            for (int q = 0; q < rq; q++) E.used[q] = 1;
            int roi = rq * E.ops_per_site + li;
            E.used[rq] = 1; E.set_site(rq, E.ops[roi].x, E.ops[roi].z);
            Syn rs; E.apply(rs, roi);
            if (rs.zero()) { R.fail = "root_zero"; return R; }
            int ri = int(R.roots.size());
            E.nodes++;  // the root node (CERT-SPEC 5.3)
            int ck = E.mrv(rs);
            std::vector<int> El = E.eligible(ck);
            R.roots.push_back({blk, li, int(El.size())});
            if (ri < ri_lo || ri >= ri_hi) continue;  // sharded run: root listed, its cells skipped
            for (int j = 0; j < int(El.size()); j++) {
                for (int t = 0; t < j; t++) E.blocked[El[t]] = 1;
                int oi = El[j];
                const Op &o = E.ops[oi];
                uint64_t before = E.nodes;
                E.record = !find_only;
                E.tr.reset();
                std::string hdr = "QDTR1";
                E.tr.update(hdr);
                uint8_t b8[8] = {uint8_t(ri >> 24), uint8_t(ri >> 16), uint8_t(ri >> 8), uint8_t(ri),
                                 uint8_t(j >> 24), uint8_t(j >> 16), uint8_t(j >> 8), uint8_t(j)};
                E.tr.update(b8, 8);
                E.apply(rs, oi);
                if (rs.pop() <= E.maxw * (D - 2) && !E.packing_exceeds(rs, D - 2)) {
                    E.used[o.q] = 1; E.set_site(o.q, o.x, o.z);
                    E.node(rs, D - 2, oi);
                    E.set_site(o.q, 0, 0); E.used[o.q] = 0;
                }
                E.unapply(rs, oi);
                for (int t = 0; t < j; t++) E.blocked[El[t]] = 0;
                if (!find_only) R.cells.push_back({ri, j, E.nodes - before, to_hex(E.tr.digest())});
                if (E.found) { R.fail = "found_logical"; R.found_vec = E.found_vec; R.total = E.nodes; return R; }
                if (E.limit_hit) { R.fail = "node_limit"; return R; }
            }
        }
    R.total = E.nodes;
    R.ok = true;
    return R;
}

std::string vec_str(const Vec &v) {
    std::string s;
    for (size_t i = 0; i < v.size(); i++) { if (i) s += ' '; s += char('0' + v[i]); }
    return s;
}

uint64_t binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    unsigned __int128 r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return uint64_t(r);
}

// CERT-SPEC 4: returns digest or empty on non-injective
std::string pure_digest(const Code &C, int t, uint64_t &ball) {
    Field F(C.p);
    auto labs = site_labels(F);
    int A = int(labs.size());
    // per-site-op syndrome columns
    std::vector<Vec> col(size_t(C.n) * A);
    for (int q = 0; q < C.n; q++)
        for (int a = 0; a < A; a++) {
            Vec e(2 * C.n, 0); e[q] = labs[a].first; e[C.n + q] = labs[a].second;
            col[size_t(q) * A + a] = syndrome(C, e, F);
        }
    std::vector<std::string> all;
    ball = 0;
    for (int w = 0; w <= t; w++) { uint64_t c = binom(C.n, w); for (int i = 0; i < w; i++) c *= A; ball += c; }
    all.reserve(ball);
    std::vector<Vec> stack(t + 1, Vec(C.m, 0));
    auto emit = [&](const Vec &s) { all.emplace_back(reinterpret_cast<const char *>(s.data()), s.size()); };
    std::function<void(int, int)> go = [&](int start, int depth) {
        emit(stack[depth]);
        if (depth == t) return;
        for (int q = start; q < C.n; q++)
            for (int a = 0; a < A; a++) {
                const Vec &cc = col[size_t(q) * A + a];
                for (int r = 0; r < C.m; r++) stack[depth + 1][r] = F.add(stack[depth][r], cc[r]);
                go(q + 1, depth + 1);
            }
    };
    go(0, 0);
    if (all.size() != ball) die("ball size mismatch");
    std::sort(all.begin(), all.end());
    for (size_t i = 1; i < all.size(); i++) if (all[i] == all[i - 1]) return "";
    Sha256 h;
    for (auto &s : all) h.update(s);
    return to_hex(h.digest());
}

Vec read_vec_file(const std::string &path, int n, int p) {
    std::ifstream in(path);
    if (!in) die("cannot open witness " + path);
    std::string magic; int ver, nn;
    in >> magic >> ver >> nn;
    if (magic != "QDVEC" || ver != 1 || nn != n) die("bad witness file");
    Vec v(2 * n, 0);
    for (int i = 0; i < 2 * n; i++) { int x; if (!(in >> x) || x < 0 || x >= p) die("bad witness entry"); v[i] = uint8_t(x); }
    return v;
}

// CERT-SPEC 8: singleton-overlap triples among generator rows
bool find_nonlccss(const Code &C, int &site, std::vector<std::pair<Vec, Vec>> &pairs) {
    Field F(C.p);
    int n = C.n;
    std::vector<std::array<uint64_t, MW>> supp(C.m);
    for (int r = 0; r < C.m; r++) {
        supp[r] = {};
        for (int q = 0; q < n; q++) if (C.H[r][q] || C.H[r][n + q]) supp[r][q >> 6] |= 1ULL << (q & 63);
    }
    auto line_of = [&](uint8_t x, uint8_t z) -> int {
        if (x == 0) return 0;
        uint8_t zz = F.mul(z, F.inv[x]);
        return 1 + zz;
    };
    for (int q = 0; q < n; q++) {
        std::vector<int> rows;
        for (int r = 0; r < C.m; r++) if (C.H[r][q] || C.H[r][n + q]) rows.push_back(r);
        std::map<int, std::pair<int, int>> by_line;
        for (int u : rows)
            for (int v : rows) {
                if (u == v) continue;
                bool apart = true;
                for (int w = 0; w < MW && apart; w++) {
                    uint64_t inter = supp[u][w] & supp[v][w];
                    if (w == (q >> 6)) inter &= ~(1ULL << (q & 63));
                    if (inter) apart = false;
                }
                if (!apart) continue;
                int li = line_of(C.H[u][q], C.H[u][n + q]);
                if (!by_line.count(li)) by_line[li] = {u, v};
            }
        if (by_line.size() >= 3) {
            site = q;
            pairs.clear();
            for (auto &[li, uv] : by_line) {
                pairs.push_back({C.H[uv.first], C.H[uv.second]});
                if (pairs.size() == 3) break;
            }
            return true;
        }
    }
    return false;
}

int selftest() {
    // SHA-256 FIPS test vectors
    if (sha_hex("abc") != "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") return 1;
    if (sha_hex("") != "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855") return 1;
    std::string longmsg = "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
    if (sha_hex(longmsg) != "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1") return 1;
    // Field tables
    for (int p : {2, 3, 5}) {
        Field F(p);
        for (int a = 1; a < p; a++) if (F.mul(uint8_t(a), F.inv[a]) != 1) return 1;
        if (int(site_labels(F).size()) != p * p - 1) return 1;
    }
    // Merkle: one leaf = H(0x00||leaf)
    {
        std::vector<std::string> lv = {"a"};
        Sha256 x; uint8_t z = 0; x.update(&z, 1); x.update(std::string("a"));
        if (to_hex(mth(lv, 0, 1)) != to_hex(x.digest())) return 1;
    }
    std::cout << "qdist_search selftest ok\n";
    return 0;
}

}  // namespace

int main(int argc, char **argv) {
    if (argc < 2) die("usage");
    std::string mode = argv[1];
    if (mode == "selftest") return selftest();
    if (mode == "layer") {
        if (argc != 5) die("usage: layer <code> <D> <sym>");
        Code C = read_code(argv[2]);
        int D = std::atoi(argv[3]);
        std::string sym = argv[4];
        int b = (sym == "none") ? 1 : std::atoi(sym.substr(6).c_str());
        if (D < 5 || b <= 0) die("bad layer args");
        BnbResult R = run_bnb(C, D, b, ~0ULL, false);
        std::cout << "layer D " << D << " status " << (R.ok ? "excluded" : R.fail) << " total_nodes " << R.total << "\n";
        return R.ok ? 0 : 1;
    }
    if ((mode != "emit" && mode != "cells" && mode != "assemble") || argc < 4) die("usage");
    Code C = read_code(argv[2]);
    std::string out = argv[3];
    int pure_t = 0, D = 0, blk = 1, find_D = 0, nonlccss = 0, b2 = 0, ri_lo = 0, ri_hi = 1 << 30;
    uint64_t node_limit = ~0ULL;
    std::string sym = "none", wit_file, found_file, parts;
    for (int i = 4; i < argc; i++) {
        std::string a = argv[i];
        auto eq = a.find('=');
        if (eq == std::string::npos) die("bad option " + a);
        std::string k = a.substr(0, eq), v = a.substr(eq + 1);
        if (k == "pure") pure_t = std::atoi(v.c_str());
        else if (k == "bnb") D = std::atoi(v.c_str());
        else if (k == "b2") b2 = std::atoi(v.c_str());
        else if (k == "sym") { sym = v; if (v == "none") blk = 1; else if (v.rfind("block:", 0) == 0) blk = std::atoi(v.substr(6).c_str()); else die("bad sym"); }
        else if (k == "witness") { if (v.rfind("file:", 0) == 0) wit_file = v.substr(5); else if (v.rfind("find:", 0) == 0) find_D = std::atoi(v.substr(5).c_str()); else die("bad witness"); }
        else if (k == "nonlccss") nonlccss = std::atoi(v.c_str());
        else if (k == "node_limit") node_limit = std::strtoull(v.c_str(), nullptr, 10);
        else if (k == "found") found_file = v;
        else if (k == "roots") { auto c = v.find(':'); if (c == std::string::npos) die("bad roots"); ri_lo = std::atoi(v.substr(0, c).c_str()); ri_hi = std::atoi(v.substr(c + 1).c_str()); }
        else if (k == "parts") parts = v;
        else die("unknown option " + k);
    }
    Field F(C.p);
    if (!isotropic(C, F)) die("code not isotropic", 1);
    Rref rr = rref(C.H, 2 * C.n, F);
    int rank = int(rr.pivs.size());
    if (C.n - rank < 1 && (pure_t > 0 || D > 0 || find_D > 0 || b2 > 0 || !wit_file.empty())) die("k < 1", 1);
    // basis- and order-invariant group binding (CERT-SPEC-r3 section 2A; idea credited to hyqec group_sha256)
    std::string grp = "QDGROUP1 " + std::to_string(C.p) + " " + std::to_string(C.n) + " " + std::to_string(rank) + "\n";
    for (const Vec &row : rr.basis) grp += vec_str(row) + "\n";
    std::string code_sha = sha_hex(C.file_bytes), group_sha = sha_hex(grp);
    std::string symtxt = (blk == 1 && sym == "none") ? "none" : ("block " + std::to_string(blk));

    auto root_line = [](size_t ri, const RootRec &r) {
        return "root " + std::to_string(ri) + " blk " + std::to_string(r.blk) + " line " + std::to_string(r.line) + " nbr " + std::to_string(r.nbr);
    };
    auto cell_line = [](size_t ci, const CellRec &c) {
        return "cell " + std::to_string(ci) + " root " + std::to_string(c.ri) + " br " + std::to_string(c.br) +
               " nodes " + std::to_string(c.nodes) + " tr " + c.tr;
    };

    if (mode == "cells") {
        // CERT-SPEC-r4 section 5A: one root range [ri_lo, ri_hi) of the partitioned tree
        if (D < 5) die("cells requires bnb >= 5");
        BnbResult R = run_bnb(C, D, blk, node_limit, false, ri_lo, ri_hi);
        if (!R.ok) die("bnb failed: " + R.fail, 1);
        int nroots = int(R.roots.size());
        if (ri_lo < 0 || ri_hi > nroots || ri_lo >= ri_hi) die("bad root range");
        size_t total_cells = 0, ci_lo = 0;
        for (int ri = 0; ri < nroots; ri++) { if (ri < ri_lo) ci_lo += R.roots[ri].nbr; total_cells += R.roots[ri].nbr; }
        std::ostringstream body;
        for (int ri = ri_lo; ri < ri_hi; ri++) body << root_line(ri, R.roots[ri]) << "\n";
        size_t ci = ci_lo;
        for (const auto &c : R.cells) body << cell_line(ci++, c) << "\n";
        std::ofstream o(out, std::ios::binary);
        o << "QDCELLS 1\ncode_sha256 " << code_sha << "\ngroup_sha256 " << group_sha << "\n"
          << "bnb D " << D << " sym " << symtxt << " roots " << nroots << " cells " << total_cells << "\n"
          << "range " << ri_lo << " " << ri_hi << " cells " << ci_lo << " " << ci << "\n" << body.str() << "end\n";
        if (!o) die("write failed");
        std::cout << "cells " << out << " roots " << ri_lo << ":" << ri_hi << " cells " << ci_lo << ":" << ci << "\n";
        return 0;
    }

    int lower = 1;
    std::string pure_line, b2_line, bnb_block, log_line, nl_block;
    if (pure_t > 0) {
        uint64_t ball = 0;
        std::string dg = pure_digest(C, pure_t, ball);
        if (dg.empty()) die("pure: syndrome map not injective", 1);
        pure_line = "pure t " + std::to_string(pure_t) + " ball " + std::to_string(ball) + " digest " + dg + "\n";
        lower = std::max(lower, 2 * pure_t + 1);
    }
    if (b2 > 0) {
        // CERT-SPEC-r4 section 4A: B2 alone gives d >= 5, degenerate codes included
        Engine E(C);
        if (!E.build_b2()) {
            if (!found_file.empty()) {
                std::ofstream fo(found_file, std::ios::binary);
                fo << "QDVEC 1 " << C.n << "\n" << vec_str(E.found_vec) << "\n";
                std::cout << "found_logical weight " << weight(E.found_vec, C.n) << " written " << found_file << "\n";
            }
            die("b2 failed: b2_logical", 1);
        }
        b2_line = "b2 D 4\n";
        lower = std::max(lower, 5);
    }
    if (mode == "assemble") {
        if (D < 5 || parts.empty()) die("assemble requires bnb >= 5 and parts=");
        std::vector<std::string> roots, cells;
        long long nroots = -1, ncells = -1, next_root = 0, next_cell = 0;
        uint64_t sum_nodes = 0;
        std::stringstream ps(parts);
        std::string pf;
        while (std::getline(ps, pf, ',')) {
            std::ifstream in(pf, std::ios::binary);
            if (!in) die("cannot open part " + pf);
            std::vector<std::string> L;
            std::string line;
            while (std::getline(in, line)) L.push_back(line);
            if (L.size() < 6 || L[0] != "QDCELLS 1" || L[1] != "code_sha256 " + code_sha || L[2] != "group_sha256 " + group_sha)
                die("part header mismatch " + pf);
            std::istringstream h(L[3]);
            std::string w1, w2, w3, w4, w5, w6, w7;
            int pD = 0; long long pR = 0, pC = 0;
            h >> w1 >> w2 >> pD >> w3;
            std::string psym; h >> psym;
            if (psym == "block") { std::string b; h >> b; psym += " " + b; }
            h >> w4 >> pR >> w5 >> pC;
            if (w1 != "bnb" || pD != D || psym != symtxt) die("part parameters mismatch " + pf);
            if (nroots < 0) { nroots = pR; ncells = pC; } else if (pR != nroots || pC != ncells) die("part totals mismatch " + pf);
            std::istringstream rg(L[4]);
            long long rlo, rhi, clo, chi;
            rg >> w6 >> rlo >> rhi >> w7 >> clo >> chi;
            if (w6 != "range" || rlo != next_root || clo != next_cell) die("parts not contiguous at " + pf);
            if (L.back() != "end") die("part trailer " + pf);
            for (size_t k = 5; k + 1 < L.size(); k++) {
                if (L[k].rfind("root ", 0) == 0) roots.push_back(L[k]);
                else if (L[k].rfind("cell ", 0) == 0) {
                    cells.push_back(L[k]);
                    std::istringstream cl(L[k]);
                    std::string t; uint64_t nn = 0;
                    for (int f = 0; f < 7; f++) cl >> t;
                    cl >> nn;
                    sum_nodes += nn;
                } else die("part body line " + pf);
            }
            next_root = rhi; next_cell = chi;
            if ((long long)roots.size() != next_root || (long long)cells.size() != next_cell) die("part counts mismatch " + pf);
        }
        if (next_root != nroots || next_cell != ncells) die("parts do not cover all roots/cells");
        std::vector<std::string> leaves = roots;
        leaves.insert(leaves.end(), cells.begin(), cells.end());
        std::ostringstream lines;
        for (const auto &l : leaves) lines << l << "\n";
        bnb_block = "bnb D " + std::to_string(D) + " sym " + symtxt + " roots " + std::to_string(nroots) +
                    " cells " + std::to_string(ncells) + " total_nodes " + std::to_string(uint64_t(nroots) + sum_nodes) +
                    " merkle " + to_hex(mth(leaves, 0, leaves.size())) + "\n" + lines.str();
        lower = std::max(lower, D + 1);
    } else if (D > 0) {
        if (D < 5) die("bnb requires D >= 5");
        BnbResult R = run_bnb(C, D, blk, node_limit, false);
        if (!R.ok) {
            if ((R.fail == "found_logical" || R.fail == "b2_logical") && !found_file.empty() && !R.found_vec.empty()) {
                std::ofstream fo(found_file, std::ios::binary);
                fo << "QDVEC 1 " << C.n << "\n" << vec_str(R.found_vec) << "\n";
                std::cout << "found_logical weight " << weight(R.found_vec, C.n) << " written " << found_file << "\n";
            }
            die("bnb failed: " + R.fail, 1);
        }
        std::vector<std::string> leaves;
        std::ostringstream lines;
        for (size_t ri = 0; ri < R.roots.size(); ri++) { leaves.push_back(root_line(ri, R.roots[ri])); lines << leaves.back() << "\n"; }
        for (size_t ci = 0; ci < R.cells.size(); ci++) { leaves.push_back(cell_line(ci, R.cells[ci])); lines << leaves.back() << "\n"; }
        bnb_block = "bnb D " + std::to_string(D) + " sym " + symtxt + " roots " + std::to_string(R.roots.size()) +
                    " cells " + std::to_string(R.cells.size()) + " total_nodes " + std::to_string(R.total) +
                    " merkle " + to_hex(mth(leaves, 0, leaves.size())) + "\n" + lines.str();
        lower = std::max(lower, D + 1);
    }
    Vec wit;
    if (!wit_file.empty()) wit = read_vec_file(wit_file, C.n, C.p);
    else if (find_D > 0) {
        BnbResult R = run_bnb(C, find_D, blk, node_limit, true);
        if (R.fail != "found_logical" && R.fail != "b2_logical") die("witness search found nothing", 1);
        wit = R.found_vec;
    }
    std::string upper = "none";
    if (!wit.empty()) {
        Vec s = syndrome(C, wit, F);
        for (uint8_t x : s) if (x) die("witness does not commute", 1);
        if (in_span(rr, wit, F)) die("witness in S", 1);
        int w = weight(wit, C.n);
        log_line = "logical weight " + std::to_string(w) + " vec " + vec_str(wit) + "\n";
        upper = std::to_string(w);
        if (w < lower) die("witness below proven lower bound", 1);
    }
    if (nonlccss) {
        int site = -1;
        std::vector<std::pair<Vec, Vec>> pr;
        if (find_nonlccss(C, site, pr)) {
            nl_block = "nonlccss site " + std::to_string(site) + "\n";
            for (int i = 0; i < 3; i++)
                nl_block += "pair " + std::to_string(i) + " u " + vec_str(pr[i].first) + " v " + vec_str(pr[i].second) + "\n";
        } else {
            std::cerr << "qdist_search: nonlccss: no singleton-overlap triple among generator rows (block omitted)\n";
        }
    }
    std::ostringstream cert;
    cert << "QDCERT 2\n";
    cert << "code_sha256 " << code_sha << "\n";
    cert << "group_sha256 " << group_sha << "\n";
    cert << "field " << C.p << " n " << C.n << " rows " << C.m << " rank " << rank << "\n";
    cert << "claim lower " << lower << " upper " << upper << "\n";
    cert << pure_line << b2_line << bnb_block << log_line << nl_block << "end\n";
    std::ofstream o(out, std::ios::binary);
    o << cert.str();
    if (!o) die("write failed");
    std::cout << "emitted " << out << " lower " << lower << " upper " << upper
              << " nonlccss " << (nl_block.empty() ? "absent" : "present") << "\n";
    return 0;
}
