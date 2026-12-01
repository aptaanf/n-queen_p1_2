#include <cstdint>
#include <string>
#include <utility>
#include <vector>
#include "nqueens.h"

namespace {

template <int W>
struct Bits {
  uint64_t w[W];
  void clear() { for (int i = 0; i < W; ++i) w[i] = 0; }
  bool any() const { uint64_t a = 0; for (int i = 0; i < W; ++i) a |= w[i]; return a != 0; }
  void set(int i) { w[i >> 6] |= 1ULL << (i & 63); }
  void reset(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }
  int count() const { int s = 0; for (int i = 0; i < W; ++i) s += __builtin_popcountll(w[i]); return s; }
  int ctz() const { for (int i = 0; i < W; ++i) if (w[i]) return (i << 6) + __builtin_ctzll(w[i]); return -1; }
  bool intersects(const Bits& o) const { for (int i = 0; i < W; ++i) if (w[i] & o.w[i]) return true; return false; }
  int andCount(const Bits& o) const { int s = 0; for (int i = 0; i < W; ++i) s += __builtin_popcountll(w[i] & o.w[i]); return s; }
  Bits operator&(const Bits& o) const { Bits r; for (int i = 0; i < W; ++i) r.w[i] = w[i] & o.w[i]; return r; }
  Bits andNot(const Bits& o) const { Bits r; for (int i = 0; i < W; ++i) r.w[i] = w[i] & ~o.w[i]; return r; }
  void andEq(const Bits& o) { for (int i = 0; i < W; ++i) w[i] &= o.w[i]; }
  void andNotEq(const Bits& o) { for (int i = 0; i < W; ++i) w[i] &= ~o.w[i]; }
};

struct Am { uint64_t w[2][2]; };

template <int W>
struct Solver {
  int best = 0, segBase[4];
  Bits<W> adj[W * 64], segMasks[304];
  uint8_t cellSeg[W * 64][4], cur[80], *fBuf;
  size_t fUsed = 0, fCap = 0;
  std::vector<uint8_t> fVec;

  void record(int placed) {
    if (placed > best) { best = placed; fUsed = 0; fVec.clear(); }
    if (placed != best) return;
    if (fVec.empty() && fUsed + static_cast<size_t>(placed) <= fCap) {
      for (int i = 0; i < placed; ++i) fBuf[fUsed++] = cur[i];
    } else {
      if (fVec.empty() && fUsed > 0) { fVec.assign(fBuf, fBuf + fUsed); fUsed = 0; }
      fVec.insert(fVec.end(), cur, cur + placed);
    }
  }

  int cliqueBound(Bits<W> rem, int limit) const {
    int k = 0;
    while (rem.any()) {
      if (k + rem.count() < limit) return 0;
      if (++k >= limit) return k;
      const int u = rem.ctz();
      Bits<W> bestSeg; int bestSz = 0;
      for (int d = 0; d < 4; ++d) {
        const Bits<W> hit = rem & segMasks[segBase[d] + cellSeg[u][d]];
        const int sz = hit.count();
        if (sz > bestSz) { bestSz = sz; bestSeg = hit; }
      }
      if (bestSz <= 3) {
        Bits<W> com = rem.andNot(bestSeg);
        for (int i = 0; i < W && com.any(); ++i)
          for (uint64_t b = bestSeg.w[i]; b && com.any(); b &= b - 1ULL) com.andEq(adj[(i << 6) + __builtin_ctzll(b)]);
        while (com.any()) { const int v = com.ctz(); com.reset(v); bestSeg.set(v); com.andEq(adj[v]); }
      }
      rem.andNotEq(bestSeg);
    }
    return k;
  }

  void dfs(Bits<W> avail, int placed, Am am) {
    while (true) {
      int bestDim = 0, minAct = 1000, bestMinSz = 1000, unitCell = -1, nBestTies = 0, need = best - placed;
      uint8_t bestTies[80], curTies[80];
      for (int d = 0; d < 2; ++d) {
        int remS = __builtin_popcountll(am.w[d][0]) + __builtin_popcountll(am.w[d][1]);
        if (placed + remS < best) return;
        int a = 0, bestSz = 1000, nTies = 0;
        for (int h = 0; h < 2; ++h) {
          uint64_t& word = am.w[d][h];
          for (uint64_t bits = word; bits; bits &= bits - 1ULL) {
            const int b = __builtin_ctzll(bits), s = (h << 6) + b;
            const Bits<W> hit = avail & segMasks[segBase[d] + s];
            const int sz = hit.count();
            if (sz == 0) { word &= ~(1ULL << b); if (placed + --remS < best) return; continue; }
            if (d == 0 && sz == 1) {
              const int u = hit.ctz();
              if (!avail.intersects(adj[u])) { cur[placed++] = static_cast<uint8_t>(u); avail.reset(u); word &= ~(1ULL << b); --remS; continue; }
            }
            ++a;
            if (sz < bestSz) { bestSz = sz; nTies = 0; curTies[nTies++] = static_cast<uint8_t>(s); }
            else if (sz == bestSz) curTies[nTies++] = static_cast<uint8_t>(s);
          }
        }
        if (d == 0) { if (a == 0) { record(placed); return; } need = best - placed; }
        if (a < need) return;
        if (a == need && bestSz == 1) { unitCell = (avail & segMasks[segBase[d] + curTies[0]]).ctz(); break; }
        if (a < minAct || (a == minAct && bestSz < bestMinSz)) {
          minAct = a; bestMinSz = bestSz; bestDim = d; nBestTies = nTies;
          for (int i = 0; i < nTies; ++i) bestTies[i] = curTies[i];
        }
      }
      if (unitCell >= 0) { cur[placed++] = static_cast<uint8_t>(unitCell); avail.andNotEq(adj[unitCell]); avail.reset(unitCell); continue; }
      if (minAct > need && need >= 2 && cliqueBound(avail, need) < need) return;
      int bestSeg = bestTies[0];
      Bits<W> bestHit = avail & segMasks[segBase[bestDim] + bestSeg];
      if (nBestTies > 1) {
        int bestDeg = -1;
        for (int ti = 0; ti < nBestTies; ++ti) {
          const Bits<W> hit = avail & segMasks[segBase[bestDim] + bestTies[ti]];
          int ds = 0;
          for (int i = 0; i < W; ++i) for (uint64_t b = hit.w[i]; b; b &= b - 1ULL) ds += avail.andCount(adj[(i << 6) + __builtin_ctzll(b)]);
          if (ds > bestDeg) { bestDeg = ds; bestHit = hit; bestSeg = bestTies[ti]; }
        }
      }
      uint8_t cand[16], cdeg[16]; int k = 0;
      for (int i = 0; i < W; ++i) for (uint64_t b = bestHit.w[i]; b; b &= b - 1ULL) cand[k++] = static_cast<uint8_t>((i << 6) + __builtin_ctzll(b));
      if (k > 1) {
        for (int i = 0; i < k; ++i) cdeg[i] = static_cast<uint8_t>(avail.andCount(adj[cand[i]]));
        for (int i = 1; i < k; ++i) {
          const uint8_t cu = cand[i], cd = cdeg[i]; int j = i - 1;
          while (j >= 0 && cdeg[j] > cd) { cand[j + 1] = cand[j]; cdeg[j + 1] = cdeg[j]; --j; }
          cand[j + 1] = cu; cdeg[j + 1] = cd;
        }
      }
      for (int i = 0; i < k; ++i) {
        const int u = cand[i]; cur[placed] = static_cast<uint8_t>(u);
        Bits<W> nxt = avail.andNot(adj[u]); nxt.reset(u);
        dfs(nxt, placed + 1, am);
      }
      if (minAct - 1 >= best - placed) { avail.andNotEq(bestHit); am.w[bestDim][bestSeg >> 6] &= ~(1ULL << (bestSeg & 63)); continue; }
      return;
    }
  }

  void solve(int m, const uint8_t* cr, const uint8_t* cc, const uint8_t seg[144][4], const int sc[4],
             std::vector<std::vector<std::pair<int, int>>>& res) {
    uint8_t flatBuf[131072]; fBuf = flatBuf; fCap = sizeof(flatBuf);
    int tot = 0; Am initAm{};
    for (int d = 0; d < 4; ++d) { segBase[d] = tot; tot += sc[d]; }
    for (int d = 0; d < 2; ++d) {
      initAm.w[d][0] = (sc[d] >= 64) ? ~0ULL : ((1ULL << sc[d]) - 1ULL);
      initAm.w[d][1] = (sc[d] > 64) ? ((1ULL << (sc[d] - 64)) - 1ULL) : 0ULL;
    }
    for (int s = 0; s < tot; ++s) segMasks[s].clear();
    for (int i = 0; i < m; ++i) for (int d = 0; d < 4; ++d) { cellSeg[i][d] = seg[i][d]; segMasks[segBase[d] + seg[i][d]].set(i); }
    Bits<W> all; all.clear();
    for (int i = 0; i < m; ++i) {
      all.set(i); adj[i].clear();
      for (int d = 0; d < 4; ++d) for (int k = 0; k < W; ++k) adj[i].w[k] |= segMasks[segBase[d] + seg[i][d]].w[k];
      adj[i].reset(i);
    }
    for (int mode = 0; mode < 2; ++mode) {
      int g = 0;
      for (Bits<W> rem = all; rem.any(); ) {
        int pick = -1, bestScore = 1000000;
        for (int i = 0; i < W; ++i)
          for (uint64_t b = rem.w[i]; b; b &= b - 1ULL) {
            const int u = (i << 6) + __builtin_ctzll(b), deg = rem.andCount(adj[u]), score = mode ? (deg * 256 - u) : deg;
            if (score < bestScore) { bestScore = score; pick = u; if (deg == 0) break; }
          }
        ++g; rem.andNotEq(adj[pick]); rem.reset(pick);
      }
      if (g > best) best = g;
    }
    dfs(all, 0, initAm);
    const uint8_t* ptr = fVec.empty() ? flatBuf : fVec.data();
    const size_t len = fVec.empty() ? fUsed : fVec.size(), cnt = (best == 0) ? 1 : (len / static_cast<size_t>(best));
    res.resize(cnt);
    for (size_t i = 0; i < cnt; ++i) {
      res[i].reserve(static_cast<size_t>(best));
      for (int j = 0; j < best; ++j) { const int u = ptr[i * static_cast<size_t>(best) + j]; res[i].emplace_back(cr[u], cc[u]); }
    }
  }
};

}

std::vector<std::vector<std::pair<int, int>>> solveWalled(int n, const std::vector<std::string>& grid) {
  std::vector<std::vector<std::pair<int, int>>> res;
  if (n <= 0 || n > 12 || static_cast<int>(grid.size()) != n) return res;
  int idMap[144], m = 0, sc[4] = {0, 0, 0, 0};
  uint8_t cr[144], cc[144], seg[144][4];
  for (int r = 0; r < n; ++r)
    for (int c = 0; c < n; ++c) {
      if (grid[r][c] == 'W') { idMap[r * n + c] = -1; continue; }
      const int id = m++; idMap[r * n + c] = id; cr[id] = static_cast<uint8_t>(r); cc[id] = static_cast<uint8_t>(c);
      const int pr[4] = {r, r - 1, r - 1, r - 1}, pc[4] = {c - 1, c, c - 1, c + 1};
      for (int d = 0; d < 4; ++d) {
        const int prev = (pr[d] >= 0 && pc[d] >= 0 && pc[d] < n) ? idMap[pr[d] * n + pc[d]] : -1;
        seg[id][d] = static_cast<uint8_t>(prev >= 0 ? seg[prev][d] : sc[d]++);
      }
    }
  if (m == 0) { res.emplace_back(); return res; }
  if (m <= 64) { Solver<1> s; s.solve(m, cr, cc, seg, sc, res); }
  else if (m <= 128) { Solver<2> s; s.solve(m, cr, cc, seg, sc, res); }
  else { Solver<3> s; s.solve(m, cr, cc, seg, sc, res); }
  return res;
}
