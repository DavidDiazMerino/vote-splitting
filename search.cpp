#include <bits/stdc++.h>
using namespace std;
using Z = __int128_t;
#ifndef R
#define R 5
#endif
constexpr int r = R, t = (1 << r) - 2;
using V = array<int, t>;
using Key = array<int, r>;
vector<V> vs;
vector<vector<int>> cc;
int k[t], fac[10] = {1}, m0 = r + 1; // n >= r+1
Z co[r + 1][r + 1][r + 2]{}, D[r + 2]{};
constexpr int scale = 60 * 32;
void init() {
  for (int i = 1; i <= r; i++)
    fac[i] = fac[i - 1] * i;
  int cur = 0;
  for (int i = 1; i < r; i++)
    for (int j = 0; j < fac[r] / fac[i] / fac[r - i]; j++)
      k[cur++] = i;
  // Decompose every rising factorial in the degree-r Bernstein basis.
  // w is n-m0.  n*z+j = j*(1-z)+(w+m0+j)*z.
  D[0] = fac[r];
  for (int i = 0; i < r; i++)
    D[0] *= scale;
  for (int i = 0; i < r; i++)
    for (int h = i + 1; h >= 0; h--)
      D[h] = (m0 + i) * D[h] + (h ? D[h - 1] : 0);
  for (int j = r + 1; j >= 0; j--)
    D[j] = (m0 - 1) * D[j] + (j ? D[j - 1] : 0);
  for (int i = 1; i < r; i++) {
    Z p[r + 1][r + 2]{};
    p[0][0] = 1;
    for (int j = 0; j < r; j++) {
      int c = j < i ? j : j - i;
      for (int h = j + 1; h >= 0; h--)
        for (int a = j + 1; a >= 0; a--) {
          Z lo = p[h][a], hi = h ? p[h - 1][a] : 0;
          p[h][a] = c * (lo + hi) +
                    (j < i ? m0 * lo + (a ? p[h][a - 1] : 0)
                           : m0 * hi + (h && a ? p[h - 1][a - 1] : 0));
        }
    }
    for (int h = 0; h <= r; h++)
      for (int a = 0; a <= r + 1; a++) {
        co[i][h][a] = fac[h] * fac[r - h] *
                      ((2 * m0 - 1) * p[h][a] + (a ? 2 * p[h][a - 1] : 0));
      }
  }
}
bool check(Key const &a) {
  Z cnt[r + 1][r + 1]{};
  for (int h = 0; h < t; h++) {
    Z z[r + 1] = {1};
    for (int j = 0; j < r; j++) {
      int u = vs[a[j]][h];
      for (int i = j + 1; i >= 0; i--)
        z[i] = z[i] * (scale - u) + (i ? z[i - 1] * u : 0);
    }
    for (int b = 1; b < r; b++)
      cnt[k[h]][b] += z[b];
  }
  for (int j = r + 1; j >= 0; j--) {
    Z w = D[j];
    for (int i = 1; i < r; i++)
      for (int h = 1; h < r; h++)
        w -= co[i][h][j] * cnt[i][h];
    if (w < 0)
      return false;
  }
  return true;
}
void gen(vector<Key> &out, vector<int> const &a, Key &x, int l = 0, int j = 0) {
  if (l == r) {
    out.push_back(x);
    return;
  }
  for (int b = j; b < a.size(); b++) {
    x[l] = a[b];
    gen(out, a, x, l + 1, b);
  }
}
int main() {
  static_assert(r >= 2 && r <= 5);
  int n, m;
  if (!(cin >> n >> m))
    return 1;
  vs.resize(n);
  cc.resize(m);
  init();
  for (auto &v : vs)
    for (auto &x : v) {
      cin >> x;
      x *= scale / 60;
    }
  for (auto &c : cc) {
    int w;
    cin >> w;
    c.resize(w);
    for (int &x : c)
      cin >> x;
  }
  set<Key> bad;
  vector<vector<int>> fresh = cc;
  for (int step = 0; step < 40; step++) {
    vector<Key> ts;
    Key tmp;
    for (auto &v : fresh)
      gen(ts, v, tmp);
    sort(ts.begin(), ts.end());
    ts.erase(unique(ts.begin(), ts.end()), ts.end());
#pragma omp parallel for num_threads(6)
    for (long i = 0; i < ts.size(); i++)
      if (!check(ts[i])) {
#pragma omp critical
        bad.insert(ts[i]);
      }
    cerr << step << " cells " << cc.size() << " tested " << ts.size() << " bad "
         << bad.size() << " vertices " << vs.size() << endl;
    if (bad.empty()) {
      cout << "end " << cc.size() << " " << vs.size() << "\n";
      return 0;
    }
    cout << "round " << cc.size() << "\n";
    map<pair<int, int>, int> edges;
    for (auto const &a : bad)
      for (int i = 0; i < r; i++)
        for (int j = i + 1; j < r; j++)
          if (a[i] != a[j])
            edges[{a[i], a[j]}]++;
    vector<pair<long long, pair<int, int>>> scores;
    for (auto [e, count] : edges) {
      long long d = 0;
      for (int j = 0; j < t; j++) {
        long long x = vs[e.first][j] - vs[e.second][j];
        d += x * x;
      }
      scores.push_back({count * d, e});
    }
    sort(scores.rbegin(), scores.rend());
    map<pair<int, int>, int> splits;
    vector<vector<int>> next;
    fresh.clear();
    for (auto &c : cc) {
      pair<int, int> pick = {-1, -1};
      for (auto [score, e] : scores)
        if (binary_search(c.begin(), c.end(), e.first) &&
            binary_search(c.begin(), c.end(), e.second)) {
          pick = e;
          break;
        }
      cout << pick.first << " " << pick.second << "\n";
      if (pick.first == -1) {
        next.push_back(c);
        continue;
      }
      if (!splits.count(pick)) {
        int id = vs.size();
        V v;
        for (int j = 0; j < t; j++) {
          int x = vs[pick.first][j] + vs[pick.second][j];
          assert(x % 2 == 0);
          v[j] = x / 2;
        }
        vs.push_back(v);
        splits[pick] = id;
      }
      for (int p : {pick.first, pick.second}) {
        auto d = c;
        d.erase(find(d.begin(), d.end(), p));
        d.push_back(splits[pick]);
        fresh.push_back(d);
        next.push_back(d);
      }
    }
    cc.swap(next);
    bad.clear();
  }
  return 1;
}
