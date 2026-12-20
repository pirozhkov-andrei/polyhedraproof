/* Search of the orientable neighbourly maps on 12 labels with the oriented link of label 0
   fixed to (1 2 ... 11) and a minimal-key framing (keys: lean/K12/Cases/Oriented.lean).  Writes the
   search tree to stdout as whitespace-separated tokens:
     B p m  c_1 <subtree_1> ... c_m <subtree_m>   branch on the ordered pair p = 12a+b;
                                                  the c_i are the valid third labels
     L                                            all 132 ordered pairs are covered
     P f                                          prune: flag f = (12v+s)*2 + [forward]
   The validity test, the key and the pruning rule must agree exactly with
   lean/K12/Compute/Cases/Checker.lean (the Lean checker recomputes everything except the
   choice of the branching pair and of the pruning flag).
   Build: cc -O2 -o gen_cases gen_cases.c */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define n 12
#define KL 8
static int succ[n][n], pred[n][n];
static long nodes, leaves, dead, pruned;
static int reaches(int v, int q, int p) { /* walk from q along succ[v], at most 9 steps */
  int x = q;
  for (int i = 0; i <= 9; i++) { if (x == p) return 1; x = succ[v][x]; if (x < 0) return 0; }
  return 0;
}
static int okf(int v, int p, int q) { return succ[v][p] < 0 || succ[v][p] == q; }
static int valid(int a, int b, int c) {
  if (c == a || c == b) return 0;
  if (!okf(a, b, c) || !okf(b, c, a) || !okf(c, a, b)) return 0;
  if (reaches(a, c, b) || reaches(b, a, c) || reaches(c, b, a)) return 0;
  return 1;
}
static void place(int a, int b, int c) {
  int t[3][3] = {{a, b, c}, {b, c, a}, {c, a, b}};
  for (int i = 0; i < 3; i++) { succ[t[i][0]][t[i][1]] = t[i][2]; pred[t[i][0]][t[i][2]] = t[i][1]; }
}
static void unplace(int a, int b, int c) {
  int t[3][3] = {{a, b, c}, {b, c, a}, {c, a, b}};
  for (int i = 0; i < 3; i++) { succ[t[i][0]][t[i][1]] = -1; pred[t[i][0]][t[i][2]] = -1; }
}
static int options(int a, int b, int *mask) {
  int k = 0, m = 0;
  for (int c = 0; c < n; c++) if (valid(a, b, c)) { k++; m |= 1 << c; }
  *mask = m; return k;
}
static int S(int v, int x, int d) { return d > 0 ? succ[v][x] : pred[v][x]; }
static int pos(int v, int s, int d, int w) {
  int x = s, j = 1;
  while (x >= 0 && j <= 11) { if (x == w) return j; x = S(v, x, d); j++; }
  return 0;
}
static void key(int v, int s, int d, int *k) { /* 0 = unknown */
  for (int i = 0; i < KL; i++) k[i] = 0;
  int w = S(v, s, -d);
  if (w < 0) return;
  for (int i = 0; i < KL; i++) {
    w = S(s, w, d); if (w < 0) return;
    k[i] = pos(v, s, d, w); if (k[i] == 0) return;
  }
}
static int complete(void) {
  for (int a = 0; a < n; a++) for (int b = 0; b < n; b++) if (a != b && succ[a][b] < 0) return 0;
  return 1;
}
static void search(void) {
  nodes++;
  if (complete()) { leaves++; printf("L\n"); return; }
  int k0[KL], k[KL];
  key(0, 1, 1, k0);
  if (k0[0])
    for (int v = 0; v < n; v++) for (int s = 0; s < n; s++) if (s != v)
      for (int d = -1; d <= 1; d += 2) {
        if (v == 0 && s == 1 && d == 1) continue;
        key(v, s, d, k);
        for (int i = 0; i < KL; i++) {
          if (!k[i] || !k0[i]) break;
          if (k[i] < k0[i]) { pruned++; printf("P %d\n", (v * 12 + s) * 2 + (d > 0)); return; }
          if (k[i] > k0[i]) break;
        }
      }
  int ba = -1, bb = -1, bc = 99, bm = 0, m;
  { int x = 11; while (succ[1][x] >= 0 && x != 2) x = succ[1][x];
    if (x != 2) { ba = 1; bb = x; bc = options(1, x, &bm); } }
  if (ba < 0)
    for (int a = 0; a < n; a++) for (int b = 0; b < n; b++) {
      if (a == b || succ[a][b] != -1) continue;
      int kk = options(a, b, &m);
      if (kk < bc) { bc = kk; ba = a; bb = b; bm = m; }
    }
  printf("B %d %d\n", ba * 12 + bb, bc);
  if (bc == 0) dead++;
  for (int c = 0; c < n; c++) if (bm >> c & 1) {
    printf("%d\n", c);
    place(ba, bb, c); search(); unplace(ba, bb, c);
  }
}
int main(void) {
  memset(succ, -1, sizeof succ); memset(pred, -1, sizeof pred);
  for (int i = 1; i < n - 1; i++) place(0, i, i + 1);
  place(0, n - 1, 1);
  search();
  fprintf(stderr, "nodes %ld leaves %ld dead %ld pruned %ld\n", nodes, leaves, dead, pruned);
  return 0;
}
