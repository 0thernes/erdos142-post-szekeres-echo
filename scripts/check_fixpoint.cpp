#include <bits/stdc++.h>
using namespace std;

static int gN, gK, gForbid[200];
static vector<int> gCur;
static vector<vector<int>> gSols;

static void dfs(int start, int need) {
    if (need == 0) { gSols.push_back(gCur); return; }
    if (gN - start < need) return;
    for (int x = start; x <= gN - need; ++x) {
        if (gForbid[x] == 0) {
            int added[32], ac = 0;
            for (int y : gCur) {
                int z = 2 * x - y;
                if (z < gN) { gForbid[z]++; added[ac++] = z; }
            }
            gCur.push_back(x);
            dfs(x + 1, need - 1);
            gCur.pop_back();
            for (int i = 0; i < ac; ++i) gForbid[added[i]]--;
        }
    }
}

static pair<int, int> sig(const vector<int>& s, int edge) {
    int L = 0, R = 0;
    for (int x : s) {
        if (x < 10) L |= (1 << x);
        if (x >= edge - 5 && x <= edge + 5) R |= (1 << (x - (edge - 5)));
    }
    return {L, R};
}

static bool compat(pair<int, int> sA, pair<int, int> sB) {
    int LA = sA.first, RA = sA.second;
    int LB = sB.first, RB = sB.second;
    for (int beta = 1; beta <= 5; ++beta) {
        if (!((RA >> (5 + beta)) & 1)) continue;
        for (int a = 0; a < 10; ++a) {
            if (!((LA >> a) & 1)) continue;
            int r = 2 * beta - 1 - a;
            if (r >= 0 && r < 10 && ((LB >> r) & 1)) return false;
        }
    }
    for (int ia = 0; ia <= 10; ++ia) {
        if (!((RA >> ia) & 1)) continue;
        int alpha = ia - 5;
        for (int ig = 0; ig <= 10; ++ig) {
            if (!((RB >> ig) & 1)) continue;
            int gamma = ig - 5;
            int sum = alpha + gamma;
            if (sum >= 1 && (sum % 2 == 1)) {
                int r1 = (sum - 1) / 2;
                if (r1 < 10 && ((LB >> r1) & 1)) return false;
            }
        }
    }
    return true;
}

int main() {
    for (int d = 0; d <= 5; ++d) {
        gN = 41 + d; gK = 16;
        gSols.clear(); gCur.clear(); memset(gForbid, 0, sizeof(gForbid));
        dfs(0, 16);
        map<pair<int, int>, long long> v4;
        for (auto& s : gSols) v4[sig(s, 40)]++;
        auto step = [&](const map<pair<int, int>, long long>& v) {
            map<pair<int, int>, long long> nxt;
            for (auto& [sA, cA] : v)
                for (auto& [sB, cB] : v)
                    if (compat(sA, sB))
                        nxt[{sA.first, sB.second}] += cA * cB;
            return nxt;
        };
        auto v5 = step(v4);
        auto v6 = step(v5);
        auto v7 = step(v6);
        auto sum = [](const map<pair<int, int>, long long>& v) {
            long long s = 0; for (auto& [k, c] : v) s += c; return s;
        };
        cout << "d=" << d
             << " |v4|=" << sum(v4)
             << " |v5|=" << sum(v5)
             << " |v6|=" << sum(v6)
             << " |v7|=" << sum(v7)
             << " (v5==v6? " << (v5 == v6) << ", v6==v7? " << (v6 == v7)
             << ", #sigs(v5)=" << v5.size() << ")\n";
    }
    return 0;
}
