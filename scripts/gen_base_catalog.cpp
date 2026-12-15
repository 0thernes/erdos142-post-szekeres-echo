#include <algorithm>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;

static int gN = 46;
static int gForbid[64];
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

int main() {
    dfs(0, 16);
    ofstream out("/mnt/l/Erdos 142/04_Research_Campaigns/10_HighStrangeness_Frontier/03_post_szekeres_echo/PostSzekeres/BaseCatalogT4.lean");
    out << "-- SPDX-License-Identifier: Apache-2.0\nmodule\n\n";
    out << "/-! # Exact Base Catalog of All 266 Optimal 16-Element 3-AP-Free Sets in `[0, 45]` (`T_4 + 5`) -/\n\n";
    out << "set_option autoImplicit false\n\nnamespace PostSzekeres\n\n";
    out << "@[expose] public def baseCatalog5 : List (List Nat) := [\n";
    for (size_t i = 0; i < gSols.size(); ++i) {
        out << "  [";
        for (size_t j = 0; j < gSols[i].size(); ++j) {
            if (j) out << ", ";
            out << gSols[i][j];
        }
        out << "]" << (i + 1 < gSols.size() ? "," : "") << "\n";
    }
    out << "]\n\n";
    out << "@[expose] public def baseCatalog (d : Nat) : List (List Nat) :=\n";
    out << "  baseCatalog5.filter (fun s => s.all (· ≤ 40 + d))\n\n";
    out << "end PostSzekeres\n";
    cout << "Wrote " << gSols.size() << " sets to BaseCatalogT4.lean\n";
    return 0;
}
