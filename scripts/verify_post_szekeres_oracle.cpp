// Independent C++17 verification oracle for the Post-Szekeres Echo (1, 4, 14, 41, 99, 260...)
// and Universal Klein-Bottle Mirror Immunity of Szekeres Cantor Crystals T_m.
#include <algorithm>
#include <cstring>
#include <iostream>
#include <set>
#include <vector>

using namespace std;

static int gN;
static int gForbid[200];
static vector<int> gCur;
static vector<vector<int>> gSols;

static void dfs(int start, int need) {
    if (need == 0) {
        gSols.push_back(gCur);
        return;
    }
    int rem = gN - start;
    if (rem < need) return;
    for (int x = start; x <= gN - need; ++x) {
        if (gForbid[x] == 0) {
            int added[32], ac = 0;
            for (int y : gCur) {
                int z = 2 * x - y;
                if (z < gN) {
                    gForbid[z]++;
                    added[ac++] = z;
                }
            }
            gCur.push_back(x);
            dfs(x + 1, need - 1);
            gCur.pop_back();
            for (int i = 0; i < ac; ++i) gForbid[added[i]]--;
        }
    }
}

static bool is3APFree(const vector<int>& s) {
    int n = (int)s.size();
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) {
            int z = 2 * s[j] - s[i];
            if (binary_search(s.begin() + j + 1, s.end(), z)) return false;
        }
    return true;
}

static bool isKBFree1Indexed(const vector<int>& s0, int N) {
    // s0 is 0-indexed in [0, N-1]; 1-indexed a = x + 1 in [1, N]
    // Forbidden: a + c = 2b (a != c) OR a + c + 2b = 2N + 2 (a != c)
    int n = (int)s0.size();
    for (int i = 0; i < n; ++i) {
        int a = s0[i] + 1;
        for (int j = i + 1; j < n; ++j) {
            int c = s0[j] + 1;
            if ((a + c) % 2 == 0) {
                int b1 = (a + c) / 2;
                if (binary_search(s0.begin(), s0.end(), b1 - 1)) return false;
                int b2 = (N + 1) - b1;
                if (b2 >= 1 && b2 <= N && binary_search(s0.begin(), s0.end(), b2 - 1)) return false;
            }
        }
    }
    return true;
}

// At N=20 enumerate every ordinary progression-free subset by its increasing
// list, pruning only when a new largest element closes an ordinary progression.
// Each node contributes its current set. The mirror test is applied separately.
static unsigned ordinary[21], mirror[21];
static void visit20(vector<int>& chosen, int first) {
    ++ordinary[chosen.size()];
    if (isKBFree1Indexed(chosen, 20)) ++mirror[chosen.size()];
    for (int x = first; x < 20; ++x) {
        bool ok = true;
        for (int y : chosen) {
            if (binary_search(chosen.begin(), chosen.end(), 2*y - x)) {
                ok = false;
                break;
            }
        }
        if (ok) {
            chosen.push_back(x);
            visit20(chosen, x + 1);
            chosen.pop_back();
        }
    }
}

int main() {
    vector<int> chosen;
    visit20(chosen, 0);
    const unsigned expectedOrdinary[21] = {1,20,190,1050,3452,6470,6396,2894,469,2};
    const unsigned expectedMirror[21] = {1,20,184,876,2038,2080,1044,284,37};
    for (int j = 0; j <= 20; ++j) {
        if (ordinary[j] != expectedOrdinary[j] || mirror[j] != expectedMirror[j]) {
            cerr << "N=20 count mismatch at size " << j << "\n";
            return 1;
        }
    }
    cout << "N=20: 2 ordinary maximizers of size 9, 37 mirror-safe maximizers of size 8.\n";

    constexpr size_t expectedBase[] = {1,4,14,41,99,266};
    constexpr size_t expectedLifts[] = {1,4,14,41,99,260};
    for (int d = 0; d <= 5; ++d) {
        gN = 41 + d;
        gSols.clear();
        gCur.clear();
        memset(gForbid, 0, sizeof(gForbid));
        dfs(0, 16);
        if (gSols.size() != expectedBase[d] ||
            set<vector<int>>(gSols.begin(), gSols.end()).size() != gSols.size()) {
            cerr << "Base count mismatch at d=" << d << "\n";
            return 1;
        }
        set<vector<int>> lifted;
        for (const auto& left : gSols) {
            if (left.size() != 16 || !is3APFree(left)) return 1;
            for (const auto& right : gSols) {
                vector<int> both = left;
                for (int x : right) both.push_back(81 + x);
                if (is3APFree(both)) lifted.insert(both);
            }
        }
        if (lifted.size() != expectedLifts[d]) {
            cerr << "Lift count mismatch at d=" << d << "\n";
            return 1;
        }
        cout << "d=" << d << " base=" << gSols.size() << " lifts=" << lifted.size() << "\n";
    }

    cout << "\n=== Part 2: Universal Klein-Bottle Immunity of Szekeres Crystals T_m (m=1..10) ===\n";
    for (int m = 1; m <= 10; ++m) {
        int p3 = 1;
        for (int i = 0; i < m; ++i) p3 *= 3;
        int N = (p3 + 1) / 2;
        vector<int> Tm;
        for (int mask = 0; mask < (1 << m); ++mask) {
            int val = 0, w = 1;
            for (int i = 0; i < m; ++i) {
                if ((mask >> i) & 1) val += w;
                w *= 3;
            }
            Tm.push_back(val);
        }
        bool ok = isKBFree1Indexed(Tm, N);
        if (!ok) {
            cout << "FAIL at m=" << m << "\n";
            return 1;
        }
        if (m <= 7) {
            cout << "  [PASS] m=" << m << " N=" << N << " |T_m|=" << Tm.size()
                 << " is 100% 3-AP-free AND Klein-bottle mirror-free!\n";
        }
    }
    cout << "  [PASS] Verified through m=10 (N=29525, |T_10|=1024)!\n";
    return 0;
}
