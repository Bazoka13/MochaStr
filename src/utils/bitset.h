#pragma once

#include <climits>
#include <cstring>
#include <cassert>

namespace mocha::utils {
template<const int S>
struct Bitset{
    const static int sz = (S + 63) / 64, extra = 64 - sz * 64 + S;
    unsigned long long a[sz];
    Bitset() { memset(a, 0, sizeof a); }
    bool operator [] (const int i) {
        return (bool)(a[i / 64] & (1ull << (i & 63)));
    }
    void set(int i) {
        a[i / 64] |= (1ull << (i & 63));
    }
    void set() {
        for(int i = 0; i < sz; i++) a[i] = ULLONG_MAX;
    }
    void reset(int i) {
        a[i / 64] &= (ULLONG_MAX ^ (1ull << (i & 63)));
    }
    void reset() {
        memset(a, 0, sizeof a);
    }
    void flip(int i) {
        a[i / 64] ^= (1ull << (i & 63));
    }
    int count() {
        int ans = 0; for(int i = 0; i < sz; i++) ans += __builtin_popcountll(a[i]);
        return ans;
    }
    
    inline Bitset operator & (const Bitset &x) const {
        Bitset ans; for(int i = 0; i < sz; i++) ans.a[i] = a[i] & x.a[i];
        return ans;
    }
    inline Bitset operator | (const Bitset &x) const {
        Bitset ans; for(int i = 0; i < sz; i++) ans.a[i] = a[i] | x.a[i];
        return ans;
    }
    inline Bitset operator ^ (const Bitset &x) const {
        Bitset ans; for(int i = 0; i < sz; i++) ans.a[i] = a[i] ^ x.a[i];
        return ans;
    }
    inline Bitset operator << (const int k) const {
        if(k == 0) return *this;
        assert(k >= 0);
        Bitset b;
        int s1 = k & 63, s2 = 64 - s1;
        for (int i = sz - 1, j = i - (k + 63) / 64; j > -2; i--, j--){
            b.a[i] = a[j+1] << s1;
            if (j > -1) b.a[i] |= a[j] >> s2;
        }
        if (extra != 64) b.a[sz - 1] ^= (b.a[sz - 1] >> extra) << extra;
        return b;
    }
    inline Bitset operator >> (const int k) const {
        if(k == 0) return *this;
        assert(k >= 0);
        Bitset b;
        int s1 = k & 63, s2 = 64 - s1;
        for (int i = 0, j = (k + 63) / 64; j <= sz; i++, j++){
            b.a[i] = a[j - 1] >> s1;
            if (j < sz ) b.a[i] |= a[j] << s2;
        }
        return b;
    }
    inline bool operator == (const Bitset &x) const {
        for(int i = 0; i < sz; i++) if(a[i] != x.a[i]) return false;
        return true;
    }
    inline bool operator > (const Bitset &x) const {
        for(int i = sz - 1; i >= 0; i--) if(a[i] != x.a[i]) return a[i] > x.a[i];
        return false;
    }
    inline bool operator < (const Bitset &x) const {
        for(int i = sz - 1; i >= 0; i--) if(a[i] != x.a[i]) return a[i] < x.a[i];
        return false;
    }
    friend Bitset operator ~ (const Bitset &x) {
        Bitset ans; for(int i = 0; i < sz; i++) ans.a[i] = ~x.a[i];
        return ans;
    }
    int _Find_first() {
        for(int i = 0, ans = 0; i < sz; i++, ans += 64){
            if(a[i]) return ans + __builtin_ctzll(a[i]);
        }
        return S;
    }
    int _Find_next(int k) {
        int id = k / 64; for(int i = (k & 63)+ 1; i < 64; i++) if((a[id] >> i) & 1) return id * 64 + i;
        for(int i = id + 1, ans = (id + 1) * 64; i < sz; i++, ans += 64){
            if(a[i]) return ans + __builtin_ctzll(a[i]);
        }
        return S;
    }
};
}