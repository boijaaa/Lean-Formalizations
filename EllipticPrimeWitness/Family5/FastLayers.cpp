// C++17. Read rows ell,p,h from standard input. No number theoretic libraries.
// FastLayers.md gives the proof and the input bounds.
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using u = uint32_t;
using w = uint64_t;
constexpr u d = 474553;
static bool prime(u p) {
    if (p < 2) return false;
    for (u i=2; i<=p/i; ++i) if (p%i==0) return false;
    return true;
}
static void require(bool cond) {
    if (!cond) throw runtime_error("invalid certificate");
}
static u p;
static u mul(u a, u b) { return w(a)*b%p; }
static u add(u a, u b) { return a+b>=p ? a+b-p : a+b; }
static u sub(u a, u b) { return a>=b ? a-b : a+p-b; }
static u sq(u a) { return mul(a,a); }
static u cube(u a) { return mul(sq(a),a); }
static u power(u a,u n) {
    u y=1;
    for (;n;n>>=1,a=sq(a)) if (n&1) y=mul(y,a);
    return y;
}
// psi_13 at the first coordinate t on s^2=t^3+1.
static u f13(u t) {
    u v=cube(t);
    u r=mul(3,mul(t,add(v,4)));
    u s=mul(2,sub(add(sq(v),mul(20,v)),8));
    u z=sq(mul(4,add(v,1)));
    u a=sub(mul(z,s),cube(r));
    u b=mul(r,sub(a,sq(s)));
    u c=sub(mul(a,cube(r)),mul(z,cube(s)));
    u e=mul(s,sub(mul(b,sq(r)),sq(a)));
    return sub(mul(z,mul(e,cube(b))),mul(a,cube(c)));
}
// h must be the first positive zero of the sequence for the twist at R.
static u check(u ell,u q,u h) {
    require(ell>=5 && ell!=13 && prime(ell));
    require(q>78 && q<=100000000 && prime(q) && (q-1)%(2*ell)==0 && d%q!=0);
    require(h>4 && h<=3000000 && h%13!=0 && gcd(h,6u)>1);
    p=q;
    u D=d%p, x=mul(78,D), y=sq(D), B=cube(D);
    vector<u> W(h+2);
    W[1]=1; W[2]=mul(2,y);
    W[3]=mul(3,mul(x,add(cube(x),mul(4,B))));
    W[4]=mul(mul(4,y),sub(add(sq(cube(x)),mul(20,mul(B,cube(x)))),mul(8,sq(B))));
    u iv=power(W[2],p-2);
    for (u i=5;i<=h+1;++i) {
        u k=i/2;
        if (i&1) W[i]=sub(mul(W[k+2],cube(W[k])),mul(W[k-1],cube(W[k+1])));
        else W[i]=mul(mul(W[k],iv),sub(mul(W[k+2],sq(W[k-1])),mul(W[k-2],sq(W[k+1]))));
    }
    for (u i=1;i<h;++i) require(W[i]!=0);
    require(W[h]==0);
    u g=gcd(h,6u), id=power(D,p-2);
    vector<u> C(h);
    // Invert all admissible W[b] using one field inversion and prefix products.
    u product=1;
    for (u b=1;b<=h/2;++b) if (gcd(b,g)==1) {
        C[b]=product;
        product=mul(product,W[b]);
    }
    u inverse=power(product,p-2);
    for (u b=h/2;b>0;--b) if (C[b]!=0) {
        u inv_b=mul(C[b],inverse);
        inverse=mul(inverse,W[b]);
        require(mul(W[b],inv_b)==1);
        u ratio=mul(mul(W[b-1],W[b+1]),sq(inv_b));
        u t=sub(78,mul(id,ratio));
        C[b]=C[h-b]=power(f13(t),(p-1)/ell);
        require(C[b]!=0);
    }
    // Maximum length of an initial run of equal characters, plus one.
    u needed=2;
    for (u b=1;b<=h/2;++b) if (C[b]!=0) {
        u a=b, length=1;
        while (length<5) {
            a=13*a%h;
            require(C[a]!=0);
            if (C[a]!=C[b]) break;
            ++length;
        }
        if (length==5) return 0;
        if (length+1>needed) needed=length+1;
    }
    return needed;
}
#ifndef SEARCH
int main() {
    u totals[6]={};
    for (u i=2747;i<=35701;++i) if (prime(i)) {
        u ell,q,h;
        require(bool(cin>>ell>>q>>h) && ell==i);
        u length=check(ell,q,h);
        require(length!=0);
        ++totals[length];
        cout<<ell<<' '<<q<<' '<<h<<' '<<length<<" 0\n";
    }
    cin>>ws;
    require(cin.eof());
    for (u i=2;i<=5;++i) cout<<"Layers "<<i<<": "<<totals[i]<<" levels\n";
    cout<<"All consecutive tests have empty intersections.\n";
}
#endif
