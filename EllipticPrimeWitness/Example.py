"""Validate the denominator witness for n = b = 1, using only arithmetic mod r²."""
from Family import N,D,check,division,odd_psi_169
from math import isqrt

m = 13**5 * 31
j = m // N
r = 3770051
check(all(r%i for i in range(2,isqrt(r)+1)))
M = r*r
# On the quadratic twist W²=U³+d³, [j]R has U coordinate d*t_j.
x,y=78*D,D**2
g = division(x, y, D**3, M)
tj = (x-g(j-1)*g(j+1)*pow(g(j)**2,-1,M))*pow(D,-1,M)%M
z = odd_psi_169(tj,M)
check(z % r == 0 and z != 0, z)
# Extra check: v_r(psi_m(R))=1 on the twist, so t_m has pole of order two.
check(g(m)%r==0 and g(m)!=0 and g(m-1)*g(m+1)%r!=0)
check(r>13**3)
print(f"m={m}, j={j}, r={r}, r^2={M}, t_j mod r^2={tj}, psi169 mod r^2={z}={z//r}*r")
print("v_r(t_m)=-2, v_r(J)=-6. OK.")
