# Erdős #677: reduced ratios across two equal-LCM intervals

Let $A=(n,n+k]\cap\mathbb Z$ and $B=(m,m+k]\cap\mathbb Z$ with $m\ge n+k$, $k\ge1$. Suppose their least common multiples agree and denote their common value by $L$. The following are necessary conditions.

* The later start satisfies $m>50000k$.
* For every $x\in A$ and $y\in B$, write $y/x=b/a$ in lowest terms. Then $b/a<3$ and $a+b\ge12$. In particular $a\ge4$ and $b\ge7$. No early term has the form $c p^e$ with $c\le3$, and no later term has this form with $c\le6$, for any prime $p$ and positive exponent $e$.
* Along any sequence of collisions with $k\to\infty$, uniformly in the pair $x,y$, one has $a+b\ge(1-o(1))\log(m/k)\ge(19/21-o(1))\log k$. More precisely $a\ge(1/(1+e)-o(1))\log(m/k)$ and $b\ge(1/2-o(1))\log(m/k)$, where $e$ in these constants is the base of the natural logarithm.

These leave cases with large coprime numerators and denominators. None is a full solution of the equal-length conjecture. Published background covers lengths three and four, adjacent intervals, a genus-two bounded search at length five, and other transport obstructions. A separate public verification studies small prime-power cofactors. [Danesh–Bianchetti](https://doi.org/10.14445/22315373/IJMTT-V72I9P101) · [Wu's public certificate description](https://open-research-index.vercel.app/r/palomar/PALOMAR-2026-11-29-000011)

## The determinant and the zero differences

Fix one such $b/a$. Among all pairs of block elements the solutions $a(m+j)=b(n+i)$ have the form $(n+i,m+j)=(at,bt)$ for a consecutive interval of $h$ integers $t$. In particular $1\le h\le\lceil k/b\rceil$ and $t\le(m+k)/b$. Put $R=(a+b)(k-1)-ab(h-1)$. Every determinant $a(m+j)-b(n+i)$ has absolute value at most $R$. Indeed take the first zero pair $(i_0,j_0)$. Its indices satisfy $i_0\le k-a(h-1)$ and $j_0\le k-b(h-1)$. The largest possible positive difference is $a(k-j_0)+b(i_0-1)$; the largest possible negative absolute difference is $b(k-i_0)+a(j_0-1)$. Each admits the claimed bound.

Each maximal prime power $q\parallel L$ divides some member of each interval. If their determinant is nonzero, then $q\le R$. If it is zero the members are $at,bt$, so $q\mid t$ by coprimality. Thus, writing $\lambda_s=\operatorname{lcm}(1,\ldots,s)$,

$$L\mid\lambda_R\operatorname{lcm}(t:\ (at,bt)\in A\times B).$$

For a length-$s$ block its product divided by its LCM lies between $s!/\lambda_s$ and $(s-1)!$. For the lower bound, at each power $p^e\le s$ at least $\lfloor s/p^e\rfloor-1$ multiples remain after removing a member of maximal valuation. For the upper bound choose a maximal-valuation site at index $i$. Every other valuation is at most that of its index distance from $i$, whose total product is $(i-1)!(s-i)!\mid(s-1)!$. Applying these bounds at lengths $k,h$ gives

$$\frac{k m^k}{k!}\le L\le\lambda_R\lambda_h\frac{(m+k)^h}{b^h h!}.\tag{1}$$

For fixed $k,h$ with $h<k$, $m^k/(m+k)^h$ increases with $m$. To rule out $m\ge B_0k$ it suffices to contradict (1) at $m=B_0k$. The case $k=1$ is immediate from the distinct singleton entries.

## The explicit location bound

No prime can lie in $(m,m+k]$, since it would exceed every earlier element. Ramaré and Saouter prove that for $z\ge10,726,905,041$ there is a prime in $(z(1-1/28,314,000),z]$. If $m\ge10,726,905,041$ apply this to $z=m(1+1/50000)$; its lower endpoint exceeds $m$, so $m\le50000k$ is impossible. [Ramaré–Saouter, Short effective intervals containing primes](https://doi.org/10.1016/S0022-314X(02)00029-X)

For $15,000,000\le m\le10,726,905,041$, [prime_ladder.cpp](prime_ladder.cpp) constructs a prime chain from 14,999,981 to 10,727,054,909 using 331,212 hops. For any consecutive primes $p,p'$ on that chain, $p'-p\le p/50000$. Between them the same bound $p'-m\le m/50000$ holds for $p\le m<p'$. Every primality test trial-divides up to the square root.

For $m<15,000,000$ a sieve gives a maximum prime-free later block length of 153. For each $k\le153$, [finite_strip.cpp](finite_strip.cpp) checks all starts through $\min(15,000,000-1,50000k)$. To a block it assigns the sum modulo $2^{64}$ of fixed weights of all prime powers $q>k$ dividing some member. Each such power occurs in the block at most once. Equal LCMs imply equal sums. The program sorts the sums and tests the two extreme starts of each equal-sum group for disjointness. It found no disjoint equal-sum pair, over 589,050,153 starts. This implication uses no assumption on independence of the weights or injectivity of the fingerprint. These arguments prove $m>50000k$ for every collision.

## Explicit forbidden ratios

The product ratio of the later and earlier blocks is at most $\lambda_k/k$, using the defect bounds above. Rosser and Schoenfeld give $\log\lambda_s<1.03883s<(26/25)s$; write $\theta=26/25$. In particular $(m+k)/(n+k)<\exp(\theta)<2.83$, since this is the minimum of the pointwise aligned ratios. If some $y\ge3x$ then $n+k\le(m+k)/3+k-1$, and combining the two inequalities gives $m<50k$. The location bound excludes this possibility. [Rosser–Schoenfeld](https://doi.org/10.1215/ijm/1255631807)

Assume then $1<b/a<3$ and $a+b\le11$. The possible $(a,b)$ are $(1,2),(2,3),(2,5),(3,4),(3,5),(3,7),(3,8),(4,5),(4,7),(5,6)$. For the first three (1) rules out $m\ge4500k$, and for the other seven it rules out $m\ge50000k$. Here is the exact calculation verified by [check_slope_constants.py](check_slope_constants.py).

For $r\ge1$ integrate $\log x$ to obtain $r\log r-r+1\le\log(r!)\le(r+1)\log r-r+1$. At $m=B_0k$ the log of the left side of (1) is at least $k(1+\log B_0)-1$. The log of the right side is at most

$$\theta R+h\left(\theta+1+\log(B_0+1)+\log\frac{k}{bh}\right)-1.$$

For the first three ratios replace the LCM of the diagonal interval by the upper estimate at $H=\lceil k/b\rceil$. This is valid because $\lambda_h$ is nondecreasing, and $u^h/h!$ is nondecreasing up to $H$ for $u=(B_0+1)k/b$. Use $R\le(a+b)(k-1)$. Then the $\log(k/(bH))$ term is nonpositive. With $B_0=4500$, the strict lower-versus-upper comparison follows for every $k\ge32$ by comparing slopes and intercepts, and for $2\le k<32$ by direct integer comparison in (1) at $H$.

For the other seven use $B_0=50000$, the full value of $R$, and $h\log(k/(bh))\le k/(eb)<k/(2b)$. Write $C=\max(0,\theta+1+10.83-\theta ab)$. The desired comparison follows from

$$11.81k>\left(\theta(a+b)+\frac1{2b}+\frac Cb\right)k+\theta(ab-a-b)+\frac{C(b-1)}b.$$

The checker verifies this bound for all $k\ge80$ by the positive slope difference and the inequality at 80. For $2\le k<80$ it evaluates the original factorial inequality exactly at every $1\le h\le\lceil k/b\rceil$. All logarithm estimates are certified with rational Taylor bounds. Hence $a+b\ge12$; $a\le3$ would imply $a+b<4a\le12$, and $b\le6$ would imply $a+b<2b\le12$. Finally, if $x=cq$ for a prime power $q$, it has a multiple $y$ in the other block since $q\mid L$. The reduced denominator of that pair is at most $c$. Applying the numerator version at a later member proves the two cofactor conclusions.

## Growing denominators and rational strips

For a sequence of collisions with $k\to\infty$ put $X=m/k$. Baker–Harman–Pintz implies $k\ll m^{21/40}$, as the later interval is prime-free. Hence $X\to\infty$ and $\log X\ge(19/21-o(1))\log k$. The defect ratio and the prime number theorem give $(m+k)/(n+k)\le\lambda_k^{1/k}=e+o(1)$. Since $X\to\infty$, this implies $m/n\le e+o(1)$ and $b/a\le e+o(1)$ uniformly for all cross-block pairs. [Baker–Harman–Pintz](https://doi.org/10.1112/plms/83.3.532)

If $b$ stays bounded along a subsequence, (1) with $h/k\le1/b+1/k\le1/2+o(1)$ and $h\log(k/(bh))\le k/(eb)$ gives $\log X=O(1)$, impossible. Thus $b\to\infty$ uniformly and $h/k=o(1)$. The PNT gives $\log\lambda_R\le(1+o(1))(a+b)k$, using $R\le(a+b)k$. Substitution into the factorial comparison just proved gives

$$\log X\le(1+o(1))(a+b)+o(\log X).$$

This gives the stated growing lower bounds, using $b/a\le e+o(1)$ and $b>a$.

More generally, for any fixed $1\le a<b$ coprime and $C\ge0$, there are only finitely many collisions in $|am-bn|\le Ck$. Every nonzero determinant is at most $(C+a+b)k$ in absolute value. If there are zero determinants, their $t$'s form the same consecutive diagonal interval as above. If there are none, use $L\le\lambda_{\lfloor(C+a+b)k\rfloor}$ directly. In either case the factorial comparison bounds $m/k$ in terms of $a,b,C$ alone (for fixed exceptional small $k$, $h<k$ for $k\ge2$). The prime number theorem prohibits a prime-free later interval for arbitrarily large $m$ under that bound.

## Separate length-five check with unbounded common scale

For $k=5$ put $x=n+3,y=m+3$ and $F(x)=x(x^2-1)(x^2-4)$. An LCM collision requires $A F(y)=B F(x)$, where $A,B$ are coprime, $A<B$, $AB\mid12$. Write $\alpha=(B/A)^{1/5}<5/3$, $v/u=y/x$ in lowest terms, and $h=x/u$. Since $F(x)/x^5$ increases for $x\ge3$, $1<y/x<\alpha$. For $x\ge32$ the ratio $z=y/(\alpha x)$ satisfies $z^5\ge1-5/x^2$. Hence $1-z\le (5/x^2)/(5z^4)$ and $0<\alpha-v/u<2/x^2\le2/u^2$. Small $x$ can be checked directly using $y<2x$.

Given a denominator cap $Q$, take $D=100Q^2$, $T=\lfloor D\alpha\rfloor$ by exact integer fifth root, and $\beta=T/D$. Then $|v/u-\beta|<3/u^2$ for $u\le Q$. The following finite enumeration finds every such reduced fraction. Choose consecutive convergents $p_i/q_i,p_{i+1}/q_{i+1}$ with $q_i\le u<q_{i+1}$ and use the determinant-one adjacent bases. If $u\le q_{i+1}/2$ and $v/u\ne p_i/q_i$, then

$$1\le |v q_i-u p_i|< 3q_i/u+u/q_{i+1}\le 3q_i/u+1/2,$$

so $u\le6q_i$. In the basis formed by the $i$th and $(i-1)$st convergents, the absolute second coefficient is at most 4 and the first is at most 10. The convergent itself has coordinates $(1,0)$. If $u>q_{i+1}/2$, use the $(i+1)$st and $i$th basis. The absolute second coefficient is at most $3q_{i+1}/u+u/q_{i+2}\le7$ and the absolute first coefficient at most 8. This last argument remains valid at the terminal exact rational convergent, whose approximation error vanishes. Enumerating primitive coordinates between $-11$ and $11$ in every adjacent basis is therefore sufficient.

For every surviving direction the positive scale $h$ is unrestricted. The necessary and sufficient product equation in $h^2$ is

$$ (A v^5-Bu^5)h^4-5(A v^3-Bu^3)h^2+4(A v-Bu)=0.$$

The leading coefficient is nonzero for these seven non-fifth-power ratios. A modular sieve uses small primes, and the exact quadratic formula and integer square-root tests handle every surviving direction. For $u\le10^{1000}$, [five_directions.py](five_directions.py) tested 61,106 directions across the seven coefficient pairs. Twenty passed the modular sieve. Six product solutions remained, all overlapping; four have equal LCMs. The program also rechecks the LCM itself. The published height-100,000 genus-two search concerns a different height parameter. The present bound is on the denominator $x/\gcd(x,y)$ and includes every common scale, including scales exceeding the search height.

```powershell
g++ -O3 -std=c++20 finite_strip.cpp -o finite_strip.exe
g++ -O3 -std=c++20 prime_ladder.cpp -o prime_ladder.exe
.\finite_strip.exe 15000000 50000
.\prime_ladder.exe 15000000 10726905041 50000
python check_slope_constants.py
python five_directions.py 1000
```
