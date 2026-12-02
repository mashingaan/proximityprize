# A Hankel criterion for three partial fibers on a dyadic grid

Author: Mikhail Izhutkin (@mashingaan)

Let \(K\) contain \(n\) distinct \(n\)-th roots of unity and let \(A,B,C\) be disjoint prescribed subsets of that grid. Write \(a,b,c\) for their sizes and \(A(X),B(X),C(X)\) for their monic locators. A rational map of degree at most \(m\) sending the sets to \(0,\infty,1\) requires a polynomial relation

\[
AU-BV=0\pmod{C},\qquad \deg U\le e=m-a,\quad \deg V\le d=m-b.
\]

Assume \(0\le e,d<c\). Denote by \(L\) the monic locator of the unused grid points, so \(ABCL=X^n-1\).

## Elimination of one defect polynomial

Define \(s_j=\sum_{x\in C}x^j A(x)/(B(x)C'(x))\) for \(0\le j\le c-d-2+e\). The relation has a nonzero pair exactly when \(H=(s_{j+i})_{0\le j\le c-d-2,\ 0\le i\le e}\) has a nonzero kernel. If there are no rows, there is no constraint on \(U\).

The evaluations of degree-at-most-\(d\) polynomials on \(C\) are the kernel of the \(c-d-1\) checks \(\sum_{x\in C}x^j v_x/C'(x)=0\). The coefficient of degree \(c-1\) in Lagrange interpolation of \(X^j V(X)\) is zero, so each check vanishes on the evaluation space. The checks are independent by Vandermonde rank, and the dimensions agree. Substituting \(v_x=A(x)U(x)/B(x)\) gives \(H\). Interpolation recovers the unique \(V\) for each kernel vector, and \(U=0\) forces \(V=0\).

Full column rank excludes the profile. For a surviving kernel vector, check coprimality of \(AU,BV\) and their maximum degree to certify a rational map realizing the prescribed points. Coprimality ensures that none is a base point. If exact fiber sizes are required, also test the unused grid points for additional zeros of \(AU\), \(BV\), or \(AU-BV\).

## Complementary evaluations without individual divisions

For the same range of \(j\),

\[
n s_j=-\sum_{x\in B}x^{j+1}A(x)^2L(x).
\]

Differentiating \(ABCL=X^n-1\) at \(x\in C\) gives \(A(x)B(x)C'(x)L(x)=n/x\). Thus \(n s_j\) is the sum on \(C\) of \(X^{j+1}A(X)^2L(X)\). This polynomial vanishes on \(A\) and on the unused points. Its degree is \(n+a-b-c+j+1\le n-1\), and its constant coefficient is zero. Its sum over the full grid is zero by the root-of-unity power sums. Subtracting the sum on \(B\) proves the formula. The unit \(n\) does not affect the rank, so the \(B\) representation needs only products, powers and additions in the ground field.

## The first open benefit profile at length 64

For the degree-\(15\) profile \((14,14,15)\), the full evaluation system has \(32\) unknown coefficients and \(43\) equations. Factoring \(A,B\) leaves four coefficients. Eliminating \(V\) leaves the \(13\times2\) matrix with rows \((s_j,s_{j+1})\) for \(0\le j\le12\).

When \(s_0\ne0\), passage of this screen means \(s_j=s_0(s_1/s_0)^j\) for \(0\le j\le13\), by comparing each row with the first. When \(s_0=0\), passage means \(s_1=\cdots=s_{12}=0\), with \(s_{13}\) unrestricted. Any first nonzero \(s_i\) for \(1\le i\le12\) gives a nonzero minor on rows \(i-1,i\). Conversely, these two conditions give rank at most one.

The project report identifies this profile as the remaining length-64 benefit case. The criterion applies over either named field and over the characteristic-zero cyclotomic field. This derivation leaves open whether every support choice fails the rank test. Lean formalization is pending.

## Rotation exclusions for the exact \((14,14,15)\) profile

Suppose \(f=P/Q\) is reduced of degree \(15\), and the three fibers have exactly \(14,14,15\) grid points. For a grid multiplier \(\omega\ne1\) and a permutation \(\pi\) of the three labels, let

\[
N_\pi(\omega)=\sum_{\lambda\in\{0,\infty,1\}}
|\{x\in S_\lambda:\omega x\in S_{\pi(\lambda)}\}|.
\]

Then \(N_\pi(\omega)\le30\) for **every** permutation. Let \(M_\pi\) be the fractional linear transformation implementing \(\pi\). Cross multiplying \(f(\omega X)=M_\pi(f(X))\) gives a polynomial of degree at most \(30\), with a root at every counted grid point, including poles since the relation is projective. If the polynomial vanished identically, multiplication by \(\omega\) would biject the three exact grid fibers according to \(\pi\). In particular it would preserve the unique fiber of size \(15\). Every orbit of a nonidentity rotation of \(\mu_{64}\) has even size, so this is impossible.

For \(\omega=-1\) and \(\pi=\mathrm{id}\), the bound improves to \(N_{\mathrm{id}}(-1)\le28\). The nonzero polynomial \(P(-X)Q(X)-P(X)Q(-X)\) is odd, has degree at most \(29\), and already vanishes at zero. Thus among the 32 antipodal pairs at most 14 can be monochromatic in the three prescribed fibers combined.

In particular, if the two \(14\)-point fibers are antipodally closed, they use all 14 monochromatic pairs, and the \(15\)-point fiber must use 15 distinct antipodal pairs. The same implication has a direct shortening proof. The locators \(A,B\) of the two closed fibers are even. After factoring them out, the defect polynomials \(U,V\) have degree at most \(1\), and the odd cross product reduces to

\[
P(-X)Q(X)-P(X)Q(-X)
=A(X)B(X)\big(U(-X)V(X)-U(X)V(-X)\big).
\]

The bracket is a nonzero scalar times \(X\). Its scalar is nonzero because proportional \(U,V\) would either leave a common factor or reduce the degree to \(14\). Thus a second point opposite any point of the third fiber is impossible. These filters use only degree and the action on the grid, so they apply over both named finite fields as well as over the complex numbers. They do not exclude supports satisfying the overlap limits.

## Exact quotient test when both 14-point fibers are antipodally closed

Work over any field \(K\) containing \(\mu_{64}\). Write \(Y=X^2\), and let \(A_0,B_0\) be the monic degree-seven locators of the disjoint squared images of the two closed fibers. The previous section shows that the third fiber has 15 distinct squared images outside those 14 points. Let \(L_0\) be the monic locator of the other three points in \(\mu_{32}\), and set

\[
G(Y)=\frac{Y^{32}-1}{A_0(Y) B_0(Y) L_0(Y)}.
\]

There is a reduced degree-15 map containing the two prescribed 14-point fibers and with precisely the specified squared third fiber if and only if

\[
G(Y)=Y q_1(Y)^2-q_0(Y)^2
\]

for independent \(q_0,q_1\) in the \(K\)-span of \(A_0,B_0\).

**Necessity.** Factor \(P=A_0(X^2)(u_0+u_1X)\), \(Q=B_0(X^2)(v_0+v_1X)\). Then the monic third locator \(C(X)\) is a scalar multiple of \(P-Q\), and \(C(X)=q_0(X^2)+Xq_1(X^2)\). The coefficient vectors of \(q_0,q_1\) are independent since proportional defect factors of positive degree would give a common factor, and proportional constant factors would give degree at most \(14\). As \(C\) is monic of odd degree, \(-C(X)C(-X)=G(X^2)\), which gives the identity.

**Sufficiency.** Define \(C(X)=q_0(X^2)+Xq_1(X^2)\) and write it as \(A_0(X^2)U(X)-B_0(X^2)V(X)\) with independent linear or constant \(U,V\). Every root of \(G\) has two lifts on the original grid, and the factorization \(-C(X)C(-X)=G(X^2)\) forces precisely one of the two lifts to be a root of \(C\), since \(G\) is squarefree. No lift above \(A_0\) or \(B_0\) is a root of \(C\). In particular \(V\) is nonzero at the roots of \(A_0(X^2)\), and \(U\) is nonzero at the roots of \(B_0(X^2)\). Independence of \(U,V\) rules out a common root of the two defects. Thus the rational map is reduced and has degree \(15\), as \(G\) has degree \(15\). If its two grid fibers at \(0,\infty\) acquire additional points from \(U,V\), discard it for the exact \((14,14,15)\) profile. Equivalently, test separately that \(U,V\) have no roots in \(\mu_{64}\) outside their own prescribed fibers. This last test is part of the exact-profile criterion.

**Unique linear certificate.** First express \(G\) as

\[
G=A_0^2(\alpha_1Y+\alpha_0)+A_0B_0(\beta_1Y+\beta_0)+B_0^2(\gamma_1Y+\gamma_0).
\]

The six columns are independent. If a nonzero relation existed, division by \(B_0^2\) would give \(Y h_1(R)+h_0(R)=0\) for \(R=A_0/B_0\) of degree \(7\) and quadratics \(h_0,h_1\). If \(h_1\ne0\), this expresses \(Y\) as a rational function of the degree-seven map \(R\), contradicting multiplicativity of degrees. If \(h_1=0\), then \(h_0(R)=0\) forces \(h_0=0\). Therefore a candidate quotient support requires only a linear solve with six columns, followed by checking that the coefficient triples for \(Y\) and \(-1\) are squares of two independent linear forms in \(A_0,B_0\). This last check is rank one of each binary quadratic form together with the ground-field square class of a nonzero diagonal coefficient. Independent choices of the two signs give only the two globally opposite lifts of the third fiber, up to scaling \(C\), so there is no \(2^{15}\) sign search.

The six coefficients can also be recovered by interpolation on the two closed fibers. At a root \(y\) of \(A_0\), the value \(G(y)/B_0(y)^2\) must equal \(\gamma_1 y+\gamma_0\), and at a root of \(B_0\), \(G(y)/A_0(y)^2\) must equal \(\alpha_1 y+\alpha_0\). Two evaluations determine each line, and the five remaining evaluations on each fiber test it. If both lines pass, subtraction of their contributions makes the residual divisible by \(A_0B_0\). The quotient must have degree at most one, giving \(\beta_1Y+\beta_0\). This gives a direct field-arithmetic test of a support choice without constructing an evaluation matrix.

The quotient criterion covers the case of two antipodally closed 14-point fibers only. No complete quotient census is claimed.

## A five-column quotient rank test for arbitrary supports

The same quotient also yields a necessary condition when neither 14-point fiber is closed. For any prescribed support \(S\subseteq\mu_{64}\), put

\[
R_S(Y)=\prod_{x\in S}(Y-x^2),\qquad
J_S(Y)=\prod_{\{x,-x\}\subseteq S}(Y-x^2),
\]

where the second product counts each antipodal pair once. Thus \(R_S\) retains multiplicities, and \(J_S\) identifies the double roots. For disjoint fibers \(A,B,C\), the three \(J_S\) have disjoint roots.

Let \(N(F)=F(X)F(-X)\), regarded as a polynomial in \(Y=X^2\). If a reduced degree-15 map realizes the profile with \(P\) zero on \(A\), \(Q\) zero on \(B\), and \(P-Q\) zero on \(C\), then

\[
p=N(P)=R_A(u_0+u_1Y),\qquad
q=N(Q)=R_B(v_0+v_1Y),\qquad
r=N(P-Q)=wR_C.
\]

Here \(w\ne0\) since \(P-Q\) is a nonzero scalar times the monic degree-15 locator of \(C\). In fact \(-w\) must be a nonzero square, because the antipodal norm of a monic polynomial of degree 15 has leading coefficient \(-1\). Each defect norm \(u_0+u_1Y\) or \(v_0+v_1Y\) has square constant coefficient and negative-square linear coefficient, allowing zero coefficients.

At a root of \(J_A\) both antipodal values of \(P\) are zero, so \(q=r\). At a root of \(J_B\) the analogous equation is \(p=r\). At a root of \(J_C\) both antipodal evaluations of \(P\) agree with \(Q\), so \(p=q\). These equations give a homogeneous matrix in the five coordinates \((u_0,u_1,v_0,v_1,w)\). The rows at \(y\) are

\[
\begin{array}{c|ccccc}
J_A &0&0&R_B(y)&yR_B(y)&-R_C(y)\\
J_B &R_A(y)&yR_A(y)&0&0&-R_C(y)\\
J_C &R_A(y)&yR_A(y)&-R_B(y)&-yR_B(y)&0 .
\end{array}
\]

Rank five excludes the squared support profile over \(K\). Even at lower rank, the kernel must contain a vector with \(w\ne0\) and with the stated square classes. This test is invariant under changing the lift of any single occupied point in a pair, so it can exclude all sign completions of a profile at once.

### A reduced-degree test on the surviving kernel

Put \(J=J_AJ_BJ_C\) and \(h=\deg J\). For any realization, the norm discriminant satisfies

\[
(p+q-r)^2-4pq = Y J(Y)^2 W(Y)^2
\]

for a nonzero \(W\in K[Y]\) of degree at most \(14-h\). Indeed, \(p+q-r=P(X)Q(-X)+P(-X)Q(X)\), so the left side equals the square of \(P(X)Q(-X)-P(-X)Q(X)\). This determinant is odd and has degree at most \(29\) in \(X\). On each monochromatic antipodal pair it vanishes at both points, hence it has the form \(XJ(X^2)W(X^2)\). It is nonzero because otherwise \(P/Q\) belongs to \(K(X^2)\), and a nonconstant rational map in \(X^2\) has even degree.

For \(h=14\) the quotient by \(YJ^2\) must therefore be a nonzero constant square. For \(h=13\) it must be a nonzero square of degree at most two. This gives a second filter using the small remaining degree after all monochromatic pairs are factored out. When the five-column kernel is one-dimensional, a single candidate discriminant up to square scaling suffices for this second test. These are necessary filters. A support that passes still requires reconstruction and verification of the signed fibers.

### Exact reconstruction when the kernel is one-dimensional

Suppose the quotient matrix has rank four. If its kernel has \(w=0\), the profile is impossible. Otherwise normalize its unique kernel line by \(w=-1\), which is the normalization of any realizing pair with \(P-Q\) monic. This normalization is achieved by scaling both original polynomials by the inverse of the leading coefficient of \(P-Q\).

Let \(T=p+q-r\). Reject \(q=0\) or failure of the nonzero square test. If the test passes, choose either square root \(W\) in the ground field polynomial ring and form

\[
f(X)=\frac{T(X^2)+XJ(X^2)W(X^2)}{2q(X^2)}.
\]

Reduce the numerator and denominator by their polynomial gcd before examining the fibers. Any realization with the specified squared fibers is either this rational function or \(f(-X)\). Indeed, for an actual pair \(P,Q\) the trace of \(P/Q\) under \(X\mapsto -X\) is \(T/q\), and its norm is \(p/q\). Hence it solves the quadratic

\[
q Z^2-TZ+p=0
\]

over \(K(X)\), whose two roots are exactly the displayed function and its antipodal transform. There are exactly two roots since the norm discriminant is nonzero.

Conversely, evaluate the reduced candidate on the 64-point grid, counting poles projectively, and check its degree and the three squared supports with multiplicity. If these checks pass it realizes the quotient profile. The other root has exactly the same squared supports. If a particular signed support was prescribed, compare that support with the two antipodal lifts explicitly. Thus rank four gives a complete quotient decision with one gcd and one grid scan after the square test. Reconstruction is required because the norm ratios alone can cancel common factors or allow a pair of opposed orders at the two lifts of a quotient point.

## When the support forces at most one normalized norm candidate

Set \(h_S=\deg J_S\). In the normalized equations \(w=-1\), subtracting two solutions leaves a homogeneous system for differences \(U,V\) of the affine defect norms:

\[
V|_{J_A}=0,\qquad U|_{J_B}=0,\qquad
(R_AU-R_BV)|_{J_C}=0.
\]

All the factors used in dividing these equations are nonzero: a monochromatic pair consists of both lifts of its quotient point, so neither of the other colors meets that quotient point.

If \(h_A\ge2\), the first equation forces \(V=0\). Then \(U\) vanishes at the \(h_B+h_C\) distinct points of \(J_B\) and \(J_C\). In this case the normalized homogeneous nullity is exactly \(\max(0,2-h_B-h_C)\). Interchanging \(A,B\) gives the analogous result if \(h_B\ge2\).

**Consequently every squared profile with at least ten monochromatic pairs has at most one normalized candidate**, since each color contributes at most seven. In fact at least one of \(A,B\) contributes at least two pairs, and the other two colors combined contribute at least three. In matrix terms, on this regime the four columns for \(u_0,u_1,v_0,v_1\) have full column rank. Rank five of the full matrix rules out the profile, while rank four permits the exact reconstruction above. A search over norm coefficients is unnecessary in this entire regime.

For the borderline pattern \(h_A=h_B=1\), denote the unique roots by \(a_*,b_*\). Then \(U=u(Y-b_*)\) and \(V=v(Y-a_*)\). If \(h_C>0\), the normalized homogeneous system has nonzero nullity exactly when

\[
y\longmapsto
\frac{R_A(y)(y-b_*)}{R_B(y)(y-a_*)}
\]

is constant on \(J_C\). This follows by dividing the last homogeneous equation, as all four factors are nonzero there. In particular any two different values force uniqueness, including when nine monochromatic pairs are distributed as \((1,1,7)\). When the ratio is constant the nullity is one, so even this exceptional search has only one affine parameter.

The reduction has not yet been run as a census or formalized in Lean.

## Thirty-two further quotient tests from reflections

Let \(a\in\mu_{64}\) have odd exponent with respect to a generator. The involution \(\sigma(X)=a/X\) has no fixed point on the grid, because \(x^2=a\) has no solution in \(\mu_{64}\). Its 32 grid pairs have distinct quotient coordinates \(Y=x+a/x\). The two points above a quotient coordinate are determined by \(X^2-YX+a=0\). There are 32 choices of \(a\), in addition to the antipodal involution.

For each such quotient, define \(R_S(Y)\) by the product of \(Y-(x+a/x)\) over the prescribed points \(x\in S\), retaining multiplicities. Define \(J_S\) by the same product over monochromatic pairs, counting each pair once. The same five-column rank test applies. In place of the antipodal norm, use \(N_\sigma(F)=F(X)F(a/X)\). The elementary identities

\[
(X-x)(a/X-x)=-x\big(Y-(x+a/x)\big),\qquad
(c+dX)(c+da/X)=c^2+ad^2+cdY
\]

show that \(p=N_\sigma(P)\), \(q=N_\sigma(Q)\), and \(r=N_\sigma(P-Q)\) again have the forms \(R_A\) times an affine polynomial, \(R_B\) times an affine polynomial, and \(wR_C\) with \(w\ne0\). The nonzero constants attached to the monic locators are absorbed into the coefficients. On each monochromatic pair the corresponding norm comparison is exactly the same as for the antipodal quotient.

The discriminant now satisfies

\[
(p+q-r)^2-4pq=(Y^2-4a)J(Y)^2W(Y)^2,
\qquad \deg W\le14-\deg J,
\]

with \(W\ne0\) and \(J=J_AJ_BJ_C\). The cross product \(P(X)Q(a/X)-P(a/X)Q(X)\) is an antisymmetric Laurent polynomial whose exponents lie between \(-15\) and \(15\). Each \(X^j-(a/X)^j\), for \(1\le j\le15\), is \(X-a/X\) times a polynomial of degree \(j-1\) in \(Y\), by the two-term-root power recurrence. Thus the cross product is \(X-a/X\) times a polynomial in \(Y\) of degree at most \(14\). At every monochromatic grid pair the cross product vanishes, and \(X-a/X\ne0\) there. Factoring \(J\) gives the bound. The cross product cannot be identically zero, since an invariant rational function belongs to \(K(X+a/X)\) and has even degree.

If the kernel line has \(w\ne0\), use any representative of it. The discriminant square condition after division by \((Y^2-4a)J^2\) is invariant under scaling that representative. On passage, the two candidate rational functions are

\[
\frac{p+q-r\ \pm\ (X-a/X)J W}{2q},
\]

with all quotient polynomials evaluated at \(Y=X+a/X\). The two signs are related by \(\sigma\), and reduction and grid evaluation give the same exact check as in the antipodal case. This construction needs no assumption that the coefficient \(w\) on this quotient is minus a square. The missing scalar \(\prod_{x\in C}(-x)\) depends on the lifts, but all candidate ratios are independent of overall scaling.

One failed quotient test suffices to exclude a signed support, even though the reflection partitions themselves are different. As a counting check, summing the number of monochromatic pairs over the 32 reflections gives \(\sum_S |S_{\rm even}|\,|S_{\rm odd}|\) for \(S\in\{A,B,C\}\), where parity refers to generator exponent. Each same-color pair with opposite exponent parities occurs once, for \(a\) equal to the product of its points. No census across these partitions has yet been run.

### Reflections with fixed grid points

The other 32 reflections have even exponent \(a\) and each has two singleton orbits at \(x^2=a\), in addition to its 31 pairs. The norm-polynomial formulas are unchanged. Each occupied singleton supplies the same linear row as a monochromatic pair of its color. At a fixed point of \(A\), for example, \(P(x)=0\) gives \(q=(Q(x))^2=(P(x)-Q(x))^2=r\).

Use the singleton rows in the linear system, but leave their quotient coordinates out of \(J\) in the discriminant test. The factor \(Y^2-4a\) already accounts for the obligatory zero of the odd cross product at these two ramified coordinates. Dividing by an additional \(J^2\) there would impose an unproved multiplicity condition. Thus the proof provides 65 rank tests in total including the antipodal quotient.

Summing the linear row count over the 64 reflections gives \(\sum_S \binom{|S|}{2}+|S|\) for the three colors. Every unordered same-color pair \(x,z\) appears at precisely the reflection with \(a=xz\), and every occupied singleton \(x\) appears once, at \(a=x^2\). For \((14,14,15)\) this is 330 rows in total. The count alone does not ensure rank five on one reflection.

### Inconsistency below rank five

Write the matrix as \([M\mid b]\) with four defect-norm columns in \(M\). A necessary condition is \(\operatorname{rank}[M\mid b]=\operatorname{rank}M\), since a realizing vector must have \(w\ne0\) and can thus be rescaled to solve \(M z=-b\). In row elimination ordered with the \(w\) column last, a pivot in that last column excludes the support independently of the total rank. Rank five is just one way this can occur.

For example, three occupied monochromatic or fixed orbits of color \(A\) already give a three-row obstruction if the three pairs \((y,R_C(y)/R_B(y))\) are not collinear. This detects a nonzero final-column pivot using only rows for a single color. The symmetric test uses \((y,R_C(y)/R_A(y))\) on color \(B\). For any reflection with at least six rows, either it has at least three rows of some color, or it has two rows of every color. In the latter case the two \(A\) rows fix the affine defect norm for \(Q\), and the two \(B\) rows fix the affine defect norm for \(P\), so any further constraint can only reject that unique normalized candidate. The total of 330 reflection rows forces at least one reflection with at least six.

### Independent check when the signed support is specified

The full third fiber allows normalization \(P-Q=C\), with \(C\) monic. At two distinct points of \(B\), interpolate \(U=P/A\) from \(C(x)/A(x)\). At two distinct points of \(A\), interpolate \(V=Q/B\) from \(-C(x)/B(x)\). Any realizing pair must use these two affine polynomials.

The verifier then checks \(AU-BV=C\) and checks the exact three supports on all 64 grid points. The polynomial identity follows from the evaluations because both sides have degree at most 15. It also checks that at least one slope is nonzero and that there is no common grid root of \(AU,BV\). Outside the grid a common root would have to be a common root of both affine factors, so that last possibility is checked by the \(2\times2\) coefficient determinant when both slopes are nonzero. This gives a complete field-arithmetic check of any fully specified signed support, independent of all the norm matrices. It does not enumerate the remaining signed supports. The sample uses this procedure to verify whether any sampled signed support is a witness and to check that a witness is never excluded by a quotient filter.

### Enumerating the third fiber from three anchors

Fix disjoint 14-point supports \(A,B\). On the 36 available points \(x\) form the row
\((A(x), xA(x),-B(x),-xB(x))\). For any actual 15-point third fiber, these 15 rows have rank exactly three. To prove this, consider the space of pairs of affine polynomials \((U,V)\) annihilating the rows. The map \((U,V)\mapsto AU-BV\) sends this space into the one-dimensional space of multiples of \(C\) of degree at most 15. The map is injective: if \(AU=BV\), coprimality of \(A,B\) implies \(B\mid U\), hence \(U=0\) and \(V=0\). As a realization gives a nonzero pair, the kernel of the rows has dimension one.

Every available row is nonzero. Therefore any prescribed point of the third fiber extends to a three-row basis using two other points of that fiber. Enumerating all such anchor triples, solving each rank-three system and counting all zeros of the resulting \(AU-BV\) on the grid is exhaustive for \(C\) at fixed \(A,B\). The independent signed-fiber verifier discards improper candidates. A rank-three kernel vector is normalized by setting its sole free coordinate to one, so duplicate candidates can be removed before the grid scan.

For a global existence search one may rotate the grid to put a point of \(C\) at \(1\), and then restrict \(A,B\) to avoid \(1\). This reduces each fixed-pair search to \(\binom{35}{2}=595\) candidate systems, independently of the size of the third-fiber support space. The probe samples two fixed pairs on each named field using the refinement below. It does not enumerate all \(A,B\). No hosted results are available yet.

### A 31-system search for each fixed pair

In a reduced degree-15 realization the affine factors \(U,V\) are linearly independent. At least one has degree one, so dependence would give \(AU,BV\) a common linear factor. At a point of \(C\) both \(A,B\) are nonzero and \(AU=BV\). If \(U\) vanished there, \(V\) would vanish there too, contradicting independence. Thus \(A/B=V/U\) on \(C\), and these values are pairwise distinct by injectivity of the fractional linear transformation.

In fact every three distinct points of \(C\) give rank three. Divide the three rows by \(B(x)\) and write \(r=A/B\). If their rank were at most two, the independent columns \(1,x\) would span the other columns \(r,xr\). Writing \(r=a+bx\) and \(xr=d+ex\) on the three points gives three distinct zeros of \(bx^2+(a-e)x-d\), forcing \(b=0\). This contradicts distinctness of the ratios. The solution \((U,V)\) supplies a nonzero kernel vector, so the rank is exactly three.

After anchoring, partition the remaining 35 available sites into nine triples and four pairs. The 14 non-anchor roots occupy 13 blocks, so some within-block pair is contained in the third support. That pair and the anchor recover the realization. Only \(9\cdot3+4=31\) systems need to be solved for each fixed \(A,B\). The signed-fiber verifier still checks every recovered candidate on the whole grid.

### At most two third fibers for any fixed first two supports

Fix \(A,B\) and set \(r=A/B\) on the 36 available sites. Each admissible third support corresponds to a nonconstant fractional linear function \(V/U\) agreeing with \(r\) on its 15 sites. Two distinct such functions agree at at most two available sites where both are defined, by cross multiplication and the degree-two root bound. A given function determines its support exactly: the nonzero polynomial \(AU-BV\) already has degree at most 15. Therefore three distinct third supports would use at least \(3\cdot15-3\cdot2=39\) sites. Only 36 are available, so there are at most two third supports even before anchoring.

At an anchor \(x_0\) put \(r_0=r(x_0)\). For a candidate function through \((x_0,r_0)\), the affine polynomial \(V-r_0U\) is a nonzero scalar multiple of \(x-x_0\). Rescale \(U,V\) to make that scalar one. At any other hit the transformed height
\[
h(x)=\frac{x-x_0}{r(x)-r_0}
\]
then equals \(U(x)\). Sites with \(r(x)=r_0\) besides the anchor are excluded by injectivity. Conversely, an affine line \(h(x)=U(x)\) with \(U(x_0)\ne0\) defines an independent pair \(U,V=r_0U+x-x_0\). Each hit has \(U(x)\ne0\), since the transformed height is nonzero. A line with 14 hits reconstructs \(C\) and the existing signed-fiber verifier checks the realization.

The probe now uses the same block covering on the surviving sites and solves each candidate line by two-point interpolation. It can reject a fixed pair immediately when fewer than 15 distinct values of \(r\) occur on the available sites. The bound of two is deterministic and covers the named fields as well as characteristic zero.

### A complete same-size pair search without an anchor

For fixed \(A,B\), partition the 36 available sites into seven blocks, one of size six and six of size five. Every 15-point third support contains three sites in one block, since otherwise it contains at most 14 points. Every three sites of a reduced realization give independent rows, so it suffices to solve the \(\binom63+6\binom53=80\) three-row systems corresponding to triples within the blocks. No grid rotation or a priori site of \(C\) is needed. Each independent affine pair is normalized by its free coefficient. The verifier then checks its exact signed fibers.

For modular exclusion the same 80 systems cover all independent affine pairs. A proportional pair is handled separately by taking each 14-site ratio level and adjoining any remaining available site to it. This implements the full rank-only test without anchoring. On the existing sampled pairs over both named fields, the workflow compares the candidates containing site 0 with the independent 31-pair projectivity search at anchor 0.

### Mixed-pair degree and intersection bounds

Fix a 14-point \(A\) and a 15-point \(C\). On the 35 sites outside \(A\cup C\), consider the graph of \(C(x)/A(x)\). A missing \(B\) consists of 14 hits of an affine line \(U(x)\), since \(AU-BV=C\). Conversely, any 14 distinct hits give a locator \(B\) dividing \(AU-C\); the quotient \(V\) has degree at most one. This describes exactly the polynomial-identity candidates, and the signed-fiber verifier imposes the remaining support and coprimality conditions.

Two distinct affine lines intersect at at most one site. Three lines with 14 hits each would use at least 39 sites, exceeding the available 35. A single line supplies at most one genuine support \(B\): if it has 15 hits, no 14-subset can be the exact fiber. In the rank-only problem such a line yields all 15 subsets of size 14. Consequently there are at most two genuine choices of \(B\), and any two intersect in at most one site. This holds over both named fields and in characteristic zero, without fixing an anchor. Together with the same-size pair bound, every pair of prescribed supports has codegree at most two in the family of genuine triples.

The mixed-pair search partitions the 35 available sites into 13 blocks, yielding at most 31 pairs to interpolate. Every 14-site support has two points in one block. The probe checks the reverse implication on all anchored modular rank candidates: starting from \(A,C\), the mixed-pair search must recover the original \(B\).

### A cyclic gap condition in characteristic zero

Consider a reduced complex realization \(AU-BV=C\) on the unit circle with disjoint supports of sizes \(14,14,15\). For each color, call the open arcs between consecutive sites of that color its gaps. Count only the occupied sites of the other two colors in each gap. Then \(A\) and \(B\) each have exactly one gap with an odd count, and \(C\) has at most two such gaps. This condition depends only on the cyclic word of 43 occupied sites and can be imposed before constructing the grid locators.

For a locator \(D\) with root arguments \(\phi_j\), \(D(e^{it})\) is a constant of modulus \(2^{\deg D}\) times \(e^{it\deg D/2}\prod_j\sin((t-\phi_j)/2)\). Thus \(e^{-it/2}C(e^{it})/B(e^{it})\), after division by a fixed phase, is real, with a sign change at each root of \(B\) or \(C\). At every site of \(A\) the identity gives \(C/B=-V\). In the same phase convention, the imaginary part of \(e^{-it/2}V(e^{it})\) is a real linear combination of \(\cos(t/2)\) and \(\sin(t/2)\) which vanishes at two distinct sites of \(A\). Those evaluation rows are independent, so the imaginary part vanishes identically. The real part is a nonzero combination of the same two functions and has exactly one zero on a full turn. It is nonzero at the endpoints of every \(A\)-gap. Comparing signs along each gap (using a continuous lift of its arguments, including the wraparound gap) shows that the unique odd gap of \(A\) contains this zero. At sites of \(B\), the identity \(C/A=U\) gives the same conclusion for \(B\).

This argument also gives one unit-circle root for each of \(U,V\). On the sites of \(C\), the ratio \(A/B=V/U\) compares two real functions after a fixed phase normalization. The ratio \(A/B\) changes sign at each site of \(A\) or \(B\), while \(V/U\) changes sign only at its unit-circle zero and pole. Neither is zero or undefined at a site of \(C\). Hence an odd \(C\)-gap must contain exactly one of those two points. This proves the claimed bound, with two odd gaps when the zero and pole are in different \(C\)-gaps, and zero otherwise.

The argument applies to the complex cyclotomic realization. It does not impose an order on the named finite fields.

### At most 392 sector parity patterns for a fixed pair

Fix \(A,B\). The 28 sites of their union cut the circle into 28 open sectors. Each sector lies in one \(A\)-gap and one \(B\)-gap. Make a bipartite multigraph on the 14 \(A\)-gaps and 14 \(B\)-gaps, with one edge for each sector, including sectors containing no available grid sites. Consecutive sectors share a gap because their common endpoint belongs to exactly one of \(A,B\). Every gap contains a sector, so the graph is connected. It has 28 vertices and 28 edges and therefore has a one-dimensional cycle space over \(\mathbb F_2\).

Label each sector edge by the parity of the number of \(C\)-sites in it. The sum of incident labels at an \(A\)-gap must be the parity of the number of \(B\)-sites in that gap, toggled at the unique odd \(A\)-gap. The symmetric equation holds at each \(B\)-gap. Given the two exceptional gaps, this fixes the incidence equations on the sector labels. Their right-hand side has even total parity, since there are 14 sites of each color and two toggles, so the incidence equations have exactly two formal solutions. Hence every admissible \(C\) lies in at most \(14^2\cdot2=392\) parity patterns, regardless of spacing. Empty sectors force label zero, so an empty sector on the unique cycle leaves at most one pattern per exceptional pair.

For a pattern \(\epsilon\), let \(m_e\) be the number of available sites in sector \(e\). Before imposing the \(C\)-gap condition, the exact number of 15-point sets for this pattern is
\[
[t^{15}]\prod_e\sum_{\substack{0\le j\le m_e\\j\equiv\epsilon_e\bmod2}}\binom{m_e}{j}t^j.
\]
Thus a zero coefficient for every pattern excludes the fixed pair even without modular arithmetic. Positive coefficients give the size of the sector-constrained search, with each subset counted at most once. The existing modular sampler applies the equivalent gap parity check directly to surviving exponent triples before their exact lifts.

### Coupled defect locations and completed cyclic words

The two odd gaps of \(A\) and \(B\) constrain distinct defect roots. The root of \(V\) lies in the unique odd \(A\)-gap and the root of \(U\) lies in the unique odd \(B\)-gap. If \(C\) has two odd gaps, one defect must lie in each of them. Therefore those two \(C\)-gaps must admit a matching to the odd \(A\)-gap and odd \(B\)-gap by nonempty arc intersection. If \(C\) has no odd gaps, a single \(C\)-gap must intersect both exceptional gaps. The probe checks these intersections using slots between consecutive occupied sites. If a defect coincides with a site of its own color, it can move into an adjacent slot without crossing a site of either other color. Both defects may be placed in one slot when needed because that slot is an open arc.

An actual 43-site word can be completed by inserting one \(A\) and one \(B\) so that every gap of every color contains an even number of other sites. Each insertion toggles exactly one gap in each of the other two colors and splits a gap of its own color. For the split, both new gaps also need even counts. In the actual polynomial configuration the even counts follow by comparing the other two full degree-15 fibers, whose real ratio is constant on the completed color. The probe enumerates compatible slot pairs, tries both orders when they share a slot, and checks every gap in the resulting 45-site word. This imposes the split parity as well.

There is also a global encoding of every completed word from a realization. At each position, a color is eligible if the number of sites since its last occurrence is even. Choosing an eligible color keeps it eligible at the next position and toggles the two other eligibility bits. Thus if there are \(m\) eligible colors now, there are \(4-m\) next. Since the cycle length is odd, every position has exactly two eligible colors. Record the sole ineligible color at each position. This is a proper ternary coloring of the 45-cycle, and the original color at a position is the third color distinct from the ineligible colors at that position and the next. If an ineligible color occurs \(k\) times, its original color occurs \(45-2k\) times. Consequently balanced completed words correspond exactly to proper cyclic ternary words with 15 occurrences of each color. Deleting the two defect sites from this representation covers all possible 43-site words of actual realizations.

### Sixteen cyclic orders for one support triple

The realization can be taken over \(K=\mathbb Q(\zeta_{64})\): the row entries lie in \(K\), and any three rows on a realized \(C\) have rank three, so the signed maximal minors recover the unique projective coefficient vector over \(K\). For each odd \(t\), the automorphism \(\zeta_{64}\mapsto\zeta_{64}^{t}\) then gives a reduced realization whose three support sets are obtained by multiplying their exponents by \(t\) modulo 64. Consequently the completed-word test must pass in every such order. The orders for \(t\) and \(-t\) are cyclic reversals, so it suffices to check \(t=1,3,\ldots,31\). This gives a filter using only exponent arithmetic, independent of the size of the cyclotomic coefficients. The probe applies it to the modular survivors before exact lifting.

If an affine exponent symmetry \(j\mapsto tj+b\) preserves the unordered pair \(\{A,B\}\), it acts on the set of valid third supports. That set has size at most two by the projectivity agreement bound. In particular every symmetry of odd order fixes each such \(C\), and the square of every stabilizing symmetry fixes each \(C\). Hence if the orbits of this forced subgroup on available sites admit no union of size 15, the pair has no characteristic-zero realization. The orbit condition uses equality of the unordered pair because exchanging \(A,B\) preserves the fiber problem.

### A symmetry obstruction for an entire support class

Let the quarter-turn \(x\mapsto ix\) preserve the unordered pair \(\{A,B\}\). It permutes the at most two admissible third supports, so its square fixes each. The square is \(x\mapsto-x\), a fixed-point-free involution on the grid, and an invariant set must have even size. This contradicts \(|C|=15\). The argument uses field arithmetic only and holds over both named prime fields and over the complex numbers.

This excludes exactly \(\binom{16}{7}2^6=732160\) unordered pairs with quarter-turn symmetry. The rotation cannot preserve either 14-set individually, since its grid orbits have size four. It must swap the two sets. The union fills seven of the sixteen four-cycles, and in each occupied cycle the two sets occupy alternating sites. There are two assignments in each of the seven cycles with global interchange counted only once.

Over \(K\), the same obstruction applies whenever an affine exponent symmetry \(j\mapsto tj+b\) preserves the unordered pair and squares to the half-turn. The congruences are \(t^2=1\) and \((t+1)b=32\) modulo 64. The probe checks these conditions on modular survivors before exact lifting. This generalizes the rotational obstruction using the characteristic-zero Galois action.

### The antipodally closed case is confined to one exponent parity

Suppose \(A\) and \(B\) are each unions of antipodal pairs in characteristic zero. The ratio \(A(x)/B(x)\) is even. It is injective on any genuine third support \(C\), so \(C\) contains no antipodal pair. In particular \(C\) and \(-C\) are disjoint, and the geometric half-turn gives two distinct valid third supports for the same pair \(A,B\). The codegree bound says these are the only two.

Now apply the Galois automorphism \(\zeta_{64}\mapsto\zeta_{64}^{33}\). It fixes every even exponent and swaps the two points in each antipodal pair of odd exponents, so it preserves each of \(A,B\). If \(C\) used both exponent parities, its conjugate would share its even-exponent sites with \(C\) and its transformed odd-exponent sites with \(-C\). Since \(C\) and \(-C\) are disjoint, this would be a third valid support. Thus \(C\) lies entirely in one exponent parity.

Each exponent parity contains 16 antipodal pairs, and \(C\) requires 15 of them. Consequently \(A\cup B\) occupies at most one antipodal pair of that parity. Of the \(\binom{32}{14}\binom{14}{7}/2=808983489600\) unordered antipodally closed disjoint pairs, at most
\[
\left(\binom{16}{14}+16\binom{16}{13}\right)\binom{14}{7}=31162560
\]
remain. The two cases have zero or one occupied antipodal pair in the parity containing \(C\). The parity is unique since the other parity has at least 13 occupied pairs. This excludes 808952327040 such pairs before any rank arithmetic. The probe also filters the actual modular survivors by the required single parity. The Galois step is specific to the characteristic-zero problem here.

### A normalized census for the antipodally closed case

Rotate the original grid so the sole missing quotient site in the parity used by \(C\) is \(1\) and that parity is even. This is possible because rotating \(X\) multiplies the quotient coordinate \(Y=X^2\) by a 32nd root of unity. The projection of \(C\) is now the nonidentity part of \(\mu_{16}\). Both seven-point quotient supports are disjoint subsets of \(\{1\}\cup(\mu_{32}\setminus\mu_{16})\), leaving precisely \(\binom{17}{14}\binom{14}{7}/2=1166880\) unordered pairs to check.

For a normalized realization let \(D(Y)=(Y^{16}-1)/(Y-1)\). The antipodal norm \(C(X)C(-X)\) equals \(-D(X^2)\). At a root \(a\) of \(A_0(Y)\), the identity \(AU-BV=C\) forces \(D(a)/B_0(a)^2\) to be the negative of the affine polynomial \(V(X)V(-X)\) evaluated at \(Y=a\). The symmetric condition holds on \(B_0\). Both necessary affine tests remain valid after reduction at the split prime 193, since the rank normalization gives a degree-15 monic \(AU-BV\) and all prescribed sites remain distinct. The tests allow proportional reduced affine factors.

The antipodal census enumerates these pairs without repeats, checks the two affine conditions over \(\mathbb F_{193}\), then uses the rank-only search on any pairs that survive. In a genuine characteristic-zero realization, the third support contains exactly one point above quotient index 2. A half-turn fixes the first two supports and puts this point at grid index 2, so the final search can use that anchor. Rank candidates are filtered to have the prescribed quotient projection and pass the exact cyclotomic verifier. This is a complete decision procedure for the antipodally closed branch in characteristic zero.

### A reverse census with only 16384 signed supports

The normalized antipodal case has only \(2^{14}=16384\) possible third supports after anchoring index 2. Each of the 14 other occupied quotient sites has two lifts. For each third locator write \(C(X)=E(X^2)+XO(X^2)\), with \(E,O\) of degree at most seven. A realization gives \(E=u_0A_0-v_0B_0\) and \(O=u_1A_0-v_1B_0\); thus the seven sites of each of \(A_0,B_0\) must form a full level of the projective ratio \(E/O\) on the 17 available quotient points.

The same search works modulo 193. The monic third locator has 15 distinct roots and no opposite pair after reduction. Hence \(E,O\) cannot be proportional: that would factor \(C\) into an affine polynomial times an even polynomial, which can account for at most one of the specified roots unless it also contributes an opposite pair. Also \(E,O\) have no common zero on the 17 quotient sites because neither of their lifts is a root of \(C\). In consequence every level contains at most seven sites. There are at most two seven-site levels, since three would require 21 quotient sites. The reduced identities therefore identify the only possible unordered pair, even though normalization initially allowed proportional affine factors.

The reverse census computes \(E/O\) using \(C(x)+C(-x)\) and \(C(x)-C(-x)\), and checks any pair recovered this way in the exact cyclotomic ring. It traverses the signed third supports directly, independently of the forward census over pairs. The workflow runs both through the same command-line entry point.

### Exact arithmetic exclusion in the antipodally closed branch

Two independent modular enumerations with the primitive 64th root \(11\in\mathbb F_{193}\) gave the following counts.

| Enumeration | Candidates checked | Outcome |
| --- | ---: | --- |
| Signed third supports up to half-turn | 16384 | Every support has zero seven-site projective levels on the available quotient sites |
| Unordered normalized support pairs | 1166880 | Zero pairs pass both affine norm conditions |

The reverse calculation evaluated the monic third locator directly at \(x\) and \(-x\). The forward calculation evaluated \(D\) using \(D(1)=16\) and \(D(y)=-2/(y-1)\) on the other 16 available sites. Both used exact integer modular operations in separate JavaScript calculations. The Python entry point for the hosted workflow follows the two derivations and now asserts both expected counts. The separate calculations rule out characteristic-zero realizations in this branch. Their conclusion concerns individually antipodally closed \(A,B\), and uses a characteristic-zero Galois step before the modular enumeration.

### Half-turn exchange within one exponent parity

Suppose \(B=-A\) and \(A\cup B\) lies in a single exponent parity. Rotate that parity to even. For any third support \(C\), the sets \(C,-C\) are distinct because \(|C|=15\), and their intersection has size at most two by the projectivity agreement bound. Thus \(C\) contains at most one antipodal pair. The Galois involution of exponent 33 fixes \(A,B\), so it must send \(C\) to \(C\) or \(-C\). In the first case its odd sites come in antipodal pairs, so there are at most two odd sites. Only four even sites are available, making that case impossible. In the second case the even sites come in antipodal pairs, so \(C\) contains at least 13 odd sites.

Normalize one of the two unused even quotient indices to 0 by rotation. There are then 15 choices for the other unused quotient index and \(2^{13}\) ways to orient the occupied pairs, with the lift above the first occupied index fixed by exchanging \(A,B\). This covers all pairs in the branch, allowing repetitions across normalizations.

Reduce at 193. A proportional affine pair requires a ratio level of size 14 among all available sites. An independent pair matches a projectivity on at least 13 odd sites. Partition the 32 odd sites into six blocks, two of size six and four of size five. At least one of the 80 within-block triples belongs to the match. For each triple with distinct ratio values, using a site \(x_0\) in the triple and \(r_0=A(x_0)/B(x_0)\), interpolate the line \((x-x_0)/(r(x)-r_0)\) at the other two, and check its hits on the odd sites.

An exact modular calculation with root \(11\) enumerated 122880 normalized pairs. Zero had a ratio level of size 14, and zero had a projectivity with 13 hits on odd sites. This rules out the entire same-parity half-turn-exchange branch in characteristic zero. The Python census reproduces the calculation and checks both zero counts.

### The full stabilizer constrains a third support

For a fixed unordered pair \(A,B\) in characteristic zero, consider every affine exponent symmetry \(j\mapsto tj+b\), with \(t\) odd, preserving the pair. All images of a genuine \(C\) under this stabilizer form an orbit of size at most two, and if there are two images their intersection has size at most two. The probe now checks the entire orbit of each modular survivor before exact lifting. Checking each symmetry separately for a small overlap is insufficient: two different symmetries may produce different alternative supports.

For the partial half-turn \(j\mapsto33j\), the size of \(C\cap\tau(C)\) is the number of even sites of \(C\) plus twice the number of full odd antipodal pairs in \(C\). There is a symmetric condition for \(j\mapsto33j+32\). Whenever one of these maps preserves \(\{A,B\}\), either \(C\) is invariant under it or that count is at most two. For example, if \(A\cup B\) lies entirely in even exponents, the first map fixes the pair. In the invariant case the odd part is paired and the even part has size one or three, since only four even sites are available and \(|C|=15\). In the exchanged case there are at most two even sites, so in either case at least twelve sites of \(C\) are odd. This applies to every partition of the 28 occupied even sites.

If both partial half-turns preserve the unordered pair, the pair is impossible in characteristic zero by the two completed exclusions. If both fix the labels, their composition is the full half-turn and fixes each first support, giving the antipodally closed case. If exactly one swaps the labels, no occupied site can lie in its fixed parity, so both first supports lie in a single parity and are exchanged by the full half-turn. Both partial half-turns cannot swap the labels because their fixed parities together cover the grid.

### A sound modular exclusion test for characteristic zero

Fix three supports by exponents, and let \(K=\mathbb Q(\zeta_{64})\). At any prime ideal over an odd prime \(p\equiv1\bmod64\), normalize a nonzero kernel vector \((U,V)\) by a coefficient of minimal valuation. The integral vector then reduces to a nonzero kernel vector for the same 15 rows on the reduced grid. The primitive root stays primitive since its 32nd power is \(-1\). The reduced grid locators are still coprime. Consequently the reduction has \(AU-BV\ne0\) by injectivity and degree exactly 15 by the distinct roots in \(C\). All 15 sites survive, even when the map itself loses degree after cancellation.

If the reduced \(U,V\) are independent, every row hit is detected by the projectivity search. For the modular test, keep the 15-point root set without requiring the first two fibers to remain exact, since new grid roots of \(U\) or \(V\) may enlarge those fibers after reduction.

If the reduced \(U,V\) are dependent, neither can vanish identically, since the 15 available sites are disjoint from \(A,B\). Then \(V=\lambda U\), and \(AU-BV=U(A-\lambda B)\). Degree 15 forces \(U\) to be linear and \(A-\lambda B\) to have degree 14. The 15 distinct available roots consist precisely of the 14 sites with \(A/B=\lambda\) and one additional site. Thus the rank-only search also emits all anchored extensions of any 14-site ratio level. Smaller levels cannot contribute, and no level can contain more than 14 sites by the polynomial root bound.

A characteristic-zero witness must occur in the rank-only candidate intersection for every tested split prime, comparing supports by their exponents. An empty intersection excludes the fixed pair in characteristic zero. The same test applies to a normalized anchor by rotating the grid first. A nonempty intersection still requires an exact lift.

For candidates surviving the modular filters, the probe now lifts directly over the integer ring \(\mathbb Z[Z]/(Z^{32}+1)\). It computes the signed maximal minors of the three rows at the first three sites of \(C\). In a reduced realization any such triple has rank three, so the minors recover its coefficient vector up to scale without division. A zero affine determinant rejects the lift. The verifier then checks the exact zero sets of \(AU\), \(BV\) and \(AU-BV\) on all 64 sites. The nonzero affine determinant rules out common roots away from the grid, and the 15 distinct roots of the difference force degree 15. This certifies an actual reduced map for any accepted triple. Together the modular enumeration and exact lift decide the anchored characteristic-zero problem for each fixed pair.

[Project cubic-benefit report](https://github.com/SlopDotCash/proximityprize/blob/main/docs/research/proximity-gap/surveys/2026-11-29-cubic-benefit-char0.md)
