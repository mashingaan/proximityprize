# Joint degree bounds from even Fourier moments

Mikhail Izhutkin (@mashingaan)

Take p=2^30(2^128+192)+1, the multiplicative grid of order n=2^30 over the prime field, dimension n/2 and t=n/4+1. For the [punctured profiles](joint-matching-support.md), let S be the union of degrees occurring in the six differences, using the same choice of common gcd removal for all six. Put s=|S|. These are necessary lower bounds.

| Ordinary sites with zero, two, three errors | Original | After common gcd removal |
| --- | ---: | ---: |
| (0,3,1) | 31,785 | 31,785 |
| (0,5,0) | 29,015 | 29,015 |
| (1,6,0) | 26,863 | 26,593 |

The last entry rises to 26,652 unless the eight marked sites fill an eighth-root coset with three opposite matching pairs. The [small-order check](../../../scripts/probes/probe_short_chord.py) and [residue check](../../../scripts/probes/probe_octagon_moments.py) certify the arithmetic. The reductions are written arguments. The threshold itself remains open.

## A common moment bound

For h uniform in S use theta=2 pi h/n-pi/2. All phases lie on the half-circle where cosine is nonnegative. Let u be the largest modulus of the phase averages at frequencies 1,2,4,6,...,128. In the absolute cosine series given below, the first 64 nonconstant weights sum to 128/129. Using u on these terms and one on the tail yields
$$
u\ge E\cos\theta\ge (2/\pi)(128/129)(1-u),\qquad u>0.387.
$$

In every cyclic window of length r with rank two select two occupied indices with weight 2/r each. A window of rank one can still use two occupied indices if available, or just one with that weight. Every index receives at most two units, available after doubling the diagonal of the ordered sums. If the total selected weight minus the modulus of its Fourier sum is at least H at every tested frequency, the two diagonal corrections give
$$
(1-0.387^2)s^2+2s\ge H.
$$
Indeed the ordered sum has modulus s^2 times the squared moment modulus. Unselected augmented pairs cost at most s^2+s minus the selected weight, and removing duplicate diagonals costs at most s.

With full rank in all windows the relocated selections at the starts give a constant distribution. Relocation costs at most (4n/r)(2 pi)(128)(r-1)/n < 3300 in Fourier magnitude. Use H=4n/r-3300 with r=5,6,7 respectively by the joint matching argument. This proves all entries except the reduced six-overlap one.

## Reduced six-overlap case

Use T, W and the three monic matching quadratics from [seven columns](seven-columns.md). The target outside the octagon is H=(4n/7)(1-1/64)-3300. First assume none of the lists of pair sums, pair products and sums of reciprocals of the paired sites is constant.

## The common ratio

Let W be the span of the three monic quadratics. It contains no coordinate monomial. Deleting any coefficient column leaves rank two by nonconstancy of the pair sums, products and sums divided by products, respectively. Conversely these are the only three ways a coordinate monomial can occur. For a deficient seven-column start j put k=j+7 modulo n. The kernel calculation below shows that a member of W agrees with X^k on the eight marked sites.

For each pair (a,qa), the linear interpolant of this member lies in W by subtraction of a multiple of the corresponding matching quadratic. The linear part of W is a single line spanned by X-z for a fixed nonzero z. Hence
$$
z=a(q^k-q)/(q^k-1).
$$
Neither q^k=1 nor q^k=q is possible, since either gives a monomial interpolant. The three monic quadratics have the same value C at z, since their differences are multiples of X-z. This value is nonzero by disjointness. It is also different from z^2, since otherwise W would contain X^2. Substitution gives the common invariant
$$
\frac{z^2}{C}=\frac{q^{k-1}+q^{1-k}-2}{q+q^{-1}-2}.
$$
In particular this ratio is neither zero nor one. Pair ratios are distinct up to inversion, because fixing q in the formula for z determines a uniquely.

If two pair ratios are q and q^2 up to inversion, the identity for both, with D(q)=q+q^{-1}-2 and D(q^2)=D(q)(D(q)+4), forces D(q^{k-1})=D(q), a contradiction. This test works at arbitrary ratio order.

## Exact small-order exclusion and the remaining large orders

At p=2^30(2^128+192)+1, put g=3^((p-1)/32). The companion certificate checks g has order 32. For every integer l from 2 through 16 the values D(g^(il))/D(g^i), for 1 <= i <= 16, are distinct after discarding values zero and one. Negating either exponent leaves D unchanged, while l=0,1 give only discarded values. Thus two ratios with orders at most 32 already exclude every deficient start. The computation has 196 retained values across the rows, with comparisons only within a row.

Otherwise some matching has ratio order R at least 64. Any two deficient exponents k,k' are congruent modulo R: the quotient of their power values is constant on that matching pair because both linear interpolants are proportional to X-z. Thus at most n/R starts are deficient. The weighted seven-column argument selects weight at least 4n/7-2n/(7R). Moving the selections back to the starts costs less than 3300 in Fourier magnitude at the tested frequencies. The deficient starts contribute at most 2n/(7R) more by the triangle inequality. These bounds hold as well when there are no deficient starts, taking R=64.

## The symmetric cases on the full grid

Keep the same six-overlap notation. In fact **the bound 26,652 holds unless T is an eighth-root coset and all three matching pairs are opposite**. Here T consists of the six double-error sites, the all-correct site and the puncture. No condition on the placement of these sites within a smaller subgroup is imposed.

Write M for the order of the subgroup generated by all ratios of elements of T. In a row LQ with Q in W, the coefficient columns repeat up to a common nonzero factor after M cyclic positions, by Fourier inversion on T. In particular their zero patterns repeat. The rank-drop test for a start j is that X^(j+7) on T belongs to the evaluation space of W. It follows directly from the kernel vector with entries x^6/P'(x) for the seven inverse-power rows, where P is the monic vanisher of T and L=(X^n-1)/P. Indeed L(x)=n/(xP'(x)) on T. Seven-column rank is always at least one.

### Common nonzero pair sum or inverse sum

For each ratio q of order at most 32, other than 1 and -1, the value (1+q)^n distinguishes q up to inversion. The certificate checks 15 distinct values at representatives g^i for 1 <= i < 16. If two disjoint pairs (a,aq) and (b,br) have the same nonzero sum, raising that sum to n gives equal values. After reorientation q=r, and the sum then determines the initial point uniquely, a contradiction. Thus some pair has ratio order at least 64. Inverting the sites gives the same conclusion for nonzero inverse sums. On this pair all deficient exponents are congruent modulo its ratio order: two independent representing polynomials give the same projective value at the two roots, while proportional polynomials give a constant ratio on T. The large-order argument above applies.

### Common pair product

Write c for the common product. Then W is spanned by X and X^2+c. If Q represents X^k on T, dividing by X gives
$$
x^{k-1}=A+B(x+c/x).
$$
For each pair (x,y) the two values agree, so (x/y)^(k-1)=1. Consequently (x^(k-1))^2=c^(k-1) at all six paired sites. Among the three pairs two therefore have equal values. Their sums are distinct because their products coincide and they are disjoint. This forces B=0. Thus the only deficient start is -6 modulo M. That seven-column window contains both degree n-6 and degree zero, which are nonzero in the row L(X^2+c). By periodicity every window contains two occupied indices even when its rank is one. The seven-column count applies with no loss.

### Three opposite pairs

Now the two rows can be taken to be L and X^2 L. A seven-column window with just one occupied position must have one row identically zero there. Otherwise both rows are nonzero at the sole occupied position, and the two shifts by plus and minus two of that position are also occupied, at least one still in the window. By the kernel calculation, vanishing of one of these rows forces the start to be -7 or -5 modulo M.

If the two remaining sites u,v are not opposite, both the coefficient of degree n-9 and the linear coefficient of L are nonzero. Indeed the former is u+v by division at infinity and the latter is L(0)(1/u+1/v) by division at zero. Thus in the window starting at -7 the shifted row has both degrees n-7 and n-6, and the window starting at -5 contains degrees zero and one of L. There are again no singleton windows.

If u,v are opposite, L is even and only even positions are occupied. Use just the n/2 windows starting at odd positions. Each even index occurs in three such windows. At most 2n/M windows have only one occupied position. Put weight 2/3 on two occupied indices per window, or on one when necessary. Use a choice periodic modulo M. The selected weight is at least
$$
(2n/3)(1-2/M).
$$
For 16 <= M <= n/256, relocating these selections to their starts has zero Fourier sum at the tested frequencies by periodicity. The relocation costs at most (2n/3)(1536 pi/n) < 3300. The weight is at least 7n/12 > 4n/7. For M > n/256 the constant part on odd starts still sums to zero, and the missing weight costs at most 4n/(3M) more in Fourier magnitude. Even after this subtraction the effective weight before relocation error exceeds 4n/7. This proves the claimed support bound whenever M >= 16. If M=8, T fills an eighth-root coset, exactly the outstanding configuration.

## Octagon with three opposite pairs

Suppose s=|S| <= 26592. In the opposite-pair coset case the sumset contains every integer in [0,n) congruent to 0 or 2 modulo eight, by the vanisher calculation in [seven columns](seven-columns.md). Put P=0.37953. Each target has ordered mass at least (n/4-s)/s^2 > P. At each integer frequency j not divisible by n/8 the ordered phase sum in either target, normalized by s^2, has modulus at most its mass minus P. Indeed two copies of each required integer have zero phase sum, and adding and removing diagonal copies costs at most 2s in total, with (n/4-2s)/s^2 > P.

The majority parity has mass w > 0.85 since w^2+(1-w)^2 >= 2P. Conditional on both draws having that parity the probability of hitting either target is at least (2P-(1-w)^2)/w^2 >= 2P. Relabel residues by i -> 1-i if needed to make the majority even. Translate by four if needed so that the conditional masses a,b,c,d at 0,2,4,6 have a >= c. Both operations preserve the target set. As in the seven-column calculation the conditional probability is at most 1/2+(a-c)^2. Thus a-c > 0.508.

Let X,Y be the classes now labeled 0 and 2, of full masses x=wa > 0.43 and y=wb. Write e=1-x-y and R=max(e^2,2ye). The two targets require
$$
x^2+R\ge P,\qquad 2xy+e^2\ge P.
$$
For the first target, if the mass at 6 is d', the residual contribution is at most 2yd'+(e-d')^2, maximized at an endpoint. For the second target all residual pairs lie outside both classes. In particular y is positive since otherwise e^2 < 0.57^2.

Use the original exponents h for phases, with theta=2 pi h/n-pi/2. Write A_j,B_j for the averages of exp(ij theta) on X,Y. The ordered phase bounds and the triangle inequality give, whenever n/8 does not divide j,
$$
|A_j|\le u,\qquad |A_j B_j|\le v,\qquad
u^2\ge (x^2+2R-P)/x^2,\quad v\ge (2xy+2e^2-P)/(2xy),
$$
where u,v are any nonnegative upper bounds satisfying the last two inequalities.

### Using the even frequencies together

Consider u,v below one. Since (u-|A_j|)(1-|B_j|) is nonnegative, we have
$$
|A_j|+u|B_j|\le u+v.
$$
The absolutely convergent cosine series obtained by integrating against the even harmonics is
$$
|\cos\theta|=\frac2\pi\left(1-\sum_{k\ge1}
\frac{2(-1)^k}{4k^2-1}\cos(2k\theta)\right).
$$
The positive weights telescope to one. Those from k=n/16 onward sum to 1/(n/8-1). Bound this entire tail trivially by using one for each modulus. On our half-circle the left side equals cos theta. Averaging over X alone and then adding u times the average over Y gives, with C=0.6366 below (2/pi)(1-1/(n/8-1)),
$$
r=|A_1|\ge L=C(1-u),\qquad r+u|B_1|\ge C(1-v).
$$
But r <= u and r times |B_1| is at most v. Convexity of r+uv/r on [L,u] therefore requires
$$
L\le u,\qquad C(1-v)\le\max(u+v,L+uv/L).
$$

The [rational certificate](../../../scripts/probes/probe_octagon_moments.py) subdivides the unit square, taking upper endpoints for x,y in numerators, lower endpoints in denominators and the largest possible e. Square roots are rounded upward to millionths using integer arithmetic. It discards a box only by the simplex and mass constraints or by failure of a necessary moment inequality. If u or v is too large for the latter test it subdivides further. All 3,285 boxes meeting the initial range test are resolved by depth 13.
