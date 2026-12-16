# Supplemental mathematical proof

Companion to *Arithmetic Classification of Uniform Average Mixing on Open Quantum Spin Chains* (CP523 internally reviewed manuscript candidate, 16 December 2026; seven internal reviews complete). Original manuscript material: CC BY 4.0. Author information is withheld pending confirmation. AI-assisted research; no peer review or new certification is claimed.

## Statement and proof organization

Let $q=N+1\ge3$ be an integer and $A$ the complex adjacency matrix of the unweighted path $P_N$. Set $M_{yx}(t)=|[\exp(itA)]_{yx}|^2$ in dimensionless time $t=g\tau/\hbar$, where $g>0$ is the uniform hopping energy and $\tau$ physical time. Uniform average mixing (UAM) means that there exists one Borel probability law $\mu$ on $\mathbb R$ such that $\int M_{yx}(t)\,d\mu(t)=1/N$ for every ordered pair of sites $x,y$. In particular the choice of $\mu$ precedes and is independent of the choice of both sites. The main result is the equivalence between uniform average mixing under one Borel probability measure on real time and the arithmetic conditions
\[
15\nmid q,\quad 21\nmid q,\quad (6\nmid q\ \text{or}\ q=6).
\]
For every admitted modulus and every real offset $t_0$ and nonzero real algebraic step $\delta$, the same target is realized by a finite probability on $t_0+\delta\mathbb Z_{\ge0}$. The finite representation uses nonnegative weights summing to one and natural-number grid indices; zero weights or repeated indices can be eliminated. The term bound is $m^2+1$ for odd $q$, $m(m+1)+1$ for even $q$, where $m=\lfloor(q-1)/2\rfloor$, equivalently $\lfloor N^2/4\rfloor+1$. The condition is also necessary on any such grid because every finite grid law induces a Borel probability measure. Algebraicity is with respect to the normalized time variable. In the physical case use $t_0\ge0$ and $\delta>0$; no claim about a maximum grid index, optimal support, or minimum waiting time is made.

This supplement contains the full three-branch mathematical proof and exact arithmetic tables, not simply a list of claims or a reference to a program. S1 establishes the spectral reduction, the negative direction, and the common moment framework; S2, S3 and S4 prove full-support phase probability for the remaining odd, odd-three-divisible and even moduli respectively; S5 turns that probability into an exact convex combination on actual time grids. S6 identifies the formal endpoints and the limits of verification. Subsection labels retain the numbering used in the prior proof. Cross-references use their full S-prefix; skipped initial local numbers are intentional for traceability. The detailed branch algebra and tables are intentionally retained from the earlier proof through the present revision rather than replaced with unchecked abbreviated calculations.

### Prior-work lemmas and coverage

The standard path average is Godsil [3], Lemma 4.3, recovered in Kang [5], Proposition S6. Kang's Proposition S9 shows the target is sufficient, Theorem S13 proves that the cosine targets are necessary for every realizing probability, and Corollary S16 excludes a parity collision. Theorem S18 proves that a collision occurs precisely for the union of the three forbidden classes. We invoke this arXiv preprint result for necessity, not as an original lemma. Kang’s earlier preprint [7] proves nonexistence for $P_{11}$ by a dual certificate; that result is not needed as a proof premise here. The positive direction at prime, twice-prime and power-of-two moduli (including finite and absolutely continuous time laws) is also due to Kang, Theorem S24. For these moduli with $q\ge4$, his Lemma S21 shows that the representative phases fill the torus, S22 provides a positive slope density for $1<\lambda<N/(2g_K)$, $g_K=\lfloor(N-1)/2\rfloor$ (Kang’s integer parameter, unrelated to the hopping energy $g$), and S23 gives phase moments on the ray extending from Haar through the target by the factor $\lambda$. Mixing this phase law with Haar with weights $1/\lambda$ and $1-1/\lambda$ gives exactly the target and full support. At $q=3$, direct Haar averaging of the one nonzero representative phase gives UAM. These known cases include $q=6$. We use their full-support phase laws in S5.

For the full positive direction beyond Kang's known families the allowed cases are partitioned exhaustively by parity of $q$ and divisibility by 3: S2 for odd $3\nmid q$, S3 for odd $3\mid q$ with $5,7\nmid q$, and S4 for even $3\nmid q$. Viren [6], Theorems 1.1 and 1.2, establishes $q=9$ and sixteen further moduli $20,25,27,28,33,35,39,40,44,49,50,51,52,55,56,57$ using exact finite sampling certificates on rational times. In these cases his support count is already $\lfloor N^2/4\rfloor+1$; together with Kang's results, Corollary 1.3 covers all $2\le N\le63$. His Proposition 1.4 identifies the failure of the phase ramp at $q=9$, and Proposition 3.7 establishes smooth compactly supported time densities for the certified cases. Our unrestricted positive direction addresses the mathematical statement of his Conjecture 1.5, with a different full-support phase construction and a prescribed-grid conclusion for every admitted modulus. Neither finite-support existence nor the relative-interior technique is being claimed as new in itself (Kang's Theorem S24; Viren's Propositions 3.5–3.7). No priority claim is made for overlapping finite cases.

## S1. Spectral reduction, Fourier correction, and short-relation localization
### S1.1. Sine spectrum and the necessary and sufficient moment target

Use one-based indices $1\le x,r\le q-1=N$; Lean uses zero-based Fin N, so $r$ here is r.val+1 there. Write $\theta_r=2\cos(r\pi/q)$, $v_r(x)=\sqrt{2/q}\sin(rx\pi/q)$, $E_r=v_rv_r^{\mathsf T}$, and let $S$ be the reversal matrix. Extend each sine wave to $x=0,q$ by zero. The identity $\sin((x-1)r\pi/q)+\sin((x+1)r\pi/q)=2\cos(r\pi/q)\sin(xr\pi/q)$ proves the adjacency eigenvalue equation, including the endpoints. The eigenvalues are distinct by strict decrease of cosine on $(0,\pi)$. The real symmetric adjacency matrix has mutually orthogonal eigenvectors, and $\sum_{x=1}^{q-1}\cos(2rx\pi/q)=-1$ by the finite geometric sum, so each unnormalized sine vector has squared norm $q/2$. Thus $E_r$ are the orthogonal spectral projectors, $\sum_r E_r=I$, and $\sum_r(-1)^{r-1}E_r=S$ since $v_r(q-x)=(-1)^{r-1}v_r(x)$.

For arbitrary real time the propagator is $\sum_r e^{it\theta_r}E_r$. Expanding the squared modulus gives the entrywise matrix identity

    M(t) = sum_{r,s} cos((theta_r−theta_s)t) E_r∘E_s
         = D0 + 2 sum_{r<s} cos((theta_r−theta_s)t) E_r∘E_s,
    D0 = sum_r E_r∘E_r.

To compute D0, use $4\sin^2 a\sin^2 b=2(\sin^2 a+\sin^2 b)-\sin^2(a+b)-\sin^2(a-b)$. For an integer $k$, $\sum_{r=1}^{q-1}\sin^2(rk\pi/q)$ is $q/2$ if $q\nmid k$, zero otherwise (by the same geometric sum). Hence the two subtracted sums at $k=x+y$ and $k=x-y$ equal $q/2$ except when $x=q-y$ and $x=y$, respectively. Including the factor $(2/q)^2$ from the projectors yields

    D0_xy = (2 + 1_{x=y} + 1_{x=q−y})/(2q).

In particular $D_0=(2J+I+S)/(2q)$, the standard path average of Godsil [3]. For a real Borel probability $\mu$, the bounded continuous functions $\cos(t(\theta_r-\theta_s))$ are integrable. Put $y_{rs}=\int\cos(t(\theta_r-\theta_s))\,d\mu(t)$. Then $y_{rr}=1$, $y_{rs}=y_{sr}$, and $y_{q-r,q-s}=y_{rs}$ by cosine evenness and $\theta_{q-r}=-\theta_r$. Define the target

    y*_{rs} = (q/N) 1_{r=s} − (1+(-1)^(r−1)(-1)^(s−1))/(2N).

This gives 1 on the diagonal, −1/N between distinct modes of equal parity, and 0 otherwise. The parity projectors are $(I+S)/2$ and $(I-S)/2$, whose entrywise squares sum to $(I+S)/2$. Therefore substituting the target into the full double sum gives
$ (q/N)D_0-(I+S)/(2N)=J/N$.

For necessity, we reproduce the folded-cosine route of the frozen proof, rather than assume that all unfurled projector products are linearly independent. This recovers the conclusion of Kang [5], Theorem S13 (whose proof uses the reflection-orbit affine space). Suppose that the actual mean transition matrix is $J/N$, and let $D_{rs}=y_{rs}-y^*_{rs}$. Both arrays are symmetric and invariant under simultaneous spectral reflection. Subtraction gives $\sum_{r,s}D_{rs}E_r(x,y)E_s(x,y)=0$. For each ordered pair put

    a=|r−s|, b=min(r+s,2q−r−s), 0<=a<b<=q,
    C_a(x)=cos(a x pi/q), x=0,...,q.

The product-to-sum identity, including $\cos((2q-b)x\pi/q)=\cos(bx\pi/q)$ at integer $x$, shows that $C_a(x)-C_b(x)=2\sin(rx\pi/q)\sin(sx\pi/q)$. Multiply the transition identity by $q^2$ to obtain

    sum_{r,s} D_{rs}(C_a(x)−C_b(x))(C_a(y)−C_b(y))=0.

The identity also holds whenever $x$ or $y$ is 0 or $q$, since the sine waves vanish there. Let $e_a$ be the coordinate unit vector indexed by $a\in\{0,\dots,q\}$ and form the coefficient matrix
$L=\sum_{r,s}D_{rs}(e_a-e_b)(e_a-e_b)^{\mathsf T}$.
The preceding identity says $CLC^{\mathsf T}=0$ for the matrix $C=(C_a(x))_{x,a=0}^q$. Since $C_a(x)=T_a(\cos(x\pi/q))$ with the Chebyshev polynomial $T_a$ of degree $a$, the columns are evaluations of a polynomial basis at $q+1$ distinct real nodes. A polynomial of degree at most $q$ vanishing on all nodes is zero, so $C$ is invertible and $L=0$.

For a fixed edge $(a,b)$ with $a<b$, its off-diagonal entry is $L_{ab}=-\sum_{(r,s): (a,b)=(|r-s|,\min(r+s,2q-r-s))}D_{rs}$. No other edge contributes to this entry. For $r\le s$ the two equations $s-r=a$ and $r+s=b$ or $2q-b$ determine the pair up to simultaneous reflection and interchange. Thus each fiber is exactly one orbit of these symmetries, and $D$ is constant on it. Each realized edge has a nonempty fiber; hence $0=L_{ab}=-|\mathrm{fiber}(a,b)|D_{rs}$ forces $D_{rs}=0$. This proves necessity for every Borel probability, not only for symmetrical, finite, or absolutely continuous time laws. (The diagonal also lies in the folded system, though it was already fixed by normalization.)

The corresponding frozen declarations are Spectrum.adjacency\_sine, wave\_norm, sine\_square, evolution\_entry, diagonal\_ensemble, projector\_sum, signed\_projector\_sum, mixing\_expansion and target\_uniform; PathNecessityLinear.uniform\_linear\_constraints; PathNecessityFiber.gap\_fiber and gap\_fiber\_constant; PathNecessityCosine.cosine\_tensor\_coefficients and laplacian\_edge\_recovery; PathNecessityFolded.folded\_uniqueness; and PathNecessityPhysical's uniform\_forces\_coherence (module-qualified locations in S6). The direct spectral sum above and the finite trigonometric induction in Lean prove the same identities by different elementary steps.

### S1.2. Incompatible frequency coincidences

If $r<s$ and $u<v$ give $\theta_r-\theta_s=\theta_u-\theta_v$ but different parities of the differences $s-r$ and $v-u$, the single integral at their common frequency is forced to be both $-1/N$ and zero. Here are explicit witnesses matching the frozen negative-branch proof, written in one-based indices.

* $q=6h$, $h\ge2$: choose $k=1$ if $h$ is even and $k=2$ otherwise. Then $1\le k\le h$ and $h+k$ is odd. The identity $\cos x-\cos(x+\pi/3)=\cos(\pi/3-x)$ at $x=k\pi/q$ gives $\theta_k-\theta_{2h+k}=\theta_{2h-k}-\theta_{3h}$, since $\theta_{3h}=0$. Both pairs are within the path's modes, and their differences $2h$ and $h+k$ have opposite parity. This proof requires $h\ge2$ and does not rule out $q=6$.
* $q=15k$ with $k$ odd: the fifth-root sum gives $\cos(\pi/5)-\cos(2\pi/5)=1/2$. Applying the cosine-third identity at $2\pi/15$ gives
  $\theta_{2k}-\theta_{7k}=2\cos(\pi/5)=1+2\cos(2\pi/5)=\theta_{5k}-\theta_{9k}$.
  The index differences $5k$ and $4k$ have opposite parity.
* $q=21k$ with $k$ odd: the seventh-root sum gives $\cos(\pi/7)-\cos(2\pi/7)+\cos(3\pi/7)=1/2$.
  Consequently $\theta_{3k}-\theta_{7k}=2\cos(\pi/7)-1=2\cos(2\pi/7)-2\cos(3\pi/7)=\theta_{6k}-\theta_{9k}$. The differences $4k$ and $3k$ have opposite parity.

The fifth- and seventh-root identities follow by taking real parts of $1+\sum_{j=1}^{p-1}\exp(2\pi ij/p)=0$ and using $\cos(\pi-x)=-\cos x$. If $q$ is a multiple of 15 or 21 with even cofactor, then $6\mid q$ and $q>6$, already covered. Therefore UAM implies the three arithmetic conditions. The witness indices for the odd cofactors differ from those in Kang's Theorem S18; these are alternative representatives of the same known obstruction. Kang also establishes the converse classification of which moduli contain a parity collision. The frozen necessity chain needs only the implication from a forbidden modulus to a collision, then impossibility. The absence of collisions is not itself a positivity proof; the all-moduli sufficiency argument follows in S2–S5.

### S1.3. Fourier correction

The relevant compact phase groups are the closures of the real energy flow; their annihilator lattices are exactly the integer spectral relations. A real character cosine has Haar mean zero and squared norm 1/2 if its frequency is nonzero; distinct frequency classes modulo sign are orthogonal. Indeed the identity $C_vC_w=(\Re\chi_{v+w}+\Re\chi_{v-w})/2$ gives the Gram matrix, with $\int C_v^2=1/2$ because a nonzero real frequency has nonzero double. Thus for a real nonnegative Fourier polynomial F, its actual mean Z\_H and actual moments M\_v, a scalar T>0, and target y\_v, the polynomial

    f=[F+(T−Z_H)+2 sum_v(T y_v−M_v) Re chi_v]/T

has mass one: its unnormalized integral is Z\_H+T−Z\_H=T. For the moment at w, the unnormalized integral is M\_w+2(T y\_w−M\_w)/2=T y\_w. Pointwise the unnormalized polynomial is bounded below by T−Z\_H−2 sum\_v |T y\_v−M\_v| since F>=0 and |Re chi\_v|<=1. Hence T−Z\_H>2 sum\_v |T y\_v−M\_v| suffices for strict positivity. These are precisely the algebraic identities of PathUAM.Correction.correction\_spec; its hypotheses on integration and character orthogonality must be discharged separately. Stronger pointwise lower bounds on the correction may be used instead, as in q=33 below. Full support is sufficient for this relative-interior argument; it is not necessary for existence of a time law.

### S1.4. Short-relation localization

We give an explicit justification of the localization step used in the three proof parts. A finite signed rational root array of zero evaluation is partitioned by successively removing nonempty vanishing subsets minimal under inclusion with the original coefficients. This process preserves the original weights; no coefficient is split and the supports are disjoint. For each minimal subset the Conway–Jones theorem (signed rational version [8]; see also Lenstra [9], Theorem 2.6) says its reduced order d is squarefree and its support cardinality is >=2+sum\_{p|d}(p−2). All exponents are in a single coset of the subgroup of order d. In the odd case use the cyclic group Z/q directly. In the even case put zeta=exp(pi i/q). Exponents ±r, 0<r<q/2, are distinct modulo q. Reducing modulo q identifies antipodal roots, absorbing the sign into the integer coefficient. A squarefree reduced order d' in the order-2q group projects to order d=d'/gcd(2,d'), which is odd and squarefree. The support size of each block is unchanged and the factor 2 contributes zero to the Conway–Jones bound. For a coset of order d, choose a representative a and lift its entries as zeta\^a times d-th roots; signs are absorbed exactly. If every block order divides d, every block stays entirely in one d-coset; the restriction of the root array to that coset vanishes after this lift. This applies also if the original choice of minimal partition was not invariant under inversion. Reflection on cosets then follows from inversion symmetry of the *whole* array. A stable odd-order coset in Z/q contains exactly one solution of 2x=0, since multiplication by two is bijective on its odd-order subgroup. The fixed point is 0 in the odd case, and either 0 or q/2 in the even case. Both are absent from the positive-mode spectral array. In an even central lift, the common factors at the two fixed points are respectively 1 and i; the corresponding coefficient arrays obey A(−x)=A(x) and A(−x)=−A(x). Noncentral cosets are paired with their inverse and have equal absolute weight. Complete prime cycles are forced by irreducibility of Phi\_p. Pure cycles of distinct prime orders intersect in at most one point, while two cosets of the same order coincide or are disjoint. These facts justify the pure-cycle pairing and central reduction used below. Support cardinality is always bounded above by absolute coefficient weight, and root absolute weight is twice spectral L1 weight. In the mixed case the relevant orders are read off from the Conway–Jones inequality and the total budget 20; the detailed partitions and multiplicities are established in the corresponding parts. This lemma does not assume symmetry of the minimal partition.

## S2. Odd q coprime to 3
### S2.2. Spectral moments and polynomial density

For odd q put alpha\_j=2cos(2 pi j/q), 1<=j<=m, the energy at mode 2j; the energy at mode q−2j is −alpha\_j. These alpha\_j need not be positive. Let H be the closure of t alpha modulo 2 pi and h its normalized Haar measure. Put z\_j=exp(i phi\_j). The integral relation lattice is Lambda={c in Z\^m: c dot alpha=0}. The character chi\_c=z\^c has Haar integral 1 if c in Lambda and 0 otherwise, by translation invariance and density. Write |c|=sum |c\_j| and Q(c)=sum c\_j (length and charge).

It suffices to realize the moments

    E Re(z_i conjugate(z_j))=−1/(2m), i<j;
    E Re(z_i z_j)=0, i<=j.

By the path sine eigenvectors the Cesaro mean is D0=(2J+I+S)/(2q), where S is reflection. The two parity projector sums are (I+S)/2 and (I−S)/2. The sum of their entrywise squares is (I+S)/2. Substitution of these moments into the spectral expansion of M yields D0−((I+S)/2−D0)/N=J/N. This is the established spectral identity in Kang. The complete target index set is V={e\_i−e\_j:i<j} union {e\_i+e\_j:i<=j}, of size m².

Use the nonnegative polynomial F=(100−60X+7X²)² with X=|sum z\_j|²/m. Denote independent-circle Haar integration by E\_\*, and set Z=E\_\* F, Y=E\_\* XF. The exact moments E\_\* X\^k=(k!)²/m\^k [t\^k](sum\_{j=0}\^k t\^j/(j!)²)\^m follow by equating occupancies in the two multinomial expansions. Equivalently the unnormalized counts C(m,k)=m\^k E\_\* X\^k satisfy C(m,0)=1, C(0,k)=0 for k>0, and C(m+1,k)=sum\_{a=0}\^k binom(k,a)\^2 C(m,k−a), by choosing the occupancy a in the last coordinate on each side. This is the recurrence in FreeMoments.count0 through count5. For k=0,...,5 the normalized counts are respectively

    1, 1, 2−1/m, 6−9/m+4/m²,
    24−72/m+82/m²−33/m³,
    120−600/m+1250/m²−1225/m³+456/m^4.

Thus

    Z=(4136m³−968m²+658m−1617)/m³,
    Y=(1720m^4−1920m³+12370m²−32305m+22344)/m^4,
    (m+1)Z−2mY=3(m−1)T(m)/m³,
    T(m)=232m³+2568m²−5782m+15435.

For m>=3, T>=232m³ (substitute m=3+x and expand T−232m³), 3000<Z<4210. More explicitly, for x=m−3>=0 the numerators of Z−3000 and 4210−Z after multiplication by m³ are respectively 1136x³+9256x²+25522x+22317 and 74x³+1634x²+7148x+10353. Both are positive. By permutation symmetry and global rotation invariance of the independent density F/Z, its distinct conjugate moments are (Y/Z−1)/(m−1), and all ordinary products vanish. Put tau=(m−1)Z/[2m(Z−Y)], so 0<tau<1: the displayed positive gap gives 2m(Z−Y)>(m−1)Z>0. Equivalently, writing T0=Z/tau=2m(Z−Y)/(m−1), the independent target identity is M\^\*\_v=T0 y\_v. Then tau F/Z+(1−tau) realizes exactly the target under E\_\*. The available unnormalized slack is G=Z(1−tau)/tau=3T(m)/m³>=696. The small prime case q=5 follows from Kang; the rest of this proof assumes m>=3.

### S2.3. Classification of the short relations that matter

We give the details because a bound on only the number of prime factors would not suffice. A relation c yields a symmetric integer array on Z/qZ, with coefficients c\_j at j and −j (the same coefficient at both positions) and zero at 0, vanishing when evaluated at the primitive q-th root zeta. Its total absolute weight is 2|c| and its support size is at most 2|c|. We classify relations of even length <=10 and charge 0 or ±2. For the oriented target list used in the error sum, only charge 0 or +2 contributes: the −2 cases are their sign reversals and have zero cost in that convention. The full radius-ten relation set used before filtering includes other charges and lengths.

#### S2.3.1. Minimal support decomposition

Use the signed rational version of the Conway–Jones bound: a minimal vanishing relation on distinct roots with reduced exponent d has d squarefree and support length at least 2+sum\_{p|d}(p−2). Here minimal means that no proper nonempty subset, with its original coefficients, vanishes. Repeatedly remove minimal vanishing subsets; the resulting supports are disjoint. Each block is contained in a coset of the subgroup of order d. A block with prime reduced exponent is a full prime cycle with constant nonzero coefficient, by irreducibility of Phi\_p. The prime factors of d divide q and hence are >=5.

In particular, no nonzero relation of length <=4 exists (without a parity or charge restriction): its root support would be at most 8, allowing at most one block; a mixed block needs >=10 roots and a single prime cycle has odd support, impossible by inversion symmetry with zero origin. Thus V consists of nontrivial characters distinct up to inversion modulo Lambda; the Haar cosines are orthogonal, with squared norm 1/2.

In the range of support <=20, the only possible composite reduced exponents are

    35, 55, 65, 85, 77, 91, 385.

This follows directly from the support bound: the two-prime lower bound is p+r−2, giving p+r<=22 with distinct primes >=5; the three-prime bound is p+r+s−4, giving p+r+s<=24. The latter permits only 5,7,11 (5+7+13=25). Four primes already require at least 5+7+11+13−6=30 entries. Reduced order one cannot yield a nonempty vanishing array on distinct roots with a single nonzero term.

#### S2.3.2. Pure prime-cycle relations

If all minimal blocks are prime cycles, there are at most four of them. Inversion sends each prime coset to a disjoint coset of the same subgroup, because an inversion-invariant coset in an odd cyclic group would contain 0, which is forbidden. The inverted cycle must coincide with another cycle of the same prime: otherwise it meets every other block of a different prime in at most one root and every block of the same prime in zero roots, and at most three intersections cannot cover >=5 roots. Symmetry then forces the equal coefficients on the paired cycles.

An inverse pair of p-cycles of coefficient A contributes p|A| to spectral length and pA to charge. Even length <=10 and charge 0 or ±2 therefore require exactly two inverse pairs of 5-cycles with coefficients +1 and −1: a lone pair of weight-one coefficient has odd length, a doubled 5-cycle has charge ±10, and combining different primes costs at least 12. This is Type I. There are P=(q/5−1)/2=(m−2)/5 noncentral pairs of 5-cosets when 5|q, and at most P(P−1)<=m²/25 ordered choices. Each relation has five +1 and five −1 entries. If 5 does not divide q, there are no such relations.

#### S2.3.3. Mixed reduced exponents other than 35 and 385

For d in {55,65,85,77,91} a mixed block has at least 14 roots. There can be only one. Its support lies in a central coset: if not, inversion would require >=14 more roots in its disjoint inverse coset. The only possible remaining block is one 5-cycle (when d=55), necessarily inside the central subgroup; outside it inversion could not be supplied. Thus the whole array is supported on the subgroup of order d.

For d=pr, CRT coordinates identify the kernel of rational root evaluation with the additive arrays A\_ij=a\_i+b\_j. Indeed row-constant and column-constant arrays vanish by prime cycles, and their combined dimension p+r−1 equals pr−phi(pr). With zero origin choose a0=b0=0. Inversion gives a\_i=a\_−i and b\_j=b\_−j. If one axis is identically zero the array is pure cycles, already counted. Otherwise let u,v be the even counts of nonzero a\_i,b\_j. The support size is at least u(r−v)+(p−u)v. The only even choices with this bound <=20 are:

| p,r | (u,v,baseline) |
|---|---|
| 5,11 | (4,8,20), (4,10,14) |
| 5,13 | (4,12,16) |
| 5,17 | (4,16,20) |
| 7,11 | (6,10,16) |
| 7,13 | (6,12,18) |

In all cases at most one cell of the matrix of paired nonzero row and column indices could have a nonzero sum: such a cell costs four support entries beyond the listed baseline, and the smallest baseline is fourteen. But a matrix of additive sums on at least 2x2 indices cannot have exactly one nonzero cell, by the rectangle identity. Therefore all intersections vanish. The nonzero a\_i are a common A and the nonzero b\_j are −A. The length is baseline\*|A|/2, so |A|=1. In the full-axis cases the length is (p+r−2)/2 and charge ±(r−p)/2. Only d=77 gives even length and allowed charge: length 8, charge ±2, five positive and three negative entries (choose orientation for charge +2). Call this Type II. For d=55 the partial-axis case u=4,v=8 gives length 10, charge ±2, six positive and four negative entries for charge +2, with five possibilities for the omitted nonzero column pair. Call this Type III. There are no other relevant relations in this case.

#### S2.3.4. The conductor 35

If some mixed block has d=35, no block of any other mixed conductor or prime >=11 can coexist (minimum total support would exceed 20). All blocks lie in cosets of the subgroup of order 35. Group them by coset. The restriction to each coset vanishes, and inversion exchanges noncentral cosets. Each occupied noncentral inverse pair has spectral length at least 5; its length and charge are the absolute weight and signed sum of the 5x7 additive array in one coset. The central array also has length at least 5 by the unrestricted short-support argument of S2.3.1. Hence at most two components (one central or one inverse coset pair counts as a component) occur.

If two components occur, both have length 5. A noncentral length-5 array is a pure 5-cycle: its support is at most five, so a minimal block is a complete 5-cycle with coefficient of magnitude one. A central length-5 array has charge ±5 (pure 5-cycle pair) or ±1 (axis difference), as verified below. The only allowed combined charge is zero, from opposite 5-cycle pairs, which is Type I. If a single noncentral component occurs, an additive array with one axis constant consists of pure cycles, giving only Type I. For both axes nonconstant, choose the most frequent row value as zero. If its multiplicity were <=3, each column would have >=2 nonzero entries and total support >=14. Hence four rows are zero and one row is A!=0. Each of the seven columns has at least one nonzero; a column value −A costs four nonzero entries, while a value other than 0 or −A costs five. The support limit 10 forces exactly one column with value −A, all others zero. The ten nonzero entries must be ±1, as the length is <=10. This gives length 10, charge ±2, and six positives and four negatives for charge +2. There are 5\*7=35 choices per noncentral inverse pair, with (q/35−1)/2 such pairs, at most m in total. Call this Type IV.

It remains to classify the central symmetric 5x7 array. Its independent coordinate values are

    a1,a2,b1,b2,b3, and two copies of each a_i+b_j (i=1,2; j=1,2,3).

Here a0=b0=0; a1,a2,b1,b2,b3 are integer axis values; the other axis values follow by inversion. The length is

    L=|a1|+|a2|+sum_j (|b_j|+2|a1+b_j|+2|a2+b_j|),

and charge Q=7(a1+a2)+5 sum b\_j. We need L<=10. If a1!=a2, their difference is <=1 in absolute value by L>=6|a1−a2|. Up to permutation and global sign the only possible unequal pair is (0,1): if consecutive entries are u,u+1 with both of the same nonzero sign, each column costs at least 2+min(|u|,|u+1|), so L>=12. This column bound follows from |u+b|+|u+1+b|=1+2 dist(b,[−u−1,−u]) and the triangle inequality for |b|. For a=(0,1) each column b is 0 (cost 2) or −1 (cost 3); any other value costs >=7, incompatible with L<=10. With k entries −1 the length is 7+k and charge 7−5k. Even length and allowed charge require k=1, giving six possibilities (two row choices and three column choices) of length 8, charge +2, five +1 and three −1. Include the negatives for charge −2. Call this Type V.

If a1=a2=A then L>=5|A| so |A|<=2. For A=0, L=5 sum|b|, giving the pure cycles of Type I and the length-5 charge ±5. For A=1 up to global sign, each column costs |b|+4|1+b|; the baseline is 1 at b=−1. The only options within the total budget are all b=−1 (length 5, charge −1), one b=0 (length 8, charge 4), or one b=−2 (length 10, charge −6). None of these has even length and allowed charge. For A=2 all b=−2, with length 10 and charge −2; its negative has three +2 entries and two −2 entries. This is Type VI, one for each charge sign. These arguments also establish the length-5 classification used for two components. The companion checker exhaustively enumerates the five integer axes with l1 norm <=10, which is a necessary bound as the axis values are themselves among the coordinates; it independently confirms all 20 relevant central arrays and the length-5 cases.

#### S2.3.5. Excluding the three-prime reduced exponent 385

The Conway–Jones bound for 5\*7\*11 is 19; inversion forces even support, and weight <=20 forces exactly 20 entries, each +1 or −1. This is a single minimal block in the central subgroup. Write its CRT array as eleven 5x7 slices indexed by the 11-coordinate. Evaluating each slice at the primitive 35-root gives eleven elements of Q(zeta\_35) that must all be equal, since Phi\_11 is irreducible over Q(zeta\_35) (the field degree ratio is 10). The common value is nonzero: otherwise every nonempty slice vanishes and minimality forces at most one nonempty slice, contradicting reduced exponent 385. Each slice is nonempty; since total support is 20, at least two are singletons. The common value is therefore ± a 35th root of unity. Inversion pairs the slice evaluations by conjugation, so the common value is real, necessarily ±1. Multiply all signs to make it +1. Every singleton is then +1 at the origin of its 35-slice.

A nonsingleton slice representing 1 must have at least four entries: subtracting the origin produces a nonzero vanishing relation on at most one additional root, and the minimum support is five. The central slice has zero origin and even support by inversion. Counting the nine support entries in excess of eleven singletons leaves only two configurations: (a) central slice with four entries, plus one inverse pair of slices of four entries; (b) central slice with ten entries and all other slices singleton. In case (a) each exceptional slice minus the origin is a five-term relation, so it is a 5-cycle through the origin and all its coordinates are in the subgroup of order 5. This would restrict the whole conductor to 55, a contradiction.

In case (b), subtract the origin in the central 35-slice. The result is an additive array A\_ij=a\_i+b\_j with a0=0,b0=−1. Inversion pairs the axes. Since every entry is 0 or ±1, the two other independent a values belong to {0,1,2} and the three other independent b values to {−1,0,1}. The nonorigin half-weight would have to be 5, namely

    |a1−1|+|a2−1|+sum_j (|b_j|+2|a1+b_j|+2|a2+b_j|)=5.

This is impossible. If an a is 2, all b must be −1 and the left side is >=10. Otherwise a1,a2 in {0,1}. If both are zero the weight is 2+5k; if one is one and one zero each column costs at least two, and the axis contribution is one, giving >=7. If both are one, b=1 is excluded by the entry bound |a\_i+b\_j|<=1; each b is then −1 or 0, of cost one or four, giving 3+3k (k is a nonnegative integer). None is 5. The checker independently tests all 243 parameter tuples. This excludes reduced exponent 385 entirely in the relevant even-length range.

The six types above exhaust all relevant relations. Note that the classification is for length <=10 and charge 0 or ±2, not for all cyclotomic relations, and uses signed coefficients. In the frozen proof, ConductorInventory and Cyclic385 exclude the unwanted reduced conductors; RelationCoverage.exhaustive covers every nonzero relation satisfying OddSupport.Relevant (length <=10, even, charge 0 or +2). PartI.count\_I through count\_VI give bounds on the actual covered sets in a single ambient modulus, not independent counts over different moduli. The charge-negative copies are not included in those positive-oriented counts.

### S2.4. Positivity after Fourier correction

Write Fhat(u) for the real Fourier coefficient of F on the independent torus. It is zero unless Q(u)=0 and |u|<=8. Let

    E0=E_h F−Z,
    E_v=E_h(F Re chi_v)−E_*(F Re chi_v).

By Fourier expansion and Haar orthogonality these are the sums of Fhat(c) and Fhat(c−v), respectively, over nonzero c in Lambda. Inversion symmetry ensures the expectation of the cosine equals the real character expectation. Only the just-classified lengths and charges can contribute. All charge-zero nonzero relations listed have length 10, so E0=0. On H define

    f=tau F/Z+(1−tau)−(tau/Z) E0−(2tau/Z) sum_{v in V} E_v Re chi_v.

This has mass one and the exact target moments by cosine orthogonality. It suffices to prove E=|E0|+2 sum |E\_v| < G. All estimates below count absolute contributions before summing, hence remain valid even if cancellations occur or some types are overcounted.

For balanced u of length 2h, the coefficient of X\^j is

    (j!)²/m^j sum_{l_i>=0,sum l_i=j−h} prod_i 1/[(u_i^++l_i)!(u_i^−+l_i)!].

Consequently, using F=10000−12000X+5000X²−840X³+49X\^4, the coefficient satisfies |Fhat(u)|<=58464/m³ for h=3, and <=28224/m\^4 for h=4. For h>4 it is zero. These follow by bounding the number of occupancy vectors by m\^(j−h) (each occupancy vector has at least one ordered realization) and the individual reciprocal factorial products by one. For h=3 the two surviving terms contribute 840(3!)²/m³ and 49(4!)²/m³, totaling 58464/m³; for h=4 only 49(4!)²/m\^4=28224/m\^4 survives.

For a length-10 relation, cancellation of both units of v is required, since |c−v|=|c|+2−2k with k the number of canceled signed units. For a length-8 relation, at least one unit must cancel. In the cost estimate the absolute values can first be taken per relation and summed, giving an upper bound on the absolute value of each actual coefficient deviation. Type I has at most 25 oriented difference choices per relation, <=m²/25 relations counting both signs. Its contribution to E is <=56448/m². For Type II, a charge +2 length-8 relation with five positives and three negatives can cancel both units at ten distinct positive pairs, or one unit at at most 5m other pairs; the negative charge cannot contribute to our positive-sum orientation. Its E contribution is <=2(10\*58464/m³+5m\*28224/m\^4)=1451520/m³. Type V has six such relations, so <=8709120/m³. Type III has five charge +2 relations of length 10 with six positive entries, each allowing at most 15 pairs, contributing <=4233600/m\^4. Type IV has <=m charge +2 relations of the same pattern, contributing <=846720/m³. Type VI permits at most six positive pairs including repeats (three +2 coordinates), contributing <=338688/m\^4. Thus, uniformly,

    E <= 56448/m² + 11007360/m³ + 4572288/m^4.

When 35 does not divide q, only Types I, II, III remain, giving

    E <= 56448/m² + 1451520/m³ + 4233600/m^4.

For q>=55 with 35 not dividing q, m>=27, and the last bound is at most 3132416/19683<160. For 35|q with q!=35, coprimality to six implies q>=175 and m>=87; the full bound is at most 17153920/707281<25. For q<55 other than 35 no mixed conductor is possible, and the only pure contribution can occur at q=25 (m=12); it is <=392 by the generic bound. The frozen q=25 certificate also gives the exact budget: its lattice is parametrized by two independent coefficients on disjoint five-coordinate supports, with two remaining coordinates identically zero. Its scaled mass is 84166740/12\^4=2337965/576=Z, its normalizer is T0=190919/36, and its scaled difference coefficients are −4553832 (25 cross-support pairs) and −4582056 (all other 41 difference pairs). All ordinary coefficients vanish. Dividing the coefficients by 12\^4 and subtracting the independent target −T0/24 gives an error of 49/36 on each cross-support pair and zero elsewhere. Thus E=1225/18 and T0−Z−E=677539/576>0, as certified by Q25.exact\_margin. The uniform Part I proof may use the coarser generic bound instead.

For q=35 there is only the central array; the exact finite coefficient sum is

    E = 31239432/83521 < 375,
    G = 5397327/4913 > 1098.

The frozen Q35Relations.shortAxes table contains 73 distinct radius-ten axis tuples including zero (not just the relevant vectors). Its kernel and axis-bound declarations cover every spectral relation of length <=10. Filtering the nonzero table as above leaves 6 charge-zero length-ten vectors, 6 of each charge sign at length eight, and 1 of each charge sign at length ten: 20 in the sign-symmetric convention, 13 in the charge-0/+2 convention. For each of the 289 target characters, sum its scaled coefficient deviations over the nonzero relation set before taking its absolute value; then sum over the targets with factor two, also including the mass error. Q35Mixing's total\_error\_exact and exact\_error give precisely the displayed integer numerator and denominator 17\^4=83521. Its strict reserve is G−E=60515127/83521>0. These are exact archived kernel-certified arithmetic results, not numerical tolerances; the original full coefficient enumeration was not rerun during this review. Consequently E<=849/2<696<=G in all cases q>=7. The density f is strictly positive on H and realizes the desired moments. In fact f>1/50 in this branch: since T0=Z+G, the same estimate is f>= (G−E)/(Z+G). With G>=696, E<=849/2, Z<4210 this is at least (696−849/2)/(4210+696)=543/9812>1/50; the ratio (G−849/2)/(4210+G) increases with G. This bound concerns this constructed S2 density only. This completes the phase-group proof.


## S3. Odd q divisible by 3 and coprime to 35
### S3.2. Phase torus and required moments
For odd q, put m=(q−1)/2 and alpha\_j=2 cos(2 pi j/q), j=1,...,m. The physical energies consist of alpha\_j at even mode 2j and −alpha\_j at odd mode q−2j. Let H be the compact subgroup closure of t alpha modulo 2 pi, h its Haar probability, and z\_j=exp(i phi\_j). The relation lattice Lambda={c integer: c dot alpha=0} is the annihilator of H. For the character chi\_c=z\^c, E\_h chi\_c=1 if c in Lambda and zero otherwise.

The needed moments are E Re(z\_i conjugate(z\_j))=−1/(2m) for i<j, and E Re(z\_i z\_j)=0 for i<=j. These yield the target equal-parity coherence −1/N and opposite-parity coherence zero. The known spectral projector identity D0=(2J+I+S)/(2q), where S is reflection, and the squared parity projectors sum (I+S)/2 give D0−[(I+S)/2−D0]/N=J/N. Let V\_index consist of the m² characters e\_i−e\_j (i<j), e\_i+e\_j (i<=j). Write |c| for its l1 length and Q(c)=sum c\_i for its charge.

### S3.3. A model that retains every relation coming from three
Put b=(q/3−1)/2, so m=3b+1. In Z/qZ the subgroup {0,q/3,2q/3} has order three. Pair each noncentral coset with its inverse; no noncentral coset is fixed by inversion, since q is odd. Each coset pair gives three distinct coordinates among the alpha\_j, after identifying j and −j. Their energy sum is zero by the three-term geometric sum. The central coset has only the free singleton alpha\_(q/3)=−1 among the nonzero cosine coordinates. Hence H is a subgroup of H\_3, the product of b independent tori z\_1 z\_2 z\_3=1 and one independent circle. H\_3 is only a model: the actual H can have further constraints. Its annihilator Lambda\_3 consists of integer vectors constant on each triple, with zero singleton. Lambda\_3 is contained in Lambda.

Under H\_3 Haar probability, let X=|sum z\_j|²/m and F=(100−60X+7X²)\^2. Define Z=E\_3 F, U=E\_3 F Re(z\_i conjugate(z\_j)) for distinct coordinates in one triple, V=the analogous moment across two distinct triples, and W=the triple-to-singleton moment. For b>=2 these are, with common denominator m\^4:

    Z m^4 = 335016 b^4 + 414504 b^3 + 122490 b² + 126705 b + 2209;
    U m^4 = −8(8154 b³ + 9171 b² + 21603 b − 14243);
    V m^4 = −24(2718 b³ + 1857 b² + 11035 b − 21989);
    W m^4 = −8(8154 b³ + 9171 b² + 21015 b − 13655).

All ordinary-product moments under F are zero: multiplying all coordinates by the same cube root preserves H\_3 and F, but multiplies z\_i z\_j by its square, which is not identically one.

Derivation of the four rational expressions, which can be reproduced by exact coefficient extraction: for one block of n=3 or n=1 coordinates and a marked exponent vector u, define the bivariate polynomial P\_(n,u) with coefficient at x\^a y\^d, a,d<=4, equal to

    sum_(A,B>=0, sum A=a, sum B=d)  1/(prod_i A_i! B_i!)
       * indicator[A−B+u in Lambda_block].

For n=3 the indicator says all three components equal; for n=1 it says the component is zero. The polynomial for all b triples and the singleton is the product of the respective factors. For Z use no marks; for U mark (1,−1,0) in one triple; for V mark (1,0,0) and (−1,0,0) in distinct triples; for W mark (1,0,0) and singleton (−1). A complex character and its inverse have the same real integral. The expectation of X\^k times the marked character is (k!)²/m\^k times the coefficient of x\^k y\^k in that product. Multiply by F's coefficients (10000,−12000,5000,−840,49) and sum k=0,...,4. Expanding the unmarked triple factor P\^b as sum\_(j=0)\^8 binomial(b,j)(P−1)\^j after truncation gives the displayed rational expressions symbolically for all b, not by interpolation. For the marked moments use b−1 or b−2 unmarked factors as appropriate. The frozen TripleMomentModel implements precisely these occupancy atoms and convolutions, with b=e+2 and two specified triple factors in each expression; its Z\_from\_atoms, U\_from\_atoms, V\_from\_atoms and W\_from\_atoms establish the rational identities. TripleActualMoments connects them to the actual phase group after proving the charge-zero relation characterization below.

Let G=−2m V−Z. The constant term G makes the desired common unnormalized conjugate moment V. The differences V−U and V−W are positive for b>=4, as shown by their shifted numerators:

    (V−U)m^4=16(1800b²−5751b+25862),
    (V−W)m^4=16(1800b²−6045b+26156).

The total absolute correction for within-triple and singleton-triple moments is E\_b=6b(2V−U−W), because there are 3b pairs of each type. Direct expansion gives

    G m^4=56376b^4−16632b³+1555686b²−2763441b−1057681,
    E_b m^4=192b(1800b²−5898b+26009).

At b=4+x, the numerator of G−E\_b is

    56376x^4+539784x³+3753414x²+10792767x+2172683,

which is strictly positive for every x>=0. It remains to control the extra relations in Lambda.

### S3.4. Exact classification of the additional short relations
Only even-length c with |c|<=10 and Q(c) in {0,±2} can contribute to E\_h F or E\_h(F Re chi\_v): F has length<=8 and charge zero in Fourier space, and v has length two. For orthogonality of the target cosines we also use the absence of any nonzero even relation of length<=4, regardless of charge.

Represent c as a symmetric signed integer array on Z/qZ, with coefficients c\_j at ±j and zero at 0. Its support and absolute weight are at most 20. Partition its nonzero support into disjoint minimal vanishing subsets with their original coefficients. By the rational signed Conway–Jones theorem (Theorem 5, 1976; see also Lenstra's survey, Theorem 2.6), each subset is contained in a coset of a subgroup of squarefree order d, and the support size is at least 2+sum\_(prime p|d)(p−2). A prime-order subset is a full prime cycle with constant coefficient by cyclotomic irreducibility.

Under gcd(q,35)=1 and 3|q, possible prime factors are 3 and primes>=11. Two distinct primes >=11 would have bound >=22, and a mixed triple of primes has bound >=23. Thus the only mixed conductors are 3r for r=11,13,17,19, with support at least r+1. At most one such block can occur. A pure large-prime cycle cannot occur in any symmetric array here: it cannot be in the central coset (contains 0), and its inverse coset is disjoint and requires at least r additional support entries, exceeding 20. In the absence of a mixed block, every component is a pure 3-cycle, and inversion pairs the disjoint cosets. The relation is then in Lambda\_3. In particular for length<=4 (root support<=8) all relations are in Lambda\_3; a nonzero such vector has length a multiple of 3, so none has even length<=4. This proves the target cosines on H are nontrivial, distinct up to inversion, mutually orthogonal, with squared norms 1/2.

If there is a mixed block, it must lie in the central subgroup of order 3r: otherwise its inverse coset would require another >=r+1 entries. Every remaining block is a 3-cycle. Those outside the central subgroup occur in inverse pairs, and inside are included in the central array. The central array vanishes at the 3r-th primitive root, since each of its constituent blocks vanishes. CRT identifies all such rational arrays on a 3 by r rectangle with additive arrays A\_(i,j)=a\_i+d\_j: row and column constant arrays are in the kernel, and their dimension 3+r−1 equals 3r−phi(3r). Normalizing a\_0=d\_0=0 is valid because the origin coefficient is zero; the axis values are integers. Inversion gives a\_1=a\_2=t and d\_j=d\_(−j). Denote the R=(r−1)/2 independent nonzero d values by d\_1,...,d\_R. The central independent spectral coordinates are exactly

    t, and (d_j,t+d_j,t+d_j) for each j.

If t=0 the array consists only of 3-cycles and lies in Lambda\_3. Otherwise |t|>=1, and central length L=|t|+sum\_j (|d\_j|+2|t+d\_j|)>=(R+1)|t|, forcing |t|=1. By global sign assume t=1. Then each d\_j is in {−2,−1,0,1}, because any other value has cost>=7 while each remaining column costs at least one, R>=5 and total length<=10. At most one outside inverse pair of 3-cycles can be present, of length3 and coefficient sign ±1, since L>=6. The column values (−2,−1,0,1) have respective length contributions (4,1,2,5), and charges (−4,−1,2,5); the initial t contributes one to length and charge. Count the number of each column value. Keeping only even total length<=10 and charge 0 or ±2, including a possible outside triple, gives the following exhaustive table. Counts refer to t=1; sign is selected uniquely to give charge +2 for the actual correction.

| r | central d pattern (permutation) | outside triple sign | total length | charge | count |
|---|---|---|---|---|---|
| 11 | two 0, three −1 | none | 8 | +2 | 10 |
| 11 | one 1, four −1 (two coefficients of magnitude 2) | none | 10 | +2 | 5 |
| 11 | one 0, four −1 | +1 | 10 | +2 | 5 per external triple |
| 13 | one 0, five −1 | none | 8 | −2 | 6 |
| 13 | six −1 | +1 | 10 | −2 | 1 per external triple |
| 17,19 | none | — | — | — | 0 |

For an elementary check of exhaustiveness, write n\_-2,n\_0,n\_1 for the exceptional counts relative to all d=-1. Then L=R+1+3n\_-2+n\_0+4n\_1 and Q=1−R−3n\_-2+3n\_0+6n\_1. For outside triple add 3 to L and ±3 to Q. The constraints are n\_-2+n\_0+n\_1<=R and 3n\_-2+n\_0+4n\_1<=9−R (or <=6−R with outside triple). Substitution of R=5,6,8,9 gives exactly the table. The historical checker enumerated all 332800 individual central arrays for these four R values, with the outside sign options. The frozen Lean statement TripleShortTable.table\_iff instead checks the three exceptional column counts and outside sign by linear integer arithmetic, after localization. TripleMixedCoverage.nonmodel\_shape provides the actual relation-to-table bridge; balanced\_model\_iff excludes all extra charge-zero relations in the required even length range.

The counts above are upper bounds on actual physical relations, not an assumption that each candidate is realized. Once the central column data and the optional outside triple are specified, the folded physical vector is unique: the central and outside pieces have disjoint supports, and the CRT coordinate correspondence fixes each entry. The length-eight cover has 10+6 codes, the length-ten simple cover at most 5b+b codes (allowing all b triple slots, deliberately overcounting the external ones), and the length-ten double cover has 5 codes. In the frozen proof, TripleCountCodes.fits\_unique and extra\_codes give this uniqueness and coverage, and inventory\_counts gives the three cardinal bounds 16, 6b, 5. TripleTargetCounts.target\_counts bounds each within-triple and singleton difference set by 3b, using actual balanced moments rather than assuming independent physical phases.

All extra relations have charge ±2. In particular Z,U,V,W on H agree with those on H\_3, since their Fourier integrands have charge zero. Only ordinary-product target moments need extra corrections. This argument includes arbitrary prime powers and arbitrary combinations of the larger primes; it does not require enumeration for the full q.

### S3.5. Uniform Fourier error bound and positivity
Let E\_v=E\_h(F Re chi\_v) for ordinary-product characters v=e\_i+e\_j. Under H\_3 these are zero. By Fourier expansion, E\_v is the sum of Fhat(c−v) for c in $\Lambda\setminus\Lambda_3$ with charge +2. For balanced u of length 2h, the Fourier coefficient of X\^k is

    (k!)²/m^k sum_(ell>=0,sum ell=k−h) prod_i 1/[(u_i^++ell_i)!(u_i^−+ell_i)!].

Thus |Fhat(u)|<=58464/m³ at h=3, <=28224/m\^4 at h=4, and zero at h>4. The first bound follows by the triangle inequality using −840X³ and 49X\^4, bounding the number of additional single occupancies by m. The second uses only 49X\^4. The table's length-8 relations have five positive unit coefficients, allowing at most ten two-unit cancellation choices of v and at most 5m one-unit choices. There are at most 16 such relations. The length-10 simple relations have six positive unit coefficients, allowing at most fifteen v choices with two-unit cancellation; there are at most 6b of them counting external triples. The five length-10 double relations have two +1 and two +2 entries, allowing at most eight such choices including repeats. It follows that

    E_extra := 2 sum_v |E_v|
       <= 16*2*(10*58464/m³+5m*28224/m^4)
          + 2*6b*15*28224/m^4 + 2*5*8*28224/m^4
       <= 24917760/m³ + 2257920/m^4.

When neither 11 nor 13 divides q, E\_extra=0. When either divides q and q>39, q>=99, so b>=16. For b=16+x the numerator of G−E\_b minus the last upper bound is

    56376x^4+3245832x³+71894502x²+648979023x+1550708831 >0.

Thus for all these q the following is a strictly positive density on H (the sums are over the indicated cosines):

    f = [F+G+2(V−U) sum_within cos+2(V−W) sum_singleton cos
                   −2 sum_ordinary E_v Re chi_v] / (Z+G).

The correction magnitude is at most E\_b+E\_extra<G. The denominator is positive since F>=0 and G>0. Haar orthogonality shows its mass is exactly one and its distinct conjugate moments all equal V/(Z+G)=−1/(2m); its ordinary-product moments vanish. This gives the exact target, with a strict positive floor (not necessarily uniform in q). For q=39, b=6, there are no external triples and the only extra six vectors are the charge +2 sign reversals in the table. The frozen TripleQ39 proof uses the per-relation triangle bound E\_extra<=37618560/130321 rather than the smaller historical exact-error sum. Since G−E\_b=43992161/130321, it certifies G−E\_b−E\_extra>=6373601/130321>0. The earlier exact coefficient calculation reported E\_extra=34231680/130321 and a residual of 9760481/130321; that tighter historical value is not needed for the certified conclusion. The q=39 frozen readout uses six physical cover codes, each with mass residual zero and scaled absolute residual sum 3134880 over the target representatives. The row certificates classify the difference residuals as nonviable and the ordinary residuals by three viable partition types, with scaled absolute coefficients 28224, 122976, 14112. TripleQ39Cost.vector\_cost gives 2\*3134880/19\^4 per relation; TripleQ39Bound.ordinary\_bound and cp341\_difference\_bound transfer the bounds to the actual ordinary and difference errors. For q=33 the separate L1 bound is insufficient, but S3.6 supplies a sharper square-completion bound proving the same density strictly positive.

### S3.6. Small cases
For q=3 the known positive result is in Kang's theorem; Haar on the free phase circle also directly gives the required ordinary moment zero.

For q=9 the real cyclotomic field degree is three, and the four representative cosine indices have the one triple relation. Indeed the real root values span the real field because they contain 1 up to sign (alpha\_3=−1), and the real subfield is spanned by the symmetric sums of powers of zeta. Thus H=H\_3. For auxiliary a=1/7>1/8, choose the triple aligned at a uniform cube root with probability rho=5/21, or a uniform permutation of all three roots otherwise. In the aligned event choose the singleton opposite the common root with probability lambda=3/5, independently uniform otherwise. In the balanced event make the singleton independently uniform. Triple product is one; both distinct within-triple and singleton-to-triple conjugate moments equal −a, since rho−(1−rho)/2=−a and −rho lambda=−a. All ordinary moments vanish by global cube rotation. Mix this auxiliary law with weight 7/8 and Haar with weight 1/8 to realize the exact target −1/8 and 0 with full support. This differs from Viren's finite actual-time certificate; it proves no priority for existence at q=9. It is also an alternative exposition to the frozen Lean route: TripleQ9.uniform\_eight uses the independent polynomial's budget after proving its needed actual coefficients agree with the free coefficients, via short\_sector\_zero and trial\_eq\_free. Both constructions realize the same target.

For q=33 no probability certificate is needed. There are five triples, with sums s\_j=z\_{j,1}+z\_{j,2}+z\_{j,3}, and a singleton z0. Write A\_c=V−U=42107/4096>0 and B\_c=V−W=40931/4096. The two conjugate correction sums in the numerator of f, per triple, equal

    A_c(|s_j|²−3)+2 B_c Re(s_j conjugate(z0))
      = A_c |s_j+(B_c/A_c) z0|²−3A_c−B_c²/A_c.

Hence the combined five-triple correction is bounded below by −5(3A\_c+B\_c²/A\_c), rather than the old separate L1 bound −30(A\_c+B\_c). Exact independent cyclotomic enumeration (134245 free vectors of length at most 10, 352 nonzero short relations) and multinomial coefficient extraction give Z=16555999/4096, U=−1342297/8192, V=−1258083/8192, W=−1339945/8192, G=3573329/4096 and E\_extra=862785/2048. Therefore

    G−5(3A_c+B_c²/A_c)−E_extra = 42831862673/172470272 > 0.

The historical exact calculation checked all 256 target moments and normalization (see verify\_q33\_density.py). The frozen Lean proof uses a different, looser error envelope, TripleQ33Envelope.ordinary\_bound: E\_extra<=1278585/2048. Its 15 cover codes (10 two-column choices and 5 single-column choices) have residual representatives A–E with scaled coefficients 28224, −116928, 14112, 14112, 7056, respectively, and all other residuals are nonviable. For each target x, the maximum of the sums of positive and negative parts over the cover bounds the absolute signed sum over any actual subset. The checked sum of these envelopes is 20457360 in the 16\^4 scaling, giving 2\*20457360/16\^4=1278585/2048. This does not assume equality of candidate and actual relation sets. Substituting this bound into the same square completion gives G−5(3A\_c+B\_c²/A\_c)−1278585/2048=7815681473/172470272>0. TripleQ33Readout.numerator\_pos proves the resulting strict positivity for the actual phase group. Thus the certified conclusion does not require the more precise historical error or the archived LP certificate. The failed earlier separate L1 bound and exploratory polynomial optimization are not counterexamples.


## S4. Even q coprime to 3
### S4.2. Spectral reduction and independent parity groups

The eigenvalues of the adjacency matrix A of P\_N are theta\_r=2 cos(r pi/q), 1<=r<=N, with real projectors E\_r from normalized sine eigenvectors. If y\_rs=E cos((theta\_r−theta\_s)T), the mean mixing matrix is D0+2 sum\_{r<s} y\_rs E\_r∘E\_s. The standard sine sum gives D0=(2J+I+S)/(2q), where S is the reversal matrix. The sum of the two squared parity-projector sums is (I+S)/2. Thus it suffices to realize y\_rs=−1/N for distinct indices of the same parity and zero otherwise. The resulting matrix is D0−[(I+S)/2−D0]/N=J/N. The criterion and its necessity are due to Kang, not new here.

For even q=2h there are h−1 positive modes r=1,...,h−1, their negatives at q−r, and a zero mode at r=h. Let H be the closure of the continuous phase flow of the positive modes. Its integer relation lattice Lambda consists of c with sum c\_r theta\_r=0. Put z\_r=exp(i phi\_r). The character form of Kronecker's theorem says H is precisely the common kernel of the characters in Lambda. The automorphism of Q(zeta), zeta=exp(pi i/q), sending zeta to −zeta (valid since gcd(q+1,2q)=1) sends theta\_r to (−1)\^r theta\_r. Indeed an integer relation and its conjugate under this automorphism give E+O=0 and E−O=0, where E and O are sums on the even and odd index sets. Thus E=O=0, and conversely combining the two sector relations gives an actual relation. The integer relation lattice splits as a direct sum. H, being its annihilator in the character torus, is then the direct product of its two parity phase groups. In Lean EvenParity.signed\_relation uses the equivalent cyclotomic polynomial kernel at zeta and −zeta, and relation\_split and haar\_split give the lattice and character factorization. We construct independent phase laws on these two groups.

In a group of n positive coordinates write b=1 if its parity is that of the zero mode, and b=0 otherwise. Set a=1/N. Required moments are

    E cos phi_i=−b a,
    E cos(2 phi_i)=−a,
    E cos(phi_i+phi_j)=E cos(phi_i−phi_j)=−a for i<j.

Conjugation-symmetric laws have zero sine means. Independence between groups, and the zero cosine means in the b=0 group, make all cross-parity moments zero: for angles from different groups, E exp(i(phi\_i±phi\_j)) factors into the corresponding first moments, one of which is zero. This is the physical factorization used by EvenWeightedMoments.productDensity\_character and cross\_cosine\_zero. Negative modes receive the opposite phase and the zero mode phase zero; hence the listed requirements cover all full spectral pairs. Counting parity sizes gives N>=4n−1 for b=0 and N>=4n+1 for b=1. Indeed if h=2l the group sizes are l (unbiased) and l−1 (biased), and N=4l−1; if h=2l+1 both sizes are l and N=4l+1.

### S4.3. A nonnegative low-degree density and exact independent-circle moments

In one group define C\_i=cos phi\_i, S0=sum C\_i, T2=sum cos(2 phi\_i), X=2(S0+b/2)\^2/n, and

    F=[10000−3707 X+254 X^2−1336 T2/n]^2.

It is nonnegative pointwise. On the full independent torus its Fourier monomials have l1 length <=8. It is permutation-symmetric and invariant under individual sign reversals of the phase angles. Let Z=E\_\*F, U=E\_\*F C\_1 C\_2, D=E\_\*F cos(2 phi\_1), W=E\_\*F C\_1, where E\_\* denotes independent uniform angles. The same U is E\_\*F cos(phi\_1±phi\_2), because the sine product integrates to zero. The following exact formulas are derived by coefficient extraction in verify\_low\_degree.py.

For b=0:

    2 n^3 Z = 121704774 n^3−4750735 n^2+11341862 n−18628995
    n^4 U = −2(9427103 n^3+9607186 n^2−29923359 n+64354710)
    2 n^4 D = −(37705166 n^3+15783578 n^2−43863387 n+51483768)
    W=0.

For b=1:

    4 n^4 Z=243409548 n^4−47209882 n^3+26186325 n^2−7941564 n+16129
    n^4 U=−(18854206 n^3+6845765 n^2−40652319 n+60741814)
    2 n^4 D=−(37705166 n^3+498483 n^2−25384760 n+18516092)
    n^4 W=−(18854206 n^3+5639384 n^2−32204787 n+28870910).

To reproduce these formulas, define a truncated bivariate series B\_j(t,u) whose coefficient at t\^k u\^l is E[C\^k (2C\^2−1)\^l cos(j phi)]/(k!l!), with 0<=k<=8 and 0<=l<=2, C=cos phi and phi uniform. The cosine moments used in it follow from E[C\^k exp(i j phi)]=2\^(−k) binomial(k,(k−j)/2) when k>=j and k−j is even, zero otherwise. The four marked moment series before multiplying by exp(bt/2) are B\_0\^n, B\_0\^(n−2) B\_1\^2, B\_0\^(n−1) B\_2, B\_0\^(n−1) B\_1. Write P(X)=10000−3707X+254X\^2 and B=−1336. Use F=P(X)\^2+2B P(X)T2/n+B\^2 T2\^2/n\^2. For a term X\^j T2\^l extract coefficient t\^(2j)u\^l, multiply by (2j)!l! (2/n)\^j. Symbolic powers of B\_0 are evaluated by the finite binomial expansion in B\_0−1 (weighted degree at least two, weight of u two). This proves the displayed rational formulas for every integer n>=2 rather than fitting finite samples.

Let G=−NU−Z. Exact polynomial expansion with n=2+x gives Z>0, U<0 and, for b=0,1 and all n>=2,

    G−2n(|U−D|+|bU−W|) > 14500000.                 (1)

For this check use the smallest N for the corresponding parity group, 4n−1 or 4n+1, since U<0. To verify the absolute-value inequality, check all four expressions G−2n[s(U−D)+t(bU−W)]−14500000 for s,t in {−1,1}. Each has a positive constant numerator and nonnegative numerator coefficients after shifting n=2+x, and a strictly positive denominator; all eight checks are asserted in the script. Thus the unnormalized density has an absolute correction budget independent of n. These same eight signed polynomial inequalities are EvenBudget.signed\_mm, signed\_mp, signed\_pm and signed\_pp for each bias. The independent Fourier moment identification is a separate statement (EvenMomentIdentification.independent\_mark), and EvenCorrection.base\_cost counts exactly n single and n double marks; the pair marks require no independent-model correction. The numerical choice of integer coefficients was informed by a preliminary optimization, but the proof uses only the explicit polynomial and exact algebra.

### S4.4. The phase lattice: all short relations relevant to this density

Only integer relations c of length |c|\_1<=10 can affect normalization or a moment of length <=2. In this section assume 3 does not divide the even modulus q, so its odd primes are >=5. Work in one parity group of positive indices. Write a relation as an integer root array on exponents ±r, using coefficient c\_r at both r and −r. Its support is inversion-symmetric and has size at most 2|c|\_1; its absolute weight is exactly 2|c|\_1.

#### S4.4.1. Projective reduction

Project exponents modulo q, identifying antipodal roots of order 2q (the two roots differ by a sign). No two supported exponents are identified: the chosen range −h<r<h has diameter q−2. The two fixed points of inversion, 0 and h, are absent. Each root coefficient keeps its absolute value, and a sign may be absorbed into the coefficient when changing lifts. Partition the root support into disjoint minimal vanishing subsets, retaining the original coefficients. The Conway–Jones bound [8] (Theorems 1 and 5, 1976, p.235) gives a squarefree reduced exponent and support at least 2+sum(p−2) over its distinct prime divisors. After projective reduction the conductor d is odd and squarefree, and the block lies in a coset of the subgroup of order d of Z/q. Indeed the possible factor 2 becomes a sign, and dropping it leaves the support bound unchanged. For odd d, choose a lift of any such coset as zeta\^a times all d-th roots. Ratios and coefficients can be adjusted by signs, without changing the absolute weight or vanishing property. A prime-conductor block consists of a complete prime cycle with a constant signed coefficient in this lift.

An inverse-stable coset of an odd-order subgroup contains exactly one of the two fixed points 0,h. In a central coset containing 0, the lifted coefficient array is symmetric under inversion; in the central coset containing h, use zeta\^h=i as a common factor and the lifted array is antisymmetric, because inversion conjugates i to −i. For noncentral inverse coset pairs, the arrays correspond by conjugation up to a common sign and have equal absolute weight. These facts are why the even case needs an additional antisymmetric analysis compared with the odd proofs.

A nonzero relation of length <=4 cannot occur: its support is even and <=8, so there is at most one minimal block; a mixed odd conductor needs >=10 entries, and a pure prime cycle has odd support. This also holds if all odd primes are absent. In particular all characters in V={e\_i,2e\_i, e\_i±e\_j (i<j)} are nontrivial and pairwise distinct up to sign modulo Lambda. Their real cosines are orthogonal under Haar measure, with squared norm 1/2.

If every odd prime factor is >=11, the same reasoning rules out all nonzero relations of length <=10: two minimal blocks need at least 22 entries, a mixed conductor needs at least 22, and a sole prime cycle has odd support. In that case all moments in S4.3 are exactly the actual Haar moments and no extra correction is necessary.

#### S4.4.2. Pure cycles

For general odd primes >=5, the support bound allows at most four minimal blocks. If all are pure prime cycles, inversion pairs cycles with other cycles of the same prime. To see this, the inverse coset cannot equal the original one (it would contain an excluded fixed point). If it did not coincide with another same-prime coset, it could meet each of the at most three other blocks in at most one point, insufficient to cover its >=5 points. Equal absolute coefficients follow by symmetry of the original root array. An inverse pair of p-cycles contributes p|A| to the spectral length, where A is a nonzero integer. Distinct inverse pairs of p-cycles have disjoint spectral supports, at most n/p in a parity group. Therefore the possible patterns of absolute nonzero spectral coefficients, with upper bounds on their multiplicities, are:

    5 ones, 2n/5;
    5 twos, 2n/5;
    10 ones from two distinct 5-cycle pairs, 2(n/5)(n/5−1);
    7 ones, 2n/7.

These are real-valued upper bounds on integer counts for n>=35; they include both signs. No combination of 5 and 7 can fit length ten.

#### S4.4.3. Other mixed conductors than 35 and 385

By the support bound the only possible mixed odd conductors are 35,55,65,85,77,91,385. For d=55,65,85,77,91 a mixed block needs >=14 entries, so its coset is central (otherwise inversion doubles that count). Only a further pure 5-cycle can fit when d=55. It must be inside the same central coset: if outside it would be the only block there and would have to be inversion-stable, impossible for a complete cycle with excluded fixed points. Thus the entire array is in the central coset.

For d=pr, the kernel of root evaluation on a p by r array consists of additive arrays A\_ij=a\_i+b\_j, because these vanish by the complete prime cycles and their dimension p+r−1 is the kernel dimension pr−phi(pr). With the origin coefficient zero, set a0=b0=0; the axes are integer. In the symmetric case a\_−i=a\_i, b\_−j=b\_j. In the antisymmetric case a\_−i=−a\_i, b\_−j=−b\_j. If an axis vanishes the relation consists of pure cycles already counted. Otherwise let u,v be the even counts of nonzero entries on the axes. The support is at least u(r−v)+(p−u)v. For the antisymmetric case, the nonzero-axis intersection contains at least uv/2 additional nonzero entries (at most two of the four sign-pair sums can vanish). The minimum of this lower bound over the allowed even u,v is respectively 26, 30, 38, 30, 34 for (p,r)=(5,11),(5,13),(5,17),(7,11),(7,13), all exceeding 20.

In the symmetric case the only options with the baseline <=20 are

    5,11: (u,v,baseline)=(4,8,20),(4,10,14);
    5,13: (4,12,16);
    5,17: (4,16,20);
    7,11: (6,10,16);
    7,13: (6,12,18).

There is room for at most one nonzero cell of the matrix on paired nonzero axes (each cell costs four support entries). The rectangle identity for an additive matrix rules out precisely one nonzero cell on a matrix with at least two rows and columns. Hence all intersections vanish, a\_i have the same nonzero value A and b\_j have −A on their nonzero axes. Since the length is half the baseline times |A|, |A|=1. Counting choices including sign gives at most 2 length-7, 12 length-10, 4 length-8 and 2 length-9 vectors, all with absolute coefficients one. In detail, 55 has two full-axis length-7 relations and ten partial-axis length-10 relations, 65 has two length-8, 85 two length-10, 77 two length-8, and 91 two length-9. All are in the symmetric central coset; overcounting a parity group is harmless.

#### S4.4.4. Conductor 35

If a minimal block of conductor 35 occurs, all other blocks (if any) have conductors 5,7,35, since a 35 block needs >=10 support entries and every different mixed conductor or prime >=11 would exceed the remaining budget. Restrict to cosets of the subgroup of order 35; every restriction vanishes. If a mixed block is in a noncentral coset, its inverse coset doubles the support, so each coset has exactly ten nonzero entries, all ±1, and there are no other components. In a 5 by 7 additive array in that coset both axes must vary to require the mixed conductor. Choose the most frequent row value as zero. If at most three rows have the same value, every column has at least two nonzero entries and the support is >=14. Thus four rows have zero and one A!=0. Every column costs at least one entry, and a column with value −A costs four; any other nonzero column value costs five. With ten support entries there is exactly one column of value −A, all others zero. Hence |A|=1 and there are 35 choices of exceptional row and column, two choices of sign. Noncentral inverse coset pairs each occupy 35 spectral coordinates of the same parity, so at most n/35 such pairs exist. The total multiplicity of these length-10 all-unit relations is <=2n.

For central cosets, a symmetric or antisymmetric additive array is determined by five independent integer axes (a1,a2,b1,b2,b3). The spectral absolute coefficient lists are respectively the five axes followed by two copies of each a\_i+b\_j, or the five axes followed by a\_i+b\_j and a\_i−b\_j for each pair. Therefore sum of absolute axis values <=10 is a necessary finite enumeration bound. The exact enumeration in verify\_classification.py covers all 36,365 axis tuples for each symmetry and retains arrays with both axes nonzero and 0<total length<=10. Counts (both signs included) are:

| absolute pattern | symmetric | antisymmetric |
|---|---:|---:|
| five ones | 2 | 0 |
| five twos | 2 | 0 |
| eight ones | 18 | 0 |
| nine ones | 12 | 0 |
| ten ones | 4 | 0 |
| eight ones and one two | 6 | 24 |

The inventory above also has a short analytic proof. In the symmetric case with unequal a1,a2, the length bound L>=6|a1−a2| implies they differ by one. If both are nonzero with the same sign, each column costs at least 2+min(|a1|,|a2|), and the total is at least 12. Up to row swap and global sign the pair is (0,1); b entries are 0 or −1, since any other costs at least 7 and the other two columns cost at least 2 each. The nonzero-axis condition leaves k=1,2,3 entries of −1, giving 4 binomial(3,k) arrays of respective lengths 8,9,10, all unit coefficients. For equal a1=a2=A!=0, each column costs at least |A|, so |A|<=2. At |A|=2 all b\_j=−A. At A=1 up to sign, all b\_j=−1, except possibly one 0 or one −2; the cost increments are 3 and 5 respectively from baseline 1. This gives 2 length-five, 2 five-double, 6 length-eight and 6 mixed-double arrays. Thus the symmetric table is exactly 44. In the antisymmetric case each column costs |b|+2 max(|a1|,|b|)+2 max(|a2|,|b|). Therefore L>=7(|a1|+|a2|); with both axes nonzero the row pair has precisely one entry ±1. A nonzero column adds at least 3, so exactly one column is ±1 and others zero. The 2\*2\*3\*2=24 arrays have eight unit coefficients and one double. This proves the full inventory without enumeration.

If a central mixed component is accompanied by another nonzero component, each has spectral length >=5 by S4.4.1, so each has length exactly five. A central mixed component of length five is one of the two symmetric entries in the table; there is no antisymmetric one. An accompanying component must therefore be a pure 5-cycle inverse pair, with at most 2n/5 signed choices; its support is disjoint from the central component. This produces at most 4n/5 additional length-10 all-unit relations. If one axis vanishes or a whole central array is purely a sum of cycles, it is already covered by the pure cases; extra counts only enlarge the bound.

#### S4.4.5. Exclusion of conductor 385

A 5\*7\*11 minimal block requires >=19 roots. It is alone, must be central by inversion, and has exactly 20 roots of coefficients ±1. In a central lift, take slices indexed by the 11-coordinate. All 11 slices have the same evaluation in Q(zeta\_35), by irreducibility of Phi\_11 over that field (degree ratio 10). The common value is nonzero by minimality and all slices nonempty. At least two slices are singletons because there are only 20 terms. In the antisymmetric case the common value is purely imaginary, impossible for ± a root of odd order 35. In the symmetric case it is real, thus ±1; fix sign to make it 1. Every singleton is then at the slice origin with coefficient +1. A nonsingleton representing 1 needs at least four entries, since subtracting the origin produces a vanishing sum of minimum length five. The central slice (index zero) has even support, with origin absent. There are nine excess entries beyond eleven singletons, allowing only (i) a central slice of four entries plus one inverse pair of four-entry slices, or (ii) a central slice of ten entries. In (i) subtracting the origin from each exceptional slice produces a five-cycle through the origin, confining all coordinates to the order-5 subgroup and lowering the conductor to 55. In (ii) subtract the origin from the central slice. The resulting additive 5 by 7 array has a0=0,b0=−1, and by symmetry a1,a2 in {0,1,2}, b1,b2,b3 in {−1,0,1}. Its nonorigin spectral absolute weight must be five, with all entries 0,±1. The half-weight is |a1−1|+|a2−1|+sum\_j(|b\_j|+2|a1+b\_j|+2|a2+b\_j|). If either a is 2, all b must be −1 and the weight is at least 10. If both a are zero it is 2+5k; if one is zero and one is one it is at least 7; if both are one, b\_j=1 is forbidden by the unit entry bound, leaving b\_j in {−1,0}, and the weight is 3+3k (k>=0 integer). None equals 5. Thus no enumeration is needed, although verify\_classification.py independently confirms all 243 tuples. It excludes 385 and completes the short-relation count for all even q not divisible by 3.

### S4.5. Uniform error bound and positivity

For a group Haar measure h, let E0=E\_h F−Z and for v in V let E\_v=E\_h(F Re z\^v)−E\_\* (F Re z\^v). Fourier coefficients Fhat(u) of the independent polynomial are real, invariant under individual sign changes and permutation of the indices, and vanish for |u|\_1>8. By Haar character orthogonality the errors are sums of Fhat(c−v) over nonzero c in Lambda (v=0 for E0). For a fixed relation c, define the error cost as the sum of |Fhat(c−v)| over all integer v of length <=2 (including 0). This equals the triangle bound for its contribution to |E0|+2 sum\_{v in V}|E\_v| after summing both signs of v. Costs only depend on the absolute coefficient pattern of c.

The exact checker verify\_all.py computes bounds E\_pattern on each cost as follows. Use the marked generating functions of S4.3 for Fhat(u), with B\_|u\_i| for each nonzero component and B\_0 for each zero component. For every pattern of c, enumerate v=0, ±e\_i,±2e\_i,±e\_i±e\_j. Indices inside the support are enumerated directly; outside indices are counted with multiplicity n−s for a single outside choice or binomial(n−s,2) for two, where s is support size. Use polynomial triangle bounds on individual coefficients before multiplying by nonnegative combinatorial multiplicities. Negative lower-order coefficients may remain in the aggregated bounds. The frozen Lean route groups signed shifts by absolute-coordinate histograms: if h\_k counts coordinates of magnitude k, single-index shifts use multiplicity h\_k and ordered distinct-index shifts use h\_k(h\_l−delta\_kl). A shift of degree d changes one occupied magnitude k to k+d or |k−d|, and the degree-one sum has offset b/2. Iterating these shifts yields the Fourier coefficients by exact polynomial recurrence (EvenPolynomialRead.trialP\_exact and EvenCostGrouping.scaled\_fullCost\_polynomial). The factor two in groupedP is removed by division by twice the common denominator. The fourteen inequalities EvenEnvelopeBridge.bound\_0\_0 through bound\_1\_6 give these bounds on the full signed cost, with denominator 4n\^4 and n>=35:

| Pattern | Scaled bound b=0 | Scaled bound b=1 |
|---|---:|---:|
| 5 ones | 549974040 n²+4435175280 n−5961278400 | 3116253960 n²+9348825600 n−28912200240 |
| 7 ones | 1493946720 n+6828373440 | 11178357120 n−8454176640 |
| 8 ones | 11178357120 n−4552248960 | 11178357120 n−8454176640 |
| 9 ones | 5852891520 | 29264457600 |
| 10 ones | 29264457600 | 29264457600 |
| 5 twos | 1016127000 | 1016127000 |
| 8 ones and one two | 14957389440 | 14957389440 |

The physical inventory is an exhaustive cover, not necessarily a disjoint list of geometric templates. EvenActualFamilies.block35\_family\_cover resolves the conductor-35 alternatives, and EvenActualInventory.actual\_inventory chooses one class per actual nonzero short relation (19 classes grouped into seven absolute patterns) with the stated cardinal bounds.

Write E\_l for l ones, E\_D for five twos and E\_M for eight ones and one two. From S4.4, a simultaneous (possibly redundant) upper bound on the total error is

    Berr = (2n/5)(E5+E_D) + 2(n/5)(n/5−1)E10 + (2n/7)E7
         +2E_D+18E8+2E5+30E_M+12E9+4E10+(2n+4n/5)E10
         +2E7+12E10+4E8+2E9.

The first line is the pure-cycle bound, second line conductor 35, third line all other mixed conductors. Conductor 385 gives no additional term. The resulting exact expressions are

    b=0: Berr=12(4583117 n^3+117542015 n^2+6833118795 n+18802301105)/n^4;
    b=1: Berr=12(25968783 n^3+323062731 n^2+7159146083 n+22249229695)/n^4.

At n=35 these equal 4187416224/875 and 122193103488/8575, respectively, both less than 14500000. All numerator coefficients are positive, so each term decreases for n>0. Equivalently verify\_all.py proves 14500000−Berr>0 by shifted polynomial coefficients for all n>=35. This and (1) give strict positivity after all corrections, regardless of the number and powers of odd prime factors.

Let M\_v=U for v=2e\_i or e\_i±e\_j, and M\_v=bU for v=e\_i. Let M\_v\^\*=E\_\* F Re z\^v, i.e. D,U,W in these cases. The actual phase density is

    f=[F+G−E0+2 sum_{v in V}(M_v−M_v^*−E_v) Re z^v]/(−NU).

By orthogonality of the cosines, its Haar mass is one and its required moments are U/(−NU)=−1/N or bU/(−NU)=−b/N. Pointwise its unnormalized numerator is at least G−2n(|U−D|+|bU−W|)−Berr>0. Thus it is a strictly positive probability density. It also is invariant under simultaneous phase conjugation. When no short relations occur, E0=E\_v=0 and the same proof works for every n>=2. This proves the even positive direction for all q>=142 with 3 not dividing q, and for smaller even q with all odd primes >=11 and both group sizes >=2.

### S4.6. The finite exceptional even moduli: a uniform density proof
For q>=142 both parity groups have n>=35 and the preceding global estimate applies. For q<142, all odd primes >=11 give the relation-free construction when n>=2; Kang's prime, twice-prime and power-of-two cases include the remaining small trivial groups. The only leftover moduli are 20,28,40,50,56,70,80,98,100,110,112,130,140. We now use the same F and f from S4.3 and S4.5 at each of these, rather than separate rational phase laws. For each group compute its full short relation set using the classified coset templates. Independently, form the integer matrix whose columns are the coefficient vectors of zeta\^r+zeta\^(2q−r) reduced modulo Phi\_(2q). Its kernel is exactly the relation lattice. In exact rational RREF, pivot coordinates are determined by the free coordinates; every vector of L1 length <=10 has free coordinates of L1 length <=10. Enumerate every such free integer vector and retain those whose reconstructed pivots are integral and full length <=10. The two independently generated lists agree for all 26 groups. The exhaustive free-vector count in dimension d is sum\_{k=0}\^{min(d,10)} 2\^k binomial(d,k) binomial(10,k), including zero; this count is checked for every run. The full enumeration visited 30,094,218 free vectors, finding 1,032 nonzero short relations across these groups.

For each group let E0 and E\_v be the signed deviations from independent-circle Fourier moments. Use the exact coefficients derived in S4.3, or equivalently the independent rational convolution in verify\_small\_density.py. Set G=−NU−Z, and compute the lower bound G−|E0|−2 sum\_v |M\_v−M\_v\^\*−E\_v|. This uses the combined correction rather than the loose universal error bound, and it is strictly positive in every group. The historical exact fractions are as follows (conservative unnormalized density numerator lower bounds). With H0=E\_h F and H\_v=E\_h(F Re z\^v), the frozen proof certifies the signed gap directly:

    L_signed = −NU−H0−2 sum_v |M_v−H_v|.

This exceeds or equals the conservative bound L\_abs by |E0|−E0. Finite relation-list completeness (`complete_list` and `relation_eq`), key coverage, checked integer coefficients, and `positive_integer` imply `positive_gap` via `finiteGap_of_table`; the integer gap equals 4n\^4 L\_signed. The displayed numerical margins are readouts of frozen data, not newly kernel-checked equalities.

| q | b=0 | b=1 |
|---:|---:|---:|
| 20 | 752081112/125 | 30605133975/1024 |
| 28 | 4974457406/343 | 133492232099/5184 |
| 40 | 22777155583/2000 | 39539812072/6561 |
| 50 | 55156219957/3456 | 317250915367/82944 |
| 56 | 89452933839/5488 | 516127998194/28561 |
| 70 | 827409267032/83521 | 592910213054/83521 |
| 80 | 8652465777/640 | 75240923933/6859 |
| 98 | 60257790181/3456 | 6700525612253/442368 |
| 100 | 1080680395096/78125 | 15674992291783/1327104 |
| 110 | 2708915506934/177147 | 5465057910343/531441 |
| 112 | 687151899013/43904 | 8869353993959/531441 |
| 130 | 3980234001653/262144 | 44423332664567/4194304 |
| 140 | 589959734214/42875 | 53601692253139/5345344 |

For traceability, the table gives nonzero stored short-relation counts and signed-gap readouts from frozen evidence. In the ten sectors q<=56 the readout adds stored histogram coefficients only; in the sixteen sectors q>=70 it uses archived integer mass and error-block totals. No relation enumeration, coefficient recurrence, or Lean compilation was rerun. The conservative values above agree in all 26 sectors; signed gaps are strictly larger in 8 sectors.

| q | n (b=0,1) | Nonzero relations (b=0,1) | L\_signed (b=0) | L\_signed (b=1) |
|---:|---:|---:|---:|---:|
| 20 | 5, 4 | 4, 0 | 752081112/125 | 30605133975/1024 |
| 28 | 7, 6 | 2, 0 | 4974457406/343 | 133492232099/5184 |
| 40 | 10, 9 | 12, 4 | 22777155583/2000 | 41305762312/6561 |
| 50 | 12, 12 | 12, 12 | 55156219957/3456 | 332041274407/82944 |
| 56 | 14, 13 | 4, 2 | 89452933839/5488 | 516127998194/28561 |
| 70 | 17, 17 | 72, 52 | 827409267032/83521 | 597570178334/83521 |
| 80 | 20, 19 | 40, 24 | 8652465777/640 | 1435703851847/130321 |
| 98 | 24, 24 | 6, 6 | 60257790181/3456 | 6700525612253/442368 |
| 100 | 25, 24 | 60, 40 | 1080680395096/78125 | 15709875066823/1327104 |
| 110 | 27, 27 | 72, 60 | 2708915506934/177147 | 5476373000743/531441 |
| 112 | 28, 27 | 8, 6 | 687151899013/43904 | 8869353993959/531441 |
| 130 | 32, 32 | 86, 84 | 3980234001653/262144 | 44480958884087/4194304 |
| 140 | 35, 34 | 192, 172 | 589959734214/42875 | 53636652569299/5345344 |

All thirteen physical finite readouts use both sectors via the corresponding q-grid theorem, and PathGridFiniteEvenDispatch dispatches precisely this modulus list. PathEvenDispatch.even\_grid\_ge\_four chooses the all-scale bound for m>=70 and otherwise uses the finite-exception or relation-free result. No hypothesis of completeness or favorable positivity of a finite input table is left unproved at these production endpoints.

Thus all thirteen small even moduli use the same positive density as the general construction. This removes the need for any large probability matrix certificate. Verification consists of rational Fourier sums and exhaustive integer lattice checks, not a numerical optimizer. The coset-template generator is the fast route; RREF is an independent check of the enumeration.

## S5. From full-support phase laws to exact finite readout times

### S5.1. The probability and the moment coordinates

The full-support-to-relative-interior approach follows Kang [5], Lemma S3 and Theorem S24, using standard convex results [10]. Every admitted modulus has a full-support probability $\nu$ on its actual energy phase group $H$. For the known classes one may use the full-support mixture described above; for $q=9$ use the explicit phase mixture in S3; the positive corrected densities in S2–S4 handle the remaining classes. In particular, a nonnegative continuous normalized density $\rho$ with dense strictly positive set suffices: every nonempty relatively open $U\subseteq H$ meets $\{\rho>0\}$ in a nonempty open set, which has positive normalized Haar measure. Its $\rho$-weighted measure of $U$ is therefore positive. No uniform lower bound in the modulus is required.

The frozen proof uses this distinction at small moduli. For $q=3$ it uses Haar itself. The frozen small-case endpoint PathGridSmallOdd.odd\_uniform\_grid\_five\_seven (covering $q=5,7$; selected explicitly by the root dispatch at $q=5$, while $q=7$ also follows from the generic Part I dispatch) uses $\rho=1+2\sum_x y_x C_x$, with $2\sum_x|y_x|\le1$ and $\rho\ge0$. At least one difference target has $y_x<0$ and nonzero frequency $f_x$; the set $C_x<1$ is dense in $H$. Indeed, inside any nonempty open set choose a point on the dense real orbit; if its cosine is one, slightly advance the real time by $s>0$ with $0<|sf_x|<2\pi$, staying inside that open set. Its cosine then becomes strictly less than one. The corresponding correction term is strictly above its lower bound, so $\rho>0$ on a dense set. PathGridFullSupport.dense\_cosine\_lt\_one and weighted\_open\_pos\_dense prove precisely this, without requiring $\rho>0$ at every point. For $q=4,6,8$, the production route instead uses the strictly positive explicit Fourier polynomials p4, p6, p8 and their exact moment checks (SmallFourier.p4\_pos/p6\_pos/p8\_pos and p4\_check/p6\_check/p8\_check). For $q=9$ the frozen route uses the independent-polynomial budget as explained in S3. These small-case constructions are alternative witnesses to the same phase-moment conditions; neither the known phase-ramp method nor these readouts are claims of first existence at these lengths.

Define $B:H\to\mathbb R^D$ to be the continuous vector of required cosine moments. The odd case uses $e_i-e_j$ for $i<j$ and $e_i+e_j$ for $i\le j$ (including $2e_i$). The even case uses $e_i\pm e_j$ for $i<j$, $2e_i$, and $e_i$ for gaps to the zero mode. In the even case take the law on the full physical phase group, not separate quadratures on the two parity factors: the product law has all the within-sector and cross-sector moments required in S4. The common target $\bar y$ is exactly $\int_H B\,d\nu$. Even if characters coincide as functions, retaining the labeled coordinates is valid.

### S5.2. Arithmetic density on every prescribed algebraic grid

Let $\gamma(t)=(\exp(it\alpha_j))_{j=1}^m$ and $H=\overline{\gamma(\mathbb R)}$. The representative energies are algebraic integers: for odd $q$ each $\alpha_j$ is a sum of a $q$-th root of unity and its inverse; for even $q$ use roots of order $2q$. Thus $c\cdot\alpha$ is algebraic for every integer vector $c$. Let $K$ be the closed subgroup of $H$ generated by $\gamma(\delta)$, for real algebraic $\delta\ne0$ (algebraic over $\mathbb Q$, equivalently a root of a nonzero integer polynomial, as in IsAlgebraic ℤ). The integer character $\chi_c(z)=\prod_jz_j^{c_j}$ satisfies

\[
\chi_c(\gamma(t))=e^{it(c\cdot\alpha)},\qquad
\chi_c|_H=1\ \Longleftrightarrow\ c\cdot\alpha=0.
\]

A continuous character is trivial on $K$ exactly when it is one on the cyclic generator. The equality $\chi_c(\gamma(\delta))=1$ holds precisely when $\delta c\cdot\alpha=2\pi k$ for an integer $k$. The left side of that frequency equality is algebraic. If $k\ne0$, division by the nonzero integer $2k$ would make $\pi$ algebraic, which contradicts its transcendence. Therefore $k=0$, and since $\delta\ne0$ this is exactly $c\cdot\alpha=0$. In particular, the condition on $\delta$ is sufficient to prevent all aliasing of nonzero integer spectral frequencies, not only those in the finite target set.

Here is the measure-theoretic form of the character separation argument used in the frozen proof. The normalized Haar probability of a compact group integrates a character to one if the character is trivial, and to zero otherwise: translation by a point at which the character differs from one multiplies the integral by that value different from one while leaving it unchanged. With the preceding annihilator equality, the Haar law of $K$, pushed forward to $H$ by inclusion, has the same integral of every $\chi_c$ as the Haar law of $H$. The restricted coordinate characters separate points, include the constant character and are closed under products and conjugation. Their complex linear span is consequently uniformly dense in the continuous complex functions on the compact space $H$ by Stone–Weierstrass. Integration is a continuous linear functional in the uniform norm for a probability, so the two laws agree on all continuous functions and hence as Borel measures. If $K$ were a proper closed subgroup, its nonempty open complement would have positive Haar measure on $H$ but zero pushed-forward mass. This is impossible. Thus $K=H$.

In Lean this is the sequence GridSpectrum.cosine\_energy\_algebraic, GridArithmetic.algebraic\_freq/period\_no\_alias/step\_character\_iff, GridCharacters.span\_dense, GridMeasure.measure\_eq\_of\_characters, and GridDensity.cyclic\_character/pushed\_eq\_haar/dense\_zpow. The transcendence of $\pi$ is supplied by the pinned Lindemann–Weierstrass backport in PathLindemannBasic.lean (declaration Real.transcendental\_pi); it is not an extra hypothesis of the classifier.

To pass from integer powers to nonnegative powers, write $g=\gamma(\delta)$. Compactness gives an increasing sequence of nonnegative powers $g^{n_\ell}$ converging to some point; pass to a subsequence with $n_{\ell+1}-n_\ell\to\infty$. Then $g^{n_{\ell+1}-n_\ell}\to1$. For every fixed $r\ge1$, the nonnegative powers $g^{n_{\ell+1}-n_\ell-r}$ for sufficiently large $\ell$ approximate $g^{-r}$. The argument also holds when the powers are periodic. Hence nonnegative powers have the same closure $K=H$ as integer powers. Since $\gamma(t_0)\in H$ for \*\*every real\*\* $t_0$, multiplication by $\gamma(t_0)$ is a homeomorphism of $H$ onto itself. Thus

\[
\overline{\{\gamma(t_0+k\delta):k\in\mathbb Z_{\ge0}\}}=H.
\]

GridOrbit.dense\_grid\_of\_dense\_zpow implements the compact-group recurrence and translation, and GridDensity.dense\_grid supplies the actual dense map with natural-number indices. Neither algebraicity of $t_0$ nor positivity of $\delta$ is assumed. The condition is on the dimensionless time step, not on the physical spacing before normalization.

### S5.3. Full support implies exact finite quadrature, not just approximation

Let $C=\operatorname{conv}B(H)$, compact because $H$ is compact and finite-dimensional Carathéodory gives a compact parametrization of its convex hull. The mean $\bar y$ belongs to $C$: if it were outside, a strictly separating affine functional would contradict $\bar y=\int B\,d\nu$. If the affine hull is zero-dimensional, its sole point is already relatively interior. Otherwise, if $\bar y\notin\operatorname{ri} C$, a nonconstant supporting affine functional on the affine hull attains its maximum at $\bar y$. Nonconstancy on $C$ implies nonconstancy on $B(H)$, so by continuity there is a nonempty relatively open subset of $H$ on which the functional is strictly below its maximum. Full support gives positive measure there, while the functional is at most the maximum everywhere. Its expectation is strictly below its value at $\bar y$, a contradiction. Thus $\bar y\in\operatorname{ri} C$.

For the fixed $t_0,\delta$, let

\[
Q=\operatorname{conv}\{B(\gamma(t_0+k\delta)):k\in\mathbb Z_{\ge0}\}.
\]

The inclusion $Q\subset C$ is immediate. By density and continuity every point of $B(H)$ belongs to $\overline Q$, and $\overline Q$ is convex and closed, so $C\subseteq\overline Q$. Conversely $\overline Q\subseteq C$ since $C$ is closed. Therefore $\overline Q=C$. The relative interiors of a nonempty finite-dimensional convex set and its closure coincide [10, Theorem 6.3]. It follows that

\[
\bar y\in\operatorname{ri} C=\operatorname{ri} Q\subseteq Q.
\]

In particular, membership is in the convex hull itself, not merely in its closure; it gives an exact finite probability on grid times.

The actual Lean proof of FiniteReadout.finite\_quadrature uses an equivalent direct separation argument, which handles affine dependencies explicitly. Choose a grid image $b_0$ and restrict the centered images $B-b_0$ to the linear span $W$ of the centered grid images. Finite dimensionality makes $W$ closed, and density places every centered phase image in $W$. The grid convex hull in $W$ has full affine span (it contains zero), hence nonempty interior in $W$. If its mean were outside that interior, open-convex-set separation would give a strict inequality on the interior and the weak inequality throughout the hull and, by density, throughout $H$. Integration against a probability gives equality of the functional almost everywhere, and continuity plus full support upgrades that to equality everywhere. This contradicts strict separation on the nonempty interior. Translating by $b_0$, using total weight one, proves exact convex-hull membership. FiniteReadout.bounded\_quadrature then uses the affine-independent convex-span theorem in the pinned Mathlib to compress the representation. GridDensity.algebraic\_grid\_moments composes this proof with the actual grid density.

For a corrected density $\rho$, GridWeighted.weighted\_grid and weighted\_grid\_full\_support use the probability $\rho\,dh$ itself, with $\int \rho\,dh=1$. The moment integral is therefore $\int B\rho\,dh$; there is no additional density-value or mass coordinate in the moment map. The quadrature produces nonnegative real weights (indeed positive weights in the compressed representation) summing to one. The same weights apply to every coordinate of $B$.

### S5.4. Support count and physical transition equality

For odd $q=2m+1$, $N=2m$, the two triangular index sets have $m(m-1)/2$ and $m(m+1)/2$ elements. Their sum is $D=m^2$. For even $q=2m+2$, $N=2m+1$, there are $m(m-1)$ sum and difference coordinates from distinct pairs, $m$ double coordinates and $m$ single coordinates for the zero mode, giving $D=m(m+1)$. ReadoutBounds.odd\_mark\_card and even\_mark\_card give these exact cardinalities via explicit equivalences to an ordered square and to an ordered square plus a singleton index per mode, respectively. No linear independence of the actual cosine functions is required.

Carathéodory [10, Theorem 17.1] thus gives a representation with $L\le D+1$ terms. Its support contains at most $L$ distinct times after discarding zero weights and merging repeated indices; since $\delta\ne0$, distinct grid indices give distinct times. In both parities $D=\lfloor N^2/4\rfloor$. More explicitly, for some natural indices $k_j$ and nonnegative real $p_j$ with $\sum_jp_j=1$,

\[
\bar y=\sum_{j=1}^{L}p_j B(\gamma(t_0+k_j\delta)),\qquad
\mu=\sum_{j=1}^{L}p_j\,\delta_{t_0+k_j\delta}.
\]

The probability normalization gives the zero-frequency moment one. Reflection of the eigenvalue indices sends an energy to its negative, and cosine is even. Hence the odd differences and sums (including the double gaps) supply every odd-path spectral gap; the even differences, sums, doubles, and singleton gaps supply every even-path spectral gap, including the zero mode. The target diagonal entries are one and the target off-diagonal entries are the same parity-dependent moments of S1.1. OddSpectrum.gap\_moments\_of\_odd\_moments and EvenSpectrum.gap\_moments\_of\_positive\_moments perform this transport explicitly, with the even proof covering all nine ordered positive/zero/negative mode cases. GridPathReadout.grid\_of\_gap\_moments substitutes these exact moments in the actual mixing matrix expansion. The theorem UniformGridMixing requires a single list of weights and grid indices for all ordered pairs of sites; Walk.of\_finite\_readout realizes it as a Borel probability measure on the real line.

All branches call this physical grid conclusion: odd Part I and Part II transport their positive budgets and small cases, the even branch transports the full product-sector law, and each of the thirteen finite even exceptions supplies both sector relation lists and positive gaps. The final arithmetic dispatch holds for all admitted $q\ge3$, including $q=6$. Necessity from S1 applies to any such finite law. This completes the grid classification and the unrestricted classification (take $t_0=0,\delta=1$ for sufficiency). For physical nonnegative evolution, $t_0\ge0$ and $\delta>0$ are sufficient; a general grid with negative step is a mathematical real-time statement. Taking absolute values of times preserves mixing but need not preserve the specified grid. The theorem establishes existence, not effective indices, rational weights, minimum support, robustness or a waiting-time bound.

## S6. Formal endpoints, exact arithmetic and evidence boundary

The three final declarations of the frozen production formalization are in PathUAM.Classification:

| Frozen declaration | Independent specification endpoint | Mathematical scope |
|---|---|---|
| uniform\_average\_mixing\_iff | CP494Statement.classification | $q\ge3$; one Borel law on $\mathbb R$ for all sites, iff admissible |
| grid\_sufficient | CP494Statement.manuscript\_grid | Every admitted $q\ge3$; all real offsets and nonzero real algebraic steps in production; the independent manuscript-specific specialization has $t_0\ge0$, $\delta>0$ |
| grid\_classification | CP494Statement.grid\_classification | $q\ge3$, every real offset and nonzero real algebraic step; bounded grid law iff admissible |

The definitions use Mathlib's unweighted path adjacency matrix over $\mathbb C$, the matrix exponential and squared modulus, and one probability law shared across all initial/final site pairs. The grid predicate quantifies the length $L$, indices in $\mathbb N$, and nonnegative weights of sum one before quantifying site pairs. The support bound is defined in the source by natural-number arithmetic: $(q/2)^2+1$ for odd $q$, and $(q/2-1)(q/2)+1$ for even $q$, with integer division. Since $q\ge3$, the natural subtraction is harmless and these equal $\lfloor(q-1)^2/4\rfloor+1$. Admissible is exactly $(15\nmid q)\wedge(21\nmid q)\wedge((6\nmid q)\vee q=6)$. The production theorem grid\_classification implements necessity via the finite-to-Borel bridge and the established obstruction; grid\_sufficient uses odd and even dispatches, with small even $m=1,2,3$ and all larger even $m=q/2-1$ with $3\nmid q$. The proof of uniform\_average\_mixing\_iff uses the fixed grid $(t_0,\delta)=(0,1)$ for the positive implication. There is no assumed upper size cut-off.

The mathematical proof includes the exact rational Fourier and integer lattice arguments in S2–S4 and the full grid passage in S5. Historical exact checkers provide cross-checks and are not substitutes for proofs; some precise numerical readouts have conservative margins distinct from the inequalities used in the frozen Lean proof. The manuscript review is static. CP517–CP521 reviewed the attribution, statement semantics, spectral and necessity, all-scale sufficiency, and actual grid readout, with key proof statements and historical production evidence matched to the text; it does not amount to a fresh kernel verification or a line-by-line recheck of every private auxiliary proof.

The frozen production certification used Lean 4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) with pinned dependencies. Commit d83c8435a7839d1ba4b1c9518fbd1c88c9a72ce4 records the production assembly provenance, not a complete standalone checked-out project. It recorded 1209/1209 original modules, 9957/9957 module audit targets, and 9984/9984 aggregate root audit targets, with no rejected targets. The CP359 ledger projection (8552 original module targets and 8579 original root targets) remains a separate historical inventory. The final module's raw axiom report lists propext, Classical.choice and Quot.sound for each of the three declarations. CP521 matched all three declarations in the module and aggregate ledgers, the root source hash and the original module axiom report; all 1209 archived source hashes match the production ledger. No new compilation took place.

The independent specification artifacts CP496Spec, CP496Solution and Challenge in the CP514 source-release candidate use identical five definitions in the specification/Challenge prefix, and the three theorem headers of Challenge and CP496Solution match. Challenge has specification-only proof placeholders, is not imported by CP496Solution or the production project, and is not part of the accepted proof set. CP496Solution derives the independent statements from the three original proved declarations. The archived bridge log reports only the same three permitted axioms. The CP498 independent statement-comparison and permitted-axiom gates passed, but the ensuing paranoid kernel was interrupted with exit code 143; the complete independent comparator did not pass. Enhanced independent kernel rechecking and third-party clean-source full replay remain incomplete. The CP522 static release audit recovered the actual four archives and verified their recorded SHA-256 digests. All 1,254 entries of the CP514 outer manifest and 1,223 entries of the project manifest match; every one of the 1,224 project files (including its manifest) is byte-identical to CP512. The certification ledger is byte-identical across CP492, CP512 and CP514, and all 1,214 paths recorded in its source hash map match. Across CP492 and CP512, the 1,210 raw axiom-output files (modules plus root) are byte-identical, with exactly the expected 9,957 module and 9,984 root records and only the three permitted axioms wherever axioms occur. These are static checks of historical evidence, not new kernel runs. The candidate contains no compiled PathUAM objects. Its resumable production script checks exact Lean version and source identity and uses pinned Mathlib dependency caches; it does not rebuild all dependencies from source or establish third-party provenance by itself. The independence and completion conditions and staged artifact release plan are given in REPRODUCIBILITY.md. The candidate and separate evidence archives remain unchanged and have not been newly issued. Internal editorial review is complete; public deposition, author metadata and venue-specific typesetting approval remain pending.

The original code is MIT, copyright Quantum4242; original manuscript material and documentation are CC BY 4.0; the three Mathlib compatibility backports retain Apache-2.0. The author identity and final public release are deferred. The earlier global Haar-floor and conditional timing-noise statements are outside the independently matched theorem set and are not asserted by this manuscript. The historical sources and actual evidence remain unchanged.

## References

Numbering is shared with the main manuscript (including its two introductory spin-chain references).

1. M. Christandl, N. Datta, A. Ekert, A. J. Landahl, Perfect State Transfer in Quantum Spin Networks, Phys. Rev. Lett. 92, 187902 (2004), https://doi.org/10.1103/PhysRevLett.92.187902.
2. C. Godsil, S. Kirkland, S. Severini, J. Smith, Number-Theoretic Nature of Communication in Quantum Spin Systems, Phys. Rev. Lett. 109, 050502 (2012), https://doi.org/10.1103/PhysRevLett.109.050502.
3. C. Godsil, Average mixing of continuous quantum walks, J. Combin. Theory Ser. A 120, 1649–1662 (2013), https://doi.org/10.1016/j.jcta.2013.05.006.
4. P. Baptista, G. Coutinho, V. Marques, Unexpected Averages of Mixing Matrices, Quantum Information Processing 23, 272 (2024), https://doi.org/10.1007/s11128-024-04480-0; arXiv:2308.16378.
5. Musung Kang, Arithmetic of Bohr Frequencies Governs Uniform Mixing in Randomly Timed Quantum Spin Chains, arXiv:2609.14463v1 (2026), https://arxiv.org/pdf/2609.14463v1.
6. S. Viren, Uniform Average Mixing on Paths: Computer-Assisted Certificates and Classification up to 63 Vertices, arXiv:2612.12347v2 (10 December 2026), https://arxiv.org/abs/2612.12347v2.
7. M. Kang, An Exact Obstruction to Uniform Average Mixing on $P_{11}$, arXiv:2607.25490v1 (28 July 2026), https://arxiv.org/abs/2607.25490v1 (not used as a proof premise here).
8. J. H. Conway, A. J. Jones, Trigonometric diophantine equations (On vanishing sums of roots of unity), Acta Arith. 30 (1976), 229–240, https://doi.org/10.4064/aa-30-3-229-240.
9. H. W. Lenstra Jr., Vanishing sums of roots of unity, in \*Proceedings Bicentennial Congress Wiskundig Genootschap\*, ed. P. C. Baayen, D. van Dulst, J. Oosterhoff, Math. Centre Tracts 100/101 (Mathematisch Centrum, Amsterdam, 1979), pp. 249–268, Theorem 2.6, https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1979d/art.pdf.
10. R. T. Rockafellar, \*Convex Analysis\*, Princeton University Press (1970), Theorems 6.3 and 17.1.
