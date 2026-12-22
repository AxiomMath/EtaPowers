# Departures and external inputs

## Status

The [per-result matrix](RESULTS.md) records the audited status and explicit
literature hypotheses for each numbered result. A typechecked declaration with
a proof placeholder is not a proof, even conditionally.

## Conventions in the statements

- Cutoffs are real. The ordinary partition counts include zero; the comparison counts require positive indices.
- Multipliers form a finite set, so repetitions do not contribute. A fixed nonempty family of comparisons is represented by a tuple indexed by `Fin (d + 1)`.
- `chi p a` is Mathlib's Jacobi symbol with numerator `a` and denominator `p`. Wherever it is used as a Legendre symbol, `p` is an odd prime.
- Estimates coerce natural counts to the reals. Lean's real logarithm is total; the asymptotic estimates concern sufficiently large cutoffs. The lower logarithmic density uses `dX/X` from `exp (exp 1)`, and the lower mean uses `dt` from `1`.

## Scope of the conditional statements

- **Abstract words (`lem:words`).** The [objective](PartitionParityEtaPowers/Objectives/Words.lean)
  is stated for a group with a homomorphism to any abelian grading group, a
  commutative base ring and a commutative algebra of characteristic two, and
  an abstract determinant-one group trace. The traces of the two elements must
  be the scalar images of `x` and `y`, and the trace of their product must be
  the scalar image of `xyc` for some base-ring element `c`. The conclusion is a
  word of trivial grade with the specified leading term in the quotient of the
  ordinary group algebra by the trace radical. No topology, Galois group, or
  completed eta Hecke algebra is required by this objective.
- **Haar law as prime frequencies.** In [`cor:cosetlaw`](PartitionParityEtaPowers/Objectives/CosetLaw.lean),
  the mass of a dual functional on a finite-dimensional eta space of grade
  `b = 5` or `11` is represented by the limiting fraction of primes `p ≤ X`
  in that grade for which coefficient evaluation equals that functional.
  [`HasEtaHaarLaw`](PartitionParityEtaPowers/Eta.lean) asserts convergence,
  nonnegativity, and total mass one; these are not assumed through the
  definition of `etaHaarMass`. Uniformity is conditional on the restriction
  to the kernel of `T₇T₁₃` having positive mass, not a claim that the whole
  dual is uniformly distributed. The tensor bound uses independent draws
  from the two limiting laws.
- **Seeded row selection (`lem:manyinputs`).** For each row-admissible `(D,K)`,
  the [objective](PartitionParityEtaPowers/Objectives/RowInputs.lean) supplies a
  single [package](PartitionParityEtaPowers/RowObjects.lean): a finite Galois
  field unramified at rational primes greater than three, a power of four
  `L ≥ 16`, and a reference prime `α > 3` of grade `5g` not dividing the local
  modulus. The package must supply both seed entries, matching Hecke action
  and grade on the reference Frobenius class, and dyadic prime counts of order
  `V/log V` for both selections (prescribed signs for row primes and all
  positive signs for auxiliary primes). It is chosen before `x`, `κ`, `C₂`,
  the large cutoff, and the subset of rows. Neither the seeds nor the two
  prime supplies are extra assumptions.
- **Qualitative versus quantitative.** The qualitative prime laws
  and the dilation, frequency and mean arguments do not use quantitative
  Chebotarev. Fixed-field prime-counting Chebotarev, ray class reciprocity,
  the different bound and the pro-`p` Burnside basis theorem are available
  through the pinned dependencies; see the [field notes](blueprint/notes/field-inputs.md).
  The effective prime count is used for `prop:transfer` and
  `cor:exceptionalrange`; the quadratic zero-free region and Euler-product
  estimate are used for `lem:scaled` and carried by `prop:count`. The combined
  signatures of `th:comparison`, `th:local` and
  `cor:patterns` carry the union of inputs for their conclusions: the effective
  inputs are for the uniform lower bound. The separate theorems
  [`comparison_dilationBounds`](PartitionParityEtaPowers/Uniform/Qualitative.lean)
  (local and finite-family dilation, including the exponent and frequency clauses) and
  [`hasFrequentPatterns_density`](PartitionParityEtaPowers/Uniform/PatternDensity.lean)
  (the lower-logarithmic-density clause of `cor:patterns`) each use only
  M1–M4, H1, H8 and S1–S2, with no effective estimate E1–E3.

## Discharged cusp-cover input

[`Shifts.levelNineCuspCover`](PartitionParityEtaPowers/Shifts/LevelNineCusps.lean)
now proves the level-nine cusp cover directly. The axiom audit reports only
`propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`. The four
scaling matrices are $I$, $\begin{pmatrix}0&-1\\1&0\end{pmatrix}$,
$\begin{pmatrix}1&0\\3&1\end{pmatrix}$, and
$\begin{pmatrix}2&1\\3&2\end{pmatrix}$; they send $\infty$ to $\infty$, $0$,
$1/3$, and $2/3$, respectively. Writing a cusp as $g\infty$, a finite
calculation modulo nine chooses a matrix $R$ from this list and a translation
power $T^k$ such that $gT^kR^{-1}\in\Gamma_0(9)$. See the
[direct proof summary](blueprint/notes/modular-inputs.md#verified-cusp-cover).

The cusp cover is a supporting theorem, not a numbered manuscript result or a
remaining literature hypothesis. See the [per-result matrix](RESULTS.md) for the
inputs still in the numbered signatures and their audited proof status.

## Literature inputs

The hypotheses below are carried by the
[objective declarations](PartitionParityEtaPowers/Objectives).
Names are relative to `PartitionParityEtaPowers`. Each list of
*Dependents* gives the manuscript labels of all objectives with that input
in their signature, including inputs carried forward from earlier results.
A citation identifies the source for the stated specialization, not a Lean
proof of the proposition.

### Modular functions, cusps, and rank

[Lean declarations](PartitionParityEtaPowers/Inputs/Modular.lean) ·
[Modular input notes](blueprint/notes/modular-inputs.md)

#### `Inputs.LevelNineModularity`

L. Wang, [*New lower bounds for even and odd values of the partition function*](https://arxiv.org/abs/2611.10899v2),
Lemma 2.2 (invariance only). The function $H_9(z)=E_4(3z)/\eta(3z)^8$, with
normalized $E_4$, satisfies $H_9(\gamma z)=H_9(z)$ for every $z$ in the upper
half-plane and every $\gamma\in\Gamma_0(9)$.

*Dependents:* `th:dilation`, `th:means`, `th:comparison`, `th:local`,
`lem:coeff`, `th:primshift`, `lem:rank`, `lem:manyinputs`, `cor:crude`,
`prop:alternative`, `lem:grid`, `prop:count`, `cor:patterns`.

#### `Inputs.UnramifiedWeightZeroHecke`

T. Miyake, *Modular Forms*, §4.5, (4.5.25)–(4.5.26), and A. O. L. Atkin and
J. Lehner, [*Hecke operators on Γ₀(m)*](https://doi.org/10.1007/BF01359701),
Lemmas 11 and 17(ii), with the unramified Hecke relations. For positive
integers $N,m$ with $\gcd(m,N)=1$ and an arbitrary $\Gamma_0(N)$-invariant
function $f$ on the upper half-plane, the unnormalized sum
$$
(\mathcal H_m f)(z)=\sum_{\substack{a,b>0\\ab=m}}\sum_{r=0}^{b-1}f((az+r)/b)
$$
is $\Gamma_0(N)$-invariant and satisfies
$\mathcal F_N\mathcal H_m f=\mathcal H_m\mathcal F_N f$, where
$(\mathcal F_N f)(z)=f(-1/(Nz))$. Neither assertion requires holomorphy at
cusps or a Fourier coefficient identity.

*Dependents:* `th:dilation`, `th:means`, `th:comparison`, `th:local`,
`lem:coeff`, `th:primshift`, `lem:manyinputs`, `cor:crude`,
`prop:alternative`, `lem:grid`, `prop:count`, `cor:patterns`.

#### `Inputs.GammaOneIntegralTransport`

F. Diamond and J. Im, [*Modular forms and modular curves*](https://wstein.org/edu/Fall2003/252/references/diamond-im/Diamond-Im-Modular_forms_and_modular_curves.pdf),
Theorem 12.3.4 and Remark 12.3.5.
For odd $N>4$ and natural weight $k$, let $f$ be a holomorphic form on
$\Gamma_1(N)$, including at the cusps, with integer coefficients at infinity
in $e^{2\pi iz}$ (width $1$). All coefficients of $z^{-k}f(-1/z)$ in
$e^{2\pi iz/N}$ (the expansion at zero after slashing, width $N$) lie in
$\mathbb Z[1/N,\zeta_N]\subseteq\mathbb C$, the subring generated by $1/N$
and $\zeta_N=e^{2\pi i/N}$ over the integers.

*Dependents:* `th:dilation`, `th:means`, `th:comparison`, `th:local`,
`lem:rank`, `lem:manyinputs`, `cor:crude`, `prop:alternative`, `lem:grid`,
`cor:patterns`.

#### `Inputs.GammaOneSturmModTwo`

J. Sturm, [*On the congruence of modular forms*](https://doi.org/10.1007/BFb0072985),
Theorem 1, with the zero form modulo two. For every positive odd $N$ and
natural $k$, let $f$ be a holomorphic form on $\Gamma_1(N)$, including at
its cusps, whose width-one expansion at infinity has integer coefficients
$a_n$. If $a_n$ is even for every $0\le n\le\lfloor k[\mathrm{SL}_2(\mathbb Z):\Gamma_1(N)]/12\rfloor$,
then all $a_n$ are even. The initial range includes the constant term.

*Dependents:* `th:dilation`, `th:means`, `th:comparison`, `th:local`,
`lem:rank`, `lem:manyinputs`, `cor:crude`, `prop:alternative`, `lem:grid`,
`cor:patterns`.

### Eta Hecke algebra and trace

[Lean declarations](PartitionParityEtaPowers/Inputs/Hecke.lean) ·
[Hecke input notes](blueprint/notes/hecke-inputs.md)

Here $C$, its coefficients $c_j(n)$, and $T_p$ are the characteristic-two
series and coefficient operators in [`Eta.lean`](PartitionParityEtaPowers/Eta.lean).
Let $W$ be the span of the positive powers $C^j$ with $\gcd(j,6)=1$, $W_{<a}$
the span of just those with $j<a$, and $W^{(5)}$ the span of the $C^{6r+5}$
for $r\ge0$. If $v$ has binary digits $v_i$, set $w(v)=\sum_i v_i4^i$.
The monomial $M_{r,s}$ is $C^{5+6w(r)+12w(s)}$; $S_n$ is the span of the
$M_{r,s}$ with $r+s<n$. Order the pairs by $(r+s,s)$ lexicographically.

#### `Inputs.EtaMonskyDegreeBound`

[Monsky], Theorem 2.17. For each prime $p>3$ and natural $j$ coprime to six,
$T_p C^j$ lies in the span of $C^i$ with $1\le i\le j$ and
$i\equiv pj\pmod{24}$.

*Dependents:* `th:dilation`, `th:means`, `th:comparison`, `th:etaintro`,
`th:local`, `lem:manyinputs`, `cor:crude`, `prop:alternative`, `lem:grid`,
`thm:toggle`, `cor:cosetlaw`, `lem:kerthirteen`, `thm:law`, `prop:transfer`,
`cor:patterns`.

#### `Inputs.EtaMonskyLeadingX`

[Monsky], Theorem 2.24, with Definitions 2.21 and 2.23. For $r>0$ and $s\ge0$,
$T_7 M_{r,s}-M_{r-1,s}$ lies in the span of the monomials preceding
$M_{r-1,s}$ in the order above.

*Dependents:* `th:etaintro`, `lem:kerthirteen`, `thm:law`.

#### `Inputs.EtaMonskyHeightLowering`

[Monsky], Lemma 4.8 and Theorem 4.9. For every natural $n$, both $T_7$ and
$T_{13}$ send $S_{n+1}$ into $S_n$.

*Dependents:* `th:etaintro`, `lem:kerthirteen`, `thm:law`.

#### `Inputs.EtaMonskyAdaptedBasis`

[Monsky], Corollary 4.13 and Theorem 4.14. There is an $\mathbb F_2$-basis
$m_{r,s}$ of $W^{(5)}$ indexed by natural pairs, with $m_{0,0}=C^5$.
The operator $T_7$ lowers the first index by one and gives zero at $r=0$;
$T_{13}$ lowers the second index by one and gives zero at $s=0$. For each
natural $n$, the basis elements with $r+s<n$ span $S_n$.

*Dependents:* `th:comparison`, `th:etaintro`, `th:local`, `thm:toggle`,
`cor:cosetlaw`, `lem:kerthirteen`, `thm:law`, `prop:transfer`, `cor:patterns`.

#### `Inputs.HasMonskyHeckeAction`

[Monsky], Corollary 4.21 and Theorems 5.3–5.5. Put $R=\mathbb F_2[[x,y]]$
and $\mathfrak m=(x,y)$. There exist $\lambda\in\mathfrak m$ and an injective
unital $\mathbb F_2$-algebra homomorphism
$R[\epsilon]/(\epsilon^2)\to\operatorname{End}_{\mathbb F_2}(W)$ under which
$x,y,Z=\lambda+\epsilon$ act as $T_7,T_{13},T_5$, respectively. For each prime
$p>3$, the same action gives $T_p$ on all of $W$ from an element of
$\mathfrak m$ if $p\equiv1\pmod6$, and from an element of $ZR$ if
$p\equiv5\pmod6$.

*Dependents:* `th:comparison`, `th:etaintro`, `th:local`, `thm:toggle`,
`cor:cosetlaw`, `thm:law`, `prop:transfer`, `cor:patterns`.

#### `Inputs.EtaJacobiCube`

[Charlton–Mauth–Medvedovsky], equations (2.3), (2.5), and (2.6).
In $\mathbb F_2[[q]]$, $C^3=\sum_{v>0,\,v\text{ odd}}q^{3v^2}$; the
coefficient is one precisely at the exponents $3v^2$ with $v$ positive and odd.

*Dependents:* `th:etaintro`, `lem:kerthirteen`, `thm:law`, `cor:exceptionalrange`.

#### `Inputs.EtaCmmFiveCoefficients`

[Charlton–Mauth–Medvedovsky], Proposition 6.1, restricted to $C^5$. For
all primes $p>3$, $c_5(p)=1$ if and only if $p\equiv5\pmod{24}$.

*Dependents:* `th:comparison`, `th:etaintro`, `th:local`, `thm:toggle`,
`cor:cosetlaw`, `thm:law`, `cor:patterns`.

#### `Inputs.HasCmmEtaTrace`

[Charlton–Mauth–Medvedovsky], Definition 3.7 and §6.1(v), (viii)–(ix),
restricted to the degree windows stable by [Monsky], Theorem 2.17.
There exists a compatible family of finite trace windows, one for each
natural cutoff $a$. At $a$ it consists of:

- A finite Galois subextension $N_a/\mathbb Q$ of a fixed algebraic closure,
  unramified at rational primes $p>3$.
- A commutative $\mathbb F_2$-algebra $A_a$ acting by an injective unital
  algebra map on $W_{<a}$, with image the subalgebra generated by the
  endomorphisms that agree with some $T_p$ ($p>3$ prime) on this window.
- A [group trace](PartitionParityEtaPowers/TraceAlgebra.lean) $t_a$ from
  $\operatorname{Gal}(N_a/\mathbb Q)$ to $A_a$: $t_a(1)=0$,
  $t_a(uv)=t_a(vu)$, and $t_a(uv)+t_a(u^{-1}v)=t_a(u)t_a(v)$.
  For every prime $p>3$ and every arithmetic Frobenius representative at
  $p$, its trace acts as $T_p$ on the window.

For any two cutoffs and any absolute Galois element, the trace actions of
its two restrictions must agree on all series in the intersection of the
windows. The fields need not be nested. No degree bound or pro-2
factorization is part of this hypothesis.

*Dependents:* `th:dilation`, `th:means`, `th:comparison`, `th:etaintro`,
`th:local`, `lem:manyinputs`, `cor:crude`, `prop:alternative`, `lem:grid`,
`thm:toggle`, `cor:cosetlaw`, `thm:law`, `prop:transfer`, `cor:patterns`.

### Character sums, divisors, and sieves

[Lean declarations](PartitionParityEtaPowers/Inputs/Sieve.lean) ·
[Sieve input notes](blueprint/notes/sieve-inputs.md)

#### `Inputs.PolyaVinogradov`

[Iwaniec–Kowalski], Theorem 12.5. One absolute constant $C>0$ works for
all integer moduli $q\ge2$, all nonprincipal complex Dirichlet characters
$\chi$ modulo $q$ (not necessarily primitive), and all integers $a,b$:
$|\sum_{a<n\le b}\chi(n\bmod q)|\le C\sqrt q\log q$.

*Dependents:* `th:dilation`, `th:means`, `th:comparison`, `th:local`,
`lem:manyinputs`, `cor:crude`, `prop:alternative`, `lem:grid`, `cor:patterns`.

#### `Inputs.DivisorLogLogBound`

Wigert's bound; G. Tenenbaum, *Introduction to Analytic and Probabilistic
Number Theory*, 3rd ed., §I.5.2. There is an absolute $C>0$ such that for
all integers $n\ge3$ the number of positive divisors of $n$ is at most
$\exp(C\log n/\log\log n)$.

*Dependents:* `th:dilation`, `th:means`, `th:comparison`, `th:local`,
`prop:alternative`, `lem:grid`, `cor:patterns`.

#### `Inputs.SecondDerivativeExpSum`

[Iwaniec–Kowalski], Corollary 8.13, (8.38). One absolute $C>0$ works for
all real phases $f$ twice continuously differentiable on $[a,b]$, with
$b-a\ge1$, and reals $\delta>0$, $\eta$ satisfying
$\delta\le |f''(x)|\le\eta\delta$ throughout the interval (derivatives within
$[a,b]$). With $e(u)=\exp(2\pi i u)$ the bound is
$$
\left|\sum_{\lceil a\rceil\le n\le\lfloor b\rfloor} e(f(n))\right|
\le C\left(\eta(b-a)\sqrt\delta+1/\sqrt\delta\right).
$$

*Dependents:* `th:means`, `lem:grid`.

#### `Inputs.ErdosTuranDiscrepancy`

P. Erdős and P. Turán, *On a problem in the theory of uniform distribution*,
[I](https://users.renyi.hu/~p_erdos/1948-02.pdf), Theorem III, and
[II](https://users.renyi.hu/~p_erdos/1948-03.pdf), proof. There is an absolute
$C>0$ such that for every finite index set $I$, real phases $x_i$ indexed by
$I$, integer $H\ge1$, and $0\le a\le b\le1$,
$$
\left|\#\{i\in I:a\le\{x_i\}<b\}-|I|(b-a)\right|
\le C\left(\frac{|I|}{H+1}+\sum_{h=1}^H\frac{1}{h}\left|\sum_{i\in I}e(hx_i)\right|\right).
$$
Here $\{x_i\}$ is the fractional part and repeated phases count at each
of their indices.

*Dependents:* `th:means`, `lem:grid`.

For the next two hypotheses let $A$ be a finite set of natural numbers and
$P$ a finite set of primes with $0<g(p)<1$ on $P$. Put
$M_P(z)=\prod_{p\in P,\,p<z}p$,
$V(w,z)=\prod_{p\in P,\,w\le p<z}(1-g(p))$, and let $S(A;P,z)$ count
members of $A$ prime to $M_P(z)$. Write
$$
R(X,Q,z)=\sum_{\substack{d\mid M_P(z)\\0<d<Q}}
\left|\#\{n\in A:d\mid n\}-X\prod_{p\mid d,\,p\text{ prime}}g(p)\right|.
$$
The dimension condition with parameters $(\kappa,K)$ is
$V(w,z)^{-1}\le (\log z/\log w)^\kappa(1+K/\log w)$ for every real
$2\le w<z$. The remainders and strict cutoffs are those in [`Sieve.lean`](PartitionParityEtaPowers/Inputs/Sieve.lean).

#### `Inputs.MatomakiLinearUpperSieve`

[Matomäki], §2, Lemma 2 and the following formula, with dimension $1$ and
sieve parameter $2$. For each real $K\ge2$ there are $C>0$ and $z_0\ge2$
such that for all $A,P,g$ as above satisfying the dimension condition
$(1,K)$, and for all real $X>1$ and $z\ge z_0$,
$S(A;P,z)\le C\bigl(XV(2,z)+R(X,z^2,z)\bigr)$.

*Dependents:* `th:means`, `lem:grid`.

#### `Inputs.MatomakiHalfDimensionalLowerSieve`

[Matomäki], §2, Lemma 2 and the following formula, with dimension $1/2$
and the positive lower sieve function at $9/8$. For each real $K\ge2$
there are $c,C>0$ and $z_0\ge2$ such that for all $A,P,g$ as above
satisfying the dimension condition $(1/2,K)$, and for all real $X>1$ and
$z\ge z_0$, one has $cXV(2,z)-C R(X,z^{9/8},z)\le S(A;P,z)$.

*Dependents:* `th:means`, `lem:grid`, `lem:mean-sieve`.

### Effective prime counts and quadratic characters

[Lean declarations](PartitionParityEtaPowers/Inputs/Effective.lean) ·
[Effective input notes](blueprint/notes/analytic-inputs.md)

#### `Inputs.EffectiveChebotarev31Over32`

C. Frei, E. Sofos and M. Widmer, [*Some applications of the quasi-Riemann hypothesis to class groups and small generators of number fields*](https://arxiv.org/abs/2610.18491v2),
Theorem 1.1, combined with [Cureton–Thorner], Theorem 1.1. For every finite
Galois extension $L/K$ of number fields, every conjugation-invariant subset
$S$ of $G=\operatorname{Gal}(L/K)$, and every real $Y>2$, put
$\beta=|S|/|G|$. Let $N_S(Y)$ count the nonzero prime ideals of $\mathcal O_K$
unramified in $L$ with absolute norm in the closed interval $[Y,2Y]$ and
arithmetic Frobenius in $S$ (each base prime is counted once). There is a
single absolute $C>0$ such that
$$
\left|N_S(Y)-\beta\int_Y^{2Y}\frac{dt}{\log t}\right|
\le C\beta Y^{31/32}\bigl(\log|\operatorname{disc}(L)|+[L:\mathbb Q]\log Y\bigr).
$$
Both the discriminant and degree on the right are absolute, and the
error retains the factor $\beta$.

*Dependents:* `th:comparison`, `th:local`, `prop:transfer`,
`cor:exceptionalrange`, `cor:patterns`.

#### `Inputs.QuadraticLFunctionZeroFree31Over32`

[Cureton–Thorner], Corollary 1.2, in the nonprincipal quadratic case.
For every positive integer modulus $q$ and every nonprincipal complex
Dirichlet character $\chi$ modulo $q$ with values in $\{0,1,-1\}$, the
continued Dirichlet $L(s,\chi)$ is nonzero for all complex $s$ with
$\operatorname{Re}(s)>31/32$. Primitivity is not required in the Lean input.

*Dependents:* `th:comparison`, `th:local`, `lem:scaled`, `prop:count`,
`cor:patterns`.

#### `Inputs.GoodDiscriminantEulerProduct`

J. Bellaïche, B. Green and K. Soundararajan,
[*Nonzero coefficients of half-integral weight modular forms mod ℓ*](https://doi.org/10.1007/s40687-018-0123-7),
Lemma 7 in [arXiv:1704.07440](https://arxiv.org/abs/1704.07440).
There are absolute constants $C>0$, $X_0\ge3$ with the following property.
Let $X\ge X_0$ be real, $1\le a\le X$ an integer, $d$ a nonzero fundamental
discriminant, and $m$ a natural number with $-4a=dm^2$. Let $\chi$ be a
complex Dirichlet character modulo $|d|$ whose value at each odd prime $p$ is the
Jacobi symbol $(d/p)$ and whose value at $2$ is $0$ for even $d$, $1$ for
$d\equiv1,7\pmod8$, and $-1$ for $d\equiv3,5\pmod8$. If $L(s,\chi)\ne0$
whenever $\operatorname{Re}(s)>99/100$ and $|\operatorname{Im}(s)|\le|d|$,
then
$$
\prod_{\substack{2<p\le X^{1/4}\\p\text{ prime}}}
\left(1-\frac{(-4a/p)}p\right)\le C\log\log X.
$$
The factors use the imprimitive numerator $-4a$, not $d$. The omitted
factor at $2$ would be one.

*Dependents:* `th:comparison`, `th:local`, `lem:scaled`, `prop:count`,
`cor:patterns`.

[Monsky]: https://arxiv.org/abs/1508.07523v2 "P. Monsky, A Hecke algebra attached to mod 2 modular forms of level 3"
[Charlton–Mauth–Medvedovsky]: https://doi.org/10.1007/s40687-025-00507-9 "S. Charlton, L. Mauth and A. Medvedovsky, On the parity of coefficients of eta powers"
[Iwaniec–Kowalski]: https://doi.org/10.1090/coll/053 "H. Iwaniec and E. Kowalski, Analytic Number Theory"
[Matomäki]: https://doi.org/10.1016/j.jnt.2007.01.013 "K. Matomäki, The binary Goldbach problem with one prime of the form p=k²+l²+1"
[Cureton–Thorner]: https://hexagonmath.org/2610.00200?version=2 "D. Cureton and J. Thorner, A quasi-Riemann hypothesis for Dedekind zeta functions"

## The revision of December 2026

The manuscript was revised in December 2026.  The revision changes six
numbered results and adds five.  All of them are proved against the revised statements;
this section records what the revision changed, how each new result is proved, and how the
Lean statements depart from the manuscript.  `RESULTS.md` carries the per-result audit.

### What the revision changes

| Result | Previous | Revised |
| --- | --- | --- |
| `th:dilation` (1.3) | `d_* = μ/(1+φμ) = 0.06524758…` | `(23-8√5)/33 = 0.15489261…` |
| `th:density` | — | new: `d(ρ)` for `3/4 < ρ < R` |
| `th:means` (1.4) | `av(r) > 0.79059` | `av(r) > 0.790739` |
| `th:means` (1.5) | `av(r) ≥ 2160583/2700000` | `av(r) > 0.800657` |
| `th:means`, dichotomy | `Λ > 49/60` or `av(r) > 4/5` | `Λ > 0.8173` or `av(r) > 4/5` |
| `th:comparison`, `th:local` | `th:dilation` with `d_*` | `d_*` in general; the revised constant and `th:density` when the multipliers of each comparison have rational-square quotients |
| `cor:patterns` | density `d_*` | `d_*` in general; `(23-8√5)/33` when the `m_i` share a squarefree part |
| `lem:cover`, `prop:cover`, `lem:squareclass`, `lem:interval` | — | new |
| `lem:mean-sieve` | unrestricted data, `d = Bt+u²` | restricted data with a common squarefree part, `d = (Bt+u²)/J` in a residue class mod `6JM` |

### Formalized against the revised statements

Everything in this section is proved and axiom-clean.

- **`lem:cover`** (new Lemma 8.1) is proved outright, in
  `PartitionParityEtaPowers/Exponents/CoverLemma.lean`, with the objective in
  `Objectives/Cover.lean`.  It is the manuscript's form of the rising-sun argument that
  `Exponents/EndpointCover.lean` already contained: the latter uses a strict density
  inequality and `β < 1`, and letting that parameter increase to `β` gives the weak
  inequality and `β = 1`.
- **The constants of `th:density`** are all verified in
  `PartitionParityEtaPowers/Exponents/DensityConstants.lean`:
  - `betaRho_goldenExponent : betaRho goldenExponent = 1 - goldenExponent`, the second
    intercept of the revised Figure 2;
  - `densityFn_goldenExponent : densityFn goldenExponent = (23 - 8√5)/33`, the constant of
    the revised (1.3), including that the maximum in `densityFn` is attained by the second
    covering and that `2R·betaRho R ≤ 1`, so `coverD2` takes its first branch;
  - `densityFn_four_fifths : densityFn (4/5) = 3/10`;
  - `densityFn_seventy_nine : densityFn 0.79 = 50/129`, where `betaRho 0.79 = 1` and the
    *first* covering is the operative one;
  - `densityFn_point_eight_zero_nine : 0.1552 < densityFn 0.809`.
- **`prop:cover` (Proposition 8.2) is proved in full**, in
  `PartitionParityEtaPowers/Exponents/DoubleCover.lean`, resting on three supports:
  - `CoverMass.lean` introduces `M(T) = |E ∩ [e,T]|` and proves it monotone, bounded by `T`,
    and additive across a cutoff (the two windows share one point, which is null);
  - `cover_step` applies `lem:cover` to the dilated bad set `Ψ·([c, T/Ψ] \ E)`, checking that
    the window the hypothesis supplies lies inside `[ψc, T]`;
  - `LiminfRecursion.lean` supplies the fixed-point step: from `a·T + b·M(T/k) - C ≤ M(T)`
    for large `T`, with `b ≥ 0` and `k > 1`, it derives `a + (b/k)·δ ≤ δ` for
    `δ = liminf M(T)/T`.

  The three bounds are then obtained as the manuscript does them.  `β/(1+Ψβ)` needs no
  recursion at all: bounding both sides of `cover_step` by `M(T)` itself closes it at finite
  `T`, and the constant is the `T → ∞` limit.  For `Ψβ ≤ 1`, the weights `1-Ψβ` and `Ψβ`
  applied to `eq:cover1` and `eq:cover2` cancel `M(T/Ψ)` and leave a single recursion in
  `M(T/(ψΨ))`, whose fixed point is `(ψβ-Ψβ²)/(ψ-Ψβ²)`.  For `Ψβ > 1` the hypothesis is
  weakened to the density `1/Ψ`, for which `Ψβ = 1`, and the same formula evaluates to
  `(ψ-1)/(ψΨ-1)` -- which is exactly how the second branch of `coverD2` arises.
- **`lem:squareclass` is proved outright**, in
  `PartitionParityEtaPowers/Objectives/SquareClass.lean`.  The hypothesis is stated as
  `HasCommonSquarefreePart`, without a squarefree-part function: two positive integers share
  a squarefree part exactly when each becomes the other after multiplication by a square,
  which is the form the sieve uses.  Every member of `shiftSet F S` is `b·h²` with `b ∈ F`
  and `h ∣ M`, so the shifts inherit the common squarefree part of the multipliers.
- **The revised `lem:mean-sieve` is proved**, with its spec layer in place:
  `MeanSieveColumnOn` (coprimality to every positive `j·Bℓ − v²` for `j ∈ 𝒥_F`),
  `MeanSieveClass` (the admissible classes `κ` modulo `6JM`), and `meanSieveCountOn` (the
  column `(Bt+u²)/J`).  `Exponents/MeanSieveGeneral.lean` proves that this specializes
  exactly to the previous objects when `𝒥_F = {1}`, `M = 1`, `κ = 1`, so the generalization
  is faithful and the previously verified case is the one unrestricted data use.  The
  restricted case is proved from it: the sieving primes are coprime to `J`, so `m` divides
  `(Bt+u²)/J` exactly when it divides `Bt+u²` and the Chinese-remainder count is the
  previous one with the step of the progression changed; and the dimension estimate holds
  for the `c`-twist because `columnDensity` does not involve the multiplier.

- **`lem:interval` (§9.4) is proved**, in `Objectives/Interval.lean`, from
  `prop:alternative` on top of the sieved plateau.  Sieving the columns makes every common
  divisor one, so a single choice of inputs serves every dilation `B` between `Z^b` and `P`
  rather than a single `B`; the selection of the largest power of four `B` with `X_B ≤ Z^w`
  is what turns one cutoff into the stated bound for every `w` in `[u₀, 2ρ]`.  Its
  proportion at the golden exponent is `1 - R = 0.190983…`, against the `0.072949…` of
  `Exponents/GoldenPersistence.lean`, which is what lets the revised constants exceed
  `generalDensityBound`.
- **The density constant is now a parameter.**  `DilationBounds` was a fixed predicate
  carrying `densityBound`; it is now `DilationBoundsWith d` for a constant `d`, with
  `DilationBounds = DilationBoundsWith densityBound`.  This is forced by the revision: the
  revised `th:comparison` keeps `d_*` (now `generalDensityBound`) for a general comparison
  and only reaches the larger constant under the square-class hypothesis.  The whole of the
  previously verified argument of §§8–9 carries over unchanged to
  `DilationBoundsWith generalDensityBound`, and is preserved under the names
  `smallerCount_dilationBoundsGeneral` and `lowerMean_parityRate_boundsPrevious`, both of
  which remain axiom-clean.

### Departures in the Lean statements

Every numbered result of the revised manuscript is proved, and the axiom audit of all
twenty-nine returns exactly `propext`, `Classical.choice` and `Quot.sound`.  The statements
depart from the manuscript only as follows.

- **The half-dimensional lower sieve is an explicit hypothesis of five more results.**
  `th:dilation`, `th:density`, `th:comparison`, `th:local` and `cor:patterns` now carry
  `Inputs.MatomakiHalfDimensionalLowerSieve`, because each of them reaches its revised
  constant through the interval lemma, whose sieve of the columns rests on that input.  In
  the manuscript the dependence is the same; it is explicit here because the Lean statements
  name their literature inputs.
- **`lem:mean-sieve` carries two side conditions on the data.**  The objective adds
  `∀ p ∈ S, 5 ≤ p` (the restricted data of the revision use no prime below five) and
  `((shiftSet F S).sup id : ℝ) ≤ K` (the data constant dominates the largest shift).  Both
  are supplied by the restricted data the manuscript constructs; they are stated because the
  general objective quantifies over data the manuscript never forms.
- **Three declarations raise `maxHeartbeats`.**  `exists_meanSieve_exceptional_sets_on`,
  `isolate_plateau_sieved` and `densityFn_le_lowerLogDensity` each exceed the default
  elaboration budget.  The cell lemmas of §10.5 raise it too, and
  `Exponents/MeanNumeric.lean` raises `maxRecDepth`, because the kernel evaluates several
  thousand exact rational cells there.
- **Some previously private declarations are now public.**  `Exponents/GridTailTests.lean`
  exposes `minimumRate_eq_cutoff`, `exponentAt_smallerCount_bounds` and
  `minimumRate_measurable`; `Exponents/DistributionTests.lean` exposes `tendsto_closed_tail`.
  The revised §10.3 needs them outside their own files.
- **`meanTailOne` is stated at an abstract level.**  The previous version fixed the second
  level to `B_1 x`; the revised argument uses it at `B_0 x` as well, so the level is now a
  parameter.  The previous use is the instance `B = B_1 x`.

### How §10.5 is formalized

The rewritten §10.3 and the cell evaluation of §10.5 occupy eight modules under
`PartitionParityEtaPowers/Exponents/`.

- **`LogPade.lean`** proves the two logarithmic inequalities the gain argument needs:
  `2d/(2-d) ≤ -log(1-d)` and `-log(1-cd) ≤ cd + c²(-log(1-d) - d)` for `c ≤ 1`.  Both come
  from one derivative comparison, so no power series is formalized.
- **`MeanProportion.lean`** defines `κ₀`, the cover depth `D`, `κ₁` and `κ₂`, and reduces the
  manuscript's `Π' ≥ κ₂` to a single algebraic lemma together with those two inequalities.
- **`MeanCover.lean`** defines `MeanIntervalAt x u_L`, derives it from the interval lemma at
  `L = 1` and from the upper limiting exponent at `L < 1`, and proves `eq:tail1`,
  `eq:tail2` and `eq:tail3` from it.  `IntervalCountBound.mono` passes the interval bound
  from the ordinary comparison count to the smaller count.
- **`MeanIntegral.lean`** proves `eq:mean-star`: the mean of a weak occupation limit is at
  least `x_L` plus the integral of `Υ` over `[x_L, R]`.  The two changes of variable use
  `intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos`, which needs no regularity of
  the tail function, and the identity `G - ω·min{G, 1-G} = W G + ω(2G-1)₊` keeps every
  integrand a product of a monotone function and a continuous one.
- **`MeanCells.lean`** defines the cell constants `κ₁⁻`, `κ₁⁺`, `κ₂⁻`, `G⁻` and the cell
  lower bound, and proves that the cell constant is a lower bound for the integrand
  throughout the cell.  The slope condition on `Υ` past `1/2` is discharged from
  `(1-b_L)² ≤ 18 c_L`, which holds at all three levels.
- **`MeanQuadrature.lean`** carries the exact arithmetic.  `Rat` is not kernel-reducible,
  because `Nat.gcd` is defined by well-founded recursion, so the cells are evaluated in
  unreduced fractions: a pair of integers with no common factor removed.  `FOK` records that
  such a pair has a positive denominator and represents a given real, and its closure lemmas
  carry the whole cell constant from the integers to the reals one operation at a time.
- **`MeanAssembly.lean`** combines `eq:mean-star`, the cell bounds and the quadrature sum.
- **`MeanNumeric.lean`** is the evaluation: 4612 cells at `L = 1`, 2528 at `L = 49/60` and
  2723 at `L = 0.8173`, in chunks of 256, giving the totals `17025377624`, `175067418281`
  and `187740135584` in units of `10⁻¹⁴`.  With the certified rational lower bounds for the
  base points these give `0.79073967`, `0.80065726` and `0.80000439`, against the
  manuscript's `0.790739`, `0.800657` and `4/5`.  The margins are `6.7·10⁻⁷`, `2.6·10⁻⁷` and
  `4.4·10⁻⁶`, so the exact arithmetic is not a convenience: floating point would not settle
  the second one.
