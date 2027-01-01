# Walsh Signed-Support Coset Classification and $K_3 \to K_4$ Extraction Barriers

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25873143.svg)](https://doi.org/10.5281/zenodo.25873143)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

A10 (`fwz-k4-walsh-cocycle-barrier`) targets **Lean 4.37.1 + Mathlib v4.37.1**. Its three comparator statements concern Walsh extremizers, attained blowup bounds, and an obstruction to a specified clean-subset lifting procedure. These are original statements motivated by Fox, Wigderson, and Zhou, *Finding blowups one vertex at a time*, [arXiv:2605.23301](https://arxiv.org/abs/2605.23301).

The supplied metadata records all three statements as proved in `Solution`, with `0 sorry`, `0 native_decide`, and standard Lean axioms only. The supplied `Challenge.lean` contains three `sorry` placeholders specifying the targets. The proof implementation and verification outputs were not supplied or checked for this documentation update; the retained automation and review records are project reports.

Write $U=\mathbb F_2^k$, $V=\{0,1\}\times U$, and $N=|V|=2^{k+1}$. Addition in $U$ means XOR. Let $\chi(u,v)=(-1)^{\langle u,v\rangle}$, $P_T=\operatorname{proj}T$, $f_T=\operatorname{signedInd}T$, and $D=\operatorname{triadDisc}(X,Y,Z)$. Lean's natural-number expression `k / 2` means $\lfloor k/2\rfloor$.

## 1. Signed-support and coset classification

`FwzK4WalshCocycleBarrier.walsh_subspace_and_3box_signed_support_coset_classification`

This theorem has six conjuncts.

1. **Walsh 2-boxes.** For all $A,B\subseteq U$,
   \[
   \operatorname{walshBoxSum}(A,B)^2\le |A||B|2^k.
   \]
   For nonempty $A,B$, equality holds exactly when $A$ is a linear subspace and $B=A^\perp$.

2. **Universal symmetric 3-box bound.** For all $X,Y,Z\subseteq V$,
   \[
   D^2\le |X||Y||Z|\min(|X|,|Y|,|Z|)2^k.
   \]

3. **General ordered equality classification.** For nonempty $X,Y,Z$ with $|Y|\le |Z|$,
   \[
   D^2=|X||Y|^2|Z|2^k
   \]
   holds exactly when all three factors are antipodally pure and the following structural data exist.

   There are an even subspace $H\le U$, a point $b_0\in P_Y$, and a quadratic cocycle $\psi$, taking values in $\{\pm1\}$ on $H$, such that
   \[
   \psi(s+t)=\psi(s)\psi(t)\chi(s,t)\qquad(s,t\in H).
   \]
   Here “even” means $\langle h,h\rangle=0$ for every $h\in H$. The supports satisfy
   \[
   P_Y\subseteq b_0+H,\qquad P_X+H=P_X,\qquad P_Z+H=P_Z,
   \qquad |H|\mid |X|,\quad |H|\mid |Z|.
   \]
   Their signs satisfy
   \[
   f_Y(b)=f_Y(b_0)\psi(b+b_0)\chi(b_0,b+b_0)\qquad(b\in P_Y),
   \]
   and, for $T=X,Z$,
   \[
   f_T(v+h)=f_T(v)\psi(h)\chi(v,h)\qquad(v\in P_T,\ h\in H).
   \]
   Finally, there are $\sigma\in\{\pm1\}$ and a positive integer $M\mid 2^k$ such that
   \[
   |X|M^2=|Z|2^k,\qquad
   \widehat f_Z(u+b_0)=\sigma M\chi(u,b_0)f_X(u)\quad(u\in U),
   \]
   where $\widehat f_Z(w)=\sum_{v\in U}f_Z(v)\chi(w,v)$.

   The multiplier in this equivalence is $|Y|$. Symmetric-bound equality is covered by placing a smallest factor in the $Y$ position.

4. **Equal-cardinality classification.** For nonempty factors of equal size, equality in the symmetric bound holds exactly when the factors are antipodally pure and their projections are
   \[
   P_X=a_0+H,\qquad P_Y=b_0+H,\qquad P_Z=c_0+H
   \]
   for an even subspace $H$ with $H^\perp\subseteq H$. A common quadratic cocycle $\psi$ must satisfy
   \[
   \psi(h)=\chi(a_0+b_0+c_0,h)\qquad(h\in H^\perp),
   \]
   together with
   \[
   f_T(v_T+h)=f_T(v_T)\psi(h)\chi(v_T,h)\qquad(h\in H),
   \]
   for $(T,v_T)=(X,a_0),(Y,b_0),(Z,c_0)$.

5. **Exact realizable size spectrum.** For $s>0$, equal-size factors with
   \[
   |X|=|Y|=|Z|=s,\qquad D^2=s^4\,2^k
   \]
   exist exactly when
   \[
   2\mid k,\qquad
   s=2^d,\qquad
   \lfloor k/2\rfloor\le d\le k,\qquad
   k=0\ \text{or}\ d<k.
   \]
   Thus $k=0$ permits precisely $s=1$; positive even $k$ permits $k/2\le d\le k-1$; odd $k$ permits no positive equal-size extremizer.

6. **Monochromatic `walshTri` boxes.** If every triple in $X\times Y\times Z$ has cocycle sign $+1$ and each factor has size at least $t$, then
   \[
   t^2\le 2^k,\qquad t\le 2^{\lfloor k/2\rfloor}.
   \]
   When all three sizes equal $t$ and $t^2=2^k$, monochromaticity is equivalent to antipodal purity and projections onto cosets $a_0+H,b_0+H,c_0+H$ of a Lagrangian subspace $H^\perp=H$, with
   \[
   f_X(a_0)f_Y(b_0)f_Z(c_0)
   \chi(a_0,b_0)\chi(b_0,c_0)\chi(c_0,a_0)=1
   \]
   and, for every $h\in H$,
   \[
   \begin{aligned}
   f_X(a_0+h)&=f_X(a_0)\chi(b_0+c_0,h),\\
   f_Y(b_0+h)&=f_Y(b_0)\chi(a_0+c_0,h),\\
   f_Z(c_0+h)&=f_Z(c_0)\chi(a_0+b_0,h).
   \end{aligned}
   \]
   This equivalence assumes $t^2=2^k$, which forces even $k$.

## 2. Regular Walsh relation and attained blowup ceiling

`FwzK4WalshCocycleBarrier.walsh_regular_graph_dense_K4_and_sharp_sqrt_blowup_ceiling`

Every vertex has exactly $2^k=N/2$ neighbors under `walshAdj`. For **$k\ge1$**, the ordered count satisfies
\[
4|\operatorname{K4Set}(k)|=2^{4k}+3\cdot2^{3k},
\qquad
64|\operatorname{K4Set}(k)|=N^4+3\cdot2^{3k+4}>N^4.
\]

Every `IsBlowup4 walshAdj A B C D` whose four part sizes are at least $t$ satisfies
\[
t\le 2^{\lfloor k/2\rfloor},
\qquad 2t^2\le N.
\]
There exists $L$ of size $2^{\lfloor k/2\rfloor}$ with `IsBlowup4 walshAdj L L L L`, so the first bound is attained. The two inequalities are not generally equivalent.

For every seed $S$,
\[
2|S||\operatorname{commonNbr}(S)|\le N,\qquad
8|S|^3|\operatorname{commonK3Set}(S)|\le N^3.
\]
For an injective $m$-step selection and natural numbers $\mathrm{num}>0,\mathrm{den}$, retention of a fraction $\mathrm{num}/\mathrm{den}$ of the respective ambient counts gives
\[
2\,\mathrm{num}\,m\le\mathrm{den},
\qquad\text{or}\qquad
8\,\mathrm{num}\,m^3\le\mathrm{den},
\]
under the corresponding retention hypothesis.

These are binary-relation and labeled-part statements: `walshAdj` can have loops, `K4Set` counts ordered tuples without requiring distinct coordinates, and `IsBlowup4` does not require disjoint coordinate sets.

## 3. Clean-subset lifting and its ballast obstruction

`FwzK4WalshCocycleBarrier.ballast_clean_subset_k3_to_k4_lifting_obstruction`

For any `Graph4`, `TriangleOracle G γ₀ M₀ t` together with `CleanSubsetSelection G γ₀ M₀ t` yields `Complete4 G A B C S` with all four sets of cardinality $t$.

For every $k$, `BallastGraph4 k` satisfies
\[
64\,\operatorname{countK4}(k)=N^4+6N^3\ge N^4,
\qquad N\le2|\operatorname{common}(S)|
\]
for every seed $S$. Here $N$ is the size of each labeled part, and the density normalization is $N^4$.

Every cleaned triple satisfying `Common4 (BallastGraph4 k) S X Y Z` obeys
\[
\operatorname{TriCount}(X,Y,Z)\le|\operatorname{active}(S)|^3,
\qquad
8|S|^3\operatorname{TriCount}(X,Y,Z)\le N^3.
\]
Consequently,
\[
\alpha>0,\quad\gamma_0>0,\quad M_0\ge\alpha N,\quad
8\alpha^3\gamma_0t^3>1
\]
imply `¬ CleanSubsetSelection (BallastGraph4 k) γ₀ M₀ t`, uniformly in $k$. This obstructs the specified clean-subset lifting condition; it does not establish impossibility of every $K_4$ extraction procedure.

## Building and verifying

The project's verification commands are:

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

`comparator.json` lists exactly the three theorem names above, maps `Challenge` to `Solution`, and permits `propext`, `Quot.sound`, and `Classical.choice`. No verification commands were executed for this update.

The replacement module docstring is 24 lines. The supplied expanded `Challenge.lean` listing requires additional source compaction to meet a 295-line total; replacing only its module docstring is insufficient.
