/-
The operator space of a coloured surface at a parameter of the Kauffman bracket.
-/
import Canon.Skein.Algebra
import Canon.Skein.Cable
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.QuantumRep.Colour
import Canon.WRT.KirbyColor
import Canon.Lemmas.QuantumRep.Thickened

/-!
# The operator space of a coloured surface

Let `S` be an oriented surface with a set `P` of marked points, let `A` be a non-zero complex
number, and let every boundary component and every marked point carry a colour, a natural
number.  The Witten–Reshetikhin–Turaev theory at the parameter `A`, a root of unity, gives a
finite-dimensional vector space `V` on which the skein module of the thickened punctured surface
acts by curve operators.  The operators obtained in this way form a quotient of the skein
module, which is defined here without constructing `V`: a skein is divided out when it pairs to
zero with everything that can be glued to the thickened surface, the value of a pairing being
the invariant of the closed three-manifold obtained, given by its surgery formula.

## Main definitions

* `QuantumRep.OperatorSpace.level A`: the level of the theory at the parameter `A`, read off
  the order of `A`.
* `QuantumRep.OperatorSpace.surgeryBracket A N`: the class, in the skein module of `ℝ³`, of a
  framed link together with a surgery link coloured by the Kirby colour of the level of `A`.
* `QuantumRep.radical o A`: the skeins of an oriented three-manifold that pair to zero, in every
  embedding into `ℝ³`, with every surgery link and every framed link in the complement.
* `QuantumRep.OperatorSpace o P A c d`: the skein module of the thickened punctured surface
  modulo the radical and the relations fixing the value of the curves around boundary
  components and marked points.
* `QuantumRep.OperatorSpace.mk o P A c d L`: the class of a framed link.
-/

open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The level of the theory at the parameter `A`: the multiplicative order of `A ^ 4`.  When `A`
is a primitive `4r`-th root of unity, the parameter of the SU(2) theory of level `r`, this is
`r`; it is also `r` when `A` is a primitive `2r`-th root of unity with `r` odd, the parameter of
the SO(3) theory.  In both cases the Kirby colour of this level is the sum of the terms
`⟨e_i⟩ e_i` with `i ≤ r - 2`.  When `A` is not a root of unity the level is `0`, and the Kirby
colour is zero. -/
def OperatorSpace.level (A : ℂˣ) : ℕ :=
  orderOf (A ^ 4)

/-- The bracket of a framed link of `ℝ³` in the presence of a surgery link `K` with `m`
components: the class, in the skein module of `ℝ³`, of the link together with `K`, every
component of `K` being coloured by the Kirby colour `ω` of the level of `A`.  The framed link
`N k` is the link together with the parallel cable of `K` with multiplicities `k`, and the
bracket is the sum over `k` of the class of `N k` multiplied by the coefficients of `X ^ k c` in
`ω`, one for each component `c` of `K`.  This is the surgery formula for the invariant of the
link in the closed three-manifold obtained by surgery on `K`, without the normalising factor of
that formula, which depends on `K` alone. -/
def OperatorSpace.surgeryBracket (A : ℂˣ) {m : ℕ}
    (N : (Fin m → ℕ) → Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    Skein.SkeinModule (Manifold.Orientation.euclidean 3) ℂ A :=
  ∑ k ∈ Fintype.piFinset fun _ : Fin m => (WRT.kirbyColor A (OperatorSpace.level A)).support,
    (∏ c, (WRT.kirbyColor A (OperatorSpace.level A)).coeff (k c)) •
      Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A (N k)

section Radical

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The radical of the skein module of an oriented manifold `M` at the parameter `A`: the
skeins of `M` that pair to zero with everything that can be glued to `M` to make a closed
three-manifold presented by surgery on a framed link of `ℝ³`, the value of a pairing being the
surgery bracket at the level of `A`.

It is the span of the combinations `∑ aᵢ [Lᵢ]` of classes of framed links with the following
property.  Let `j` be a smooth injective orientation-preserving map of `M` into `ℝ³`, let `K` be
a framed link of `ℝ³` with `m` components, given by bands `K c`, that misses the image of `j`,
and let `L'` be a framed link of `ℝ³` that misses the image of `j` and `K`.  Surgery on `K`
replaces the complement of the image of `j` by another three-manifold containing `L'`.  Then
the combination `∑ aᵢ ⟨j(Lᵢ) ∪ L' ∪ ω(K)⟩` of surgery brackets vanishes in the skein module of
`ℝ³`.  The framed links `j(Lᵢ) ∪ L'` together with the parallel cables of `K` enter as framed
links `Nᵢ k` of `ℝ³` with these underlying sets.

The conditions without surgery, those with `m = 0`, imply all the others, because a coloured
surgery link is a combination of framed links in the complement
(`QuantumRep.mem_radical_iff`): a skein lies in the radical exactly when it vanishes in every
embedding into `ℝ³`, whatever framed link is put in the complement.  If `M` has no such map
into `ℝ³`, as when its dimension is not three, the condition is empty and the radical is the
whole skein module. -/
def radical (o : Manifold.Orientation I M) (A : ℂˣ) : Submodule ℂ (Skein.SkeinModule o ℂ A) :=
  Submodule.span ℂ {x | ∃ (n : ℕ) (a : Fin n → ℂ) (L : Fin n → Skein.FramedLink I M),
    x = ∑ i, a i • Skein.SkeinModule.mk o ℂ A (L i) ∧
    ∀ (j : M → EuclideanSpace ℝ (Fin 3)) (m : ℕ)
      (K : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
      (L' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (N : Fin n → (Fin m → ℕ) → Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
      ContMDiff I (𝓡 3) ∞ j → Function.Injective j →
      o.Preserves (Manifold.Orientation.euclidean 3) j →
      Skein.IsBandFamily (𝓡 3) K →
      Disjoint (Set.range j) (Skein.bandSet K) →
      Disjoint (Set.range j) (L' : Set (EuclideanSpace ℝ (Fin 3))) →
      Disjoint (Skein.bandSet K) (L' : Set (EuclideanSpace ℝ (Fin 3))) →
      (∀ i k, (N i k : Set (EuclideanSpace ℝ (Fin 3))) =
        j '' (L i : Set M) ∪ L' ∪ Skein.cable (𝓡 3) K k) →
      ∑ i, a i • OperatorSpace.surgeryBracket A (N i) = 0}

end Radical

/-- The subset of `S × ℝ` underlying a framed link of the thickened punctured surface. -/
def shadow {P : Set S} (L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)) :
    Set (S × ℝ) :=
  Prod.map Subtype.val id '' (L : Set (punctured P × ℝ))

section Relations

variable {P : Set S} (o₃ : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ))

/-- The relations fixing the curves around the marked points, in the skein module of the
thickened punctured surface `(S ∖ P) × ℝ` with the orientation `o₃`.  Let `D` be a closed disc in
`S`, the image of the closed unit disc of `ℂ` under a continuous injective map `e`, whose centre
`e 0` is a marked point and which contains no other point of the closure of `P`.  Let `L` be a
framed link with no point above `D`, and `L'` the framed link made of `L` and the band of height
`[-1, 1]` above the boundary circle of `D`.  The relation is `[L'] - λ [L]`, where `λ` is the
scalar `peripheralValue A (d (e 0))` of the colour of the marked point. -/
def markedPointRelators (A : ℂˣ) (d : S → ℕ) : Set (Skein.SkeinModule o₃ ℂ A) :=
  {x | ∃ (L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)) (e : ℂ → S),
    e 0 ∈ P ∧ ContinuousOn e (Metric.closedBall 0 1) ∧ Set.InjOn e (Metric.closedBall 0 1) ∧
    e '' Metric.closedBall 0 1 ∩ closure P = {e 0} ∧
    Disjoint (shadow L) ((e '' Metric.closedBall 0 1) ×ˢ Set.univ) ∧
    shadow L' = shadow L ∪ (e '' Metric.sphere 0 1) ×ˢ Set.Icc (-1) 1 ∧
    x = Skein.SkeinModule.mk o₃ ℂ A L' -
      peripheralValue (A : ℂ) (d (e 0)) • Skein.SkeinModule.mk o₃ ℂ A L}

/-- The relations fixing the curves parallel to the boundary, in the skein module of the
thickened punctured surface `(S ∖ P) × ℝ` with the orientation `o₃`.  Let `b` be a connected
component of the boundary of `S` and `C` a closed collar of `b` in `S`: the image of the cylinder
`Circle × [0, 1]` under a continuous injective map `e` which maps the circle at level `0` onto
`b`, and which misses the closure of `P`.  Let `L` be a framed link with no point above `C`, and
`L'` the framed link made of `L` and the band of height `[-1, 1]` above the circle at level `1`
of the collar.  The relation is `[L'] - λ [L]`, where `λ` is the scalar `peripheralValue A (c b)`
of the colour of `b`. -/
def boundaryRelators (A : ℂˣ) (c : ConnectedComponents (I.boundary S) → ℕ) :
    Set (Skein.SkeinModule o₃ ℂ A) :=
  {x | ∃ (L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)) (e : Circle × ℝ → S)
      (b : ConnectedComponents (I.boundary S)),
    ContinuousOn e (Set.univ ×ˢ Set.Icc 0 1) ∧ Set.InjOn e (Set.univ ×ˢ Set.Icc 0 1) ∧
    e '' (Set.univ ×ˢ {0}) = Subtype.val '' (ConnectedComponents.mk ⁻¹' {b}) ∧
    Disjoint (e '' (Set.univ ×ˢ Set.Icc 0 1)) (closure P) ∧
    Disjoint (shadow L) ((e '' (Set.univ ×ˢ Set.Icc 0 1)) ×ˢ Set.univ) ∧
    shadow L' = shadow L ∪ (e '' (Set.univ ×ˢ {1})) ×ˢ Set.Icc (-1) 1 ∧
    x = Skein.SkeinModule.mk o₃ ℂ A L' -
      peripheralValue (A : ℂ) (c b) • Skein.SkeinModule.mk o₃ ℂ A L}

/-- The submodule of the skein module of the thickened punctured surface, with the orientation
`o₃`, by which the operator space is the quotient: the sum of the radical and of the span of the
two families of relations above. -/
def relations (A : ℂˣ) (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ) :
    Submodule ℂ (Skein.SkeinModule o₃ ℂ A) :=
  radical o₃ A ⊔ Submodule.span ℂ (markedPointRelators o₃ A d ∪ boundaryRelators o₃ A c)

end Relations

/-- The operator space of the coloured marked surface `(S, P)` at the parameter `A`, where the
boundary components have the colours `c` and the marked points the colours `d`: the skein
module of the thickened punctured surface `(S ∖ P) × ℝ` divided by the radical, that is, by the
skeins that pair to zero with all that can be glued to the thickened surface, and by the
relations giving a curve around a marked point or parallel to a boundary component the scalar
`peripheralValue A k` of the colour `k` there.  On a closed surface without marked points there
is nothing to colour, and this is the space of all operators of the theory on the surface.  In
general it is the space of operators for the single labelling given by `c` and `d`: one of the
summands of the space that the thickened surface spans when the labels are left free.  The
theory of level `r` in the count of `level`, which is the theory `V_p` with `p = 2r` and has the
level `r - 2` when levels are counted from `0`, is the case of a primitive `4r`-th root of unity
`A` and of colours between `0` and `r - 2`; the SO(3) theory `V_p` with `p = r` odd is the case
of a primitive `2r`-th root of unity and of even colours up to `r - 3`.  The definition is kept
as it stands for every other parameter and for larger colours, and for any set `P`, whose
closure is what is removed from `S`.  It is also kept for a manifold `S` of any dimension: when
the dimension is not two and the punctured manifold is not empty, the thickened manifold has no
orientation-preserving map into `ℝ³`, the radical is everything and the operator space is zero.

On a connected surface, for the parameters and colours of the theory, it is the space `End (V_p)`,
framed links acting by gluing: `FurtherNotions.QuantumAction.exists_equiv_end_rep_eq_conj` without
points and boundary, `FurtherNotions.PointAction.exists_equiv_end_rep_eq_conj_of_boundary` with them.

See more: marche-sqrt-minus-one p.2
Convention: the quotient of K(Σ, A) viewed as End V_p(Σ): skeins modulo those that every closing kills (surgery in ℝ³). Off the source's domain: S any manifold, compact or not, value 0 if dim S ≠ 2 and S ∖ P̄ ≠ ∅; any set P, any colours in ℕ, each fixing its curve's scalar; any A, r = ord(A⁴), 0 if infinite. -/
def OperatorSpace (o : Manifold.Orientation I S) (P : Set S) (A : ℂˣ)
    (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ) : Type _ :=
  Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A ⧸
    relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d

namespace OperatorSpace

variable (o : Manifold.Orientation I S) (P : Set S) (A : ℂˣ)
  (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ)

instance : AddCommGroup (OperatorSpace o P A c d) :=
  Submodule.Quotient.addCommGroup
    (relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d)

instance : Module ℂ (OperatorSpace o P A c d) :=
  Submodule.Quotient.module
    (relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d)

/-- The class in the operator space of a framed link of the thickened punctured surface. -/
def mk (L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)) : OperatorSpace o P A c d :=
  Submodule.Quotient.mk
    (Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A L)

end OperatorSpace

end QuantumRep
