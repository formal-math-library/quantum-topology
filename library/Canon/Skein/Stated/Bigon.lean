import Canon.Skein.Stated.Category
import Canon.Skein.Stated.DiagramImage
import Canon.Skein.Stated.SurfaceIsotopy

noncomputable section

open Set unitInterval TensorProduct
open scoped Manifold

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H F']

namespace ArcMarkedSurface

variable (S : ArcMarkedSurface 𝓝 F) {S' : ArcMarkedSurface 𝓝 F'}

/-- A hole of a marked surface: a component of the boundary that carries no marked edge. -/
def IsHole (P : Set F) : Prop :=
  ∃ x ∈ 𝓝.boundary F, P = connectedComponentIn (𝓝.boundary F) x ∧
    ∀ a, Disjoint P (range (S.edge a))

/-- The map `f : S → S'` identifies `S` with the complement of disjoint arcs, one for each hole
`P` of `S`, the arc of `P` joining the copy `left '' P` to the copy `right '' P`. Each arc is
thickened to a strip `D P`, whose width coordinate comes first: the strips are disjoint, meet the
boundary only at their two ends, and meet the cut exactly during the time interval `J`. The image
of `f` is the surface without the open strips, and `f` sends `P` to the circle made of the two
copies of `P` and the two sides of the strip. -/
def IsPairedHoleComplement (f left right : C(F, F')) (cut : Set F') (J : Set I) : Prop :=
  ∃ D : {P : Set F // S.IsHole P} → C(I × I, F'),
    Function.Injective (fun p : {P : Set F // S.IsHole P} × (I × I) => D p.1 p.2) ∧
    range f = (⋃ P, D P '' (Ioo 0 1 ×ˢ univ))ᶜ ∧
    ∀ P, (∀ s, D P (s, 0) ∈ left '' P.1 ∧ D P (s, 1) ∈ right '' P.1) ∧
      (∀ s t, D P (s, t) ∈ cut ↔ t ∈ J) ∧
      (∀ s t, t ≠ 0 → t ≠ 1 → D P (s, t) ∉ 𝓝.boundary F') ∧
      f '' P.1 =
        (left '' P.1 ∪ right '' P.1 ∪ D P '' ({0, 1} ×ˢ univ)) \ D P '' (Ioo 0 1 ×ˢ univ)

/-- `k` horizontal arcs of the bigon from its edge `e_l` (`t = 0`) to the other edge `e_r`
(`t = 1`): no closed component, the cores project to disjoint embedded paths (no crossing) under
vertical bands, arc `i` the `i`-th along the parametrisation of `e_r`; the end heights increase with
`i` on `e_l` iff `upL`, on `e_r` iff `upR`. The flags are relative to the parametrisation of `e_r`;
when the edges run along the boundary orientation (`S.IsPositive o`), the order `o₊` of `∂B` is
`false, true`.
Convention: the orientation arrows that fix the height order on the two edges are the flags `upL`, `upR`, so `α` is the element of the chosen arrows.
See more: costantino-le-stated-skein, §3.1, unnumbered.
Catalogue: qt-def-bigon-polygon-with-two-marked-boundary-points-removed. -/
structure HorizontalArcs (eL eR : S.Edge) (k : ℕ) (upL upR : Bool) where
  /-- The tangle. -/
  tangle : S.Tangle
  /-- The arcs, counted along `e_r`. -/
  index : Fin k ≃ tangle.κ
  /-- The surface is the bigon, and `e_l`, `e_r` are its two edges. -/
  isBigon : S.IsBigon ∧ eL ≠ eR
  isEmpty_link : IsEmpty tangle.link.ι
  vertical : ∀ a s t, (tangle.arc a (FramedLink.band s, t, ½)).1 = (tangle.arc a (½, t, ½)).1
  injective : Function.Injective fun p : tangle.κ × I => (tangle.arc p.1 (½, p.2, ½)).1
  ends : ∀ a, (tangle.arc a (½, 0, ½)).1 ∈ range (S.edge eL) ∧
    (tangle.arc a (½, 1, ½)).1 ∈ range (S.edge eR)
  along : ∃ s : Fin k → I, StrictMono s ∧ ∀ i, (tangle.arc (index i) (½, 1, ½)).1 = S.edge eR (s i)
  heightL : ∀ i j, i < j →
    (((tangle.arc (index i) (½, 0, ½)).2 : ℝ) < (tangle.arc (index j) (½, 0, ½)).2 ↔ upL = true)
  heightR : ∀ i j, i < j →
    (((tangle.arc (index i) (½, 1, ½)).2 : ℝ) < (tangle.arc (index j) (½, 1, ½)).2 ↔ upR = true)

variable {S} in
/-- The states of `α_η^μ`, `β_{η,μ}`: the end on `e_l` of height rank `j` (lowest `0`) carries
`η j`, the end on `e_r` of rank `j` carries `μ j`.
See more: costantino-le-stated-skein, §3.1, unnumbered.
Catalogue: qt-def-bigon-polygon-with-two-marked-boundary-points-removed. -/
def HorizontalArcs.state {eL eR : S.Edge} {k : ℕ} {upL upR : Bool}
    (D : S.HorizontalArcs eL eR k upL upR) (η μ : Fin k → ℤˣ) : D.tangle.κ → Bool → ℤˣ :=
  fun a e => cond e (μ (cond upR (D.index.symm a) (D.index.symm a).rev))
    (η (cond upL (D.index.symm a) (D.index.symm a).rev))

variable {S} in
open Classical in
/-- `L` with the state `ν` of every end over an edge `b` with `P b` switched to `ν̄ = -ν`.
See more: costantino-le-stated-skein, Figure 8, §3.4-3.5 (unnumbered).
Catalogue: qt-con-the-diagrams-and-used-to-define-counit-and-antipode. -/
def StatedTangle.switchStates (L : S.StatedTangle) (P : S.Edge → Prop) : S.StatedTangle :=
  { L with state := fun a e => if ∃ b, P b ∧ (L.arc a (½, cond e 1 0, ½)).1 ∈ range (S.edge b)
      then -L.state a e else L.state a e }

open ComplementaryLemmas.StatedDiagram in
variable {S} in
/-- `L'` is the diagram `α'` of a stated diagram `α = L` of the bigon, from which its counit is
read: `α` put into the monogon `S'` by `ι`, with the state `ν` of every end over `e_r` switched to
`ν̄`.

The height order belongs to both diagrams. On `α` the heights go up on the two edges, in one
direction from ideal vertex to ideal vertex: along the boundary orientation on `e_r` and against it
on `e_l`. On `α'` they go up against the boundary orientation of the monogon. A tangle whose ends
are in another order has no `α'`; it has to be rewritten first.

See more: costantino-le-stated-skein, Figure 8, §3.4-3.5 (unnumbered).
Catalogue: qt-con-the-diagrams-and-used-to-define-counit-and-antipode.
Convention: the two height orders are those with which (47) gives the values (48). The embedding `ι` may fill either ideal vertex. The coefficient of (47) is then the printed `C_{e_r}(α)` if `e_l` comes before `e_r` on the edge of the monogon, and has `C̄` in place of `C` if it comes after, as in the monogon of §3.1. -/
def StatedTangle.IsCounitDiagram [FiniteDimensional ℝ E]
    [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)]
    [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F'] [SecondCountableTopology F']
    {o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)}
    {o' : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F' × Icc (-1 : ℝ) 1)}
    (ι : S.Embedding S' o o') (eL eR : S.Edge)
    (L : S.StatedTangle) (L' : S'.StatedTangle) : Prop :=
  (S.IsBigon ∧ eL ≠ eR ∧ S'.IsPuncturedMonogon 0) ∧
    (IsOrderedOn o eR 1 L.toTangle ∧ IsOrderedOn o eL (-1) L.toTangle) ∧
    (∀ a, IsOrderedOn o' a (-1) L'.toTangle) ∧ IsImage ι (L.switchStates (· = eR)) L'

open ComplementaryLemmas.StatedDiagram in
variable {S} in
/-- `L'` is the diagram `α''` of a stated diagram `α = L` of the bigon, from which its antipode is
read: `α` turned by `rot`, which exchanges the edges `e_l` and `e_r`, with every state `ν` switched
to `ν̄`.

The height order belongs to both diagrams: on `α` and on `α''` the heights go up on the two edges in
one direction, along the boundary orientation on `e_r` and against it on `e_l`. A tangle whose ends
are in another order has no `α''`; it has to be rewritten first.

See more: costantino-le-stated-skein, Figure 8, §3.4-3.5 (unnumbered).
Catalogue: qt-con-the-diagrams-and-used-to-define-counit-and-antipode.
Convention: the height orders are those with which (50) agrees with the definition of the antipode by the inversions along the two edges, `rot_* ∘ inv_{e_r} ∘ (inv_{e_l})⁻¹`. -/
def StatedTangle.IsAntipodeDiagram [FiniteDimensional ℝ E]
    [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)]
    {o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)}
    (rot : S.Embedding S o o) (eL eR : S.Edge) (L L' : S.StatedTangle) : Prop :=
  (S.IsBigon ∧ eL ≠ eR ∧ rot.target eL = eR ∧ rot.target eR = eL) ∧
    (IsOrderedOn o eR 1 L.toTangle ∧ IsOrderedOn o eL (-1) L.toTangle) ∧
    (IsOrderedOn o eR 1 L'.toTangle ∧ IsOrderedOn o eL (-1) L'.toTangle) ∧
    IsImage rot (L.switchStates fun _ => True) L'

end ArcMarkedSurface

namespace Kauffman

open ArcMarkedSurface

/-- The exponent `h(η)` of a sequence of states `η ∈ {±}ᵏ`, the states being the units `1` and
`-1` of `ℤ`: with `n₊` the number of entries `1` and `n₋` the number of entries `-1`, the integer
`(2 n₊ n₋ + n₊ + n₋ - n₊² - n₋²) / 2`. The numerator is even, so nothing is rounded.

It is the power of `q` in `β'_{η,μ} = q ^ h(η) • β_{η,μ}`, where `β_{η,μ}` is the diagram of `k`
horizontal arcs of the bigon stated by `η` on the left edge, with the height order of the
boundary orientation, and `β'_{η,μ}` is the same diagram with the height order of its left ends
reversed, an element of the candidate canonical basis `B_can`. The reversal exchanges every two
left ends once; `h(η)` counts `1` for each two ends with different states and `-1` for each two
ends with the same state.

See more: standard textbooks
See more: costantino-le-stated-skein p.28
Convention: the coefficient of `n₊ n₋` is `2`, as in the cited entry; equation (69), as we read it, has `1` there, and our formal version of that reading gives no integer at `η = (+, -)`. -/
def bigonHeightExponent {k : ℕ} (η : Fin k → ℤˣ) : ℤ :=
  let p : ℤ := (Finset.univ.filter (η · = 1)).card
  let m : ℤ := (Finset.univ.filter (η · = -1)).card
  (2 * p * m + p + m - p ^ 2 - m ^ 2) / 2

variable (S : ArcMarkedSurface 𝓝 F) [FiniteDimensional ℝ E]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)) (R : Type*)
  [CommRing R] (ω : Rˣ) (S' : ArcMarkedSurface 𝓝 F')
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F'] [SecondCountableTopology F']
  (o' : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F' × Icc (-1 : ℝ) 1))

/-- `C = (C(η η̄))`, rows and columns `+, -`: `C = !![0, q^{-1/2}; -q^{-5/2}, 0]`, `q^{1/2} = ω`.
See more: costantino-le-stated-skein, §3.3, equation (41), unnumbered.
Catalogue: qt-not-matrices-a-and-c-for-the-bigon-algebra-presentation. -/
def bigonConstMatrix : Matrix (Fin 2) (Fin 2) R := (cMatrix R ω).submatrix ![1, -1] ![1, -1]

/-- `A = (α_{ij})`, `α` a simple arc from `e_l` (`t = 0`) to `e_r` (`t = 1`): row the state on
`e_l`, column on `e_r`.
See more: costantino-le-stated-skein, §3.3, equation (41), unnumbered.
Catalogue: qt-not-matrices-a-and-c-for-the-bigon-algebra-presentation. -/
def StatedSkeinAlgebra.bigonGenMatrix {eL eR : S.Edge} (α : S.Tangle)
    (_hα : α.IsSimpleArc eL eR) : Matrix (Fin 2) (Fin 2) (StatedSkeinAlgebra S o R ω) :=
  Matrix.of fun i j => StatedSkeinAlgebra.arcClass S o R ω α (![1, -1] i) (![1, -1] j)

variable {S} in
/-- `[D, s] ∈ S(B)` for horizontal arcs `D` stated by `η` on `e_l`, `μ` on `e_r` (by height rank);
`α_η^μ` for `upL = upR = true`, `β_{η,μ}` for `false, true` (the order `o₊` when `S.IsPositive o`;
the flags are relative to the parametrisation of `e_r`).
See more: costantino-le-stated-skein, §3.1, unnumbered.
Catalogue: qt-def-bigon-polygon-with-two-marked-boundary-points-removed. -/
def StatedSkeinAlgebra.horizontalArcs {eL eR : S.Edge} {k : ℕ} {upL upR : Bool}
    (D : S.HorizontalArcs eL eR k upL upR) (η μ : Fin k → ℤˣ) : StatedSkeinAlgebra S o R ω :=
  StatedSkeinAlgebra.of S o R ω ⟨D.tangle, D.state η μ⟩

/-- `rot : B → B`, an orientation-preserving involutive self-embedding swapping `e_l` and `e_r`
(the 180° rotation, up to isotopy), with `rot_* : S(B) → S(B)`.
See more: costantino-le-stated-skein, §3.1, unnumbered, equation (35).
Catalogue: qt-def-rotation-involution-rot-on-s-b. -/
structure BigonRotation (eL eR : S.Edge) where
  isBigon : (S.IsPuncturedPolygon 2 0 ∧ eL ≠ eR)
  /-- The rotation `rot`. -/
  rot : S.Embedding S o o
  involutive : Function.Involutive rot.toFun
  target_eL : rot.target eL = eR
  target_eR : rot.target eR = eL
  /-- The induced map `rot_*`. -/
  rotStar : InducedMap S o R ω S o rot

variable {F₀ : Type*} [TopologicalSpace F₀] [ChartedSpace H F₀]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F₀] [SecondCountableTopology F₀]

open ComplementaryLemmas.SurfaceIsotopy in
/-- The geometric data of the Hopf algebra structure on `S(Bₙ)`, where `Bₙ` is the bigon with `n`
holes.

* For the coproduct: the embedding `ι : Bₙ ↪ B₂ₙ` onto the complement of arcs that join the holes of
  the left half of `B₂ₙ` to those of the right half, and the splitting of `B₂ₙ` into its halves,
  which are two copies of `Bₙ`.
* For the counit: the embedding of `Bₙ` in the bigon `B` without holes, and the counit of `S(B)`.
* The antipode: a stated tangle `α` is turned over by the half-turn `(x, z) ↦ (refl x, -z)` about
  the line through the two ideal vertices, its states are switched, and the result is multiplied by
  `((-1)^{1/2} q)^{δ_{e_l}(α) - δ_{e_r}(α)}`, where the exponent is even.

In the source `Bₙ` is drawn, with its holes in a row between the ideal vertices and with straight
arcs. No drawing is part of the data. Two properties of it are asked instead, both up to isotopy:
`ι` becomes the identity when one half of `B₂ₙ` is filled up, which is how the source proves the law
of the counit, and `ι` takes `refl` to the reflection of `B₂ₙ` that exchanges the halves. So the
arcs are not braided round the holes of one half alone.

See more: costantino-le-stated-skein, §4.8, p. 43
(construction preceding Proposition 4.22, Figure 18).
Catalogue: qt-con-geometric-coproduct-counit-and-antipode-on-s-b.
Convention: the linear maps are fields with their values on tangles, not built from them; the counit of `S(B)` is the homomorphism of algebras with the values (48) on the arcs from `e_l` to `e_r`. The map `refl` is a homeomorphism and need not be smooth, so `refl_orientation` speaks of oriented charts up to isotopy. -/
structure PuncturedBigonHopf (n : ℕ) (eL eR : S.Edge) (eL' eR' : S'.Edge) (π : C(F ⊕ F, F'))
    (B : ArcMarkedSurface 𝓝 F₀)
    (oB : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F₀ × Icc (-1 : ℝ) 1)) (bL bR : B.Edge)
    where
  /-- The splitting of `S' = Bₙ ∪_{e_r = e_l} Bₙ ≅ B₂ₙ` along the arc joining its ideal vertices
  into two copies of `S = Bₙ`: the map `θ_c` of the cut, then `[L₁ ⊔ L₂] ↦ [L₁] ⊗ [L₂]`. -/
  doubling : SplitGluing R ω S' o' S S o o eR eL π
  isPuncturedBigon : (S.IsPuncturedPolygon 2 n ∧ eL ≠ eR) ∧
    (S'.IsPuncturedPolygon 2 (2 * n) ∧ eL' ≠ eR')
  /-- The left copy of `Bₙ` carries the left edge of `B₂ₙ`. -/
  doubling_left : ∀ t, π (.inl (S.edge eL t)) ∈ range (S'.edge eL')
  /-- The right copy of `Bₙ` carries the right edge of `B₂ₙ`. -/
  doubling_right : ∀ t, π (.inr (S.edge eR t)) ∈ range (S'.edge eR')
  /-- The embedding `ι : Bₙ ↪ B₂ₙ` (Figure 18). -/
  incl : S.Embedding S' o o'
  incl_target : incl.target eL = eL' ∧ incl.target eR = eR'
  /-- The image of `ι` is the complement of arcs `a_P`, one for each hole `P`, from the copy of `P`
  in the left half to the copy in the right half, each crossing the cut once; `P` goes round
  `a_P`. -/
  incl_arcs : S.IsPairedHoleComplement incl.toFun (π.comp ⟨Sum.inl, continuous_inl⟩)
    (π.comp ⟨Sum.inr, continuous_inr⟩) (range fun t => π (.inl (S.edge eR t))) {½}
  /-- When the left half of `B₂ₙ` is filled up, `ι` becomes the identity of the right half, and when
  the right half is filled up, the identity of the left half. -/
  incl_fill : FillsToId S eL (π.comp ⟨Sum.inr, continuous_inr⟩) incl.toFun ∧
    FillsToId S eR (π.comp ⟨Sum.inl, continuous_inl⟩) incl.toFun
  /-- The induced map `ι_* : S(Bₙ) → S(B₂ₙ)`. -/
  inclStar : InducedMap S o R ω S' o' incl
  /-- The embedding `Bₙ ↪ B` filling the punctures. -/
  fill : S.Embedding B o oB
  fill_target : fill.target eL = bL ∧ fill.target eR = bR
  /-- The induced map `S(Bₙ) → S(B)`. -/
  fillStar : InducedMap S o R ω B oB fill
  isBigon : (B.IsPuncturedPolygon 2 0 ∧ bL ≠ bR)
  /-- The counit of `S(B)`. -/
  bigonCounit : StatedSkeinAlgebra B oB R ω →ₐ[R] R
  bigonCounit_arc : ∀ α : B.Tangle, α.IsSimpleArc bL bR → ∀ i j : ℤˣ,
    bigonCounit (StatedSkeinAlgebra.arcClass B oB R ω α i j) = if i = j then 1 else 0
  /-- The reflection `refl` of `F` in the axis through the ideal vertices. -/
  refl : F ≃ₜ F
  refl_involutive : Function.Involutive refl
  refl_edge : ∀ t, refl (S.edge eL t) = S.edge eR (σ t)
  /-- The turn `(x, z) ↦ (refl x, -z)` carries `o` to `o`: the turned ball of a smooth oriented
  cube chart is joined, through tame balls, to a smooth oriented cube chart of `o`. -/
  refl_orientation : ∀ β ∈ SkeinCube.orientedCharts o, ∀ β' : C(SkeinCube, F × Icc (-1 : ℝ) 1),
    (∀ p, (β' p).1 = refl (β p).1 ∧ ((β' p).2 : ℝ) = -(β p).2) →
      ∃ β'' ∈ SkeinCube.orientedCharts o, β' ∈ isotopicBalls (F × Icc (-1 : ℝ) 1) β''
  /-- The reflection of `B₂ₙ` that exchanges the two halves by `refl` goes with `refl` under `ι`. -/
  refl_incl : ∃ r : C(F', F'), (∀ x, r (π (.inl x)) = π (.inr (refl x)) ∧
    r (π (.inr x)) = π (.inl (refl x))) ∧
      S.EmbeddingIsotopic S' o o' incl.toFun (r.comp (incl.toFun.comp refl))
  /-- The antipode `S : S(Bₙ) → S(Bₙ)`. -/
  antipode : StatedSkeinAlgebra S o R ω →ₗ[R] StatedSkeinAlgebra S o R ω
  antipode_of : ∀ L L' : S.StatedTangle,
    L'.ribbon = {y | ∃ x ∈ L.ribbon, y.1 = refl x.1 ∧ (y.2 : ℝ) = -x.2} →
    (∀ y v, L'.HasState y v ↔ ∃ x, L.HasState x (-v) ∧ y.1 = refl x.1 ∧ (y.2 : ℝ) = -x.2) →
    antipode (StatedSkeinAlgebra.of S o R ω L) =
      (((-1) ^ ((L.edgeDegree eL - L.edgeDegree eR) / 2) *
        ω ^ (2 * (L.edgeDegree eL - L.edgeDegree eR)) : Rˣ) : R) • StatedSkeinAlgebra.of S o R ω L'

variable {S o R ω S' o'} {n : ℕ} {eL eR : S.Edge} {eL' eR' : S'.Edge} {π : C(F ⊕ F, F')}
  {B : ArcMarkedSurface 𝓝 F₀} {oB : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F₀ × Icc (-1 : ℝ) 1)}
  {bL bR : B.Edge}

/-- `Δ : S(Bₙ) → S(Bₙ) ⊗ S(Bₙ)`: `ι_*`, then the splitting of `B₂ₙ` into two copies of `Bₙ`.
See more: costantino-le-stated-skein, §4.8, p. 43
(construction preceding Proposition 4.22, Figure 18).
Catalogue: qt-con-geometric-coproduct-counit-and-antipode-on-s-b. -/
def PuncturedBigonHopf.comul (h : PuncturedBigonHopf S o R ω S' o' n eL eR eL' eR' π B oB bL bR) :
    StatedSkeinAlgebra S o R ω →ₗ[R] StatedSkeinAlgebra S o R ω ⊗[R] StatedSkeinAlgebra S o R ω :=
  h.doubling.split.toLinearMap ∘ₗ h.doubling.gluing.toLinearMap ∘ₗ h.inclStar.toLinearMap

/-- `ε : S(Bₙ) → R`: `Bₙ ↪ B`, then the counit of `S(B)`.
See more: costantino-le-stated-skein, §4.8, p. 43
(construction preceding Proposition 4.22, Figure 18).
Catalogue: qt-con-geometric-coproduct-counit-and-antipode-on-s-b. -/
def PuncturedBigonHopf.counit (h : PuncturedBigonHopf S o R ω S' o' n eL eR eL' eR' π B oB bL bR) :
    StatedSkeinAlgebra S o R ω →ₗ[R] R :=
  h.bigonCounit.toLinearMap ∘ₗ h.fillStar.toLinearMap

open ComplementaryLemmas.SurfaceIsotopy in
variable (S o R ω S' o') in
/-- `Δ : S(Mₙ) → S(Mₙ) ⊗ S(Mₙ)` data: `ι : Mₙ ↪ M₂ₙ`, `M₂ₙ = (Mₙ ⊔ Mₙ)_{a⊛a}` (an ideal triangle
attached), the fusion `Ψ` invertible (Theorem 4.17), and the split of `S(Mₙ ⊔ Mₙ)`.

The source draws `Mₙ` and the arcs that `ι` leaves out. No drawing is part of the data. Instead `ι`
becomes the identity, up to isotopy, when one of the two copies of `Mₙ` in `M₂ₙ` is filled up; this
is how the source proves the law of the counit. So the arcs are not braided round the holes of one
copy alone.

See more: costantino-le-stated-skein, §4.8, pp. 44-45 (construction preceding Proposition 4.25).
Catalogue: qt-con-intrinsic-comultiplication-on-s-m-via-the-inclusion-into-m. -/
structure MonogonComul (n : ℕ) (a : S.Edge) (q : C((F ⊕ F) ⊕ stdSimplex ℝ (Fin 3), F')) where
  isMonogon : S.IsPuncturedMonogon n ∧ S'.IsPuncturedMonogon (2 * n)
  /-- The fusion `Ψ : S(Mₙ ⊔ Mₙ) → S(M₂ₙ)` along the two copies of `a`. -/
  fusion : FusionMap (S.sum S) (o.sum o) R ω S' o' (.inl a) (.inr a) q
  /-- The inverse `Ψ⁻¹` of the fusion. -/
  fusionInv : StatedSkeinAlgebra S' o' R ω →ₗ[R] StatedSkeinAlgebra (S.sum S) (o.sum o) R ω
  fusionInv_comp : fusionInv ∘ₗ fusion.toLinearMap = LinearMap.id
  comp_fusionInv : fusion.toLinearMap ∘ₗ fusionInv = LinearMap.id
  /-- The split `[L₁ ⊔ L₂] ↦ [L₁] ⊗ [L₂]` of `S(Mₙ ⊔ Mₙ)`. -/
  split : StatedSkeinAlgebra (S.sum S) (o.sum o) R ω →ₐ[R]
    StatedSkeinAlgebra S o R ω ⊗[R] StatedSkeinAlgebra S o R ω
  split_of : ∀ (L₁ L₂ : S.StatedTangle) (L : (S.sum S).StatedTangle),
    L.ribbon = (fun x => (Sum.inl x.1, x.2)) '' L₁.ribbon ∪
      (fun x => (Sum.inr x.1, x.2)) '' L₂.ribbon →
    (∀ z v, L.HasState z v ↔ (∃ w, (Sum.inl w.1, w.2) = z ∧ L₁.HasState w v) ∨
      ∃ w, (Sum.inr w.1, w.2) = z ∧ L₂.HasState w v) →
    split (StatedSkeinAlgebra.of _ _ R ω L) =
      StatedSkeinAlgebra.of S o R ω L₁ ⊗ₜ StatedSkeinAlgebra.of S o R ω L₂
  /-- The embedding `ι : Mₙ ↪ M₂ₙ` (Figure 19). -/
  incl : S.Embedding S' o o'
  /-- The image of `ι` is the complement of arcs, one for each hole, pairing the copies of that
  hole in the two summands; each arc passes once through the triangle between them. -/
  incl_arcs : S.IsPairedHoleComplement incl.toFun
    (q.comp ⟨fun x => .inl (.inl x), continuous_inl.comp continuous_inl⟩)
    (q.comp ⟨fun x => .inl (.inr x), continuous_inl.comp continuous_inr⟩)
    (range fun x => q (.inr x)) {t | (t : ℝ) ∈ Icc (1 / 3) (2 / 3)}
  /-- When either copy of `Mₙ` in `M₂ₙ` is filled up, `ι` becomes the identity of the other one. -/
  incl_fill : FillsToId S a (q.comp ⟨fun x => .inl (.inr x), continuous_inl.comp continuous_inr⟩)
      incl.toFun ∧
    FillsToId S a (q.comp ⟨fun x => .inl (.inl x), continuous_inl.comp continuous_inl⟩) incl.toFun
  /-- The induced map `ι_* : S(Mₙ) → S(M₂ₙ)`. -/
  inclStar : InducedMap S o R ω S' o' incl

/-- `Δ = split ∘ Ψ⁻¹ ∘ ι_* : S(Mₙ) → S(Mₙ) ⊗ S(Mₙ)`.
See more: costantino-le-stated-skein, §4.8, pp. 44-45 (construction preceding Proposition 4.25).
Catalogue: qt-con-intrinsic-comultiplication-on-s-m-via-the-inclusion-into-m. -/
def MonogonComul.comul {a : S.Edge} {q : C((F ⊕ F) ⊕ stdSimplex ℝ (Fin 3), F')}
    (m : MonogonComul S o R ω S' o' n a q) :
    StatedSkeinAlgebra S o R ω →ₗ[R] StatedSkeinAlgebra S o R ω ⊗[R] StatedSkeinAlgebra S o R ω :=
  m.split.toLinearMap ∘ₗ m.fusionInv ∘ₗ m.inclStar.toLinearMap

variable (S o R ω S' o') in
open Classical in
/-- `T = f ∘ rot_* ∘ inv_{e_l}⁻¹ : S(B) → S(M₁)`, `M₁ = B_{e_l⊛e_r}` and `f` the fusion `Ψ`;
`inv_{e_l} = inv_{e_l,C}`: for `α` with positive order on `e_l` (for `o`), `inv_{e_l}(α) =
C_{e_l}(α) α'`, `α'` the same diagram with the height order on `e_l` reversed (fibrewise isotopy
`φ`) and every state `ν` on `e_l` switched to `-ν`, `C_{e_l}(α) = ∏_{x ∈ α ∩ e_l} C(s(x))`,
`C(+) = -q^{-5/2} = -ω⁻⁵`, `C(-) = q^{-1/2} = ω⁻¹`, i.e. `C(ν) = cMatrix ω (-ν) ν`.
See more: costantino-le-stated-skein, p. 46 (proof of Proposition 4.25(b), explicit isomorphism T).
See more: costantino-le-stated-skein, §2.8, Proposition 2.7 (equation (18)) and equations (22)-(25).
Catalogue: qt-con-explicit-isomorphism-t-s-b-s-m. -/
structure BigonMonogonIso (q : C(F ⊕ stdSimplex ℝ (Fin 3), F')) where
  /-- The rotation `rot` of `B` with `rot_*`. -/
  rotation : BigonRotation S o R ω eL eR
  isMonogon : S'.IsPuncturedMonogon 1
  /-- The fusion `f = Ψ_{e_l⊛e_r} : S(B) → S(M₁)`. -/
  fusion : FusionMap S o R ω S' o' eL eR q
  /-- The reordering `inv_{e_l} = inv_{e_l,C}` of `S(B)`. -/
  reorder : StatedSkeinAlgebra S o R ω ≃ₗ[R] StatedSkeinAlgebra S o R ω
  reorder_of : ∀ (L L' : S.StatedTangle) (φ : F × Icc (-1 : ℝ) 1 ≃ₜ F × Icc (-1 : ℝ) 1),
    (∀ x ∈ L.ends, ∀ y ∈ L.ends, x.1 ∈ range (S.edge eL) → y.1 ∈ range (S.edge eL) →
      (x.2 : ℝ) < y.2 → ∃ T, S.IsEdgeChart o eL T ∧ ∃ p p' : SkeinCube, p.1.2.1 = -1 ∧
        p'.1.2.1 = -1 ∧ p.1.1 < p'.1.1 ∧ x.1 = (T p).1 ∧ y.1 = (T p').1) →
    (∀ x, (φ x).1 = x.1) → (∀ x y, x.1 = y.1 → (x.2 : ℝ) < y.2 → ((φ x).2 : ℝ) < (φ y).2) →
    L'.ribbon = φ '' L.ribbon →
    (∀ y v, L'.HasState y v ↔ ∃ x, (L.switchStates (· = eL)).HasState x v ∧ φ x = y) →
    (∀ b, ∀ x ∈ L.ends, ∀ y ∈ L.ends, x.1 ∈ range (S.edge b) → y.1 ∈ range (S.edge b) →
      (x.2 : ℝ) < y.2 → (((φ y).2 : ℝ) < (φ x).2 ↔ b = eL)) →
    reorder (StatedSkeinAlgebra.of S o R ω L) =
      (∏ u ∈ Finset.univ.filter (fun u : L.κ × Bool => (L.arc u.1 (½, cond u.2 1 0, ½)).1 ∈
        range (S.edge eL)), cMatrix R ω (-L.state u.1 u.2) (L.state u.1 u.2)) •
        StatedSkeinAlgebra.of S o R ω L'

/-- The linear map `T`.
See more: costantino-le-stated-skein, p. 46 (proof of Proposition 4.25(b), explicit isomorphism T).
Catalogue: qt-con-explicit-isomorphism-t-s-b-s-m. -/
def BigonMonogonIso.toLinearMap {q : C(F ⊕ stdSimplex ℝ (Fin 3), F')}
    (T : BigonMonogonIso (eL := eL) (eR := eR) S o R ω S' o' q) :
    StatedSkeinAlgebra S o R ω →ₗ[R] StatedSkeinAlgebra S' o' R ω :=
  T.fusion.toLinearMap ∘ₗ T.rotation.rotStar.toLinearMap ∘ₗ T.reorder.symm.toLinearMap

end Kauffman

/-- The mirror `ρ''(x ⊗ y) = ρ̄(y ⊗ x)` of the co-R-matrix `ρ`, `ρ̄` its convolution inverse.
See more: costantino-le-stated-skein, Remark 3.6.
Catalogue: qt-con-mirror-co-r-matrix-of-o-q-2-sl-2. -/
def QuantumSLTwo.CoRMatrix.mirror {k : Type*} [CommRing k] {A : kˣ} (ρ : CoRMatrix A) :
    QuantumSLTwo k (A ^ 2) →ₗ[k] QuantumSLTwo k (A ^ 2) →ₗ[k] k :=
  (HopfAlgebra.IsCoquasitriangular.inv ρ.isCoquasitriangular).flip

namespace RightComodule

variable {k C A₁ A₂ : Type*} [CommRing k] [AddCommGroup C] [Module k C] [Coalgebra k C]
  [Ring A₁] [Algebra k A₁] [Ring A₂] [Algebra k A₂]

/-- `x ∗ y = Σ ρ(u ⊗ v) y'' ⊗ x''` for `x ∈ A₂`, `y ∈ A₁`, `Δ(x) = Σ x'' ⊗ u`, `Δ(y) = Σ y'' ⊗ v`.
See more: costantino-le-stated-skein, Example 4.15.
Catalogue: qt-def-braided-tensor-product-of-comodule-algebras. -/
def braiding (r : C →ₗ[k] C →ₗ[k] k) (ρ₁ : RightComodule k C A₁) (ρ₂ : RightComodule k C A₂) :
    A₂ ⊗[k] A₁ →ₗ[k] A₁ ⊗[k] A₂ :=
  (TensorProduct.rid k _).toLinearMap ∘ₗ map (TensorProduct.comm k A₂ A₁).toLinearMap (lift r) ∘ₗ
    (tensorTensorTensorComm k A₂ C A₁ C).toLinearMap ∘ₗ map ρ₂.coact ρ₁.coact

/-- The product of `A₁ ⊗_U A₂`: `(x₁ ⊗ x₂) ∗ (y₁ ⊗ y₂) = x₁ (x₂ ∗ y₁) y₂`.
See more: costantino-le-stated-skein, Example 4.15.
Catalogue: qt-def-braided-tensor-product-of-comodule-algebras. -/
def braidedMul (r : C →ₗ[k] C →ₗ[k] k) (ρ₁ : RightComodule k C A₁) (ρ₂ : RightComodule k C A₂) :
    (A₁ ⊗[k] A₂) ⊗[k] (A₁ ⊗[k] A₂) →ₗ[k] A₁ ⊗[k] A₂ :=
  map (LinearMap.mul' k A₁) (LinearMap.mul' k A₂) ∘ₗ
    (TensorProduct.assoc k A₁ A₁ (A₂ ⊗[k] A₂)).symm.toLinearMap ∘ₗ
    ((TensorProduct.assoc k A₁ A₂ A₂).toLinearMap ∘ₗ (braiding r ρ₁ ρ₂).rTensor A₂ ∘ₗ
      (TensorProduct.assoc k A₂ A₁ A₂).symm.toLinearMap).lTensor A₁ ∘ₗ
    (TensorProduct.assoc k A₁ A₂ (A₁ ⊗[k] A₂)).toLinearMap

/-- The coaction of `A₁ ⊗_U A₂`: `Δ(x ⊗ y) = Σ (x'' ⊗ y'') ⊗ uv`.
See more: costantino-le-stated-skein, Example 4.15.
Catalogue: qt-def-braided-tensor-product-of-comodule-algebras. -/
def braidedCoact {U : Type*} [Ring U] [Bialgebra k U] (ρ₁ : RightComodule k U A₁)
    (ρ₂ : RightComodule k U A₂) : A₁ ⊗[k] A₂ →ₗ[k] (A₁ ⊗[k] A₂) ⊗[k] U :=
  (LinearMap.mul' k U).lTensor _ ∘ₗ (tensorTensorTensorComm k A₁ U A₂ U).toLinearMap ∘ₗ
    map ρ₁.coact ρ₂.coact

end RightComodule
