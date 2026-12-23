import Canon.Skein.Stated.Basic
import Canon.Skein.Stated.MarkedSurfaceSum
import Canon.RingTheory.HopfAlgebra.QuantumSLTwo
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Cutting and gluing in stated skein algebras of arc-marked surfaces

Surfaces have closed boundary edges here, and they are thickened by `[-1, 1]`. The file says what it
means to glue pairs of edges, which states a tangle may carry after it is cut along the seams, and
which linear maps take sums over these states as values. One application is the splitting into a
tensor product.

## Main declarations

* `ArcMarkedSurface.IsGluing`: one surface arises from another by identifying pairs of edges.
* `ArcMarkedSurface.Tangle.IsMatchedCut`, `ArcMarkedSurface.Tangle.IsCutState`: tangles that come
  from cutting, and their states.
* `ArcMarkedSurface.Tangle.IsArc`, `ArcMarkedSurface.Tangle.IsSimpleArc`: tangles made of one arc.
* `Kauffman.GluingMap`, `Kauffman.SplitGluing`: the maps defined through cutting.
* `Kauffman.FusionMap`: the map to the surface in which a triangle is attached to two edges.
* `Kauffman.StatedSkeinAlgebra.arcClass`: the class of a tangle whose starts all have one state and
  whose finishes all have one state.
-/

noncomputable section

open Set unitInterval
open scoped Manifold TensorProduct
open CombinatorialTriangulation
  (triangleEdge)

local notation "½" =>
  (⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩ : I)

/-- The middle third of the triangle's side from vertex `k` to vertex `k + 1`, run through in the
direction of the side. Once a triangulated surface is cut into its faces, this is a boundary edge of
a face: closed boundary edges may not meet, so each side has to stop short of its two corners. -/
def CombinatorialTriangulation.sideMiddleThird (k : Fin 3) :
    C(I, stdSimplex ℝ (Fin 3)) where
  toFun s := triangleEdge k
    ⟨(1 + (s : ℝ)) / 3, by linarith [s.2.1], by linarith [s.2.2]⟩
  continuous_toFun := by
    have third : Continuous fun s : I => (1 + (s : ℝ)) / 3 := by fun_prop
    exact (triangleEdge k).continuous.comp (third.subtype_mk _)

/-- A strand crosses the triangle on a straight segment, which joins the point at time `s` of the
side `k` to the corresponding point of the third side. This is its position at time `u`. -/
def fusionSegment (k : Fin 2) (s u : I) :
    stdSimplex ℝ (Fin 3) :=
  have atStart := (triangleEdge k.castSucc s).2
  have atEnd := (triangleEdge 2 (σ s)).2
  ⟨(1 - (u : ℝ)) • (triangleEdge k.castSucc s).1 +
      (u : ℝ) • (triangleEdge 2 (σ s)).1,
    convex_stdSimplex ℝ (Fin 3) atStart atEnd
      (by linarith [u.2.2]) u.2.1 (by ring)⟩

variable {E : Type*} {H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H}
variable {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F]
variable {E' : Type*} {H' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {𝓝' : ModelWithCorners ℝ E' H'}
variable {F' : Type*} [TopologicalSpace F']
  [ChartedSpace H' F'] {ι : Type*}

namespace ArcMarkedSurface

/-- `N` is the result of gluing `M` along `proj`: for each `k`, the edge `(pairs k).1` is identified
with the edge `(pairs k).2` run backwards. This asks that no edge occurs twice among the glued ones,
that `proj` is the quotient map for these identifications and no others, that an oriented chart of
the thickening away from the glued edges is sent to an oriented chart up to isotopy, and that the
remaining edges of `M`, parametrised as before, are the edges of `N`.

Edges are not required to lie along the boundary. Since `proj` respects the orientation on either
side of a seam, an edge along the boundary can only be glued to another edge of that kind.

See more: korinman-unicity-reduced-stated p.5
See more: korinman-stated-skein-survey p.7
See more: le-triangular p.2
Convention: one pair of edges, `ι` with one element, is the gluing of the page; here any number of disjoint pairs may be glued at once. The glued surface and the projection are given, not built, and a boundary arc is a closed arc with a parametrisation. -/
def IsGluing
    (M : ArcMarkedSurface 𝓝 F) (pairs : ι → M.Edge × M.Edge)
    (N : ArcMarkedSurface 𝓝' F') [FiniteDimensional ℝ E]
    [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
    [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)]
    (oM : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1))
    [FiniteDimensional ℝ E']
    [IsManifold 𝓝' ((⊤ : ℕ∞) : WithTop ℕ∞) F']
    [SecondCountableTopology F']
    [Fact (Module.finrank ℝ E' = 2)]
    (oN : ManifoldOrientation (𝓝'.prod (𝓡∂ 1)) (F' × Icc (-1 : ℝ) 1))
    (proj : C(F, F')) : Prop :=
  let glued : Set F :=
    ⋃ k, range (M.edge (pairs k).1) ∪ range (M.edge (pairs k).2)
  Function.Injective (Sum.elim (fun k => (pairs k).1) fun k => (pairs k).2) ∧
    Topology.IsQuotientMap proj ∧
    (∀ x y, proj x = proj y ↔
      Relation.EqvGen
        (fun v w => ∃ k s, v = M.edge (pairs k).1 s ∧ w = M.edge (pairs k).2 (σ s)) x y) ∧
    (∀ χ ∈ SkeinCube.orientedCharts oM, (∀ z, (χ z).1 ∉ glued) →
      ∃ χ' ∈ SkeinCube.orientedCharts oN,
        (proj.prodMap (.id _)).comp χ ∈ isotopicBalls (F' × Icc (-1 : ℝ) 1) χ') ∧
    ∃ free : {e // ∀ k, e ≠ (pairs k).1 ∧ e ≠ (pairs k).2} ≃ N.Edge,
      ∀ e s, N.edge (free e) s = proj (M.edge e s)

variable {M : ArcMarkedSurface 𝓝 F}

/-- The ends of `K` fit together along the seams: for each glued pair, the ends above its first
edge and the ends above its second edge become the same points of the glued thickened surface. A
tangle obtained by cutting has this property. -/
def Tangle.IsMatchedCut (pairs : ι → M.Edge × M.Edge)
    (proj : C(F, F')) (K : M.Tangle) : Prop :=
  ∀ k, proj.prodMap (.id _) '' (K.ends ∩ Prod.fst ⁻¹' range (M.edge (pairs k).1)) =
    proj.prodMap (.id _) '' (K.ends ∩ Prod.fst ⁻¹' range (M.edge (pairs k).2))

/-- `u` is a state of the cut tangle `T` compatible with the state of `L₀`. At an end away from the
glued edges it agrees with the state of `L₀` at the image point, and it takes equal values at any
two ends that the gluing brings together. When `T` is `L₀` cut along the seams of `π`, such states
are the triples `(s, s₀, s)`: the old ends carry the state `s₀` of `L₀`, and both copies of the
crossing points carry one and the same state `s`.

See more: korinman-unicity-reduced-stated p.5
See more: korinman-stated-skein-survey p.7
See more: le-triangular p.2
Convention: the condition reads the pairs `p` of glued edges and the projection `π` alone; that `π` glues these pairs, and that `T` is cut from `L₀`, is asked where the states are used, in `Kauffman.GluingMap`. -/
def Tangle.IsCutState
    (p : ι → M.Edge × M.Edge) {N : ArcMarkedSurface 𝓝' F'}
    (π : C(F, F')) (T : M.Tangle) (L₀ : N.StatedTangle)
    (u : T.κ → Bool → ℤˣ) : Prop :=
  (∀ i e,
    (∀ k, (T.arc i (½, cond e 1 0, ½)).1 ∉
      range (M.edge (p k).1) ∪ range (M.edge (p k).2)) →
    L₀.HasState (π.prodMap (.id _) (T.arc i (½, cond e 1 0, ½))) (u i e)) ∧
  ∀ k i e i' e',
    (T.arc i (½, cond e 1 0, ½)).1 ∈ range (M.edge (p k).1) →
    (T.arc i' (½, cond e' 1 0, ½)).1 ∈ range (M.edge (p k).2) →
    π.prodMap (.id _) (T.arc i (½, cond e 1 0, ½)) =
      π.prodMap (.id _) (T.arc i' (½, cond e' 1 0, ½)) →
    u i e = u i' e'

/-- `K` consists of exactly one arc, from the edge `e` to the edge `f`, and has no closed
components. Nothing is asked of the framing or of the heights, and the arc is allowed to cross
itself. For an arc of constant height with no crossing and with vertical framing, see
`Tangle.IsSimpleArc`. -/
def Tangle.IsArc (K : M.Tangle) (e f : M.Edge) : Prop :=
  IsEmpty K.link.ι ∧ Nat.card K.κ = 1 ∧
    ∀ i, (K.arc i (½, 0, ½)).1 ∈ range (M.edge e) ∧
      (K.arc i (½, 1, ½)).1 ∈ range (M.edge f)

/-- `K` is an arc from `e` to `f` whose core has constant height and projects to an embedded path,
with the whole band projecting to that path too. Hence the framing is vertical and the diagram is
free of crossings. -/
def Tangle.IsSimpleArc (K : M.Tangle) (e f : M.Edge) : Prop :=
  K.IsArc e f ∧ ∃ (path : C(I, F)) (height : Icc (-1 : ℝ) 1), Function.Injective path ∧
    ∀ i v s, (K.arc i (FramedLink.band v, s, ½)).1 = path s ∧
      (K.arc i (½, s, ½)).2 = height

/-- `K'` is what becomes of `K` when a triangle is attached to the edges `e` and `f`. The bands of
`K` are kept, those that end over `e` or `f` are continued through the triangle to its third side,
and states travel along with the ends. Moreover whatever lies over `f` is lower than whatever lies
over `e`. -/
def StatedTangle.IsFusionExtension
    {N : ArcMarkedSurface 𝓝' F'} (attach : C(F ⊕ stdSimplex ℝ (Fin 3), F'))
    (e f : M.Edge) (K : M.StatedTangle) (K' : N.StatedTangle) : Prop :=
  let side : Fin 2 → M.Edge := ![e, f]
  let old : F × Icc (-1 : ℝ) 1 → F' × Icc (-1 : ℝ) 1 := fun x => (attach (.inl x.1), x.2)
  K'.ribbon = old '' K.ribbon ∪ {y | ∃ x ∈ K.ribbon, ∃ k s t,
    x.1 = M.edge (side k) (σ s) ∧ y = (attach (.inr (fusionSegment k s t)), x.2)} ∧
  (∀ y η, K'.HasState y η ↔ ∃ x, K.HasState x η ∧
    (((∀ k, x.1 ∉ range (M.edge (side k))) ∧ y = old x) ∨
      ∃ k s, x.1 = M.edge (side k) (σ s) ∧
        y = (attach (.inr (fusionSegment k s 1)), x.2))) ∧
  ∀ x ∈ K.ribbon, ∀ y ∈ K.ribbon, x.1 ∈ range (M.edge f) → y.1 ∈ range (M.edge e) →
    (x.2 : ℝ) < y.2

end ArcMarkedSurface

namespace Kauffman

variable (S : ArcMarkedSurface 𝓝 F)
  [FiniteDimensional ℝ E]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)]
variable
  (o : ManifoldOrientation
    (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1))
variable (R : Type*) [CommRing R] (ω : Rˣ)
variable (S' : ArcMarkedSurface 𝓝' F')
  [FiniteDimensional ℝ E']
  [IsManifold 𝓝' ((⊤ : ℕ∞) : WithTop ℕ∞) F']
  [SecondCountableTopology F']
  [Fact (Module.finrank ℝ E' = 2)]
variable
  (o' : ManifoldOrientation
    (𝓝'.prod (𝓡∂ 1)) (F' × Icc (-1 : ℝ) 1))

/-- The element of the stated skein algebra given by the tangle `K`, with every start of an arc in
the state `μ` and every finish in the state `ν`. For a simple arc that joins the left edge of the
bigon to the right one (`ArcMarkedSurface.IsBigon`, `ArcMarkedSurface.Tangle.IsSimpleArc`) it is the
generator `α^{μν}` of the bigon's stated skein algebra.

See more: korinman-stated-skein-survey p.7
Convention: stated for every tangle of every marked surface; the arc of the page is the case just named. -/
def StatedSkeinAlgebra.arcClass (K : S.Tangle) (μ ν : ℤˣ) :
    StatedSkeinAlgebra S o R ω :=
  StatedSkeinAlgebra.of S o R ω
    { toTangle := K
      state := fun _ e => cond e ν μ }

open Classical in
/-- A linear map from the stated skein algebra of a glued surface `S'` to the one of `S`, with the
state sum as its values: if a stated tangle can be cut to a tangle `K`, its class goes to the sum of
the classes of `K` with all the states compatible with the given one.

As `K` is a tangle of `S`, it meets the glued edges vertically and at distinct heights, so a cut
exists only for tangles that pass through the seam in that manner. It is a theorem, not recorded in
this structure, that the sum is the same for all tangles in a class and thus that every gluing
admits such a map.

See more: korinman-unicity-reduced-stated p.5
See more: korinman-stated-skein-survey p.7
See more: le-triangular p.2
Convention: the map is a field with its values on tangles, not built from them; surfaces are thickened by `[-1, 1]`, and several pairs of edges may be glued at once. -/
structure GluingMap
    (pairs : ι → S.Edge × S.Edge) (proj : C(F, F')) where
  /-- Gluing the given pairs of edges of `S` through `proj` yields `S'`. -/
  isGluing : S.IsGluing pairs S' o o' proj
  /-- The linear map itself, which goes from the glued surface to the cut one. -/
  toLinearMap :
    StatedSkeinAlgebra S' o' R ω →ₗ[R] StatedSkeinAlgebra S o R ω
  /-- On the class of a tangle that has a cut, the map is given by the state sum. -/
  map_of : ∀ (K₀ : S'.StatedTangle) (K : S.Tangle),
    proj.prodMap (.id _) '' K.ribbon = K₀.ribbon →
    K.IsMatchedCut pairs proj →
    toLinearMap (StatedSkeinAlgebra.of S' o' R ω K₀) =
      ∑ v ∈ {v | K.IsCutState pairs proj K₀ v}, StatedSkeinAlgebra.of S o R ω ⟨K, v⟩

/-- Attaching a triangle to two distinct edges `e` and `f` induces a map of stated skein algebras.
The structure consists of the quotient conditions on `attach`, the conditions on orientations and on
edges, and a linear map under which the class of a tangle goes to the class of its continuation
through the triangle. -/
structure FusionMap (e f : S.Edge)
    (attach : C(F ⊕ stdSimplex ℝ (Fin 3), F')) where
  /-- The triangle is attached to distinct edges. -/
  ne : e ≠ f
  /-- The surface and the triangle together have the larger surface as a quotient. -/
  isQuotientMap : Topology.IsQuotientMap attach
  /-- Two sides of the triangle are identified with `e` and `f`, and nothing else is identified. -/
  eq_iff : ∀ v w, attach v = attach w ↔ Relation.EqvGen (fun x y => ∃ s : I,
    (x = .inl (S.edge e (σ s)) ∧ y = .inr (triangleEdge 0 s)) ∨
      (x = .inl (S.edge f (σ s)) ∧ y = .inr (triangleEdge 1 s))) v w
  /-- The inclusion of the old surface takes oriented charts to oriented ones, up to isotopy. -/
  orientation : ∀ χ ∈ SkeinCube.orientedCharts o, ∃ χ' ∈ SkeinCube.orientedCharts o',
    ((attach.comp ⟨Sum.inl, continuous_inl⟩).prodMap (.id _)).comp χ ∈
      isotopicBalls (F' × Icc (-1 : ℝ) 1) χ'
  /-- The larger surface has as edges the third side of the triangle and all edges of the old
  surface except `e` and `f`. -/
  edges : ∃ g : {c // c ≠ e ∧ c ≠ f} ⊕ Unit ≃ S'.Edge,
    (∀ c s, S'.edge (g (.inl c)) s = attach (.inl (S.edge c s))) ∧
      ∀ s, S'.edge (g (.inr ())) s = attach (.inr (triangleEdge 2 s))
  /-- The linear map between the two algebras. -/
  toLinearMap :
    StatedSkeinAlgebra S o R ω →ₗ[R] StatedSkeinAlgebra S' o' R ω
  /-- The class of a tangle is sent to the class of its continuation. -/
  map_of : ∀ (K : S.StatedTangle) (K' : S'.StatedTangle),
    K.IsFusionExtension attach e f K' →
    toLinearMap (StatedSkeinAlgebra.of S o R ω K) =
      StatedSkeinAlgebra.of S' o' R ω K'

variable {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) G]
  [SecondCountableTopology G]
variable (S₁ : ArcMarkedSurface 𝓝 F) (S₂ : ArcMarkedSurface 𝓝 G)
variable
  (o₁ : ManifoldOrientation
    (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1))
  (o₂ : ManifoldOrientation
    (𝓝.prod (𝓡∂ 1)) (G × Icc (-1 : ℝ) 1))
variable (a₁ : S₁.Edge) (a₂ : S₂.Edge) (π : C(F ⊕ G, F'))

/-- The data that split a surface, glued from `S₁` and `S₂` along the edges `a₁` and `a₂`, back into
these two pieces. First comes the gluing map for this one pair of edges, with values in the algebra
of the disjoint union; then an isomorphism from that algebra to the tensor product of the algebras
of `S₁` and `S₂`, under which a tangle falls apart into what lies in either piece. The composite
is the coproduct of the stated skein algebra of the bigon if both pieces are bigons, and the
coaction on the algebra of a surface if one piece is a bigon and the other is that surface.

See more: korinman-stated-skein-survey p.7
Convention: the algebras are the stated skein algebras themselves, not their quotients by the bad arcs; the two maps are fields with their values on tangles, not built from them. -/
structure SplitGluing where
  /-- The map that cuts along the seam, where `a₁` and `a₂` are the glued edges of the disjoint
  union. -/
  gluing :
    GluingMap (S₁.sum S₂) (o₁.sum o₂) R ω S' o' (fun _ : Unit => (Sum.inl a₁, Sum.inr a₂)) π
  /-- The isomorphism from the algebra of the disjoint union to the tensor product. -/
  split :
    StatedSkeinAlgebra (S₁.sum S₂) (o₁.sum o₂) R ω ≃ₐ[R]
      (StatedSkeinAlgebra S₁ o₁ R ω) ⊗[R]
        (StatedSkeinAlgebra S₂ o₂ R ω)
  /-- Its values: the union of a stated tangle in `S₁` and one in `S₂` goes to the pure tensor of
  their classes. -/
  split_of : ∀ (K₁ : S₁.StatedTangle) (K₂ : S₂.StatedTangle) (K : (S₁.sum S₂).StatedTangle),
    K.ribbon =
      (fun u => (Sum.inl u.1, u.2)) '' K₁.ribbon ∪ (fun u => (Sum.inr u.1, u.2)) '' K₂.ribbon →
    (∀ y ε, K.HasState y ε ↔
      (∃ u, (Sum.inl u.1, u.2) = y ∧ K₁.HasState u ε) ∨
        ∃ u, (Sum.inr u.1, u.2) = y ∧ K₂.HasState u ε) →
    split (StatedSkeinAlgebra.of _ _ R ω K) =
      StatedSkeinAlgebra.of S₁ o₁ R ω K₁ ⊗ₜ StatedSkeinAlgebra.of S₂ o₂ R ω K₂

end Kauffman
