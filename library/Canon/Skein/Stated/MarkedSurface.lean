import Canon.Skein.Algebra.Surface
import Mathlib.Analysis.Convex.StdSimplex

noncomputable section

open Set unitInterval
open scoped Manifold ContDiff

variable {E : Type*} {H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (𝓝 : ModelWithCorners ℝ E H)

variable (F : Type*) [TopologicalSpace F]
  [ChartedSpace H F]

variable {E' : Type*} {H' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {𝓝' : ModelWithCorners ℝ E' H'}

variable {F' : Type*} [TopologicalSpace F']
  [ChartedSpace H' F']

/-- A marked surface `(Σ, A)`. Here `Σ` is a compact Hausdorff surface, which may be empty or
disconnected, and `A` is a finite family of boundary edges `ϕ_a : [0,1] → ∂Σ` that are jointly
injective, so that their images are disjoint closed arcs.
No orientation is part of the data. The sources also print the condition that every edge follows the
orientation induced on the boundary (Karuo–Korinman, Definition 2.1(1), p. 6); here that is a
predicate of its own, `ArcMarkedSurface.IsPositive S o`, relative to an orientation `o` of the
thickening, and it is not a hypothesis of this structure. Any definition that uses the direction of
an edge states itself how, if at all, that direction is related to an orientation. In Lê's setting
an edge may have either direction (le-triangular, §2.3, p. 6). Edges are not required to be smooth:
they are only continuous, jointly injective, and valued in the boundary.
See more: karuo-korinman-semi-weight, Definition 2.1(1).
See more: korinman-stated-skein-survey, Definition 2.1.
Catalogue: qt-def-marked-surface-2.
Convention: wider than the sources, whose surfaces are oriented and whose edges run along the boundary orientation: their marked surfaces are the pairs of an `S` and an orientation `o` with `S.IsPositive o`, and `o` is a separate argument of the notions that use it; without `S.IsPositive o` the edges may run against the boundary orientation, or through a corner of the surface. -/
structure ArcMarkedSurface where
  /-- The finite type that labels the boundary edges in `A`. -/
  Edge : Type
  [fintype : Fintype Edge]
  /-- The boundary edge `ϕ_a` as a parametrised path. -/
  edge : Edge → C(I, F)
  injective : Function.Injective fun z : Edge × I => edge z.1 z.2
  edge_mem : ∀ i s, edge i s ∈ 𝓝.boundary F
  finrank_eq : Module.finrank ℝ E = (2 : ℕ)
  compactSpace : CompactSpace F
  t2Space : T2Space F

attribute [instance]
  ArcMarkedSurface.fintype

/-- The parametrisation `s ↦ (2s - 1, -1, 0)` of the middle segment of the face `y = -1` of the
cube `[-1,1]³`.
See more: karuo-korinman-semi-weight, Definition 2.1(1).
See more: korinman-stated-skein-survey, Definition 2.1.
Catalogue: qt-def-marked-surface-2. -/
def SkeinCube.bottomEdge (s : I) :
    SkeinCube :=
  ⟨(2 * (s : ℝ) - 1, -1, 0),
    ⟨⟨by
        have lower := unitInterval.nonneg s
        simp only [Prod.fst_neg, Prod.fst_one]
        linarith, by norm_num, by norm_num⟩,
      ⟨by
        have upper := unitInterval.le_one s
        simp only [Prod.fst_one]
        linarith, by norm_num, by norm_num⟩⟩⟩

variable {𝓝 F} in
/-- Every edge follows the boundary orientation of `ori`, with the outward normal put first.
Concretely, `ϕ_a` has the form `x ↦ ψ(x, -1)`, where `(x, y, z) ↦ (ψ(x, y), z)` is a product chart
of `ori` and the inside of `Σ` is on the side `y ≥ -1`.
The sources include this orientation clause in the definition of a marked surface, whereas
`ArcMarkedSurface` leaves it out. The only smoothness of an edge that it imposes is the one
provided by the chart `ψ` on its half-size cube.
See more: karuo-korinman-semi-weight, Definition 2.1(1).
See more: korinman-stated-skein-survey, Definition 2.1.
Catalogue: qt-def-marked-surface-2. -/
def ArcMarkedSurface.IsPositive
    (M : ArcMarkedSurface 𝓝 F) [FiniteDimensional ℝ E]
    [IsManifold 𝓝 ∞ F] [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (ori : ManifoldOrientation (𝓝.prod (𝓡∂ 1))
      (F × Icc (-1 : ℝ) 1)) : Prop :=
  ∀ i, ∃ ψ : C(SkeinCube, F × Icc (-1 : ℝ) 1),
    Topology.IsEmbedding ψ ∧ ψ.comp SkeinCube.halfBall ∈
      SkeinCube.orientedCharts ori ∧
    (∀ v w : SkeinCube, ((ψ v).2 : ℝ) = v.1.2.2 ∧
      (v.1.1 = w.1.1 → v.1.2.1 = w.1.2.1 → (ψ v).1 = (ψ w).1)) ∧
    ∀ t, (ψ (SkeinCube.bottomEdge t)).1 = M.edge i t

/-- A punctured surface `(S, P)` with no orientation chosen: `F` is a compact Hausdorff surface,
with or without boundary, and `P` is a finite set of punctures having a point on each boundary
component. When `P` is empty the surface is therefore closed. Notions that depend on an
orientation, for instance `IsBlowUp`, take it as a further argument; `Manifold.PuncturedSurface`
bundles the present structure with an orientation.
Convention: this is wider than the sources, whose surfaces are oriented: the orientation is a separate argument of the notions that use it, and orientable and non-orientable surfaces are both allowed here. -/
structure PuncturedSurface where
  /-- The finite set `P` of punctures. -/
  punctures : Finset F
  /-- There is a puncture on each component of the boundary. -/
  meets_boundary : ∀ y ∈ 𝓝.boundary F,
    ∃ q ∈ punctures, q ∈ connectedComponentIn (𝓝.boundary F) y
  /-- The model space is a plane, so `F` is two-dimensional. -/
  finrank_eq : Module.finrank ℝ E = (2 : ℕ)
  compactSpace : CompactSpace F
  t2Space : T2Space F

variable {𝓝 F} in
/-- The map `p : Σ → S` is a blow-up exhibiting `(Σ, A)` as the marked surface associated to the
oriented punctured surface `(S, P)`. This means that the edges follow the boundary orientation of
`ori'`; that `p` is onto; that the punctures pull back to the closure of what remains of `∂Σ` once
the marked arcs are removed; that the fibre over each puncture is connected; and that, away from
these fibres, `p` is injective and open and takes oriented cube charts of `ori'` to oriented cube
charts of `ori`, up to isotopy. Only continuity of `p` is required, not smoothness.
See more: korinman-stated-skein-survey p.3
See more: korinman-unicity-reduced-stated p.1
See more: costantino-le-stated-skein p.10 -/
def PuncturedSurface.IsBlowUp
    (Q : PuncturedSurface 𝓝 F) (M : ArcMarkedSurface 𝓝' F') (p : C(F', F))
    [FiniteDimensional ℝ E] [IsManifold 𝓝 ∞ F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (ori : ManifoldOrientation (𝓝.prod (𝓡∂ 1))
      (F × Icc (-1 : ℝ) 1))
    [FiniteDimensional ℝ E'] [IsManifold 𝓝' ∞ F']
    [SecondCountableTopology F'] [Fact (Module.finrank ℝ E' = 2)]
    (ori' : ManifoldOrientation (𝓝'.prod (𝓡∂ 1))
      (F' × Icc (-1 : ℝ) 1)) : Prop :=
  (M.IsPositive ori' ∧
      Function.Surjective p) ∧
    p ⁻¹' ↑Q.punctures = closure (𝓝'.boundary F' \ ⋃ i, range (M.edge i)) ∧
    (∀ x ∈ Q.punctures, IsConnected (p ⁻¹' {x})) ∧
    InjOn p (p ⁻¹' ↑Q.punctures)ᶜ ∧
    IsOpenMap ((p ⁻¹' ↑Q.punctures)ᶜ.domRestrict p) ∧
    ∀ β ∈ SkeinCube.orientedCharts ori', range β ⊆ (p ⁻¹' ↑Q.punctures)ᶜ ×ˢ univ →
      ∃ γ ∈ SkeinCube.orientedCharts ori,
        (p.prodMap (ContinuousMap.id _)).comp β ∈ isotopicBalls (F × Icc (-1 : ℝ) 1) γ

/-- The disc with holes `D(m)`: from the closed unit disc of `ℝ²` for the sup norm, remove `m`
pairwise disjoint open discs centred on the line `y = 0`.
See more: korinman-stated-skein-survey, Notations 2.2(1).
See more: costantino-le-stated-skein, Example 4.24.
Catalogue: qt-def-punctured-monogon. -/
def diskWithHoles (m : ℕ) :
    Set (ℝ × ℝ) :=
  Metric.closedBall 0 1 \
    ⋃ i : Fin m, Metric.ball (((i : ℝ) + 1) / (m + 1) - 1 / 2, 0) (1 / (4 * (m + 1)))

variable {𝓝 F} in
/-- The surface `Σ` is homeomorphic to `D(m)` and carries exactly `r` boundary edges, each of them
lying on the outer circle.
See more: korinman-stated-skein-survey, Notations 2.2(1).
See more: costantino-le-stated-skein, Example 4.24.
Catalogue: qt-def-punctured-monogon. -/
def ArcMarkedSurface.IsPuncturedPolygon
    (M : ArcMarkedSurface 𝓝 F) (r m : ℕ) : Prop :=
  Nat.card M.Edge = r ∧
    ∃ h : F ≃ₜ diskWithHoles m, ∀ i t, ‖(h (M.edge i t) : ℝ × ℝ)‖ = 1

variable {𝓝 F} in
/-- `M` is the `m`-th punctured monogon `(D(m), {a})`. For `m = 1` this is an annulus with a
single edge.
See more: korinman-stated-skein-survey, Notations 2.2(1).
See more: costantino-le-stated-skein, Example 4.24.
Catalogue: qt-def-punctured-monogon. -/
abbrev ArcMarkedSurface.IsPuncturedMonogon
    (M : ArcMarkedSurface 𝓝 F) (m : ℕ) : Prop :=
  M.IsPuncturedPolygon 1 m

variable {𝓝 F} in
/-- `M` is the bigon `B = (D², {a_L, a_R})`, a disc with two edges. Its companion in the source, the
punctured monogon `m_1`, is `IsPuncturedMonogon 1`.
See more: karuo-korinman-semi-weight, §8.2, unnumbered.
Catalogue: qt-def-the-bigon-and-the-punctured-monogon-marked-surfaces. -/
abbrev ArcMarkedSurface.IsBigon
    (M : ArcMarkedSurface 𝓝 F) : Prop :=
  M.IsPuncturedPolygon 2 0

variable {𝓝 F} in
/-- An embedding of marked surfaces `(Σ, A) → (Σ', A')`. It consists of an orientation-preserving
embedding that maps each edge `a` increasingly into an edge `target a`, together with a total order
on every set of edges having the same target. Compactness of the surfaces makes the embedding
proper and makes the map from an edge to its target continuous.
What it means for a continuous embedding to respect a smooth orientation is not specified in the
source, so the `orientation` clause is an encoding. If `f` is smooth and its product with the
identity takes oriented cube charts to oriented cube charts, then the constant isotopy verifies the
clause (`SkeinCube.isTameBall_of_mem_orientedCharts`, `SkeinCube.mem_isotopicBalls_self`); the
identity morphism below is treated in this way.
See more: korinman-stated-skein-survey, Definition 2.1.
Catalogue: qt-def-embedding-of-marked-surfaces-and-the-category-ms. -/
structure ArcMarkedSurface.Embedding
    (M : ArcMarkedSurface 𝓝 F) (M' : ArcMarkedSurface 𝓝' F')
    [FiniteDimensional ℝ E] [IsManifold 𝓝 ∞ F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (ori : ManifoldOrientation (𝓝.prod (𝓡∂ 1))
      (F × Icc (-1 : ℝ) 1))
    [FiniteDimensional ℝ E'] [IsManifold 𝓝' ∞ F']
    [SecondCountableTopology F'] [Fact (Module.finrank ℝ E' = 2)]
    (ori' : ManifoldOrientation (𝓝'.prod (𝓡∂ 1))
      (F' × Icc (-1 : ℝ) 1)) where
  /-- The continuous map `Σ → Σ'` of surfaces. -/
  toFun : C(F, F')
  isEmbedding : Topology.IsEmbedding ⇑toFun
  orientation : ∀ β ∈ SkeinCube.orientedCharts ori, ∃ d ∈ SkeinCube.orientedCharts ori',
      (toFun.prodMap (ContinuousMap.id _)).comp β ∈ isotopicBalls (F' × Icc (-1 : ℝ) 1) d
  /-- The edge of `Σ'` into which a given edge of `Σ` is mapped. -/
  target : M.Edge → M'.Edge
  edge_map : ∀ i, ∃ θ : I → I, StrictMono θ ∧
    ∀ s, toFun (M.edge i s) = M'.edge (target i) (θ s)
  /-- The strict order relation between edges that share a target. -/
  lt : M.Edge → M.Edge → Prop
  lt_irrefl :
    ∀ a, ¬ lt a a
  lt_trans : ∀ i b k, lt i b → lt b k → lt i k
  lt_total : ∀ i j, target i = target j →
    i = j ∨ lt i j ∨ lt j i
  target_eq_of_lt : ∀ i j, lt i j → target i = target j

namespace ArcMarkedSurface.Embedding

variable {𝓝 F}

variable {S : ArcMarkedSurface 𝓝 F}
  {M' : ArcMarkedSurface 𝓝' F'}
  [FiniteDimensional ℝ E] [IsManifold 𝓝 ∞ F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
  {ori : ManifoldOrientation (𝓝.prod (𝓡∂ 1))
    (F × Icc (-1 : ℝ) 1)}
  [FiniteDimensional ℝ E'] [IsManifold 𝓝' ∞ F']
  [SecondCountableTopology F'] [Fact (Module.finrank ℝ E' = 2)]
  {ori' : ManifoldOrientation (𝓝'.prod (𝓡∂ 1))
    (F' × Icc (-1 : ℝ) 1)}

variable (S ori) in
/-- The identity of a marked surface, as a morphism in `MS`.
See more: korinman-stated-skein-survey, Definition 2.1.
Catalogue: qt-def-embedding-of-marked-surfaces-and-the-category-ms. -/
def id : S.Embedding S ori ori where
  toFun := ContinuousMap.id F
  isEmbedding := .id
  orientation c hc := by
    have tame := SkeinCube.isTameBall_of_mem_orientedCharts ori hc
    have unchanged : ((ContinuousMap.id F).prodMap
        (ContinuousMap.id (Icc (-1 : ℝ) 1))).comp c = c :=
      ContinuousMap.ext fun _ => rfl
    refine ⟨c, hc, ?_⟩
    rw [unchanged]
    exact SkeinCube.mem_isotopicBalls_self tame
  target := _root_.id
  edge_map _ := ⟨_root_.id, fun _ _ less => less, fun _ => rfl⟩
  lt _ _ := False
  lt_irrefl _ bad := bad
  lt_trans _ _ _ bad := bad.elim
  lt_total _ _ same := Or.inl same
  target_eq_of_lt _ _ bad := bad.elim

/-- The composite of two morphisms of `MS`. Two edges with the same final target are compared
through the order of `g` on their images under `f`, and through the order of `f` when
these images agree.
See more: korinman-stated-skein-survey, Definition 2.1.
Catalogue: qt-def-embedding-of-marked-surfaces-and-the-category-ms. -/
def comp {E₂ : Type*} {H₂ : Type*}
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] {𝓝₂ : ModelWithCorners ℝ E₂ H₂}
    {F₂ : Type*} [TopologicalSpace F₂]
    [ChartedSpace H₂ F₂] {M₂ : ArcMarkedSurface 𝓝₂ F₂}
    [FiniteDimensional ℝ E₂] [IsManifold 𝓝₂ ∞ F₂]
    [SecondCountableTopology F₂] [Fact (Module.finrank ℝ E₂ = 2)]
    {ori₂ : ManifoldOrientation (𝓝₂.prod (𝓡∂ 1))
      (F₂ × Icc (-1 : ℝ) 1)}
    (g : M'.Embedding M₂ ori' ori₂)
    (f : S.Embedding M' ori ori') :
    S.Embedding M₂ ori ori₂ where
  toFun :=
    g.toFun.comp f.toFun
  isEmbedding :=
    g.isEmbedding.comp f.isEmbedding
  orientation c hc := by
    obtain ⟨d, hd, first⟩ := f.orientation c hc
    obtain ⟨k, hk, second⟩ := g.orientation d hd
    have split :
        ((g.toFun.comp f.toFun).prodMap (ContinuousMap.id (Icc (-1 : ℝ) 1))).comp c =
        (g.toFun.prodMap (ContinuousMap.id (Icc (-1 : ℝ) 1))).comp ((f.toFun.prodMap
          (ContinuousMap.id (Icc (-1 : ℝ) 1))).comp c) :=
      ContinuousMap.ext fun _ => rfl
    refine ⟨k, hk, SkeinCube.isotopicBalls_trans second ?_⟩
    rw [split]
    refine SkeinCube.comp_mem_isotopicBalls
      (g.toFun.prodMap (ContinuousMap.id _)) ?_ first
    exact g.isEmbedding.prodMap Topology.IsEmbedding.id
  target :=
    g.target ∘ f.target
  edge_map i := by
    obtain ⟨θ, θ_mono, hθ⟩ := f.edge_map i
    obtain ⟨η, η_mono, hη⟩ := g.edge_map (f.target i)
    refine ⟨η ∘ θ, η_mono.comp θ_mono, fun s => ?_⟩
    exact (congrArg (fun y => g.toFun y) (hθ s)).trans (hη (θ s))
  lt i j := g.lt (f.target i) (f.target j) ∨
    (f.target i = f.target j ∧ f.lt i j)
  lt_irrefl i := by
    rintro (less | ⟨_, less⟩)
    · exact g.lt_irrefl _ less
    · exact f.lt_irrefl _ less
  lt_trans i j k := by
    rintro (l | ⟨u, l⟩) (r | ⟨v, r⟩)
    · exact Or.inl (g.lt_trans _ _ _ l r)
    · exact Or.inl (by rwa [v] at l)
    · exact Or.inl (by rwa [← u] at r)
    · exact Or.inr ⟨u.trans v, f.lt_trans _ _ _ l r⟩
  lt_total i j same := by
    rcases g.lt_total (f.target i) (f.target j) same with u | p | p
    · rcases f.lt_total i j u with q | q | q
      · exact Or.inl q
      · exact Or.inr (Or.inl (Or.inr ⟨u, q⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨u.symm, q⟩))
    · exact Or.inr (Or.inl (Or.inl p))
    · exact Or.inr (Or.inr (Or.inl p))
  target_eq_of_lt i j := by
    rintro (less | ⟨u, _⟩)
    · exact g.target_eq_of_lt _ _ less
    · exact congrArg g.target u

end ArcMarkedSurface.Embedding

variable {𝓝 F} in
/-- Forgetting boundary edges: `Σ̄ = (Σ, A \ C)` has the same underlying surface as `(Σ, A)` and
keeps only the edges that do not lie in `C`.
See more: korinman-stated-skein-survey, §2.3, prose.
Catalogue: qt-def-forgetting-a-set-of-boundary-arcs. -/
def ArcMarkedSurface.forget
    (M : ArcMarkedSurface 𝓝 F) (C : Set M.Edge) :
    ArcMarkedSurface 𝓝 F where
  Edge := {i // i ∉ C}
  fintype := Fintype.ofFinite _
  edge i := M.edge i
  injective := by
    intro z w same
    obtain ⟨same_edge, same_time⟩ := Prod.mk.inj
      (M.injective (a₁ := (z.1.1, z.2)) (a₂ := (w.1.1, w.2)) same)
    exact Prod.ext (Subtype.ext same_edge) same_time
  edge_mem i s := M.edge_mem i s
  finrank_eq := M.finrank_eq
  compactSpace := M.compactSpace
  t2Space := M.t2Space

variable {𝓝 F} in
/-- The identity map of `Σ`, seen as an embedding `Σ̄ → Σ`. On stated skeins it induces `ι`.
See more: korinman-stated-skein-survey, §2.3, prose.
Catalogue: qt-def-forgetting-a-set-of-boundary-arcs. -/
def ArcMarkedSurface.forgetEmbedding
    (M : ArcMarkedSurface 𝓝 F) (C : Set M.Edge)
    [FiniteDimensional ℝ E] [IsManifold 𝓝 ∞ F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (ori : ManifoldOrientation (𝓝.prod (𝓡∂ 1))
      (F × Icc (-1 : ℝ) 1)) :
    (M.forget C).Embedding M ori ori where
  toFun := ContinuousMap.id F
  isEmbedding := .id
  orientation c hc := by
    have tame := SkeinCube.isTameBall_of_mem_orientedCharts ori hc
    have unchanged : ((ContinuousMap.id F).prodMap
        (ContinuousMap.id (Icc (-1 : ℝ) 1))).comp c = c :=
      ContinuousMap.ext fun _ => rfl
    refine ⟨c, hc, ?_⟩
    rw [unchanged]
    exact SkeinCube.mem_isotopicBalls_self tame
  target := Subtype.val
  edge_map _ := ⟨id, strictMono_id, fun _ => rfl⟩
  lt _ _ := False
  lt_irrefl _ bad := bad
  lt_trans _ _ _ bad := bad.elim
  lt_total _ _ same := Or.inl (Subtype.ext same)
  target_eq_of_lt _ _ bad := bad.elim

variable {𝓝 F} in
/-- The monoidal product of `MS`: for two marked surfaces over the same model, the disjoint union
`Σ ⊔ Σ'`, whose set of edges is `A ⊔ A'`.
See more: korinman-stated-skein-survey, Definition 2.1.
Catalogue: qt-def-embedding-of-marked-surfaces-and-the-category-ms. -/
def ArcMarkedSurface.sum
    {F₂ : Type*} [TopologicalSpace F₂]
    [ChartedSpace H F₂] (M : ArcMarkedSurface 𝓝 F)
    (N : ArcMarkedSurface 𝓝 F₂) :
    ArcMarkedSurface 𝓝 (F ⊕ F₂) where
  Edge := M.Edge ⊕ N.Edge
  edge := Sum.elim
    (fun i => ⟨Sum.inl ∘ M.edge i, continuous_inl.comp (M.edge i).continuous⟩)
    fun i => ⟨Sum.inr ∘ N.edge i, continuous_inr.comp (N.edge i).continuous⟩
  injective := by
    rintro ⟨i | i, s⟩ ⟨j | j, t⟩ same
    · have key := M.injective (a₁ := (i, s)) (a₂ := (j, t)) (Sum.inl_injective same)
      cases key
      rfl
    · exact (Sum.inl_ne_inr same).elim
    · exact (Sum.inr_ne_inl same).elim
    · have key := N.injective (a₁ := (i, s)) (a₂ := (j, t)) (Sum.inr_injective same)
      cases key
      rfl
  edge_mem := by
    rintro (i | i) s <;> rw [ModelWithCorners.boundary_disjointUnion]
    · exact Or.inl ⟨M.edge i s, M.edge_mem i s, rfl⟩
    · exact Or.inr ⟨N.edge i s, N.edge_mem i s, rfl⟩
  finrank_eq := M.finrank_eq
  compactSpace := by
    have left := M.compactSpace
    have right := N.compactSpace
    infer_instance
  t2Space := by
    have left := M.t2Space
    have right := N.t2Space
    infer_instance

/-- The affine parametrisation of the `k`-th closed side of the model triangle `Δ²`, which starts
at the vertex `k` and ends at the vertex `k + 1`. The rules for gluing triangles refer to it. -/
def CombinatorialTriangulation.triangleEdge
    (k : Fin 3) :
    C(I, stdSimplex ℝ (Fin 3)) where
  toFun t := ⟨(1 - (t : ℝ)) • Pi.single k 1 + (t : ℝ) • Pi.single (k + 1) 1,
    convex_stdSimplex ℝ (Fin 3)
      (single_mem_stdSimplex ℝ k)
      (single_mem_stdSimplex ℝ (k + 1))
      (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

open CombinatorialTriangulation
  (triangleEdge)

variable {𝓝 F} in
/-- The fusion `Σ' = Σ_{i⊛j}` along two distinct edges `i ≠ j`, where the edges of both marked
surfaces follow the boundary orientations of `ori` and `ori'`. It is witnessed by a quotient map
`p : Σ ⊔ T → Σ'` whose only identifications are those generated by `i(1-t) ~ e₁(t)` and
`j(1-t) ~ e₂(t)`, which preserves orientation on `Σ`, and for which the edges of `Σ'` are
`(A \ {i, j}) ⊔ {e₃}`. Only a topological quotient map is required: `p` need not be smooth, and so
its composite with a chart need not be a smooth chart. How a merely continuous `p` respects a
smooth orientation is left unsaid in the source; the clause used here is an encoding.
See more: korinman-stated-skein-survey, Definition 2.17.
Catalogue: qt-def-fusion-operation-marked-surfaces. -/
def ArcMarkedSurface.IsFusion
    (M : ArcMarkedSurface 𝓝 F) (i j : M.Edge)
    (M' : ArcMarkedSurface 𝓝' F')
    [FiniteDimensional ℝ E] [IsManifold 𝓝 ∞ F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (ori : ManifoldOrientation (𝓝.prod (𝓡∂ 1))
      (F × Icc (-1 : ℝ) 1))
    [FiniteDimensional ℝ E'] [IsManifold 𝓝' ∞ F']
    [SecondCountableTopology F'] [Fact (Module.finrank ℝ E' = 2)]
    (ori' : ManifoldOrientation (𝓝'.prod (𝓡∂ 1))
      (F' × Icc (-1 : ℝ) 1)) : Prop :=
  M.IsPositive ori ∧
    M'.IsPositive ori' ∧ i ≠ j ∧
    ∃ p : C(F ⊕ stdSimplex ℝ (Fin 3), F'),
    Topology.IsQuotientMap p ∧
    (∀ x y, p x = p y ↔ Relation.EqvGen (fun x y => ∃ t : I,
      (x = .inl (M.edge i (σ t)) ∧ y = .inr (triangleEdge 0 t)) ∨
        (x = .inl (M.edge j (σ t)) ∧ y = .inr (triangleEdge 1 t))) x y) ∧
    (∀ c ∈ SkeinCube.orientedCharts ori, ∃ d ∈ SkeinCube.orientedCharts ori',
      ((p.comp ⟨Sum.inl, continuous_inl⟩).prodMap (ContinuousMap.id _)).comp c ∈
        isotopicBalls (F' × Icc (-1 : ℝ) 1) d) ∧
    ∃ label : {k // k ≠ i ∧ k ≠ j} ⊕ Unit ≃ M'.Edge,
      (∀ k t, M'.edge (label (.inl k)) t = p (.inl (M.edge k t))) ∧
        ∀ t, M'.edge (label (.inr ())) t = p (.inr (triangleEdge 2 t))

variable {𝓝 F} in
/-- The surface `Σ*` built from `Σ` by attaching to every edge `a` a triangle `T_a` along its side
`e₁`; the attaching is the quotient map `glue`. The two new edges `a'` and `a''` are the middle
thirds of the sides `e₂` and `e₃` of `T_a`. The data include an embedding `i : Σ → Σ*`, isotopic to
the inclusion, with `i(a) ⊆ a'`. How the continuous map `glue` respects a smooth orientation is
left unsaid in the source; the clause used here is an encoding.
See more: karuo-korinman-semi-weight, §8.1, unnumbered.
See more: korinman-stated-skein-survey, §3.4, unnumbered.
Catalogue: qt-con-surface-obtained-by-gluing-a-triangle-onto-each-boundary-edg. -/
structure ArcMarkedSurface.BoundaryCompletion
    (M : ArcMarkedSurface 𝓝 F) (M' : ArcMarkedSurface 𝓝' F')
    [FiniteDimensional ℝ E] [IsManifold 𝓝 ∞ F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (ori : ManifoldOrientation (𝓝.prod (𝓡∂ 1))
      (F × Icc (-1 : ℝ) 1))
    [FiniteDimensional ℝ E'] [IsManifold 𝓝' ∞ F']
    [SecondCountableTopology F'] [Fact (Module.finrank ℝ E' = 2)]
    (ori' : ManifoldOrientation (𝓝'.prod (𝓡∂ 1))
      (F' × Icc (-1 : ℝ) 1)) where
  /-- The map `Σ ⊔ ⨆_a T_a → Σ*` that attaches the triangles. -/
  glue : C(F ⊕ (Σ _ : M.Edge, stdSimplex ℝ (Fin 3)), F')
  isQuotientMap : Topology.IsQuotientMap ⇑glue
  glue_eq_iff : ∀ x y, glue x = glue y ↔ Relation.EqvGen (fun x y => ∃ a t,
    x = .inl (M.edge a (σ t)) ∧ y = .inr ⟨a, triangleEdge 0 t⟩) x y
  orientation : ∀ c ∈ SkeinCube.orientedCharts ori, ∃ d ∈ SkeinCube.orientedCharts ori',
    ((glue.comp ⟨Sum.inl, continuous_inl⟩).prodMap (ContinuousMap.id _)).comp c ∈
      isotopicBalls (F' × Icc (-1 : ℝ) 1) d
  /-- The labelling of the edges of `Σ*`: `a'` is the image of `(a, 0)` and `a''` that of
  `(a, 1)`. -/
  edgeEquiv : M.Edge × Fin 2 ≃ M'.Edge
  edge_edgeEquiv : ∀ a k s, M'.edge (edgeEquiv (a, k)) s = glue (.inr ⟨a, triangleEdge k.succ
    ⟨(1 + s) / 3, by linarith [s.2.1],
      by linarith [s.2.2]⟩⟩)
  /-- The embedding `i` of `Σ` into `Σ*`. -/
  i : M.Embedding M' ori ori'
  target_i : ∀ a, i.target a = edgeEquiv (a, 0)
  /-- An isotopy `Φ` through embeddings leads from the inclusion `glue ∘ inl` to `i`. It moves
  points only inside a family of embedded squares `R a`, one for each edge `a`: the squares are
  jointly injective, and each edge lies in the interior of the image of its own square. In the
  sources (Karuo–Korinman, §8.1, p. 39; Korinman's survey, §3.4, p. 21) the isotopy is only said to
  be small, and taking this to mean supported in such squares is an encoding. When the surface is
  itself a single square round its only edge, the squares may cover all of it, and then the clause
  is no restriction. -/
  isotopic : ∃ (Φ : C(I × F, F')) (R : M.Edge → C(I × I, F)),
    (∀ t, Topology.IsEmbedding (Φ.curry t)) ∧
    Φ.curry 0 = glue.comp ⟨Sum.inl, continuous_inl⟩ ∧ Φ.curry 1 = i.toFun ∧
    Function.Injective (fun z : M.Edge × (I × I) => R z.1 z.2) ∧
    (∀ a, range (M.edge a) ⊆ interior (range (R a))) ∧
    ∀ t x, x ∉ ⋃ a, range (R a) → Φ (t, x) = glue (.inl x)
