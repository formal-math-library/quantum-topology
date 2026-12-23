import Canon.Topology.ManifoldGraph.Basic
import Canon.AlgebraicTopology.HQFT.XManifold
import Canon.Lemmas.Analysis.MulAbs
import Canon.Lemmas.Geometry.Manifold.LineReflection
import Canon.Lemmas.Geometry.Manifold.SmoothGraph.Basic
import Canon.Lemmas.Topology.ManifoldGraph.ConcentricCircles
import Canon.Lemmas.Topology.ManifoldGraph.Circle
import Canon.Lemmas.Topology.ManifoldGraph.HalfLine
import Canon.Lemmas.Topology.ManifoldGraph.Local
import Canon.Lemmas.Topology.ManifoldGraph.LineSupport
import Canon.Lemmas.Topology.ManifoldGraph.ModelOrientation
import Canon.Lemmas.Topology.ManifoldGraph.OrientationAgreement
import Canon.Lemmas.Topology.ManifoldGraph.Support
import Canon.Lemmas.Topology.ManifoldGraph.SupportIsotopy
import Canon.Lemmas.Topology.ManifoldGraph.Tee
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tests for graphs in manifolds

The first part is on the oriented and unoriented settings, the second on graphs, their isotopies,
their labellings and the orientations of manifolds.
-/

noncomputable section

namespace ManifoldGraph.OrientationFlavorSanity

open scoped Manifold

/-- The two settings are different. -/
theorem oriented_ne_unoriented : OrientationFlavor.oriented ≠ OrientationFlavor.unoriented := by
  decide

/-- There are exactly the two settings of the source: the oriented one and the unoriented one. -/
theorem eq_oriented_or_eq_unoriented (φ : OrientationFlavor) :
    φ = .oriented ∨ φ = .unoriented := by
  cases φ
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The number of settings is two. -/
theorem card_orientationFlavor : Nat.card OrientationFlavor = 2 := by
  have e : OrientationFlavor ≃ Bool :=
    ⟨fun φ => φ = .oriented, fun b => if b then .oriented else .unoriented,
      fun φ => by cases φ <;> simp, fun b => by cases b <;> simp⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

section Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- In the oriented setting the datum of a manifold is an orientation of it. -/
theorem data_oriented :
    OrientationFlavor.Data I M .oriented = ManifoldOrientation I M :=
  rfl

/-- In the unoriented setting a manifold carries no datum: there is exactly one value. -/
theorem unique_data_unoriented : Nonempty (Unique (OrientationFlavor.Data I M .unoriented)) :=
  ⟨inferInstanceAs (Unique PUnit)⟩

end Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The orientation of a normed space that is the same orientation `o` at every point,
with the charts of the model space. -/
def constantOrientation (o : Orientation ℝ E (Fin (Module.finrank ℝ E))) :
    ManifoldOrientation 𝓘(ℝ, E) E where
  toFun _ := o
  eventually_det_pos _ := by
    refine Filter.Eventually.of_forall fun _ b₁ b₂ h₁ h₂ => ?_
    have hpos := (b₁.orientation_eq_iff_det_pos b₂).1 (h₁.trans h₂.symm)
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, mfderiv_id]
    exact hpos

/-- The example of the source: the standard orientation of `ℝ`, given by the basis
`Module.finBasis ℝ ℝ` at every point, is a datum of the oriented setting on the line. -/
theorem exists_data_oriented_real :
    ∃ o : OrientationFlavor.Data 𝓘(ℝ, ℝ) ℝ .oriented,
      ∀ x : ℝ, o.toFun x = (Module.finBasis ℝ ℝ).orientation :=
  ⟨constantOrientation _, fun _ => rfl⟩

/-- In the oriented setting there is a genuine choice: a normed space has two different data, an
orientation and its opposite, whereas in the unoriented setting there is one
(`unique_data_unoriented`). -/
theorem exists_data_oriented_ne :
    ∃ o o' : OrientationFlavor.Data 𝓘(ℝ, E) E .oriented, o ≠ o' := by
  obtain ⟨o⟩ : Nonempty (Orientation ℝ E (Fin (Module.finrank ℝ E))) :=
    ⟨(Module.finBasis ℝ E).orientation⟩
  refine ⟨constantOrientation o, constantOrientation (-o), fun h => ?_⟩
  have h0 := congrArg (fun a : ManifoldOrientation 𝓘(ℝ, E) E => a.toFun 0) h
  exact Module.Ray.ne_neg_self o h0

/-- Every orientation `o` of a normed space is the value at every point of a datum of the oriented
setting: the constant orientation. -/
theorem exists_data_oriented_const (o : Orientation ℝ E (Fin (Module.finrank ℝ E))) :
    ∃ d : OrientationFlavor.Data 𝓘(ℝ, E) E .oriented, ∀ x, d.toFun x = o :=
  ⟨constantOrientation o, fun _ => rfl⟩

/-! ### Admissible embeddings -/

/-- The unit segment of the line as a manifold graph: the vertices `0` and `1`, joined by
the edge `t ↦ t`, and no circle. -/
def segmentGraph : ManifoldGraph 𝓘(ℝ, ℝ) ℝ where
  V := {0, 1}
  finite_V := by simp
  nE := 1
  nC := 0
  edge _ t := t
  loop j := j.elim0
  contMDiffOn_edge _ := contMDiffOn_id
  mfderivWithin_edge_ne_zero _ t ht := by
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Set.Icc (0 : ℝ) 1) t :=
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt).2 (uniqueDiffOn_Icc zero_lt_one t ht)
    have h := mfderivWithin_id (I := 𝓘(ℝ, ℝ)) hu
    intro h0
    have h1 := congrArg (fun f : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) t =>
      f (1 : ℝ)) (h.symm.trans h0)
    exact one_ne_zero (α := ℝ) h1
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem _ b := by cases b <;> simp
  cell_notMem := by
    rintro (i | j) s hs
    · have hs' : s ∈ Set.Ioo (0 : ℝ) 1 := hs
      simp only [Sum.elim_inl, ModelWithCorners.Boundaryless.boundary_eq_empty, Set.union_empty,
        Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hs'.1.ne', hs'.2.ne⟩
    · exact j.elim0
  cell_inj := by
    rintro (i | j) (i' | j') s s' hs hs' h
    · exact ⟨congrArg Sum.inl (Subsingleton.elim _ _), h⟩
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
  valence_ne_two v hv := by
    have key : ∀ b : Bool, Nat.card {p : Fin 1 × Bool // p.2 = b} = 1 := by
      intro b
      rw [Nat.card_eq_fintype_card]
      cases b <;> rfl
    rcases hv with rfl | rfl
    · have h : ∀ p : Fin 1 × Bool, (if p.2 then (1 : ℝ) else 0) = 0 ↔ p.2 = false := by
        rintro ⟨i, _ | _⟩ <;> simp
      rw [Nat.card_congr (Equiv.subtypeEquivRight h), key]
      norm_num
    · have h : ∀ p : Fin 1 × Bool, (if p.2 then (1 : ℝ) else 0) = 1 ↔ p.2 = true := by
        rintro ⟨i, _ | _⟩ <;> simp
      rw [Nat.card_congr (Equiv.subtypeEquivRight h), key]
      norm_num
  valence_ext v _ hb := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
    exact hb.elim

/-- The restriction of the identity to a map between equal subsets is open. -/
theorem isOpenMap_restrict_id {X : Type*} [TopologicalSpace X] {s t : Set X}
    (h : Set.MapsTo id s t) (hst : s = t) : IsOpenMap (h.restrict id s t) := by
  subst hst
  exact IsOpenMap.id

omit [FiniteDimensional ℝ E] in
/-- The identity of a normed space is an embedding of each of its manifold graphs into itself. -/
theorem exists_embedding_toFun_eq_id (Γ : ManifoldGraph 𝓘(ℝ, E) E) :
    ∃ e : Γ.Embedding Γ, e.toFun = id :=
  ⟨{ toFun := id
     isSmoothEmbedding := Manifold.IsSmoothEmbedding.id
     mapsTo := Set.mapsTo_id _
     isOpenMap := isOpenMap_restrict_id _ (by
      simp [extVertices, ModelWithCorners.Boundaryless.boundary_eq_empty]) }, rfl⟩

/-- In the unoriented setting no condition is imposed: every embedding of manifold graphs is
admissible. -/
theorem isAdmissible_unoriented {H₁ H₂ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
    {I₁ : ModelWithCorners ℝ E H₁} {I₂ : ModelWithCorners ℝ E H₂} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    {Γ₁ : ManifoldGraph I₁ M₁} {Γ₂ : ManifoldGraph I₂ M₂}
    (e : Γ₁.Embedding Γ₂) (d₁ : OrientationFlavor.Data I₁ M₁ .unoriented)
    (d₂ : OrientationFlavor.Data I₂ M₂ .unoriented) : e.IsAdmissible .unoriented d₁ d₂ :=
  trivial

/-- In the oriented setting the identity of a normed space, between the constant orientations `o`
and `o'`, is admissible exactly when `o = o'`: the condition is that the map preserves the
orientations. The dimension may be zero, where an orientation is a sign. -/
theorem isAdmissible_oriented_iff_of_toFun_eq_id {Γ : ManifoldGraph 𝓘(ℝ, E) E}
    (e : Γ.Embedding Γ) (he : e.toFun = id) {o o' : Orientation ℝ E (Fin (Module.finrank ℝ E))}
    (d d' : OrientationFlavor.Data 𝓘(ℝ, E) E .oriented) (hd : ∀ x, d.toFun x = o)
    (hd' : ∀ x, d'.toFun x = o') : e.IsAdmissible .oriented d d' ↔ o = o' := by
  constructor
  · intro h
    obtain ⟨A, hA, hmap⟩ := h 0
    have hA1 : A = LinearEquiv.refl ℝ E := LinearEquiv.ext fun v => by
      rw [hA, he, mfderiv_id]
      rfl
    rwa [hA1, Orientation.map_refl, hd, hd'] at hmap
  · rintro rfl x
    refine ⟨LinearEquiv.refl ℝ E, fun v => ?_, ?_⟩
    · rw [he, mfderiv_id]
      rfl
    · rw [Orientation.map_refl, hd, hd']
      rfl

/-- Something that fails: between an orientation and its opposite, the identity is not an
admissible embedding of the oriented setting. -/
theorem not_isAdmissible_oriented_neg {Γ : ManifoldGraph 𝓘(ℝ, E) E}
    (e : Γ.Embedding Γ) (he : e.toFun = id) (o : Orientation ℝ E (Fin (Module.finrank ℝ E)))
    (d d' : OrientationFlavor.Data 𝓘(ℝ, E) E .oriented) (hd : ∀ x, d.toFun x = o)
    (hd' : ∀ x, d'.toFun x = -o) : ¬ e.IsAdmissible .oriented d d' := fun h =>
  Module.Ray.ne_neg_self o ((isAdmissible_oriented_iff_of_toFun_eq_id e he d d' hd hd').1 h)

/-- The example on the line: the unit segment, a manifold graph in `ℝ` with its standard
orientation, has an admissible embedding into itself in the oriented setting, the identity. -/
theorem exists_isAdmissible_segmentGraph :
    ∃ (e : segmentGraph.Embedding segmentGraph)
      (d : OrientationFlavor.Data 𝓘(ℝ, ℝ) ℝ .oriented),
      e.toFun = id ∧ (∀ x : ℝ, d.toFun x = (Module.finBasis ℝ ℝ).orientation) ∧
        e.IsAdmissible .oriented d d := by
  obtain ⟨e, he⟩ := exists_embedding_toFun_eq_id segmentGraph
  obtain ⟨d, hd⟩ := exists_data_oriented_const (Module.finBasis ℝ ℝ).orientation
  exact ⟨e, d, he, hd, (isAdmissible_oriented_iff_of_toFun_eq_id e he d d hd hd).2 rfl⟩

/-! ### An embedding that is not the identity: the reflection of the line -/

/-- In the oriented setting an embedding of a manifold graph of the line into itself by the
reflection `x ↦ 1 - x`, between the constant orientations `o` and `o'`, is admissible exactly when
`o' = -o`: the condition compares the orientations through the derivative of the embedding, which
here turns every tangent vector round. -/
theorem isAdmissible_oriented_iff_of_toFun_eq_reflection {Γ : ManifoldGraph 𝓘(ℝ, ℝ) ℝ}
    (e : Γ.Embedding Γ) (he : e.toFun = fun x => 1 - x)
    {o o' : Orientation ℝ ℝ (Fin (Module.finrank ℝ ℝ))}
    (d d' : OrientationFlavor.Data 𝓘(ℝ, ℝ) ℝ .oriented) (hd : ∀ x, d.toFun x = o)
    (hd' : ∀ x, d'.toFun x = o') : e.IsAdmissible .oriented d d' ↔ o' = -o := by
  have hneg : ∀ x : Orientation ℝ ℝ (Fin (Module.finrank ℝ ℝ)),
      Orientation.map (Fin (Module.finrank ℝ ℝ)) (LinearEquiv.neg ℝ) x = -x := fun x => by
    rw [Orientation.map_eq_neg_iff_det_neg x _ (Fintype.card_fin _)]
    have : ((LinearEquiv.neg ℝ : ℝ ≃ₗ[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) = (-1 : ℝ) • LinearMap.id := by
      ext
      simp
    rw [this, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self]
    norm_num
  have hder : ∀ x v : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) e.toFun x v = -v := fun x v => by
    rw [he, LineReflection.mfderiv_apply]
  constructor
  · intro h
    obtain ⟨A, hA, hmap⟩ := h 0
    have hA1 : A = LinearEquiv.neg ℝ := LinearEquiv.ext fun v => (hA v).trans (hder 0 v)
    rw [hA1, hneg, hd, hd'] at hmap
    exact hmap.symm
  · rintro rfl x
    exact ⟨LinearEquiv.neg ℝ, fun v => (hder x v).symm, by rw [hneg, hd, hd']⟩

/-- The support of the unit segment graph is the unit interval. -/
theorem support_segmentGraph : segmentGraph.support = Set.Icc 0 1 := by
  ext x
  constructor
  · rintro (hx | hx)
    · rcases hx with rfl | rfl <;> simp
    · obtain ⟨c, t, ht, rfl⟩ := Set.mem_iUnion.1 hx
      rcases c with i | j
      · exact ht
      · exact j.elim0
  · intro hx
    exact Or.inr (Set.mem_iUnion.2 ⟨Sum.inl (0 : Fin 1), x, hx, rfl⟩)

/-- A homeomorphism that maps `s` into `t` and whose inverse maps `t` into `s` restricts
to an open map from `s` to `t`. -/
theorem isOpenMap_restrict_homeomorph {X : Type*} [TopologicalSpace X] (h : X ≃ₜ X)
    {s t : Set X} (hst : Set.MapsTo h s t) (hts : Set.MapsTo h.symm t s) :
    IsOpenMap (hst.restrict h s t) := by
  let g : s ≃ₜ t :=
    { toFun := hst.restrict h s t
      invFun := hts.restrict h.symm t s
      left_inv := fun x => Subtype.ext (h.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (h.apply_symm_apply y)
      continuous_toFun := h.continuous.restrict hst
      continuous_invFun := h.symm.continuous.restrict hts }
  exact g.isOpenMap

/-- The reflection `x ↦ 1 - x` of the line is an embedding of the unit segment graph into itself:
it exchanges the two vertices and turns the edge round. -/
theorem exists_embedding_segmentGraph_toFun_eq_reflection :
    ∃ e : segmentGraph.Embedding segmentGraph, e.toFun = fun x => 1 - x := by
  have hmaps : ∀ x ∈ Set.Icc (0 : ℝ) 1, 1 - x ∈ Set.Icc (0 : ℝ) 1 := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hsub : segmentGraph.support \ segmentGraph.extVertices = segmentGraph.support := by
    simp [extVertices, ModelWithCorners.Boundaryless.boundary_eq_empty]
  have hm : Set.MapsTo (fun x : ℝ => 1 - x) segmentGraph.support segmentGraph.support := by
    rw [support_segmentGraph]
    exact hmaps
  refine ⟨{ toFun := fun x => 1 - x
            isSmoothEmbedding := LineReflection.isSmoothEmbedding
            mapsTo := hm
            isOpenMap := ?_ }, rfl⟩
  refine isOpenMap_restrict_homeomorph LineReflection.homeomorph _ ?_
  rw [hsub]
  exact hm

/-- Something that fails on the unit segment: its reflection is an embedding of the graph that is
not admissible in the oriented setting for the standard orientation of the line, and it is
admissible from the standard orientation to the opposite one. -/
theorem exists_embedding_segmentGraph_not_isAdmissible :
    ∃ (e : segmentGraph.Embedding segmentGraph)
      (d d' : OrientationFlavor.Data 𝓘(ℝ, ℝ) ℝ .oriented),
      (∀ x : ℝ, d.toFun x = (Module.finBasis ℝ ℝ).orientation) ∧
        (∀ x : ℝ, d'.toFun x = -(Module.finBasis ℝ ℝ).orientation) ∧
          ¬ e.IsAdmissible .oriented d d ∧ e.IsAdmissible .oriented d d' := by
  obtain ⟨e, he⟩ := exists_embedding_segmentGraph_toFun_eq_reflection
  obtain ⟨d, hd⟩ := exists_data_oriented_const (Module.finBasis ℝ ℝ).orientation
  obtain ⟨d', hd'⟩ := exists_data_oriented_const (-(Module.finBasis ℝ ℝ).orientation)
  refine ⟨e, d, d', hd, hd', fun h => ?_, ?_⟩
  · exact Module.Ray.ne_neg_self _
      ((isAdmissible_oriented_iff_of_toFun_eq_reflection e he d d hd hd).1 h)
  · exact (isAdmissible_oriented_iff_of_toFun_eq_reflection e he d d' hd hd').2 rfl

/-! ### The two settings told apart -/

/-- Exactly one setting asks nothing of embeddings: in it every embedding of a manifold graph of
the line into itself is admissible, whatever data the line carries. (It is the unoriented one; in
the oriented one the identity of the unit segment is not admissible between the standard
orientation and its opposite.) -/
theorem existsUnique_flavor_forall_isAdmissible :
    ∃! φ : OrientationFlavor, ∀ (Γ : ManifoldGraph 𝓘(ℝ, ℝ) ℝ) (e : Γ.Embedding Γ)
      (d d' : φ.Data 𝓘(ℝ, ℝ) ℝ), e.IsAdmissible φ d d' := by
  refine ⟨.unoriented, fun _ _ _ _ => trivial, fun φ h => ?_⟩
  cases φ
  · obtain ⟨e, he⟩ := exists_embedding_toFun_eq_id segmentGraph
    obtain ⟨d, hd⟩ := exists_data_oriented_const (Module.finBasis ℝ ℝ).orientation
    obtain ⟨d', hd'⟩ := exists_data_oriented_const (-(Module.finBasis ℝ ℝ).orientation)
    exact absurd (h segmentGraph e d d') (not_isAdmissible_oriented_neg e he _ d d' hd hd')
  · rfl

/-- Exactly one setting does ask something: in it some embedding of a manifold graph of the line
into itself is not admissible for some data. (It is the oriented one.) -/
theorem existsUnique_flavor_exists_not_isAdmissible :
    ∃! φ : OrientationFlavor, ∃ (Γ : ManifoldGraph 𝓘(ℝ, ℝ) ℝ) (e : Γ.Embedding Γ)
      (d d' : φ.Data 𝓘(ℝ, ℝ) ℝ), ¬ e.IsAdmissible φ d d' := by
  obtain ⟨e, he⟩ := exists_embedding_toFun_eq_id segmentGraph
  obtain ⟨d, hd⟩ := exists_data_oriented_const (Module.finBasis ℝ ℝ).orientation
  obtain ⟨d', hd'⟩ := exists_data_oriented_const (-(Module.finBasis ℝ ℝ).orientation)
  refine ⟨.oriented, ⟨segmentGraph, e, d, d', not_isAdmissible_oriented_neg e he _ d d' hd hd'⟩,
    fun φ h => ?_⟩
  cases φ
  · rfl
  · obtain ⟨_, _, _, _, h⟩ := h
    exact absurd trivial h

end ManifoldGraph.OrientationFlavorSanity

namespace ManifoldGraph.BasicSanity

open Set OrientationFlavorSanity
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {Λ : Type*} {τ : Λ → Λ}

/-- A graph occupies a compact subspace of the manifold. -/
theorem isCompact_support (Γ : ManifoldGraph I M) : IsCompact Γ.support :=
  Γ.isCompact_support

/-- The ends of an edge are parameters of it and lie at vertices of the graph. -/
theorem ends_mem_dom (Γ : ManifoldGraph I M) (i : Fin Γ.nE) :
    (0 : ℝ) ∈ Γ.dom (.inl i) ∧ (1 : ℝ) ∈ Γ.dom (.inl i) ∧
      Γ.path (.inl i) 0 ∈ Γ.V ∧ Γ.path (.inl i) 1 ∈ Γ.V :=
  ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, Γ.edge_zero_mem i, Γ.edge_one_mem i⟩

/-- An external vertex is the end of exactly one edge. -/
theorem valence_of_mem_extVertices (Γ : ManifoldGraph I M) {v : M} (hv : v ∈ Γ.extVertices) :
    Γ.valence v = 1 :=
  Γ.valence_ext v hv.1 hv.2

/-- Every vertex, isolated ones among them, is a point of the graph. -/
theorem V_subset_support (Γ : ManifoldGraph I M) : Γ.V ⊆ Γ.support :=
  subset_union_left

/-- At either end of an edge the valency is positive. -/
theorem valence_end_pos (Γ : ManifoldGraph I M) (i : Fin Γ.nE) (b : Bool) :
    0 < Γ.valence (Γ.edge i (if b then 1 else 0)) :=
  have : Nonempty (EndsAt Γ.edge (Γ.edge i (if b then 1 else 0))) := ⟨⟨(i, b), rfl⟩⟩
  Nat.card_pos

/-- A point of the graph on the boundary of the manifold is an external vertex. -/
theorem support_inter_boundary (Γ : ManifoldGraph I M) :
    Γ.support ∩ I.boundary M = Γ.extVertices :=
  Set.ext fun _ => ⟨fun h => ⟨Γ.mem_V_of_mem_boundary h.1 h.2, h.2⟩,
    fun h => ⟨Or.inl h.1, h.2⟩⟩

/-- In a Hausdorff manifold the subspace occupied by a graph, with its vertices off the boundary,
is a graph in the sense of `SmoothManifoldGraph`: compact, a smooth curve away from these
vertices, and a star of arcs, not two, at each of them. -/
theorem isRep_support [T2Space M] (Γ : ManifoldGraph I M) :
    SmoothManifoldGraph.IsRep I Γ.support (Γ.V \ I.boundary M) :=
  ⟨Γ.isCompact_support, fun _ hx => ⟨Γ.mem_support_iff.2 (Or.inl hx.1), hx.2⟩,
    fun _ hx hb => Γ.isCurveAt_of_notMem hx.1 fun hV => hx.2 ⟨hV, hb⟩,
    fun _ hx hb => Γ.isCurveAt_of_mem_boundary (Γ.mem_V_of_mem_boundary hx.1 hb) hb,
    (Γ.finite_V.subset sdiff_subset).isClosed, (Γ.finite_V.subset sdiff_subset).isDiscrete,
    fun _ hv => ⟨_, Γ.hasStarAt_valence hv.1⟩,
    fun v hv h2 => Γ.valence_ne_two v hv.1 ((Γ.hasStarAt_valence hv.1).unique h2)⟩

/-- In a Hausdorff manifold the subspace alone determines the graph of the source: two graphs that
occupy the same subspace have the same vertices, the same valency at each of them, and the same
edges and the same loops as subspaces. The parametrisations are no further data of the graph. -/
theorem graph_determined_by_support [T2Space M] (Γ Γ' : ManifoldGraph I M)
    (h : Γ.support = Γ'.support) :
    Γ.V = Γ'.V ∧ (∀ v ∈ Γ.V, Γ.valence v = Γ'.valence v) ∧
      ∃ σ : Fin Γ.nE ⊕ Fin Γ.nC ≃ Fin Γ'.nE ⊕ Fin Γ'.nC,
        ∀ c, Γ'.path (σ c) '' Γ'.dom (σ c) = Γ.path c '' Γ.dom c ∧ (σ c).isLeft = c.isLeft :=
  ⟨V_eq_of_support_eq h, fun _ hv => valence_eq_of_support_eq h hv,
    exists_equiv_image_path_eq_of_support_eq h⟩

/-- The source's graphs are subspaces: in a Hausdorff manifold graphs that occupy one subspace are
isotopic, so the class of a graph up to isotopy depends on the subspace alone. -/
theorem isotopic_and_mk_eq_of_support_eq [T2Space M] (Γ Γ' : ManifoldGraph I M)
    (h : Γ.support = Γ'.support) :
    Γ.Isotopic Γ' ∧ (Quot.mk _ Γ : IsotopyClass I M) = Quot.mk _ Γ' :=
  ⟨isotopic_of_support_eq h, Quot.sound (isotopic_of_support_eq h)⟩

/-- In the line the graphs given by parametrised pieces are the graphs of the source: a subset and
a set of points in it form a graph, compact, a smooth curve away from these points and a star of
arcs, not two, at each of them, exactly when they are the support and the vertices of some
`ManifoldGraph`. -/
theorem isRep_iff_exists_support_eq (S V : Set ℝ) :
    SmoothManifoldGraph.IsRep 𝓘(ℝ, ℝ) S V ↔
      ∃ Γ : ManifoldGraph 𝓘(ℝ, ℝ) ℝ, Γ.V = V ∧ Γ.support = S := by
  refine ⟨LineSupport.exists_support_eq_of_isRep, ?_⟩
  rintro ⟨Γ, rfl, rfl⟩
  have h := isRep_support Γ
  rwa [ModelWithCorners.Boundaryless.boundary_eq_empty, sdiff_empty] at h

/-- A graph is isotopic to itself. -/
theorem isotopic_refl (Γ : ManifoldGraph I M) : Γ.Isotopic Γ :=
  ⟨{ toFun := fun _ => Homeomorph.refl M
     continuous_uncurry := continuous_snd
     toFun_zero := rfl
     fix_boundary := fun _ _ _ => rfl
     image_V := image_id _
     σ := Equiv.refl _
     rev := fun _ => false
     reparam := fun _ => ⟨id, fun _ _ _ _ h => h, image_id _, fun _ _ => rfl⟩ }⟩

/-- Isotopic graphs have the same external vertices, as the boundary does not move. -/
theorem Isotopic.extVertices_eq {Γ Γ' : ManifoldGraph I M} (h : Γ.Isotopic Γ') :
    Γ.extVertices = Γ'.extVertices := by
  obtain ⟨h⟩ := h
  ext x
  constructor
  · rintro ⟨hV, hb⟩
    exact ⟨h.image_V.subset ⟨x, hV, h.fix_boundary 1 x hb⟩, hb⟩
  · rintro ⟨hV, hb⟩
    obtain ⟨y, hy, hxy⟩ := h.image_V.symm.subset hV
    rw [(h.toFun 1).injective (hxy.trans (h.fix_boundary 1 x hb).symm)] at hy
    exact ⟨hy, hb⟩

/-- The external vertices are defined on classes of graphs up to isotopy. -/
theorem exists_extVertices_isotopyClass :
    ∃ f : IsotopyClass I M → Set M, ∀ Γ : ManifoldGraph I M, f (Quot.mk _ Γ) = Γ.extVertices :=
  ⟨Quot.lift (fun Γ => Γ.extVertices) fun _ _ h => Isotopic.extVertices_eq h, fun _ => rfl⟩

/-- An edge or loop labelled `1` in the direction of increasing parameter is oriented by its own
parametrisation. -/
theorem orientation_eq_path (Γ : PartiallyOrientedManifoldGraph I M)
    (c : Fin Γ.nE ⊕ Fin Γ.nC) (h : Γ.label c true = 1) : Γ.orientation c = some (Γ.path c) := by
  unfold PartiallyOrientedManifoldGraph.orientation
  rw [h]
  rfl

/-- An isotopy of labelled graphs keeps the labels that occur. -/
theorem exists_label_eq_of_isotopic (Γ Γ' : LabeledManifoldGraph I M Λ τ) (h : Γ.Isotopic Γ')
    (c : Fin Γ.nE ⊕ Fin Γ.nC) (b : Bool) : ∃ c' b', Γ'.label c' b' = Γ.label c b :=
  let ⟨h, hl⟩ := h
  ⟨h.σ c, b ^^ h.rev c, hl c b⟩

/-- An embedding of labelled graphs sends each occurring label to an occurring label. -/
theorem exists_label_eq_of_embedding (Γ Γ' : LabeledManifoldGraph I M Λ τ) (e : Γ.Embedding Γ')
    (c : Fin Γ.nE ⊕ Fin Γ.nC) (b : Bool) :
    ∃ c' b', Γ'.label c' b' = e.labelMap (Γ.label c b) :=
  let ⟨c', r, _, _, _, _, hl⟩ := e.map_cell c
  ⟨c', b ^^ r, hl b⟩

/-- When no label is fixed by the involution, an edge or loop never has the same label in its two
directions. -/
theorem label_false_ne_label_true (Γ : LabeledManifoldGraph I M Bool not)
    (c : Fin Γ.nE ⊕ Fin Γ.nC) : Γ.label c false ≠ Γ.label c true := by
  have h : Γ.label c false = !Γ.label c true := Γ.label_not c true
  rw [h]
  exact Bool.not_ne_self _

/-- A labelled graph embeds in itself, each label going to itself. -/
theorem exists_labeledEmbedding_self [T1Space M] [IsManifold I ∞ M]
    (Γ : LabeledManifoldGraph I M Λ τ) :
    ∃ e : Γ.Embedding Γ, e.toFun = id ∧ e.labelMap = Function.Embedding.refl Λ :=
  ⟨LabeledManifoldGraph.Embedding.refl Γ, rfl, rfl⟩

/-- An embedding is isotopic to itself. -/
theorem embedding_isotopic_refl {Γ₁ Γ₂ : ManifoldGraph I M} (e : Γ₁.Embedding Γ₂) :
    e.Isotopic e :=
  have ⟨i⟩ := isotopic_refl Γ₂
  have hi : ∀ f : M ≃ₜ M, f = Homeomorph.refl M → ∃ k : Γ₂.Isotopy Γ₂, k.toFun 1 = f :=
    fun _ hf => ⟨{ i with
      toFun := fun _ => Homeomorph.refl M
      continuous_uncurry := continuous_snd
      toFun_zero := rfl
      fix_boundary := fun _ _ _ => rfl
      image_V := image_id _
      σ := Equiv.refl _
      rev := fun _ => false
      reparam := fun _ => ⟨id, strictMono_id.strictMonoOn _, image_id _, fun _ _ => rfl⟩ },
      hf.symm⟩
  ⟨fun p => e.toFun p.2, fun _ => Homeomorph.refl M,
    (e.isSmoothEmbedding.contMDiff.comp contMDiff_snd).contMDiffOn, fun _ => rfl, fun _ => rfl,
    continuous_snd, rfl, hi _ rfl,
    fun _ => ⟨Γ₂, let ⟨k, hk⟩ := hi _ rfl; ⟨k, hk, e, rfl⟩⟩⟩

end General

section Line

/-- Each piece of a graph in the line is smooth on all of its parameters, ends included, and not
only of class `C¹`. -/
theorem contMDiffOn_path (Γ : ManifoldGraph 𝓘(ℝ, ℝ) ℝ) (c : Fin Γ.nE ⊕ Fin Γ.nC) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (Γ.path c) (Γ.dom c) :=
  match c with
  | .inl i => Γ.contMDiffOn_edge i
  | .inr j => (Γ.contMDiff_loop j).contMDiffOn

/-- A graph has finitely many vertices: the natural numbers are no vertex set in the line. -/
theorem V_ne_range_natCast (Γ : ManifoldGraph 𝓘(ℝ, ℝ) ℝ) :
    Γ.V ≠ range (Nat.cast : ℕ → ℝ) := fun h =>
  (infinite_range_of_injective Nat.cast_injective) (h ▸ Γ.finite_V)

/-- A graph in the line has no loop: an immersed circle does not fit in the line. -/
theorem nC_eq_zero_of_real (Γ : ManifoldGraph 𝓘(ℝ, ℝ) ℝ) : Γ.nC = 0 := by
  by_contra h
  let j : Fin Γ.nC := ⟨0, Nat.pos_of_ne_zero h⟩
  have hp : Γ.loop j 0 = Γ.loop j 1 := by simpa using (Γ.periodic_loop j 0).symm
  obtain ⟨c, -, hc⟩ := exists_deriv_eq_zero one_pos (Γ.contMDiff_loop j).continuous.continuousOn hp
  refine Γ.mfderiv_loop_ne_zero j c ?_
  rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv, hc, ContinuousLinearMap.toSpanSingleton_zero]
  rfl

/-- The edge of the unit segment is read on `[0, 1]`. -/
theorem dom_segmentGraph : segmentGraph.dom (.inl (0 : Fin 1)) = Icc 0 1 :=
  rfl

/-- The two ends of the unit segment are univalent and no edge ends at its midpoint. -/
theorem valence_segmentGraph :
    segmentGraph.valence 0 = 1 ∧ segmentGraph.valence 1 = 1 ∧
      segmentGraph.valence (1 / 2 : ℝ) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact HalfLine.card_ends (fun t : ℝ => t) zero_ne_one (Or.inl rfl)
  · exact HalfLine.card_ends (fun t : ℝ => t) zero_ne_one (Or.inr rfl)
  · change Nat.card {p : Fin 1 × Bool // (if p.2 then (1 : ℝ) else 0) = 1 / 2} = 0
    have : IsEmpty {p : Fin 1 × Bool // (if p.2 then (1 : ℝ) else 0) = 1 / 2} :=
      ⟨fun ⟨⟨_, b⟩, hb⟩ => by cases b <;> norm_num at hb⟩
    exact Nat.card_of_isEmpty

/-- A segment cannot be subdivided: no graph in the line has the vertices `0`, `1`, `2` and the
two unit edges from `0` to `1` and from `1` to `2`, for the middle vertex would be bivalent. -/
theorem isEmpty_subdivided_segment :
    IsEmpty {Γ : ManifoldGraph 𝓘(ℝ, ℝ) ℝ //
      Γ.V = {0, 1, 2} ∧ Γ.nE = 2 ∧ ∀ i t, Γ.edge i t = (i : ℕ) + t} := by
  refine ⟨fun ⟨Γ, hV, hn, he⟩ => ?_⟩
  refine Γ.valence_ne_two 1 (hV ▸ Or.inr (Or.inl rfl)) ?_
  have e : EndsAt Γ.edge (1 : ℝ) ≃ {i : Fin 2 × Bool // (i.1 = 0 ∧ i.2) ∨ (i.1 = 1 ∧ ¬ i.2)} :=
    Equiv.subtypeEquiv ((finCongr hn).prodCongr (Equiv.refl Bool)) fun ⟨i, b⟩ => by
      have hi : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
      rw [he]
      rcases hi with hi | hi <;> cases b <;> simp [hi, Fin.ext_iff]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

/-- The line has no boundary, so the unit segment has no external vertex. -/
theorem extVertices_segmentGraph : segmentGraph.extVertices = ∅ := by
  simp [extVertices, ModelWithCorners.Boundaryless.boundary_eq_empty]

/-- The graph in the line that is the single isolated vertex `a`. -/
def pointGraph (a : ℝ) : ManifoldGraph 𝓘(ℝ, ℝ) ℝ where
  V := {a}
  finite_V := finite_singleton a
  nE := 0
  nC := 0
  edge i := i.elim0
  loop j := j.elim0
  contMDiffOn_edge i := i.elim0
  mfderivWithin_edge_ne_zero i := i.elim0
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem i := i.elim0
  cell_notMem c := c.elim (fun i => i.elim0) fun j => j.elim0
  cell_inj c := c.elim (fun i => i.elim0) fun j => j.elim0
  valence_ne_two _ _ := by simp
  valence_ext v _ hb := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
    exact hb.elim

/-- An isolated vertex can be moved along the line to any other point. -/
theorem isotopic_pointGraph (a b : ℝ) : (pointGraph a).Isotopic (pointGraph b) := by
  refine ⟨{ toFun := fun t => Homeomorph.addRight ((t : ℝ) * (b - a))
            continuous_uncurry := ?_
            toFun_zero := ?_
            fix_boundary := ?_
            image_V := ?_
            σ := Equiv.refl _
            rev := fun _ => false
            reparam := fun c => c.elim (fun i => i.elim0) fun j => j.elim0 }⟩
  · simp only [Homeomorph.coe_addRight]
    fun_prop
  · ext x
    simp
  · intro t x hx
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  · simp [pointGraph]

/-- In the line an isotopy ends in an increasing map, as it starts at the identity: no isotopy
turns the line round. -/
theorem strictMono_toFun_one {Γ Γ' : ManifoldGraph 𝓘(ℝ, ℝ) ℝ} (h : Γ.Isotopy Γ') :
    StrictMono (h.toFun 1) := by
  rcases (h.toFun 1).continuous.strictMono_of_inj (h.toFun 1).injective with h1 | h1
  · exact h1
  exfalso
  let g : unitInterval → ℝ := fun t => h.toFun t 1 - h.toFun t 0
  have hg : Continuous g :=
    (h.continuous_uncurry.comp (continuous_id.prodMk continuous_const)).sub
      (h.continuous_uncurry.comp (continuous_id.prodMk continuous_const))
  have h0 : 0 < g 0 := by simp [g, h.toFun_zero]
  have hneg : g 1 < 0 := sub_neg.2 (h1 zero_lt_one)
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hg ⟨1, hneg.le⟩ ⟨0, h0.le⟩
  exact one_ne_zero ((h.toFun t).injective (sub_eq_zero.1 ht))

open OrientationFlavorSanity in
/-- The identity of the unit segment and its reflection are embeddings that are not isotopic: a
smooth family of embeddings of the line cannot exchange `0` and `1`. -/
theorem exists_embedding_not_isotopic :
    ∃ e e' : segmentGraph.Embedding segmentGraph, ¬ e.Isotopic e' := by
  obtain ⟨e, he⟩ := exists_embedding_toFun_eq_id segmentGraph
  obtain ⟨e', he'⟩ := exists_embedding_segmentGraph_toFun_eq_reflection
  refine ⟨e, e', fun ⟨F, _, hF, h0, h1, _, _, _, ht⟩ => ?_⟩
  have hc : ∀ a : ℝ, ContinuousOn (fun t => F (t, a)) (Icc 0 1) := fun a =>
    hF.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun t ht => ⟨ht, mem_univ a⟩
  have hmem : (0 : ℝ) ∈ Icc (F (1, 1) - F (1, 0)) (F (0, 1) - F (0, 0)) := by
    simp [h0, h1, he, he']
  obtain ⟨t, htI, hzero⟩ :=
    intermediate_value_Icc' zero_le_one ((hc 1).sub (hc 0)) hmem
  obtain ⟨Γ, -, -, eₜ, hfun⟩ := ht ⟨t, htI⟩
  refine one_ne_zero (eₜ.isSmoothEmbedding.isEmbedding.injective ?_)
  rw [hfun]
  exact sub_eq_zero.1 hzero

/-- In the classes up to isotopy two single vertices are one graph, and a single vertex differs
from the unit segment. -/
theorem isotopyClass_pointGraph :
    (Quot.mk _ (pointGraph 0) : IsotopyClass 𝓘(ℝ, ℝ) ℝ) = Quot.mk _ (pointGraph 1) ∧
      (Quot.mk _ (pointGraph 0) : IsotopyClass 𝓘(ℝ, ℝ) ℝ) ≠ Quot.mk _ segmentGraph := by
  refine ⟨Quot.sound (isotopic_pointGraph 0 1), fun he => ?_⟩
  have hresp : ∀ Γ Γ' : ManifoldGraph 𝓘(ℝ, ℝ) ℝ, Γ.Isotopic Γ' → Γ.V.ncard = Γ'.V.ncard :=
    fun Γ Γ' ⟨h⟩ => by
      rw [← h.image_V, ncard_image_of_injective _ (h.toFun 1).injective]
  have h2 : ((pointGraph 0).V).ncard = segmentGraph.V.ncard :=
    congrArg (Quot.lift (fun Γ : ManifoldGraph 𝓘(ℝ, ℝ) ℝ => Γ.V.ncard) hresp) he
  simp [pointGraph, segmentGraph] at h2

/-- An isolated vertex and a segment: the segment does not embed in the vertex. -/
theorem isEmpty_embedding_segmentGraph_pointGraph (a : ℝ) :
    IsEmpty (segmentGraph.Embedding (pointGraph a)) := by
  refine ⟨fun e => ?_⟩
  have hsupp : ∀ x ∈ (pointGraph a).support, x = a := by
    rintro x (hx | hx)
    · exact hx
    · obtain ⟨c, -⟩ := mem_iUnion.1 hx
      exact c.elim (fun i => i.elim0) fun j => j.elim0
  have h : ∀ x : ℝ, x ∈ ({0, 1} : Set ℝ) → e.toFun x = a := fun x hx =>
    hsupp _ (e.mapsTo (Or.inl hx))
  exact zero_ne_one (e.isSmoothEmbedding.isEmbedding.injective
    ((h 0 (Or.inl rfl)).trans (h 1 (Or.inr rfl)).symm))

/-- The unit segment labelled `s` in the direction of increasing parameter. -/
def signedSegment (s : SignType) : PartiallyOrientedManifoldGraph 𝓘(ℝ, ℝ) ℝ where
  toManifoldGraph := segmentGraph
  label _ b := if b then s else -s
  involutive := neg_neg
  label_not _ b := by cases b <;> simp

/-- The segment labelled `1` is oriented from `0` to `1`, the one labelled `-1` from `1` to `0`,
and the one labelled `0` is unoriented. -/
theorem orientation_signedSegment :
    (signedSegment 1).orientation (.inl (0 : Fin 1)) = some (fun t => t) ∧
      (signedSegment (-1)).orientation (.inl (0 : Fin 1)) = some (fun t => 1 - t) ∧
      (signedSegment 0).orientation (.inl (0 : Fin 1)) = none :=
  ⟨rfl, rfl, rfl⟩

/-- Signed segments in the line are isotopic only when their signs agree: an isotopy of the line
carries the direction of increasing parameter to itself. -/
theorem isotopic_signedSegment_iff (s s' : SignType) :
    LabeledManifoldGraph.Isotopic (signedSegment s) (signedSegment s') ↔ s = s' := by
  constructor
  · rintro ⟨h, hl⟩
    obtain ⟨φ, hφ, -, hφe⟩ := h.reparam (.inl (0 : Fin 1))
    have hsame : ∀ c : Fin 1 ⊕ Fin 0, c = .inl 0 := by
      rintro (i | j)
      · exact congrArg Sum.inl (Subsingleton.elim i 0)
      · exact j.elim0
    have hrev : h.rev (.inl (0 : Fin 1)) = false := by
      by_contra hr
      rw [Bool.not_eq_false] at hr
      rw [hr] at hφ
      have h01 : φ 1 < φ 0 :=
        hφ (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
      have he : ∀ t ∈ Icc (0 : ℝ) 1, h.toFun 1 t = φ t := fun t ht => by
        have := hφe t ht
        rw [hsame (h.σ (.inl (0 : Fin 1)))] at this
        exact this
      rw [← he 0 (left_mem_Icc.2 zero_le_one), ← he 1 (right_mem_Icc.2 zero_le_one)] at h01
      exact lt_asymm h01 (strictMono_toFun_one h zero_lt_one)
    have := hl (.inl (0 : Fin 1)) true
    rw [hrev] at this
    exact this.symm
  · rintro rfl
    obtain ⟨h⟩ := isotopic_refl (signedSegment s).toManifoldGraph
    exact ⟨{ toFun := fun _ => Homeomorph.refl ℝ
             continuous_uncurry := continuous_snd
             toFun_zero := rfl
             fix_boundary := fun _ _ _ => rfl
             image_V := image_id _
             σ := Equiv.refl _
             rev := fun _ => false
             reparam := fun _ => ⟨id, fun _ _ _ _ h => h, image_id _, fun _ _ => rfl⟩ },
      fun c b => by simp⟩

/-- In the line the label of an edge run from left to right is unchanged by isotopy. -/
theorem label_eq_of_isotopic_line (Γ Γ' : PartiallyOrientedManifoldGraph 𝓘(ℝ, ℝ) ℝ)
    (h : LabeledManifoldGraph.Isotopic Γ Γ') (hE : ∀ i, Γ.edge i = fun t => t)
    (hE' : ∀ i, Γ'.edge i = fun t => t) (i : Fin Γ.nE) :
    ∃ c', Γ'.label c' true = Γ.label (.inl i) true := by
  obtain ⟨g, hl⟩ := h
  obtain ⟨φ, hφ, himg, hφe⟩ := g.reparam (.inl i)
  obtain ⟨i', hi'⟩ : ∃ i', g.σ (.inl i) = .inl i' := by
    rcases hc : g.σ (.inl i) with i' | j'
    · exact ⟨i', rfl⟩
    · exact absurd j'.isLt (by have := nC_eq_zero_of_real Γ'.toManifoldGraph; omega)
  rw [hi'] at hφe
  have he : ∀ t ∈ Icc (0 : ℝ) 1, g.toFun 1 t = φ t := fun t ht => by
    have e := hφe t ht
    simp only [ManifoldGraph.path, Sum.elim_inl, hE, hE'] at e
    exact e
  refine ⟨g.σ (.inl i), ?_⟩
  have hrev : g.rev (.inl i) = false := by
    by_contra hr
    rw [Bool.not_eq_false] at hr
    rw [hr] at hφ
    have h01 : φ 1 < φ 0 :=
      hφ (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
    rw [← he 0 (left_mem_Icc.2 zero_le_one), ← he 1 (right_mem_Icc.2 zero_le_one)] at h01
    exact lt_asymm h01 (strictMono_toFun_one g zero_lt_one)
  have := hl (.inl i) true
  rw [hrev] at this
  exact this

/-- An oriented segment does not embed in an unoriented one, whatever the map of labels: the two
directions would need one label. -/
theorem isEmpty_embedding_signedSegment :
    IsEmpty (LabeledManifoldGraph.Embedding (signedSegment 1) (signedSegment 0)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨c', r, φ, -, -, -, hl⟩ := e.map_cell (.inl (0 : Fin 1))
  have key : ∀ b : Bool, (signedSegment 0).label c' b = 0 := fun b => by cases b <;> rfl
  exact absurd (e.labelMap.injective (((hl true).symm.trans (key _)).trans
    ((key _).symm.trans (hl false)))) (by decide)

/-- Isotopic graphs are one element of the classes up to isotopy. -/
theorem mk_eq_mk_of_isotopic (Γ Γ' : ManifoldGraph 𝓘(ℝ, ℝ) ℝ) (h : Γ.Isotopic Γ') :
    (Quot.mk _ Γ : IsotopyClass 𝓘(ℝ, ℝ) ℝ) = Quot.mk _ Γ' :=
  Quot.sound h

/-- Any two graphs in the line that consist of one vertex are isotopic. -/
theorem isotopic_of_single_vertex (Γ Γ' : ManifoldGraph 𝓘(ℝ, ℝ) ℝ) (hE : Γ.nE = 0)
    (hE' : Γ'.nE = 0) (h : Γ.V.ncard = 1) (h' : Γ'.V.ncard = 1) : Γ.Isotopic Γ' := by
  obtain ⟨a, ha⟩ := ncard_eq_one.1 h
  obtain ⟨b, hb⟩ := ncard_eq_one.1 h'
  obtain ⟨g⟩ := isotopic_pointGraph a b
  have : IsEmpty (Fin Γ.nE ⊕ Fin Γ.nC) := by
    rw [hE, nC_eq_zero_of_real Γ]; infer_instance
  have : IsEmpty (Fin Γ'.nE ⊕ Fin Γ'.nC) := by
    rw [hE', nC_eq_zero_of_real Γ']; infer_instance
  exact ⟨{ toFun := g.toFun
           continuous_uncurry := g.continuous_uncurry
           toFun_zero := g.toFun_zero
           fix_boundary := g.fix_boundary
           image_V := by rw [ha, hb]; exact g.image_V
           σ := Equiv.equivOfIsEmpty _ _
           rev := fun _ => false
           reparam := fun c => isEmptyElim c }⟩

/-- In the line no graph has a prescribed boundary vertex. -/
theorem isEmpty_withBoundary_real :
    IsEmpty (LabeledManifoldGraph.WithBoundary 𝓘(ℝ, ℝ) ℝ (id : Bool → Bool) {0} fun _ => true) := by
  refine ⟨fun Γ => ?_⟩
  have h := Γ.ext_eq
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty, inter_empty] at h
  exact (singleton_ne_empty (0 : ℝ)) h.symm

/-- The classes of graphs that span the linear graphs are more than one: the empty graph and a
single vertex give a combination of two terms. -/
theorem exists_linearManifoldGraph_two_terms (β : ℝ → Bool) :
    ∃ x : LabeledManifoldGraph.LinearManifoldGraph 𝓘(ℝ, ℝ) ℝ (id : Bool → Bool) ℤ ∅ β,
      x.support.card = 2 := by
  classical
  let Γ₀ := LabeledManifoldGraph.WithBoundary.empty 𝓘(ℝ, ℝ) ℝ
    (show Function.Involutive (id : Bool → Bool) from fun _ => rfl) β
  let Γ₁ : LabeledManifoldGraph.WithBoundary 𝓘(ℝ, ℝ) ℝ (id : Bool → Bool) ∅ β :=
    { toManifoldGraph := pointGraph 0
      label := fun _ _ => true
      involutive := fun _ => rfl
      label_not := fun _ _ => rfl
      ext_eq := by rw [ModelWithCorners.Boundaryless.boundary_eq_empty, inter_empty]
      label_outward := fun i => i.elim0 }
  refine ⟨Finsupp.single (Quot.mk _ Γ₀) 1 + Finsupp.single (Quot.mk _ Γ₁) 1, ?_⟩
  have hne : Quot.mk (fun Γ Γ' : LabeledManifoldGraph.WithBoundary 𝓘(ℝ, ℝ) ℝ (id : Bool → Bool)
      ∅ β ↦ Γ.Isotopic Γ'.toLabeledManifoldGraph) Γ₀ ≠ Quot.mk _ Γ₁ := fun h => by
    have := LabeledManifoldGraph.WithBoundary.support_eq_empty_of_quot_eq h.symm rfl rfl rfl
    exact notMem_empty (0 : ℝ) (this ▸ Or.inl (show (0 : ℝ) ∈ ({0} : Set ℝ) from rfl))
  rw [Finsupp.support_add_eq (by
    rw [Finsupp.support_single _ one_ne_zero, Finsupp.support_single _ one_ne_zero]
    simpa using hne), Finset.card_union_of_disjoint (by
    rw [Finsupp.support_single _ one_ne_zero, Finsupp.support_single _ one_ne_zero]
    simpa using hne)]
  rw [Finsupp.support_single _ one_ne_zero, Finsupp.support_single _ one_ne_zero]
  rfl

end Line

section Examples

/-- The tee in the strip: the middle vertex is trivalent, the three others are univalent, and
the two of them on the boundary of the strip are its external vertices. -/
theorem valence_and_extVertices_teeGraph :
    (∀ k, teeGraph.valence (teeVtx k) = ![3, 1, 1, 1] k) ∧
      teeGraph.extVertices = {teeVtx 1, teeVtx 2} :=
  ⟨valence_teeGraph, extVertices_teeGraph⟩

/-- A circle in the plane is a graph with one loop, read on the whole line, and no vertex: its
support is the circle. -/
theorem dom_and_support_circleGraph (r : ℝ) (hr : r ≠ 0) :
    (circleGraph r hr).dom (.inr (0 : Fin 1)) = univ ∧
      (circleGraph r hr).support = Metric.sphere 0 |r| ∧ (circleGraph r hr).V = ∅ :=
  ⟨rfl, support_circleGraph r hr, rfl⟩

variable {Λ : Type*} {τ : Λ → Λ}

/-- A circle run backwards with the opposite label is the same labelled graph: parametrisations
count only up to reversal, which applies the involution to the label. -/
theorem isotopic_oneCircle_reverse (hτ : Function.Involutive τ) (ρ : ℝ) (hρ : 0 < ρ) (ℓ : Λ)
    (β : ℂ → Λ) :
    LabeledManifoldGraph.Isotopic (Circles.oneCircle hτ ρ hρ 1 (Or.inl rfl) ℓ β).toLabeledManifoldGraph
      (Circles.oneCircle hτ ρ hρ (-1) (Or.inr rfl) (τ ℓ) β).toLabeledManifoldGraph := by
  refine ⟨{ toFun := fun _ => Homeomorph.refl ℂ
            continuous_uncurry := continuous_snd
            toFun_zero := rfl
            fix_boundary := fun _ _ _ => rfl
            image_V := image_id _
            σ := Equiv.refl _
            rev := fun _ => true
            reparam := ?_ }, ?_⟩
  · rintro (i | j)
    · exact i.elim0
    · refine ⟨fun t => -t, fun a _ b _ h => neg_lt_neg h, ?_, fun t _ => ?_⟩
      · exact Set.eq_univ_of_forall fun t => ⟨-t, trivial, neg_neg t⟩
      · change Circles.circ ρ 1 t = Circles.circ ρ (-1) (-t)
        rw [Circles.circ_neg, neg_neg]
  · rintro (i | j) b
    · exact i.elim0
    · cases b
      · rfl
      · exact hτ ℓ

/-- The arc that runs to the boundary point of the half-line is a graph with that boundary; the
label out of the graph is the prescribed one and the opposite direction has the image under the
involution. -/
theorem label_halfArc (hτ : Function.Involutive τ) (ℓ : Λ) :
    (HalfLine.halfArc hτ ℓ).label (.inl (0 : Fin 1)) true = ℓ ∧
      (HalfLine.halfArc hτ ℓ).label (.inl (0 : Fin 1)) false = τ ℓ ∧
      (HalfLine.halfArc hτ ℓ).edge (0 : Fin 1) 1 = HalfLine.hpt 0 :=
  ⟨rfl, rfl, HalfLine.halfArc_edge_one hτ ℓ _⟩

/-- Where the outward label is prescribed to be `1`, the orientation of an edge that ends at the
boundary runs towards the boundary. -/
theorem orientation_of_withBoundary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {B : Set M}
    (Γ : LabeledManifoldGraph.WithBoundary I M (Neg.neg : SignType → SignType) B fun _ => 1)
    (i : Fin Γ.nE) (hi : Γ.edge i 1 ∈ B) :
    PartiallyOrientedManifoldGraph.orientation Γ.toLabeledManifoldGraph (.inl i) =
      some (Γ.traversal (.inl i) true) := by
  have h : Γ.label (.inl i) true = 1 := Γ.label_outward i true hi
  unfold PartiallyOrientedManifoldGraph.orientation
  rw [h]

/-- Linear combinations of circles: isotopic terms give the same basis element, a single graph is
not zero, and the coefficients of one term add. -/
theorem linearManifoldGraph_oneCircle (hτ : Function.Involutive τ) (ρ : ℝ) (hρ : 0 < ρ) (ℓ : Λ)
    (β : ℂ → Λ) :
    let mk : LabeledManifoldGraph.WithBoundary 𝓘(ℝ, ℂ) ℂ τ ∅ β → ℤ →
        LabeledManifoldGraph.LinearManifoldGraph 𝓘(ℝ, ℂ) ℂ τ ℤ ∅ β :=
      fun Γ r => Finsupp.single (Quot.mk _ Γ) r
    mk (Circles.oneCircle hτ ρ hρ 1 (Or.inl rfl) ℓ β) 1 =
        mk (Circles.oneCircle hτ ρ hρ (-1) (Or.inr rfl) (τ ℓ) β) 1 ∧
      mk (Circles.oneCircle hτ ρ hρ 1 (Or.inl rfl) ℓ β) 1 ≠ 0 ∧
      mk (Circles.oneCircle hτ ρ hρ 1 (Or.inl rfl) ℓ β) 2 +
          mk (Circles.oneCircle hτ ρ hρ 1 (Or.inl rfl) ℓ β) 3 =
        mk (Circles.oneCircle hτ ρ hρ 1 (Or.inl rfl) ℓ β) 5 := by
  intro mk
  refine ⟨?_, Finsupp.single_ne_zero.2 one_ne_zero, (Finsupp.single_add _ _ _).symm⟩
  change Finsupp.single _ _ = Finsupp.single _ _
  rw [Quot.sound (r := fun Γ Γ' : LabeledManifoldGraph.WithBoundary 𝓘(ℝ, ℂ) ℂ τ ∅ β ↦
    Γ.Isotopic Γ'.toLabeledManifoldGraph) (isotopic_oneCircle_reverse hτ ρ hρ ℓ β)]

end Examples

section Orientations

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a `C¹` manifold these are the orientations in the sense of tangent bundle coordinate
changes. -/
theorem exists_manifoldOrientation_iff {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (r : M → Orientation ℝ E (Fin (finrank ℝ E))) :
    (∃ o : ManifoldOrientation I M, o.toFun = r) ↔
      ∃ o : Manifold.Orientation I M, o.toFun = r :=
  ManifoldOrientation.exists_toFun_eq_iff r

/-- They are the orientations by signs relative to the preferred charts, too: given a sign at every
point, the orientations that are `e` in the model space where the sign is `1` and `-e` elsewhere
make up an orientation of the manifold exactly when the signs do in that sense. -/
theorem exists_manifoldOrientation_iff_exists_sign {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (e : Orientation ℝ E (Fin (finrank ℝ E))) (s : M → ℤˣ) :
    (∃ o : ManifoldOrientation I M, o.toFun = fun x => if s x = 1 then e else -e) ↔
      ∃ o : HQFT.ManifoldOrientation I M, o.sign = s := by
  have hc : Fintype.card (Fin (finrank ℝ E)) = finrank ℝ E := Fintype.card_fin _
  have key (A : E ≃ₗ[ℝ] E) (a b : ℤˣ) :
      Orientation.map _ A (if a = 1 then e else -e) = (if b = 1 then e else -e) ↔
        0 < (((b * a : ℤˣ) : ℤ) : ℝ) * LinearMap.det (A.symm : E →ₗ[ℝ] E) := by
    have h : (-1 : ℤˣ) ≠ 1 := by decide
    have hn (x y : Orientation ℝ E (Fin (finrank ℝ E))) : -x = y ↔ x = -y :=
      ⟨fun h => h ▸ (neg_neg x).symm, fun h => h ▸ neg_neg y⟩
    have hnn : - -e = e := neg_neg e
    rw [LinearEquiv.det_coe_symm]
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      simp [h, Orientation.map_neg, hn, hnn, e.map_eq_iff_det_pos A hc,
        e.map_eq_neg_iff_det_neg A hc]
  rw [ManifoldOrientation.exists_toFun_eq_iff]
  constructor
  · rintro ⟨o, ho⟩
    refine ⟨⟨s, fun x => ?_⟩, rfl⟩
    filter_upwards [o.locally_const x, (chartAt H x).open_source.mem_nhds (mem_chart_source H x)]
      with y ⟨A, hA, hAo⟩ hy
    have hA' : A = Manifold.coordChangeEquiv (E := E) (I := I) (mem_chart_source H y) hy :=
      LinearEquiv.ext hA
    rw [ho, hA'] at hAo
    exact (key _ _ _).1 hAo
  · rintro ⟨o, rfl⟩
    refine ⟨⟨_, fun x => ?_⟩, rfl⟩
    filter_upwards [o.eventually_coherent x,
      (chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy hys
    exact ⟨Manifold.coordChangeEquiv (E := E) (I := I) (mem_chart_source H y) hys, fun _ => rfl,
      (key _ _ _).2 hy⟩

/-- A vector space of positive dimension, as a manifold modelled on itself, has only constant
orientations. -/
theorem manifoldOrientation_const [Nontrivial E] (o : ManifoldOrientation 𝓘(ℝ, E) E) (x y : E) :
    o.toFun x = o.toFun y := by
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace ((IsLocallyConstant.iff_eventually_eq _).2
    fun z => (o.eventually_det_pos z).mono fun w hw => ?_) x y
  have : Nonempty (Fin (finrank ℝ E)) := Fin.pos_iff_nonempty.1 finrank_pos
  have hc : Fintype.card (Fin (finrank ℝ E)) = finrank ℝ E := Fintype.card_fin _
  have h := hw ((o.toFun z).someBasis hc) ((o.toFun w).someBasis hc)
    ((o.toFun z).someBasis_orientation hc) ((o.toFun w).someBasis_orientation hc)
  rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, mfderiv_id] at h
  have h' := (((o.toFun z).someBasis hc).orientation_eq_iff_det_pos
    ((o.toFun w).someBasis hc)).2 h
  rw [(o.toFun z).someBasis_orientation hc, (o.toFun w).someBasis_orientation hc] at h'
  exact h'.symm

/-- A choice of signs that changes at the origin is no orientation of the line. -/
theorem not_exists_manifoldOrientation_jump (s : Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    ¬ ∃ o : ManifoldOrientation 𝓘(ℝ, ℝ) ℝ,
      ∀ x, o.toFun x = if x < 0 then -s else s := by
  rintro ⟨o, ho⟩
  have h := manifoldOrientation_const o (-1) 1
  rw [ho, ho, if_pos (by norm_num), if_neg (by norm_num)] at h
  exact Module.Ray.ne_neg_self s h.symm

end Orientations

section Separations

open ManifoldGraph.OrientationFlavorSanity

/-- A loop at the vertex `1` of the plane, drawn as an edge, with a straight stick to `2`. -/
def lollipop : ManifoldGraph 𝓘(ℝ, ℂ) ℂ where
  V := {1, 2}
  finite_V := toFinite _
  nE := 2
  nC := 0
  edge i t := if i = 0 then Skein.PlaneMarkedCurve.circlePath 0 1 t else ((1 + t : ℝ) : ℂ)
  loop j := j.elim0
  contMDiffOn_edge i := by
    refine contMDiffOn_iff_contDiffOn.2 ?_
    fin_cases i
    · simpa using (Skein.PlaneMarkedCurve.contDiff_circlePath 0 1).contDiffOn
    · simpa [Function.comp_def] using (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.add contDiff_id : ContDiff ℝ ∞ fun t : ℝ => 1 + t)).contDiffOn (s := Icc 0 1)
  mfderivWithin_edge_ne_zero i t ht h := by
    rw [mfderivWithin_eq_fderivWithin] at h
    have hu := uniqueDiffOn_Icc (zero_lt_one' ℝ) t ht
    have h1 : derivWithin (fun t : ℝ => if i = 0 then Skein.PlaneMarkedCurve.circlePath 0 1 t
        else ((1 + t : ℝ) : ℂ)) (Icc 0 1) t = 0 := by
      change (fderivWithin ℝ _ _ t) 1 = 0
      rw [h]; rfl
    fin_cases i
    · simp only [Fin.zero_eta, if_true] at h1
      refine Skein.PlaneMarkedCurve.deriv_circlePath_ne_zero 0 one_ne_zero t ?_
      rwa [← ((Skein.PlaneMarkedCurve.contDiff_circlePath 0 1).differentiable (by simp) t).derivWithin
        hu]
    · simp only [Fin.mk_one, if_neg one_ne_zero] at h1
      have hd : HasDerivAt (fun t : ℝ => ((1 + t : ℝ) : ℂ)) 1 t := by
        simpa using ((hasDerivAt_id t).const_add 1).ofReal_comp
      rw [hd.hasDerivWithinAt.derivWithin hu] at h1
      exact one_ne_zero h1
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem i b := by
    fin_cases i <;> cases b <;> norm_num [Skein.PlaneMarkedCurve.circlePath]
  cell_notMem := by
    rintro (i | j) s hs
    · have hs' : s ∈ Ioo (0 : ℝ) 1 := hs
      simp only [Sum.elim_inl, ModelWithCorners.Boundaryless.boundary_eq_empty, union_empty,
        mem_insert_iff, mem_singleton_iff, not_or]
      fin_cases i
      · simp only [Fin.zero_eta, if_true]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · exact hs'.1.ne' (Skein.PlaneMarkedCurve.injOn_circlePath 0 one_ne_zero
            ⟨hs'.1.le, hs'.2⟩ ⟨le_rfl, zero_lt_one⟩ (by simpa [Skein.PlaneMarkedCurve.circlePath] using h))
        · have hm : Skein.PlaneMarkedCurve.circlePath 0 1 s ∈ Metric.sphere (0 : ℂ) |(1 : ℝ)| := by
            rw [← Skein.PlaneMarkedCurve.range_circlePath 0 one_ne_zero]; exact ⟨s, rfl⟩
          rw [h] at hm; norm_num at hm
      · simp only [Fin.mk_one, if_neg one_ne_zero]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have := congrArg Complex.re h; simp at this; linarith [hs'.1]
        · have := congrArg Complex.re h; simp at this; linarith [hs'.2]
    · exact j.elim0
  cell_inj := by
    rintro (i | j) (i' | j') s s' hs hs' h
    · have hs1 : s ∈ Ioo (0 : ℝ) 1 := hs
      have hs2 : s' ∈ Ioo (0 : ℝ) 1 := hs'
      have hn : ∀ x : ℝ, ‖Skein.PlaneMarkedCurve.circlePath 0 1 x‖ = 1 := fun x => by
        have hm : Skein.PlaneMarkedCurve.circlePath 0 1 x ∈ Metric.sphere (0 : ℂ) |(1 : ℝ)| := by
          rw [← Skein.PlaneMarkedCurve.range_circlePath 0 one_ne_zero]; exact ⟨x, rfl⟩
        simpa using hm
      fin_cases i <;> fin_cases i' <;> simp only [Sum.elim_inl, Fin.zero_eta, Fin.mk_one, if_true,
        if_neg one_ne_zero] at h
      · exact ⟨rfl, Skein.PlaneMarkedCurve.injOn_circlePath 0 one_ne_zero ⟨hs1.1.le, hs1.2⟩
          ⟨hs2.1.le, hs2.2⟩ h⟩
      · have := congrArg norm h
        rw [hn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hs2.1])] at this
        linarith [hs2.1]
      · have := congrArg norm h
        rw [hn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hs1.1])] at this
        linarith [hs1.1]
      · exact ⟨rfl, by have := congrArg Complex.re h; simpa using this⟩
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
  valence_ne_two v hv := by
    rcases hv with rfl | rfl
    · rw [show Nat.card _ = 3 from ?_]; · norm_num
      rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun p : Fin 2 × Bool => p ≠ (1, true)) fun p => by
        rcases p with ⟨i, b⟩
        fin_cases i <;> cases b <;> norm_num [Skein.PlaneMarkedCurve.circlePath]),
        Nat.card_eq_fintype_card]
      rfl
    · rw [show Nat.card _ = 1 from ?_]; · norm_num
      rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun p : Fin 2 × Bool => p = (1, true)) fun p => by
        rcases p with ⟨i, b⟩
        fin_cases i <;> cases b <;> norm_num [Skein.PlaneMarkedCurve.circlePath]),
        Nat.card_eq_fintype_card]
      rfl
  valence_ext v _ hb := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
    exact hb.elim

/-- An edge with both ends at one vertex counts twice there: the vertex of the lollipop has
valency three. -/
theorem valence_lollipop : lollipop.valence 1 = 3 ∧ lollipop.valence 2 = 1 := by
  constructor
  · show Nat.card {p : Fin 2 × Bool // lollipop.edge p.1 (if p.2 then 1 else 0) = 1} = 3
    rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun p : Fin 2 × Bool => p ≠ (1, true)) fun p => by
      rcases p with ⟨i, b⟩
      change (if i = 0 then Skein.PlaneMarkedCurve.circlePath 0 1 (if b then 1 else 0)
        else ((1 + (if b then 1 else 0) : ℝ) : ℂ)) = 1 ↔ _
      fin_cases i <;> cases b <;> norm_num [Skein.PlaneMarkedCurve.circlePath]),
      Nat.card_eq_fintype_card]
    rfl
  · show Nat.card {p : Fin 2 × Bool // lollipop.edge p.1 (if p.2 then 1 else 0) = 2} = 1
    rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun p : Fin 2 × Bool => p = (1, true)) fun p => by
      rcases p with ⟨i, b⟩
      change (if i = 0 then Skein.PlaneMarkedCurve.circlePath 0 1 (if b then 1 else 0)
        else ((1 + (if b then 1 else 0) : ℝ) : ℂ)) = 2 ↔ _
      fin_cases i <;> cases b <;> norm_num [Skein.PlaneMarkedCurve.circlePath]),
      Nat.card_eq_fintype_card]
    rfl

/-- Valencies count ends, not edges: a point may have more of them than the graph has edges. -/
theorem exists_nE_lt_valence :
    ∃ (Γ : ManifoldGraph 𝓘(ℝ, ℂ) ℂ) (v : ℂ), Γ.nE < Γ.valence v :=
  ⟨lollipop, 1, by rw [valence_lollipop.1]; exact Nat.lt_succ_self 2⟩

/-- An inner point of an edge is no vertex. -/
theorem isEmpty_vertex_on_edge :
    IsEmpty {Γ : ManifoldGraph 𝓘(ℝ, ℝ) ℝ // (1 / 2 : ℝ) ∈ Γ.V ∧ ∃ i, Γ.edge i = fun t => t} :=
  ⟨fun ⟨Γ, hV, i, hi⟩ => Γ.cell_notMem (.inl i) (1 / 2) ⟨by norm_num, by norm_num⟩
    (Or.inl (by simpa [hi] using hV))⟩

/-- A vertex laid on an inner point of an edge gives no embedding: the map of graphs is not open
there. -/
theorem isEmpty_embedding_of_isolated (Γ₁ Γ₂ : ManifoldGraph 𝓘(ℝ, ℝ) ℝ) (h₁ : Γ₁.V = {1 / 2})
    (h₀ : Γ₁.nE = 0) (h₂ : Γ₂.support = Icc 0 1) :
    IsEmpty {e : Γ₁.Embedding Γ₂ // e.toFun = id} := by
  refine ⟨fun ⟨e, he⟩ => ?_⟩
  have hx : (1 / 2 : ℝ) ∈ Γ₁.support \ Γ₁.extVertices :=
    ⟨Or.inl (by rw [h₁]; rfl),
      by simp [extVertices, ModelWithCorners.Boundaryless.boundary_eq_empty]⟩
  have ho := e.isOpenMap univ isOpen_univ
  have hsub : ∀ x ∈ Γ₁.support, x = 1 / 2 := by
    rintro x (h | h)
    · rwa [h₁] at h
    · obtain ⟨c, -⟩ := mem_iUnion.1 h
      exact c.elim (fun i => absurd i.isLt (by omega))
        fun j => absurd j.isLt (by have := nC_eq_zero_of_real Γ₁; omega)
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.1 ho
  have hh : (1 / 2 : ℝ) ∈ Γ₂.support := by
    rw [h₂]; constructor <;> norm_num
  have hmem : (1 / 2 : ℝ) ∈ U := by
    have : (⟨1 / 2, hh⟩ : Γ₂.support) ∈ Subtype.val ⁻¹' U := by
      rw [hUeq]
      exact ⟨⟨1 / 2, hx⟩, trivial, Subtype.ext (by simp [MapsTo.restrict, he])⟩
    exact this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU _ hmem
  let y : ℝ := 1 / 2 + min (ε / 2) (1 / 4)
  have hy0 : 0 < min (ε / 2) (1 / 4 : ℝ) := lt_min (half_pos hε) (by norm_num)
  have hys : y ∈ Γ₂.support := by
    rw [h₂]
    constructor <;> simp only [y] <;> linarith [min_le_right (ε / 2) (1 / 4 : ℝ)]
  have hyU : y ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, show y - 1 / 2 = min (ε / 2) (1 / 4) by simp [y],
      abs_of_pos hy0]
    linarith [min_le_left (ε / 2) (1 / 4 : ℝ)])
  have : (⟨y, hys⟩ : Γ₂.support) ∈ Subtype.val ⁻¹' U := hyU
  rw [hUeq] at this
  obtain ⟨⟨x, hx'⟩, -, hxy⟩ := this
  have := congrArg Subtype.val hxy
  simp [MapsTo.restrict, he, hsub x hx'.1, y] at this
  linarith

/-- The reflection carries the segment labelled `1` onto the segment labelled `-1`: the label
follows the direction. -/
theorem exists_embedding_signedSegment_reflection :
    ∃ e : LabeledManifoldGraph.Embedding (signedSegment 1) (signedSegment (-1)),
      (e.toFun = fun x => 1 - x) ∧ e.labelMap = Function.Embedding.refl SignType := by
  obtain ⟨e, he⟩ := exists_embedding_segmentGraph_toFun_eq_reflection
  refine ⟨{ toEmbedding := e, labelMap := Function.Embedding.refl SignType, map_cell := ?_ },
    he, rfl⟩
  rintro (i | j)
  · refine ⟨.inl (0 : Fin 1), true, fun t => 1 - t, fun a _ b _ h => by dsimp; linarith,
      fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩, fun t _ => ?_, ?_⟩
    · show e.toFun t = 1 - t
      rw [he]
    · intro b; cases b <;> rfl
  · exact j.elim0

/-- An embedding may turn an edge round, its label going to that of the opposite direction. -/
theorem exists_embedding_reversed :
    ∃ Γ Γ' : PartiallyOrientedManifoldGraph 𝓘(ℝ, ℝ) ℝ, 0 < Γ.nE ∧ (∀ c, Γ.label c true = 1) ∧
      (∀ c, Γ'.label c true = -1) ∧
        ∃ e : LabeledManifoldGraph.Embedding Γ Γ', e.labelMap = Function.Embedding.refl SignType :=
  have ⟨e, _, he⟩ := exists_embedding_signedSegment_reflection
  ⟨signedSegment 1, signedSegment (-1), Nat.one_pos, fun _ => rfl, fun _ => rfl, e, he⟩

/-- Two labellings of one segment are different linear graphs. -/
theorem linearManifoldGraph_labels_ne (β : ℝ → Bool) :
    let S : Bool → LabeledManifoldGraph.WithBoundary 𝓘(ℝ, ℝ) ℝ (id : Bool → Bool) ∅ β := fun a =>
      { toManifoldGraph := segmentGraph
        label := fun _ _ => a
        involutive := fun _ => rfl
        label_not := fun _ _ => rfl
        ext_eq := by rw [ModelWithCorners.Boundaryless.boundary_eq_empty, inter_empty]
        label_outward := fun _ _ h => h.elim }
    (Finsupp.single (Quot.mk _ (S true)) 1 :
        LabeledManifoldGraph.LinearManifoldGraph 𝓘(ℝ, ℝ) ℝ (id : Bool → Bool) ℤ ∅ β) ≠
      Finsupp.single (Quot.mk _ (S false)) 1 := by
  intro S h
  have hr : ∀ Γ Γ' : LabeledManifoldGraph.WithBoundary 𝓘(ℝ, ℝ) ℝ (id : Bool → Bool) ∅ β,
      Γ.Isotopic Γ'.toLabeledManifoldGraph →
        (∃ c b, Γ.label c b = true) = (∃ c b, Γ'.label c b = true) := by
    rintro Γ Γ' ⟨g, hg⟩
    apply propext
    constructor
    · rintro ⟨c, b, hb⟩; exact ⟨g.σ c, b ^^ g.rev c, (hg c b).trans hb⟩
    · rintro ⟨c, b, hb⟩
      obtain ⟨c, rfl⟩ := g.σ.surjective c
      refine ⟨c, b ^^ g.rev c, ?_⟩
      rw [← hg, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]; exact hb
  have := congrArg (Quot.lift _ hr)
    (Finsupp.single_left_injective (one_ne_zero' ℤ) h)
  simp only [eq_iff_iff] at this
  obtain ⟨c, b, hb⟩ := this.1 ⟨.inl (0 : Fin 1), true, rfl⟩
  exact Bool.false_ne_true hb


/-- The interval as an arc with both ends external, labelled `1` towards `1`. -/
def intervalArc : LabeledManifoldGraph.WithBoundary (𝓡∂ 1) (Icc (0 : ℝ) 1)
    (Neg.neg : SignType → SignType) {⊥, ⊤} (fun p => if (p : ℝ) = 1 then 1 else -1) where
  V := {⊥, ⊤}
  finite_V := toFinite _
  nE := 1
  nC := 0
  edge _ := projIcc 0 1 zero_le_one
  loop := Fin.elim0
  contMDiffOn_edge _ := contMDiffOn_projIcc
  mfderivWithin_edge_ne_zero _ t ht h := by
    have h1 := mfderivWithin_projIcc_one (x := (0 : ℝ)) (y := 1) ht
    rw [h] at h1
    have h2 := mfderiv_subtypeVal_Icc_one (x := (0 : ℝ)) (y := 1) (projIcc 0 1 zero_le_one t)
    rw [← h1] at h2
    simp at h2
    exact one_ne_zero (α := ℝ) h2.symm
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem _ b := by
    cases b
    · exact Or.inl (projIcc_left _)
    · exact Or.inr (projIcc_right _)
  cell_notMem := by
    rintro (i | j) s hs
    · have hs' : s ∈ Ioo (0 : ℝ) 1 := hs
      rw [boundary_Icc, union_self]
      rintro (h | h) <;> have := congrArg Subtype.val h
      · change ((projIcc 0 1 zero_le_one s : Icc (0 : ℝ) 1) : ℝ) = 0 at this
        rw [projIcc_of_mem _ (Ioo_subset_Icc_self hs')] at this
        exact hs'.1.ne' this
      · change ((projIcc 0 1 zero_le_one s : Icc (0 : ℝ) 1) : ℝ) = 1 at this
        rw [projIcc_of_mem _ (Ioo_subset_Icc_self hs')] at this
        exact hs'.2.ne this
    · exact j.elim0
  cell_inj := by
    rintro (i | j) (i' | j') s s' hs hs' h
    · have := congrArg Subtype.val h
      simp only [Sum.elim_inl, projIcc_of_mem _ (Ioo_subset_Icc_self (show s ∈ Ioo (0:ℝ) 1 from hs)),
        projIcc_of_mem _ (Ioo_subset_Icc_self (show s' ∈ Ioo (0:ℝ) 1 from hs'))] at this
      exact ⟨congrArg Sum.inl (Subsingleton.elim _ _), this⟩
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
  valence_ne_two v hv := by
    rw [HalfLine.card_ends (projIcc (0 : ℝ) 1 zero_le_one)
      (by rw [projIcc_left, projIcc_right]; exact fun h => zero_ne_one (congrArg Subtype.val h))
      (by rw [projIcc_left, projIcc_right]; exact hv)]
    decide
  valence_ext v hv _ := HalfLine.card_ends (projIcc (0 : ℝ) 1 zero_le_one)
    (by rw [projIcc_left, projIcc_right]; exact fun h => zero_ne_one (congrArg Subtype.val h))
    (by rw [projIcc_left, projIcc_right]; exact hv)
  label _ b := if b then 1 else -1
  involutive := neg_neg
  label_not _ b := by cases b <;> rfl
  ext_eq := by rw [boundary_Icc, inter_self]
  label_outward _ b _ := by
    cases b <;> simp

/-- An arc between two boundary points has the prescribed label out of the graph at both of
them: `-1` at its start and `1` at its end. -/
theorem exists_withBoundary_interval :
    ∃ Γ : LabeledManifoldGraph.WithBoundary (𝓡∂ 1) (Icc (0 : ℝ) 1)
      (Neg.neg : SignType → SignType) {⊥, ⊤} (fun p => if (p : ℝ) = 1 then 1 else -1),
      ∃ i : Fin Γ.nE, Γ.edge i 0 = ⊥ ∧ Γ.edge i 1 = ⊤ :=
  ⟨intervalArc, (0 : Fin 1), projIcc_left zero_le_one, projIcc_right zero_le_one⟩

/-- The classes of graphs are at least three even with coefficients in two elements. -/
theorem exists_three_linearManifoldGraphs (β : ℝ → Bool) :
    ∃ a b c : LabeledManifoldGraph.LinearManifoldGraph 𝓘(ℝ, ℝ) ℝ (id : Bool → Bool) (ZMod 2) ∅ β,
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  obtain ⟨x, hx⟩ := exists_linearManifoldGraph_two_terms β
  obtain ⟨p, q, hpq, -⟩ := Finset.card_eq_two.1 hx
  refine ⟨0, Finsupp.single p 1, Finsupp.single q 1, ?_, ?_, ?_⟩
  · exact (Finsupp.single_ne_zero.2 one_ne_zero).symm
  · exact (Finsupp.single_ne_zero.2 one_ne_zero).symm
  · exact fun h => hpq (Finsupp.single_left_injective one_ne_zero h)

end Separations

section Classes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An isotopy can be run backwards. -/
theorem isotopic_symm {Γ Γ' : ManifoldGraph I M} (h : Γ.Isotopic Γ') : Γ'.Isotopic Γ := by
  obtain ⟨h⟩ := h
  refine ⟨{ toFun := fun t => (h.toFun 1).symm.trans (h.toFun (unitInterval.symm t))
            continuous_uncurry := h.continuous_uncurry.comp
              ((unitInterval.continuous_symm.comp continuous_fst).prodMk
                ((h.toFun 1).symm.continuous.comp continuous_snd))
            toFun_zero := by
              rw [unitInterval.symm_zero]
              exact Homeomorph.ext fun x => (h.toFun 1).apply_symm_apply x
            fix_boundary := fun t x hx => ?_
            image_V := ?_
            σ := h.σ.symm
            rev := fun c => h.rev (h.σ.symm c)
            reparam := fun c => ?_ }⟩
  · show h.toFun _ ((h.toFun 1).symm x) = x
    rw [show (h.toFun 1).symm x = x from (h.toFun 1).injective (by
      rw [(h.toFun 1).apply_symm_apply, h.fix_boundary 1 x hx])]
    exact h.fix_boundary _ x hx
  · rw [unitInterval.symm_one, h.toFun_zero, ← h.image_V, image_image]
    simp
  · obtain ⟨φ, hφ, him, heq⟩ := h.reparam (h.σ.symm c)
    rw [Equiv.apply_symm_apply] at him heq
    have hpre : ∀ t ∈ Γ'.dom c, ∃ s ∈ Γ.dom (h.σ.symm c), φ s = t := fun t ht => him.symm.subset ht
    choose! ψ hψ using hpre
    have hinj : InjOn φ (Γ.dom (h.σ.symm c)) := by
      cases hr : h.rev (h.σ.symm c) <;> simp only [hr] at hφ
      · exact hφ.injOn
      · exact hφ.injOn
    refine ⟨ψ, ?_, ?_, fun t ht => ?_⟩
    · cases hr : h.rev (h.σ.symm c) <;> rw [hr] at hφ <;>
        intro a ha b hb hab <;> by_contra hle <;> rw [not_lt] at hle
      · have := hφ.monotoneOn (hψ b hb).1 (hψ a ha).1 hle
        rw [(hψ a ha).2, (hψ b hb).2] at this
        exact (this.trans_lt hab).false
      · have := hφ.antitoneOn (hψ a ha).1 (hψ b hb).1 hle
        rw [(hψ a ha).2, (hψ b hb).2] at this
        exact (this.trans_lt hab).false
    · refine Subset.antisymm (image_subset_iff.2 fun t ht => (hψ t ht).1) fun s hs => ?_
      have hmem : φ s ∈ Γ'.dom c := him.subset ⟨s, hs, rfl⟩
      exact ⟨φ s, hmem, hinj (hψ _ hmem).1 hs (hψ _ hmem).2⟩
    · show h.toFun _ ((h.toFun 1).symm (Γ'.path c t)) = Γ.path (h.σ.symm c) (ψ t)
      have := heq (ψ t) (hψ t ht).1
      rw [(hψ t ht).2] at this
      rw [← this, Homeomorph.symm_apply_apply, unitInterval.symm_one, h.toFun_zero]
      rfl

/-- Two isotopies can be run one after the other. -/
theorem isotopic_trans {Γ Γ' Γ'' : ManifoldGraph I M} (h : Γ.Isotopic Γ') (k : Γ'.Isotopic Γ'') :
    Γ.Isotopic Γ'' := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  let a : unitInterval → unitInterval := fun t => projIcc 0 1 zero_le_one (2 * t)
  let b : unitInterval → unitInterval := fun t => projIcc 0 1 zero_le_one (2 * t - 1)
  have hb : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 → b t = 0 := fun t ht =>
    projIcc_of_le_left _ (by linarith)
  refine ⟨{ toFun := fun t => (h.toFun (a t)).trans (k.toFun (b t))
            continuous_uncurry := ?_
            toFun_zero := ?_
            fix_boundary := fun t x hx => by
              show k.toFun _ (h.toFun _ x) = x
              rw [h.fix_boundary _ x hx, k.fix_boundary _ x hx]
            image_V := ?_
            σ := h.σ.trans k.σ
            rev := fun c => h.rev c ^^ k.rev (h.σ c)
            reparam := fun c => ?_ }⟩
  · have ha : Continuous a := continuous_projIcc.comp (continuous_subtype_val.const_mul 2)
    have hb' : Continuous b :=
      continuous_projIcc.comp ((continuous_subtype_val.const_mul 2).sub continuous_const)
    exact k.continuous_uncurry.comp ((hb'.comp continuous_fst).prodMk
      (h.continuous_uncurry.comp ((ha.comp continuous_fst).prodMk continuous_snd)))
  · have h0 : a 0 = 0 := projIcc_of_le_left _ (by norm_num)
    rw [h0, hb 0 (by norm_num), h.toFun_zero, k.toFun_zero]
    rfl
  all_goals
    have h1 : a 1 = 1 := projIcc_of_right_le _ (by norm_num)
    have h2 : b 1 = 1 := projIcc_of_right_le _ (by norm_num)
    rw [h1, h2]
  · rw [← k.image_V, ← h.image_V, image_image]
    rfl
  · obtain ⟨φ, hφ, him, heq⟩ := h.reparam c
    obtain ⟨ψ, hψ, him', heq'⟩ := k.reparam (h.σ c)
    have hmaps : MapsTo φ (Γ.dom c) (Γ'.dom (h.σ c)) := fun s hs => him.subset ⟨s, hs, rfl⟩
    refine ⟨ψ ∘ φ, ?_, by rw [image_comp, him, him']; rfl, fun t ht => ?_⟩
    · cases hr : h.rev c <;> cases hs : k.rev (h.σ c) <;> rw [hr] at hφ <;> rw [hs] at hψ
      · exact StrictMonoOn.comp hψ hφ hmaps
      · exact fun x hx y hy hxy => hψ (hmaps hx) (hmaps hy) (hφ hx hy hxy)
      · exact fun x hx y hy hxy => hψ (hmaps hy) (hmaps hx) (hφ hx hy hxy)
      · exact fun x hx y hy hxy => hψ (hmaps hy) (hmaps hx) (hφ hx hy hxy)
    · show k.toFun 1 (h.toFun 1 (Γ.path c t)) = _
      rw [heq t ht, heq' _ (hmaps ht)]
      rfl

/-- Two graphs have one class exactly when they are isotopic. -/
theorem mk_eq_mk_iff (Γ Γ' : ManifoldGraph I M) :
    (Quot.mk _ Γ : IsotopyClass I M) = Quot.mk _ Γ' ↔ Γ.Isotopic Γ' := by
  rw [Quot.eq, Equivalence.eqvGen_iff]
  exact ⟨isotopic_refl, isotopic_symm, isotopic_trans⟩

/-- Isotopic graphs in the line have equally many pieces: none is lost or added. -/
theorem card_pieces_eq_of_isotopic (Γ Γ' : ManifoldGraph 𝓘(ℝ, ℝ) ℝ) (h : Γ.Isotopic Γ') :
    Γ.nE + Γ.nC = Γ'.nE + Γ'.nC := by
  obtain ⟨h⟩ := h
  simpa using Fintype.card_congr h.σ

/-- Finitely many isolated vertices in the line. -/
def pointsGraph (s : Set ℝ) (hs : s.Finite) : ManifoldGraph 𝓘(ℝ, ℝ) ℝ where
  V := s
  finite_V := hs
  nE := 0
  nC := 0
  edge i := i.elim0
  loop j := j.elim0
  contMDiffOn_edge i := i.elim0
  mfderivWithin_edge_ne_zero i := i.elim0
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem i := i.elim0
  cell_notMem c := c.elim (fun i => i.elim0) fun j => j.elim0
  cell_inj c := c.elim (fun i => i.elim0) fun j => j.elim0
  valence_ne_two _ _ := by simp
  valence_ext v _ hb := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
    exact hb.elim

theorem support_pointsGraph (s : Set ℝ) (hs : s.Finite) : (pointsGraph s hs).support = s := by
  refine Subset.antisymm (fun x hx => ?_) fun x hx => Or.inl hx
  rcases hx with hx | hx
  · exact hx
  · obtain ⟨c, -⟩ := mem_iUnion.1 hx
    exact c.elim (fun i => i.elim0) fun j => j.elim0

/-- The pieces distinguish: two isolated vertices are no segment. -/
theorem mk_twoPoints_ne_mk_segment :
    (Quot.mk _ (pointsGraph {0, 1} (toFinite _)) : IsotopyClass 𝓘(ℝ, ℝ) ℝ) ≠
      Quot.mk _ OrientationFlavorSanity.segmentGraph := fun h => by
  simpa [pointsGraph, OrientationFlavorSanity.segmentGraph] using
    card_pieces_eq_of_isotopic _ _ ((mk_eq_mk_iff _ _).1 h)

/-- In the plane concentric circles of any radii are one graph up to isotopy, and a circle is no
lollipop. -/
theorem isotopic_circleGraph (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    (circleGraph r hr.ne').Isotopic (circleGraph s hs.ne') ∧
      ¬ (circleGraph r hr.ne').Isotopic lollipop := by
  refine ⟨?_, fun ⟨h⟩ => ?_⟩
  · have hne : ∀ t : unitInterval, (1 - (t : ℝ)) + t * (s / r) ≠ 0 := fun t => by
      have hq : 0 < s / r := div_pos hs hr
      rcases lt_or_eq_of_le t.2.2 with h1 | h1
      · nlinarith [mul_nonneg t.2.1 hq.le]
      · rw [h1]; linarith
    refine ⟨{ toFun := fun t => Homeomorph.smulOfNeZero ((1 - (t : ℝ)) + t * (s / r)) (hne t)
              continuous_uncurry := by
                show Continuous fun p : unitInterval × ℂ =>
                  ((1 - (p.1 : ℝ)) + p.1 * (s / r)) • p.2
                fun_prop
              toFun_zero := Homeomorph.ext fun z => by simp
              fix_boundary := fun t z hz => by
                rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hz
                exact hz.elim
              image_V := by simp [circleGraph]
              σ := Equiv.refl _
              rev := fun _ => false
              reparam := fun c => ?_ }⟩
    rcases c with i | j
    · exact i.elim0
    · refine ⟨id, strictMono_id.strictMonoOn _, image_id _, fun t _ => ?_⟩
      show ((1 - ((1 : unitInterval) : ℝ)) + ((1 : unitInterval) : ℝ) * (s / r)) • Skein.PlaneMarkedCurve.circlePath 0 r t
        = Skein.PlaneMarkedCurve.circlePath 0 s t
      simp [Skein.PlaneMarkedCurve.circlePath, Complex.real_smul, ← mul_assoc,
        div_mul_cancel₀ (s : ℂ) (Complex.ofReal_ne_zero.2 hr.ne')]
  · have hV := h.image_V
    simp [circleGraph, lollipop] at hV
    try exact (insert_nonempty _ _).ne_empty hV.symm

/-- A translation of the line is a smooth embedding. -/
theorem isSmoothEmbedding_addRight (c : ℝ) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => x + c) := by
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := PUnit.{1}) fun x => ?_,
    (Homeomorph.addRight c).isEmbedding⟩
  have hsm : ∀ d : ℝ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => x + d) := fun d =>
    contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const)
  have hφ : (Homeomorph.addRight c).symm.toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ ℝ :=
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ (hsm (-c)).contMDiffOn
      (by simpa using (hsm c).contMDiffOn)
  apply Manifold.IsImmersionAtOfComplement.mk_of_continuousAt (by fun_prop)
    (.prodUnique ℝ ℝ _) (chartAt ℝ x) (Homeomorph.addRight c).symm.toOpenPartialHomeomorph
    (mem_chart_source ℝ x) (by simp) (IsManifold.chart_mem_maximalAtlas x) hφ
  intro y _
  simp [chartAt_self_eq, Homeomorph.symm_apply_eq]

/-- An arc with an external end may be embedded so that this end lands inside an edge: openness
is asked only off the external vertices. -/
theorem exists_embedding_external_end :
    ∃ (Γ₁ : ManifoldGraph (𝓡∂ 1) (EuclideanHalfSpace 1))
      (Γ₂ : ManifoldGraph 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))),
      ∃ e : Γ₁.Embedding Γ₂, ∃ v ∈ Γ₁.extVertices, e.toFun v ∉ Γ₂.V :=
  ⟨(HalfLine.halfArc (τ := id) (fun _ => rfl) true).toManifoldGraph,
    (HalfLine.segment (τ := id) (fun _ => rfl) true fun _ => true).toManifoldGraph,
    (HalfLine.inclEmbedding (τ := id) (hτ := fun _ => rfl) (ℓ := true)
      (β := fun _ => true)).toEmbedding, HalfLine.hpt 0,
    (HalfLine.halfArc (τ := id) (fun _ => rfl) true).ext_eq.symm.subset rfl,
    HalfLine.incl_hpt_zero_notMem_V_segment (τ := id) (fun _ => rfl) true fun _ => true⟩

/-- A vertex among two: putting it on the left one and putting it on the right one are embeddings
that are not isotopic, although translations join them; the two vertices may move, but cannot
exchange their places. -/
theorem exists_embedding_points_not_isotopic :
    ∃ Γ₁ Γ₂ : ManifoldGraph 𝓘(ℝ, ℝ) ℝ, Γ₁.V = {0} ∧ Γ₁.nE + Γ₁.nC = 0 ∧ Γ₂.V = {0, 1} ∧
      Γ₂.nE + Γ₂.nC = 0 ∧
      ∃ e e' : Γ₁.Embedding Γ₂, (e.toFun = fun x => x) ∧ (e'.toFun = fun x => x + 1) ∧
        ¬ e.Isotopic e' := by
  classical
  let Γ₁ := pointsGraph {0} (toFinite _)
  let Γ₂ := pointsGraph {0, 1} (toFinite _)
  have hopen : ∀ {g : ℝ → ℝ} (h : MapsTo g (Γ₁.support \ Γ₁.extVertices) Γ₂.support),
      IsOpenMap (h.restrict g _ _) := fun {g} h U _ => by
    have : Finite Γ₂.support := by
      rw [show Γ₂.support = {0, 1} from support_pointsGraph _ _]
      exact (toFinite ({0, 1} : Set ℝ)).to_subtype
    exact isOpen_discrete _
  have hmap : ∀ c : ℝ, c ∈ ({0, 1} : Set ℝ) → MapsTo (fun x => x + c) Γ₁.support Γ₂.support := by
    intro c hc x hx
    rw [show Γ₁.support = {0} from support_pointsGraph _ _, mem_singleton_iff] at hx
    rw [show Γ₂.support = {0, 1} from support_pointsGraph _ _]
    simpa [hx] using hc
  let e : Γ₁.Embedding Γ₂ :=
    { toFun := fun x => x
      isSmoothEmbedding := Manifold.IsSmoothEmbedding.id
      mapsTo := by simpa using hmap 0 (Or.inl rfl)
      isOpenMap := hopen _ }
  let e' : Γ₁.Embedding Γ₂ :=
    { toFun := fun x => x + 1
      isSmoothEmbedding := isSmoothEmbedding_addRight 1
      mapsTo := hmap 1 (Or.inr rfl)
      isOpenMap := hopen _ }
  refine ⟨Γ₁, Γ₂, rfl, rfl, rfl, rfl, e, e', rfl, rfl, fun ⟨F, h, hF, hF0, hF1, hc, h0, ⟨i, hi⟩, ht⟩ => ?_⟩
  have hFc : Continuous fun t : unitInterval => F ((t : ℝ), 0) :=
    hF.continuousOn.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      fun t => ⟨t.2, mem_univ _⟩
  have hhc : ∀ a : ℝ, Continuous fun t : unitInterval => h t a := fun a =>
    hc.comp (continuous_id.prodMk continuous_const)
  have hor : ∀ t : unitInterval, F ((t : ℝ), 0) = h t 0 ∨ F ((t : ℝ), 0) = h t 1 := by
    intro t
    obtain ⟨Γ, j, hj, eₜ, heq⟩ := ht t
    have hx := eₜ.mapsTo (Or.inl (show (0 : ℝ) ∈ Γ₁.V from rfl))
    rw [heq] at hx
    have hV : Γ.support ⊆ Γ.V := by
      rintro x (hx | hx)
      · exact hx
      · obtain ⟨c, -⟩ := mem_iUnion.1 hx
        exact (j.σ.symm c).elim (fun k => Fin.elim0 k) fun k => Fin.elim0 k
    have := hV hx
    rw [← j.image_V, hj, show Γ₂.V = {0, 1} from rfl, image_pair] at this
    exact this
  let g : unitInterval → ℝ := fun t => (F ((t : ℝ), 0) - h t 0) / (h t 1 - h t 0)
  have hne : ∀ t : unitInterval, h t 1 - h t 0 ≠ 0 := fun t =>
    sub_ne_zero.2 fun hh => one_ne_zero ((h t).injective hh)
  have hg : Continuous g := (hFc.sub (hhc 0)).div ((hhc 1).sub (hhc 0)) hne
  have hg01 : ∀ t, g t = 0 ∨ g t = 1 := fun t => by
    rcases hor t with hh | hh
    · exact Or.inl (by simp [g, hh])
    · exact Or.inr (by simp only [g, hh]; exact div_self (hne t))
  have hg0 : g 0 = 0 := by simp [g, hF0, h0, e]
  have hmono : StrictMono (h 1) := hi ▸ strictMono_toFun_one i
  have himg : h 1 '' {0, 1} = ({0, 1} : Set ℝ) := hi ▸ i.image_V
  have hh0 : h 1 0 = 0 := by
    have ha : h 1 0 ∈ ({0, 1} : Set ℝ) := himg.subset ⟨0, Or.inl rfl, rfl⟩
    have hb : h 1 1 ∈ ({0, 1} : Set ℝ) := himg.subset ⟨1, Or.inr rfl, rfl⟩
    have := hmono (zero_lt_one (α := ℝ))
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp_all
    linarith
  have hg1 : g 1 = 1 := by
    rcases hg01 1 with hh | hh
    · rw [div_eq_zero_iff] at hh
      have := hh.resolve_right (hne 1)
      simp [hF1, e', hh0] at this
    · exact hh
  obtain ⟨t, htg⟩ := mem_range_of_exists_le_of_exists_ge (c := (1 / 2 : ℝ)) hg
    ⟨0, by rw [hg0]; norm_num⟩ ⟨1, by rw [hg1]; norm_num⟩
  rcases hg01 t with hh | hh <;> rw [hh] at htg <;> norm_num at htg

/-- The line has no boundary, so with a prescribed external vertex its only linear graph is `0`. -/
theorem subsingleton_linearManifoldGraph_point :
    Subsingleton (LabeledManifoldGraph.LinearManifoldGraph 𝓘(ℝ, ℝ) ℝ (id : Bool → Bool) ℤ {0}
      fun _ => true) := by
  have := isEmpty_withBoundary_real
  have : IsEmpty (Quot fun Γ Γ' : LabeledManifoldGraph.WithBoundary 𝓘(ℝ, ℝ) ℝ (id : Bool → Bool)
      {0} (fun _ => true) ↦ Γ.Isotopic Γ'.toLabeledManifoldGraph) :=
    ⟨Quot.ind fun Γ => IsEmpty.false Γ⟩
  exact inferInstance

/-- The arc between the two ends of the interval is a non-zero linear graph with two external
vertices, labelled outwards `-1` and `1`. -/
theorem exists_linearManifoldGraph_interval :
    ∃ x : LabeledManifoldGraph.LinearManifoldGraph (𝓡∂ 1) (Icc (0 : ℝ) 1)
      (Neg.neg : SignType → SignType) ℤ {⊥, ⊤} (fun p => if (p : ℝ) = 1 then 1 else -1), x ≠ 0 :=
  ⟨Finsupp.single (Quot.mk _ intervalArc) 1, Finsupp.single_ne_zero.2 one_ne_zero⟩

/-- A circle labelled `1` and the same circle run backwards, labelled `-1`, are isotopic. -/
theorem exists_isotopic_labels_reversed :
    ∃ Γ Γ' : PartiallyOrientedManifoldGraph 𝓘(ℝ, ℂ) ℂ, 0 < Γ.nE + Γ.nC ∧
      (∀ c, Γ.label c true = 1) ∧ (∀ c, Γ'.label c true = -1) ∧
        LabeledManifoldGraph.Isotopic Γ Γ' :=
  ⟨(Circles.oneCircle (τ := Neg.neg) (fun x : SignType => neg_neg x) 1 one_pos 1 (Or.inl rfl) 1
      fun _ => 1).toLabeledManifoldGraph,
    (Circles.oneCircle (τ := Neg.neg) (fun x : SignType => neg_neg x) 1 one_pos (-1) (Or.inr rfl)
      (-1) fun _ => 1).toLabeledManifoldGraph,
    Nat.one_pos,
    (fun c => by
      rcases c with i | j
      · exact Fin.elim0 i
      · exact rfl),
    (fun c => by
      rcases c with i | j
      · exact Fin.elim0 i
      · exact rfl),
    isotopic_oneCircle_reverse (τ := Neg.neg) (fun x : SignType => neg_neg x) 1 one_pos 1
      fun _ => 1⟩

end Classes

section Webs

/-- The three edges of the theta web in the plane, `t ↦ (t, c * t * (1 - t))` with `c`
the numbers `-1`, `0` and `1`. -/
def thetaEdge (i : Fin 3) (t : ℝ) : ℝ × ℝ :=
  (t, (((i : ℕ) : ℝ) - 1) * (t * (1 - t)))

/-- The edges of the theta web all run from `(0, 0)` to `(1, 0)`. -/
theorem thetaEdge_end (i : Fin 3) (b : Bool) :
    thetaEdge i (if b then 1 else 0) = ((if b then 1 else 0, 0) : ℝ × ℝ) := by
  cases b <;> simp [thetaEdge]

/-- Three ends of edges of the theta web lie at each of its two vertices. -/
theorem card_endsAt_theta (b : Bool) :
    Nat.card (EndsAt thetaEdge ((if b then 1 else 0, 0) : ℝ × ℝ)) = 3 := by
  have h : ∀ p : Fin 3 × Bool,
      thetaEdge p.1 (if p.2 then 1 else 0) = ((if b then 1 else 0, 0) : ℝ × ℝ) ↔ p.2 = b := by
    rintro ⟨i, b'⟩
    rw [thetaEdge_end]
    cases b <;> cases b' <;> simp
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card]
  cases b <;> rfl

/-- Two vertices of the plane joined by three edges, a trivalent graph. -/
def thetaGraph : ManifoldGraph 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) where
  V := {(0, 0), (1, 0)}
  finite_V := by simp
  nE := 3
  nC := 0
  edge := thetaEdge
  loop j := j.elim0
  contMDiffOn_edge i := by
    exact (contDiff_id.prodMk (contDiff_const.mul (contDiff_id.mul
      (contDiff_const.sub contDiff_id)))).contMDiff.contMDiffOn
  mfderivWithin_edge_ne_zero i t ht := by
    have hd : HasDerivAt (thetaEdge i) ((1 : ℝ), (((i : ℕ) : ℝ) - 1) * (1 * (1 - t) + t * -1)) t :=
      (hasDerivAt_id t).prodMk (((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)).const_mul
        (((i : ℕ) : ℝ) - 1))
    rw [mfderivWithin_eq_fderivWithin,
      hd.hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    intro h0
    have h0' : ContinuousLinearMap.toSpanSingleton ℝ
        ((1 : ℝ), (((i : ℕ) : ℝ) - 1) * (1 * (1 - t) + t * -1)) = (0 : ℝ →L[ℝ] ℝ × ℝ) := h0
    have h1 := congrArg Prod.fst (DFunLike.congr_fun h0' 1)
    simp at h1
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem i b := by
    rw [thetaEdge_end]
    cases b <;> simp
  cell_notMem := by
    rintro (i | j) s hs
    · have hs' : s ∈ Ioo (0 : ℝ) 1 := hs
      simp only [Sum.elim_inl, ModelWithCorners.Boundaryless.boundary_eq_empty, union_empty,
        mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨fun h => hs'.1.ne' (congrArg Prod.fst h), fun h => hs'.2.ne (congrArg Prod.fst h)⟩
    · exact j.elim0
  cell_inj := by
    rintro (i | j) (i' | j') s s' hs hs' h
    · obtain rfl : s = s' := congrArg Prod.fst h
      have hs'' : s ∈ Ioo (0 : ℝ) 1 := hs
      have h2 : (((i : ℕ) : ℝ) - 1) * (s * (1 - s)) = (((i' : ℕ) : ℝ) - 1) * (s * (1 - s)) :=
        congrArg Prod.snd h
      have h3 := mul_right_cancel₀ (mul_pos hs''.1 (sub_pos.2 hs''.2)).ne' h2
      have h4 : ((i : ℕ) : ℝ) = ((i' : ℕ) : ℝ) := by linarith
      exact ⟨congrArg Sum.inl (Fin.ext (Nat.cast_injective h4)), rfl⟩
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
  valence_ne_two v hv := by
    rcases hv with rfl | rfl
    · rw [show Nat.card (EndsAt thetaEdge ((0, 0) : ℝ × ℝ)) = 3 from card_endsAt_theta false]
      norm_num
    · rw [show Nat.card (EndsAt thetaEdge ((1, 0) : ℝ × ℝ)) = 3 from card_endsAt_theta true]
      norm_num
  valence_ext v _ hb := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
    exact hb.elim

/-- The closed `A₂`-web in the plane with one source and one sink: a partially oriented graph
with two vertices, both trivalent and internal, whose three edges are all oriented from the
vertex `(0, 0)` to the vertex `(1, 0)`. -/
theorem exists_trivalent_oriented_web :
    ∃ Γ : PartiallyOrientedManifoldGraph 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ),
      Γ.V = {(0, 0), (1, 0)} ∧ Γ.nE = 3 ∧ Γ.nC = 0 ∧ Γ.extVertices = ∅ ∧
        (∀ v ∈ Γ.V, Γ.valence v = 3) ∧
        ∀ c, ∃ γ, Γ.orientation c = some γ ∧ γ 0 = (0, 0) ∧ γ 1 = (1, 0) := by
  refine ⟨{ toManifoldGraph := thetaGraph
            label := fun _ b => if b then 1 else -1
            involutive := neg_neg
            label_not := fun _ b => by cases b <;> rfl }, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp [extVertices, ModelWithCorners.Boundaryless.boundary_eq_empty]
  · rintro v (rfl | rfl)
    · exact card_endsAt_theta false
    · exact card_endsAt_theta true
  · rintro (i | j)
    · exact ⟨_, rfl, thetaEdge_end i false, thetaEdge_end i true⟩
    · exact j.elim0

/-- The closed `B₂`-web in the plane: two trivalent vertices, at each of which two edges labelled
`1` and one labelled `2` meet, the involution of the labels being the identity. -/
theorem exists_trivalent_two_label_web :
    ∃ Γ : LabeledManifoldGraph 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℕ id,
      Γ.nE = 3 ∧ Γ.nC = 0 ∧ (∀ v ∈ Γ.V, Γ.valence v = 3) ∧
        (∀ c b, Γ.label c b = 1 ∨ Γ.label c b = 2) ∧
        (∃! c, Γ.label c true = 2) := by
  refine ⟨{ toManifoldGraph := thetaGraph
            label := fun c _ => Sum.elim (fun i : Fin 3 => if i = 2 then 2 else 1) (fun _ => 1) c
            involutive := fun _ => rfl
            label_not := fun _ _ => rfl }, rfl, rfl, ?_, ?_, ⟨Sum.inl (2 : Fin 3), ?_, ?_⟩⟩
  · rintro v (rfl | rfl)
    · exact card_endsAt_theta false
    · exact card_endsAt_theta true
  · rintro (i | j) b
    · exact (show ∀ i : Fin 3, (if i = 2 then 2 else 1) = 1 ∨ (if i = 2 then 2 else 1) = 2 by
        decide) i
    · exact j.elim0
  · rfl
  · rintro (i | j) hc
    · exact congrArg Sum.inl ((show ∀ i : Fin 3, (if i = 2 then 2 else 1) = 2 → i = 2 by
        decide) i hc)
    · exact j.elim0

/-- No graph in the line has an edge run by `t ↦ 3/8 t + 1/16 + (t - 1/4) |t - 1/4|`, which goes
from `0` to `1` with positive derivative: at `1/4` it has no second derivative, so it is no smooth
arc. -/
theorem edge_ne_kinked (Γ : ManifoldGraph 𝓘(ℝ, ℝ) ℝ) (i : Fin Γ.nE) :
    Γ.edge i ≠ fun t => 3 / 8 * t + 1 / 16 + (t - 1 / 4) * |t - 1 / 4| := by
  intro he
  have h := Γ.contMDiffOn_edge i
  rw [he] at h
  have h2 : ContDiffAt ℝ 2 (fun t : ℝ => 3 / 8 * t + 1 / 16 + (t - 1 / 4) * |t - 1 / 4|) (1 / 4) :=
    ((contMDiffOn_iff_contDiffOn.1 h).contDiffAt (Icc_mem_nhds (by norm_num) (by norm_num))).of_le
      (WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))
  refine Real.not_contDiff_two_mul_abs (contDiff_iff_contDiffAt.2 fun x => ?_)
  rcases eq_or_ne x 0 with rfl | hx
  · have h3 : ContDiffAt ℝ 2 (fun x : ℝ => (fun t : ℝ =>
        3 / 8 * t + 1 / 16 + (t - 1 / 4) * |t - 1 / 4|) (x + 1 / 4) - (3 / 8 * x + 5 / 32)) 0 :=
      (ContDiffAt.comp (g := fun t : ℝ => 3 / 8 * t + 1 / 16 + (t - 1 / 4) * |t - 1 / 4|)
        (f := fun x : ℝ => x + 1 / 4) (0 : ℝ) (by simpa using h2)
        (contDiffAt_id.add contDiffAt_const)).sub
          ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const)
    refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp only [add_sub_cancel_right]
    ring
  · exact (contDiffAt_id.mul (contDiffAt_abs hx) :)

end Webs

section Square

/-- The point of the square with the given coordinates, cut off at the sides. -/
def sqPt (a b : ℝ) : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 :=
  (projIcc 0 1 zero_le_one a, projIcc 0 1 zero_le_one b)

/-- The first coordinate on the chord `i`, mirrored when `m` is `true`. -/
def chordFst (m : Bool) (i : Fin 2) (t : ℝ) : ℝ :=
  if m then (1 - i + t) / 2 else (1 + i - t) / 2

/-- The second coordinate on the chord `i`. -/
def chordSnd (i : Fin 2) (t : ℝ) : ℝ := (i + t) / 2

/-- The chord `i` of the square, cutting off a corner. -/
def chord (m : Bool) (i : Fin 2) (t : ℝ) : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 :=
  sqPt (chordFst m i t) (chordSnd i t)

/-- The middles of the sides of the square. -/
def sideMiddles : Set (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :=
  {sqPt (1 / 2) 0, sqPt 0 (1 / 2), sqPt 1 (1 / 2), sqPt (1 / 2) 1}

/-- The coordinates of the chords stay in `[0, 1]`. -/
theorem chordFst_mem (m : Bool) (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    chordFst m i t ∈ Icc (0 : ℝ) 1 ∧ chordSnd i t ∈ Icc (0 : ℝ) 1 := by
  fin_cases i <;> cases m <;> simp [chordFst, chordSnd] <;> constructor <;> constructor <;>
    linarith [ht.1, ht.2]

/-- The coordinates of a point of a chord. -/
theorem coe_chord (m : Bool) (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((chord m i t).1 : ℝ) = chordFst m i t ∧ ((chord m i t).2 : ℝ) = chordSnd i t :=
  ⟨congrArg Subtype.val (projIcc_of_mem zero_le_one (chordFst_mem m i ht).1),
    congrArg Subtype.val (projIcc_of_mem zero_le_one (chordFst_mem m i ht).2)⟩

/-- The middles of the sides are the four ends of the chords, once each. -/
theorem chord_end (m : Bool) :
    (Function.Injective fun p : Fin 2 × Bool => chord m p.1 (if p.2 then 1 else 0)) ∧
      range (fun p : Fin 2 × Bool => chord m p.1 (if p.2 then 1 else 0)) = sideMiddles := by
  constructor
  · rintro ⟨i, b⟩ ⟨j, c⟩ h
    have hb : ∀ b : Bool, (if b then 1 else 0 : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by
      cases b <;> simp
    have h1 : chordFst m i (if b then 1 else 0) = chordFst m j (if c then 1 else 0) := by
      rw [← (coe_chord m i (hb b)).1, ← (coe_chord m j (hb c)).1]
      exact congrArg (fun z : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => (z.1 : ℝ)) h
    have h2 : chordSnd i (if b then 1 else 0) = chordSnd j (if c then 1 else 0) := by
      rw [← (coe_chord m i (hb b)).2, ← (coe_chord m j (hb c)).2]
      exact congrArg (fun z : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => (z.2 : ℝ)) h
    cases m <;> fin_cases i <;> fin_cases j <;> cases b <;> cases c <;>
      simp [chordFst, chordSnd] at h1 h2 ⊢
  · refine Subset.antisymm ?_ ?_
    · rintro x ⟨⟨i, b⟩, rfl⟩
      cases m <;> fin_cases i <;> cases b <;>
        norm_num [sideMiddles, chord, chordFst, chordSnd]
    · rintro x (rfl | rfl | rfl | rfl) <;> cases m
      · exact ⟨((0 : Fin 2), false), by norm_num [chord, chordFst, chordSnd]⟩
      · exact ⟨((0 : Fin 2), false), by norm_num [chord, chordFst, chordSnd]⟩
      · exact ⟨((0 : Fin 2), true), by norm_num [chord, chordFst, chordSnd]⟩
      · exact ⟨((1 : Fin 2), false), by norm_num [chord, chordFst, chordSnd]⟩
      · exact ⟨((1 : Fin 2), false), by norm_num [chord, chordFst, chordSnd]⟩
      · exact ⟨((0 : Fin 2), true), by norm_num [chord, chordFst, chordSnd]⟩
      · exact ⟨((1 : Fin 2), true), by norm_num [chord, chordFst, chordSnd]⟩
      · exact ⟨((1 : Fin 2), true), by norm_num [chord, chordFst, chordSnd]⟩

/-- The middles of the sides lie on the boundary. -/
theorem sideMiddles_subset :
    sideMiddles ⊆ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) := by
  rw [ModelWithCorners.boundary_prod, boundary_Icc]
  rintro x (rfl | rfl | rfl | rfl)
  · exact Or.inl ⟨mem_univ _, Or.inl (projIcc_left zero_le_one)⟩
  · exact Or.inr ⟨Or.inl (projIcc_left zero_le_one), mem_univ _⟩
  · exact Or.inr ⟨Or.inr (projIcc_right zero_le_one), mem_univ _⟩
  · exact Or.inl ⟨mem_univ _, Or.inr (projIcc_right zero_le_one)⟩

/-- The chords are smooth. -/
theorem contMDiffOn_chord (m : Bool) (i : Fin 2) :
    ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡∂ 1)) ∞ (chord m i) (Icc 0 1) := by
  refine ContMDiffOn.prodMk ?_ ?_
  · refine contMDiffOn_projIcc.comp (f := chordFst m i) ?_ fun t ht => (chordFst_mem m i ht).1
    exact (by unfold chordFst; cases m <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      fun_prop : ContDiff ℝ ∞ (chordFst m i)).contMDiff.contMDiffOn
  · refine contMDiffOn_projIcc.comp (f := chordSnd i) ?_ fun t ht => (chordFst_mem m i ht).2
    exact (by unfold chordSnd; fun_prop : ContDiff ℝ ∞ (chordSnd i)).contMDiff.contMDiffOn

/-- At the middle of a side one chord ends. -/
theorem card_endsAt_chord (m : Bool) {v : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1} (hv : v ∈ sideMiddles) :
    Nat.card (EndsAt (chord m) v) = 1 := by
  obtain ⟨p, hp⟩ := (chord_end m).2.symm.subset hv
  have : Unique (EndsAt (chord m) v) :=
    ⟨⟨⟨p, hp⟩⟩, fun q => Subtype.ext ((chord_end m).1 (q.2.trans hp.symm))⟩
  exact Nat.card_unique

/-- Two chords of the square cutting off opposite corners, as a labelled graph. -/
def chordsGraph (m : Bool) : LabeledManifoldGraph.WithBoundary ((𝓡∂ 1).prod (𝓡∂ 1))
    (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) (id : Bool → Bool) sideMiddles (fun _ => true) where
  V := sideMiddles
  finite_V := by simp [sideMiddles]
  nE := 2
  nC := 0
  edge := chord m
  loop j := j.elim0
  contMDiffOn_edge := contMDiffOn_chord m
  mfderivWithin_edge_ne_zero i t ht h0 := by
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt).2 (uniqueDiffOn_Icc zero_lt_one t ht)
    have hg : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
        (fun z : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => (z.2 : ℝ)) :=
      contMDiff_subtypeVal_Icc.comp contMDiff_snd
    have he : MDifferentiableWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡∂ 1)) (chord m i) (Icc 0 1) t :=
      (contMDiffOn_chord m i t ht).mdifferentiableWithinAt (by simp)
    have hc := mfderiv_comp_mfderivWithin t ((hg _).mdifferentiableAt (by simp)) he hu
    rw [h0, ContinuousLinearMap.comp_zero, mfderivWithin_eq_fderivWithin] at hc
    replace hc : fderivWithin ℝ (fun s => ((chord m i s).2 : ℝ)) (Icc 0 1) t = (0 : ℝ →L[ℝ] ℝ) :=
      hc
    rw [fderivWithin_congr (fun s hs => (coe_chord m i hs).2) (coe_chord m i ht).2] at hc
    have hd : HasDerivAt (chordSnd i) (1 / 2 : ℝ) t :=
      ((hasDerivAt_id t).const_add ((i : ℕ) : ℝ)).div_const 2
    rw [hd.hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)] at hc
    have h1 := DFunLike.congr_fun hc (1 : ℝ)
    simp at h1
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem i b := (chord_end m).2 ▸ ⟨(i, b), rfl⟩
  cell_notMem := by
    rintro (i | j) s hs
    · have hs' : s ∈ Ioo (0 : ℝ) 1 := hs
      have hc := coe_chord m i (Ioo_subset_Icc_self hs')
      rw [union_eq_self_of_subset_left sideMiddles_subset, ModelWithCorners.boundary_prod,
        boundary_Icc, Sum.elim_inl]
      rintro (⟨-, h | h⟩ | ⟨h | h, -⟩)
      · have h' := hc.2.symm.trans (congrArg Subtype.val h)
        fin_cases i <;> simp [chordSnd] at h' <;> linarith [hs'.1, hs'.2]
      · have h' := hc.2.symm.trans (congrArg Subtype.val h)
        fin_cases i <;> simp [chordSnd] at h' <;> linarith [hs'.1, hs'.2]
      · have h' := hc.1.symm.trans (congrArg Subtype.val h)
        fin_cases i <;> cases m <;> simp [chordFst] at h' <;> linarith [hs'.1, hs'.2]
      · have h' := hc.1.symm.trans (congrArg Subtype.val h)
        fin_cases i <;> cases m <;> simp [chordFst] at h' <;> linarith [hs'.1, hs'.2]
    · exact j.elim0
  cell_inj := by
    rintro (i | j) (i' | j') s s' hs hs' h
    · have hs₁ : s ∈ Ioo (0 : ℝ) 1 := hs
      have hs₂ : s' ∈ Ioo (0 : ℝ) 1 := hs'
      have h2 : chordSnd i s = chordSnd i' s' := by
        rw [← (coe_chord m i (Ioo_subset_Icc_self hs₁)).2,
          ← (coe_chord m i' (Ioo_subset_Icc_self hs₂)).2]
        exact congrArg (fun z : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => (z.2 : ℝ)) h
      fin_cases i <;> fin_cases i' <;> simp [chordSnd] at h2 ⊢ <;>
        linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2]
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
  valence_ne_two v hv := by
    rw [card_endsAt_chord m hv]; norm_num
  valence_ext v hv _ := card_endsAt_chord m hv
  label _ _ := true
  involutive _ := rfl
  label_not _ _ := rfl
  ext_eq := inter_eq_left.2 sideMiddles_subset
  label_outward _ _ _ := rfl

/-- The mirror exchanging the left and the right side exchanges the two pairs of chords. -/
theorem symm_chord (m : Bool) (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Homeomorph.prodCongr unitInterval.symmHomeomorph (Homeomorph.refl (Icc (0 : ℝ) 1))
      (chord m i t) = chord (!m) i t := by
  refine Prod.ext (Subtype.ext ?_) rfl
  show 1 - ((chord m i t).1 : ℝ) = ((chord (!m) i t).1 : ℝ)
  rw [(coe_chord m i ht).1, (coe_chord (!m) i ht).1]
  cases m <;> simp [chordFst] <;> ring

/-- The mirror permutes the middles of the sides. -/
theorem image_mirror_sideMiddles :
    Homeomorph.prodCongr unitInterval.symmHomeomorph (Homeomorph.refl (Icc (0 : ℝ) 1)) ''
      sideMiddles = sideMiddles := by
  conv_lhs => rw [← (chord_end false).2, ← range_comp]
  rw [← (chord_end true).2]
  exact congrArg range (funext fun p => symm_chord false p.1 (by cases p.2 <;> simp))

/-- The graph has an edge through the middles of the bottom and of the left side. -/
def JoinsBottomLeft
    (Γ : LabeledManifoldGraph.WithBoundary ((𝓡∂ 1).prod (𝓡∂ 1))
      (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) (id : Bool → Bool) sideMiddles (fun _ => true)) : Prop :=
  ∃ c, sqPt (1 / 2) 0 ∈ Γ.path c '' Γ.dom c ∧ sqPt 0 (1 / 2) ∈ Γ.path c '' Γ.dom c

/-- Isotopies fixed on the boundary do not change which middles of sides are joined. -/
theorem joinsBottomLeft_iff {Γ Γ' : LabeledManifoldGraph.WithBoundary ((𝓡∂ 1).prod (𝓡∂ 1))
      (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) (id : Bool → Bool) sideMiddles (fun _ => true)}
    (h : Γ.Isotopic Γ'.toLabeledManifoldGraph) : JoinsBottomLeft Γ ↔ JoinsBottomLeft Γ' := by
  obtain ⟨h, -⟩ := h
  have him : ∀ c, h.toFun 1 '' (Γ.path c '' Γ.dom c) = Γ'.path (h.σ c) '' Γ'.dom (h.σ c) := by
    intro c
    obtain ⟨φ, -, hφ, hc⟩ := h.reparam c
    rw [← hφ, image_image, image_image]
    exact image_congr hc
  have hfix : ∀ (x : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) c, x ∈ sideMiddles →
      (x ∈ Γ'.path (h.σ c) '' Γ'.dom (h.σ c) ↔ x ∈ Γ.path c '' Γ.dom c) := by
    intro x c hx
    rw [← him c]
    conv_lhs => rw [← h.fix_boundary 1 x (sideMiddles_subset hx)]
    exact (h.toFun 1).injective.mem_set_image
  have hD : sqPt (1 / 2) 0 ∈ sideMiddles := Or.inl rfl
  have hL : sqPt 0 (1 / 2) ∈ sideMiddles := Or.inr (Or.inl rfl)
  constructor
  · rintro ⟨c, h₁, h₂⟩
    exact ⟨h.σ c, (hfix _ c hD).2 h₁, (hfix _ c hL).2 h₂⟩
  · rintro ⟨c, h₁, h₂⟩
    obtain ⟨c, rfl⟩ := h.σ.surjective c
    exact ⟨c, (hfix _ c hD).1 h₁, (hfix _ c hL).1 h₂⟩

/-- In the square, two pairs of chords with ends at the middles of the sides are mirror images of
one another, so some homeomorphism keeping the set of these ends carries one to the other; but no
isotopy fixed on the boundary does, and their difference is a non-zero linear graph of two
terms. -/
theorem exists_linearManifoldGraph_square :
    ∃ (B : Set (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1))
      (Γ Γ' : LabeledManifoldGraph.WithBoundary ((𝓡∂ 1).prod (𝓡∂ 1))
        (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) (id : Bool → Bool) B (fun _ => true)),
      B.ncard = 4 ∧ Γ.nE = 2 ∧ Γ'.nE = 2 ∧
      (∃ e : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) ≃ₜ (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1),
        e '' B = B ∧ e '' Γ.support = Γ'.support) ∧
      ∃ x : LabeledManifoldGraph.LinearManifoldGraph ((𝓡∂ 1).prod (𝓡∂ 1))
          (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) (id : Bool → Bool) ℤ B (fun _ => true),
        x (Quot.mk _ Γ) = 1 ∧ x (Quot.mk _ Γ') = -1 := by
  classical
  have hne : (Quot.mk _ (chordsGraph false) : Quot fun Γ Γ' : LabeledManifoldGraph.WithBoundary
      ((𝓡∂ 1).prod (𝓡∂ 1)) (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) (id : Bool → Bool) sideMiddles
        (fun _ => true) ↦ Γ.Isotopic Γ'.toLabeledManifoldGraph) ≠ Quot.mk _ (chordsGraph true) := by
    intro h
    have := congrArg (Quot.lift JoinsBottomLeft fun _ _ hr => propext (joinsBottomLeft_iff hr)) h
    have hA : JoinsBottomLeft (chordsGraph false) := by
      refine ⟨.inl (0 : Fin 2), ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩,
        ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩⟩ <;>
        simp [chordsGraph, ManifoldGraph.path, chord, chordFst, chordSnd]
    have h' : JoinsBottomLeft (chordsGraph false) = JoinsBottomLeft (chordsGraph true) := this
    rw [h'] at hA
    obtain ⟨c, ⟨s, hs, hs'⟩, t, ht, ht'⟩ := hA
    rcases c with i | j
    · have hs₁ : s ∈ Icc (0 : ℝ) 1 := hs
      have ht₁ : t ∈ Icc (0 : ℝ) 1 := ht
      have h1 := (coe_chord true i hs₁).2.symm.trans
        (congrArg (fun z : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => (z.2 : ℝ)) hs')
      have h2 := (coe_chord true i ht₁).1.symm.trans
        (congrArg (fun z : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => (z.1 : ℝ)) ht')
      fin_cases i <;> simp [chordFst, chordSnd, sqPt] at h1 h2 <;>
        linarith [hs₁.1, hs₁.2, ht₁.1, ht₁.2]
    · exact j.elim0
  refine ⟨sideMiddles, chordsGraph false, chordsGraph true, ?_, rfl, rfl,
    ⟨Homeomorph.prodCongr unitInterval.symmHomeomorph (Homeomorph.refl (Icc (0 : ℝ) 1)), ?_, ?_⟩,
    Finsupp.single (Quot.mk _ (chordsGraph false)) 1 -
      Finsupp.single (Quot.mk _ (chordsGraph true)) 1, ?_, ?_⟩
  · rw [← (chord_end false).2, ← Nat.card_coe_set_eq,
      Nat.card_range_of_injective (chord_end false).1]
    simp
  · exact image_mirror_sideMiddles
  · have hU : ∀ m, (chordsGraph m).support = sideMiddles ∪ ⋃ i, chord m i '' Icc 0 1 := by
      intro m
      show sideMiddles ∪ (⋃ c : Fin 2 ⊕ Fin 0, _) = _
      congr 1
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨i | j, hc⟩
        · exact ⟨i, hc⟩
        · exact j.elim0
      · rintro ⟨i, hi⟩
        exact ⟨.inl i, hi⟩
    rw [hU, hU, image_union, image_iUnion]
    congr 1
    · exact image_mirror_sideMiddles
    · refine iUnion_congr fun i => ?_
      rw [image_image]
      exact image_congr fun t ht => symm_chord false i ht
  · simp [hne]
  · simp [hne]

end Square

end ManifoldGraph.BasicSanity

end
