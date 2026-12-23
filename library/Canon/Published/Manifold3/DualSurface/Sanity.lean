/-
Tests for surfaces dual to an action of the fundamental group on a tree.
-/
import Canon.Lemmas.Links.Manifold3.DualSurface
import Canon.Lemmas.Manifold3.SurfaceCounterexamples
import Canon.Lemmas.SpineCalculus.QHExamples.Circles
import Canon.Manifold3.TreeAction.Sanity
import Canon.Published.Manifold3.DualSurface

/-!
# Tests for dual surfaces

* For an action on a tree without inversions, a dual surface has the two properties by which the
  theorems on ideal points say that a surface is associated to the action: the fundamental groups
  of the pieces of the complement fix vertices, and those of the pieces of the surface fix edges.
* A constant map to a vertex is dual to a subset exactly when the vertex is fixed and nothing lies
  over the subset.
* The empty surface is dual to an action exactly when the whole group fixes a vertex; a surface
  that is dual to an action on a graph without edges is empty.
* The trivial action: a coordinate plane of `ℝ³` is dual to the trivial action on the graph with
  one edge, and a nonempty surface with a connected complement is not dual to any trivial action.
* The fibre of a map to the circle is dual to the action on the line by winding numbers.  So the
  essential torus `(S¹ × S¹) × {1}` in the 3-torus is dual to an action on the line without a
  fixed vertex, and neither the empty surface nor the torus `(S¹ × {w}) × S¹` is dual to this
  action.

That a dual surface can be described by labellings of the universal cover by vertices is
`Published.Manifold3.isDualSurface_iff_exists_isDualLabelling`.
-/

namespace Published.Manifold3.DualSurfaceSanity

open Filter Topology UniversalCover Set
open scoped unitInterval

section Stabilisers

variable {M V : Type*} [TopologicalSpace M] {x₀ : M} {T : SimpleGraph V}
  {ρ : FundamentalGroup.Concat M x₀ →* (T ≃g T)} {S : Set M}

/-- **Dual surfaces have fixed vertices and edges.**  A surface in a connected 3-manifold that is
dual to an action of the fundamental group on a tree, without inversions, has the two properties
of the surfaces of Culler and Shalen: the fundamental group of each piece of the complement fixes
a vertex, and that of each piece of the surface fixes an edge. -/
theorem hasFixedVerticesAndEdges [ConnectedSpace M] (h : IsDualSurface T ρ S) (hT : T.IsTree)
    (hρ : ∀ g v w, T.Adj v w → ¬ (ρ g v = w ∧ ρ g w = v)) :
    _root_.Manifold3.HasFixedVerticesAndEdges T x₀
      (ρ.comp (MulEquiv.inv' (FundamentalGroup M x₀)).toMonoidHom) S := by
  obtain ⟨hM, hS, -, F, hF⟩ := h
  obtain ⟨f, hf⟩ := hF.exists_isDualLabelling
  have hfix : ∀ {γ : FundamentalGroup M x₀} {v : V}, ρ (MulOpposite.op γ) v = v →
      (ρ.comp (MulEquiv.inv' (FundamentalGroup M x₀)).toMonoidHom) γ • v = v := by
    intro γ v hv
    change ρ (MulOpposite.op γ⁻¹) v = v
    rw [MulOpposite.op_inv, map_inv]
    exact (RelIso.symm_apply_eq (ρ (MulOpposite.op γ))).2 hv.symm
  refine ⟨hM, hS, hT, fun γ v w hvw => (RelIso.map_rel_iff _).2 hvw, fun γ v w hvw => hρ _ v w hvw,
    fun a p ha => ?_, fun a p ha => ?_⟩
  · refine ⟨f ⟨a, Path.Homotopic.Quotient.mk p⟩, fun ℓ hℓ => hfix ?_⟩
    obtain ⟨Γ, hΓ, h0, h1⟩ := exists_lift hM (Path.Homotopic.Quotient.mk p) ℓ
    have h2 := label_eq_of_path hf Γ fun t => by rw [hΓ]; exact hℓ t
    rw [h0, h1, trans_eq_loopTrans, hf.map_loopTrans _ ⟨a, Path.Homotopic.Quotient.mk p⟩ ha] at h2
    exact h2
  · obtain ⟨e, he, hze⟩ := hf.exists_edge ⟨a, Path.Homotopic.Quotient.mk p⟩ ha
    induction e using Sym2.ind with
    | _ v w =>
      refine ⟨v, w, he, fun ℓ hℓ => ?_⟩
      obtain ⟨Γ, hΓ, h0, h1⟩ := exists_lift hM (Path.Homotopic.Quotient.mk p) ℓ
      have h2 := IsEdgeAt.loopTrans hM hf hze (MulOpposite.op (_root_.Manifold3.conjLoop p ℓ))
      rw [← trans_eq_loopTrans, ← h1] at h2
      have h3 := edge_eq_of_path hf Γ (fun t => by rw [hΓ]; exact hℓ t) (h0 ▸ hze) h2 he
        ((ρ (MulOpposite.op (_root_.Manifold3.conjLoop p ℓ))).map_mem_edgeSet_iff.2 he)
      rw [Sym2.map_mk, Sym2.eq_iff] at h3
      rcases h3 with h3 | h3
      · exact ⟨hfix h3.1, hfix h3.2⟩
      · exact (hρ _ v w he h3).elim

end Stabilisers

section Constant

variable {V : Type} {T : SimpleGraph V} {v : V}

/-- **Constant maps.**  The map that sends the whole universal cover to a vertex is dual to a
subset `S` exactly when the vertex is fixed and no point of the universal cover lies over `S`. -/
theorem isDualMap_const_iff {M : Type} [TopologicalSpace M] {x₀ : M}
    {ρ : FundamentalGroup.Concat M x₀ →* (T ≃g T)} {S : Set M} :
    IsDualMap T ρ S (fun _ => SimpleGraph.MetricGraph.ofVertex v) ↔
      (∀ g, ρ g v = v) ∧ ∀ z : UniversalCover M x₀, z.proj ∉ S := by
  classical
  have hv : ∀ w, (SimpleGraph.MetricGraph.ofVertex v : T.MetricGraph).1 w =
      if v = w then 1 else 0 := fun w => Finsupp.single_apply
  have hne : ¬ ∃ w, (SimpleGraph.MetricGraph.ofVertex v : T.MetricGraph).1 w = 1 / 2 := by
    rintro ⟨w, hw⟩
    rw [hv] at hw
    split_ifs at hw <;> norm_num at hw
  refine ⟨fun h => ⟨fun g => ?_, fun z hz => hne ((h.proj_mem_iff z).1 hz)⟩, fun ⟨h1, h2⟩ =>
    ⟨continuous_const, fun g z w => ?_, fun z => iff_of_false (h2 z) hne,
      fun z w hw => (hne ⟨w, hw⟩).elim⟩⟩
  · have h1 := h.map_loopTrans g (basepoint x₀) v
    rw [hv, hv, if_pos rfl] at h1
    by_contra h2
    rw [if_neg fun h3 => h2 h3.symm] at h1
    norm_num at h1
  · rw [hv, hv]
    refine if_congr ?_ rfl rfl
    conv_lhs => rw [← h1 g]
    exact (ρ g).injective.eq_iff

end Constant

section Empty

variable {M V : Type*} [TopologicalSpace M] {x₀ : M}

/-- **The empty surface.**  The empty surface in a connected 3-manifold is dual to an action of
the fundamental group on a graph exactly when the whole group fixes a vertex. -/
theorem isDualSurface_empty_iff [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    {T : SimpleGraph V} {ρ : FundamentalGroup.Concat M x₀ →* (T ≃g T)} :
    IsDualSurface T ρ (∅ : Set M) ↔ ∃ v, ∀ g, ρ g v = v := by
  refine ⟨fun ⟨_, _, _, F, hF⟩ => ?_, fun ⟨v, hv⟩ => isDualSurface_iff_exists_isDualLabelling.2
    ⟨hM, TopManifold.isProperSubmanifold_empty (by norm_num), _root_.Manifold3.isTwoSided_empty,
      fun _ => v, fun g _ _ => (hv g).symm, fun _ _ => Eventually.of_forall fun _ => rfl,
      fun _ h => (notMem_empty _ h).elim⟩⟩
  obtain ⟨f, hf⟩ := hF.exists_isDualLabelling
  refine ⟨f (basepoint x₀), fun g => ?_⟩
  rw [← hf.map_loopTrans g (basepoint x₀) (notMem_empty _)]
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g.unop)
  obtain ⟨Γ, -, h0, h1⟩ := exists_lift (x₀ := x₀) hM (Path.Homotopic.Quotient.refl x₀) γ
  have h2 := label_eq_of_path hf Γ fun t => notMem_empty _
  rw [h0, h1, hγ, Path.Homotopic.Quotient.refl_trans] at h2
  refine Eq.trans (congrArg f ?_) h2
  exact congrArg (Sigma.mk x₀) (Path.Homotopic.Quotient.trans_refl _)

/-- A surface that is dual to an action on a graph without edges is empty over the component of
the base point. -/
theorem proj_notMem_of_isDualSurface_bot
    {ρ : FundamentalGroup.Concat M x₀ →* ((⊥ : SimpleGraph V) ≃g ⊥)} {S : Set M}
    (h : IsDualSurface ⊥ ρ S) (z : UniversalCover M x₀) : z.proj ∉ S := by
  obtain ⟨-, -, -, F, hF⟩ := h
  obtain ⟨f, hf⟩ := hF.exists_isDualLabelling
  intro hz
  obtain ⟨e, he, -⟩ := hf.exists_edge z hz
  simp at he

end Empty

section Trivial

variable {M V : Type*} [TopologicalSpace M] {x₀ : M} {T : SimpleGraph V} {S : Set M}

/-- The neighbourhoods of a point of the universal cover lie over neighbourhoods. -/
theorem map_proj_nhds [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    (z : UniversalCover M x₀) : map proj (𝓝 z) = 𝓝 z.proj := by
  have := hM.pathConnectedSpace
  have := hM.locallyPathConnectedSpace
  have cov := UniversalCover.isCoveringMap_proj (x₀ := x₀) hM.semilocallySimplyConnected
  exact cov.isLocalHomeomorph.map_nhds_eq z

/-- **The trivial action.**  A labelling of the points of `M` itself, locally constant off `S`,
with the two ends of an edge on the two sides of `S`, shows that `S` is dual to the trivial
action. -/
theorem isDualLabelling_comp_proj [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    {c : M → V} (h1 : ∀ x ∉ S, ∀ᶠ y in 𝓝 x, c y = c x)
    (h2 : ∀ x ∈ S, ∃ e ∈ T.edgeSet, (∀ᶠ y in 𝓝 x, y ∉ S → c y ∈ e) ∧
      ∀ v ∈ e, ∃ᶠ y in 𝓝 x, y ∉ S ∧ c y = v) :
    IsDualLabelling T 1 S fun z : UniversalCover M x₀ => c z.proj := by
  refine ⟨fun g z _ => rfl, fun z hz => ?_, fun z hz => ?_⟩
  · have h := h1 _ hz
    rw [← map_proj_nhds hM z] at h
    exact h
  · obtain ⟨e, he, h3, h4⟩ := h2 _ hz
    rw [← map_proj_nhds hM z] at h3
    refine ⟨e, he, h3, fun v hv => ?_⟩
    have h5 := h4 v hv
    rw [← map_proj_nhds hM z] at h5
    exact h5

/-- **A plane.**  The coordinate plane of `ℝ³` is dual to the trivial action on the graph with one
edge: its two sides are labelled by the two ends. -/
theorem isDualSurface_coordPlane :
    IsDualSurface (x₀ := (0 : EuclideanSpace ℝ (Fin 3))) (⊤ : SimpleGraph Bool) 1
      (TopManifold.coordPlane 3 2) := by
  have hmem : ∀ x : EuclideanSpace ℝ (Fin 3), x ∈ TopManifold.coordPlane 3 2 ↔ x 2 = 0 := fun x =>
    ⟨fun h => h 2 le_rfl, fun h i hi => by
      obtain rfl : i = 2 := Fin.ext (by have := i.2; show (i : ℕ) = 2; omega)
      exact h⟩
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 2 := by fun_prop
  have hM := TopManifold.isTopologicalManifold_euclideanSpace (n := 3)
  refine isDualSurface_iff_exists_isDualLabelling.2 ⟨hM,
    TopManifold.isProperSubmanifold_coordPlane (by norm_num),
    _root_.Manifold3.CoordPlane.isTwoSided, _,
    isDualLabelling_comp_proj hM (c := fun x => decide (0 < x 2)) (fun x hx => ?_) fun x hx => ?_⟩
  · rw [hmem] at hx
    rcases lt_or_gt_of_ne hx with h | h
    · filter_upwards [hc.continuousAt.eventually_lt_const h] with y hy
      rw [decide_eq_false (not_lt.2 hy.le), decide_eq_false (not_lt.2 h.le)]
    · filter_upwards [hc.continuousAt.eventually_const_lt h] with y hy
      rw [decide_eq_true hy, decide_eq_true h]
  · rw [hmem] at hx
    refine ⟨s(false, true), by simp, Eventually.of_forall fun y _ => by simpa using le_or_gt _ _,
      fun v _ => ?_⟩
    have ht : ∀ s : ℝ, Tendsto (fun t : ℝ => x + (t * s) • EuclideanSpace.single 2 1)
        (𝓝[>] 0) (𝓝 x) := by
      intro s
      have h1 : Continuous fun t : ℝ =>
          x + (t * s) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by fun_prop
      have h2 := h1.tendsto 0
      simp only [zero_mul, zero_smul, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    cases v with
    | false =>
      refine (ht (-1)).frequently (Eventually.frequently ?_)
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (0 : ℝ) < t := ht
      rw [hmem]
      simp [hx, ht'.ne', ht'.le]
    | true =>
      refine (ht 1).frequently (Eventually.frequently ?_)
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (0 : ℝ) < t := ht
      rw [hmem]
      simp [hx, ht'.ne', ht']

/-- **Non-example.**  A nonempty surface with a connected complement is not dual to the trivial
action: the two sides have the same label. -/
theorem not_isDualSurface_one [ConnectedSpace M] (hS : S.Nonempty) (hS' : IsPreconnected Sᶜ) :
    ¬ IsDualSurface (x₀ := x₀) T 1 S := by
  rintro ⟨hM, hSM, -, F, hF⟩
  obtain ⟨f, hf⟩ := hF.exists_isDualLabelling
  have := hM.pathConnectedSpace
  -- the label depends only on the point of `M`
  have h1 : ∀ z w : UniversalCover M x₀, z.proj = w.proj → z.proj ∉ S → f z = f w := by
    rintro ⟨a, c⟩ ⟨b, d⟩ (rfl : a = b) ha
    have h2 := hf.map_loopTrans
      (MulOpposite.op (FundamentalGroup.fromPath (d.trans c.symm))) ⟨a, c⟩ ha
    have h3 : loopTrans (MulOpposite.op (FundamentalGroup.fromPath (d.trans c.symm))) ⟨a, c⟩ =
        (⟨a, d⟩ : UniversalCover M x₀) := by
      refine congrArg (Sigma.mk a) ?_
      change (d.trans c.symm).trans c = d
      rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
    rw [h3] at h2
    exact h2.symm
  let s : M → UniversalCover M x₀ := fun a =>
    ⟨a, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ a)⟩
  -- it is constant on the complement
  have h2 : ∀ a ∈ Sᶜ, ∀ b ∈ Sᶜ, f (s a) = f (s b) := by
    intro a ha b hb
    let _ : TopologicalSpace V := ⊥
    have : DiscreteTopology V := ⟨rfl⟩
    refine hS'.constant (f := fun a => f (s a)) (fun a ha => ?_) ha hb
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, nhds_discrete V, tendsto_pure]
    have h3 := hf.eventually_eq (s a) ha
    have h4 : ∀ᶠ z in 𝓝 (s a), f (s z.proj) = f (s a) := by
      have h5 : ∀ᶠ z in 𝓝 (s a), z.proj ∉ S := by
        have h6 : ∀ᶠ x in 𝓝 (s a).proj, x ∉ S := hSM.2.1.isOpen_compl.mem_nhds ha
        rw [← map_proj_nhds hM] at h6
        exact h6
      filter_upwards [h3, h5] with z hz hzS
      rw [← hz]
      exact h1 _ _ rfl hzS
    rw [← eventually_map (P := fun x => f (s x) = f (s a)), map_proj_nhds hM] at h4
    exact h4
  obtain ⟨a, ha⟩ := hS
  obtain ⟨e, he, -, h3⟩ := hf.exists_edge (s a) ha
  induction e using Sym2.ind with
  | _ v w =>
    obtain ⟨y, hy, rfl⟩ := (h3 v (Sym2.mem_mk_left _ _)).exists
    obtain ⟨y', hy', rfl⟩ := (h3 w (Sym2.mem_mk_right _ _)).exists
    refine (show T.Adj (f y) (f y') from he).ne ?_
    rw [h1 y (s y.proj) rfl hy, h1 y' (s y'.proj) rfl hy']
    exact h2 _ hy _ hy'

/-- **Non-example in the 3-torus.**  The torus `(S¹ × S¹) × {1}` is not dual to the trivial action
on the graph with one edge: a map that only touches the midpoint along the torus does not count.
-/
theorem not_isDualSurface_one_slice :
    ¬ IsDualSurface (x₀ := (((1, 1), 1) : (Circle × Circle) × Circle)) (⊤ : SimpleGraph Bool) 1
      {p | p.2 = 1} := by
  refine not_isDualSurface_one ⟨((1, 1), 1), rfl⟩ ?_
  have h1 : {p : (Circle × Circle) × Circle | p.2 = 1}ᶜ = univ ×ˢ {1}ᶜ := by
    ext p
    simp
  rw [h1]
  exact isPreconnected_univ.prod (SpineCalculus.Circles.isPreconnected_compl_circle 1)

end Trivial

section Fibre

open SimpleGraph

variable {M : Type*} [TopologicalSpace M] {x₀ : M}

/-- The translations of the line. -/
def translation : Multiplicative ℤ →* (hasse ℤ ≃g hasse ℤ) where
  toFun n :=
    { toEquiv := Equiv.addLeft n.toAdd
      map_rel_iff' := by
        intro a b
        simp only [Equiv.coe_addLeft, hasse_int_adj]
        omega }
  map_one' := by
    ext a
    exact zero_add a
  map_mul' m n := by
    ext a
    exact add_assoc _ _ _

/-- The action of the fundamental group of `M` on the line through a map to the circle: a loop
translates the line by the winding number of its image. -/
noncomputable def windingAction (f : C(M, Circle)) (x₀ : M) :
    FundamentalGroup.Concat M x₀ →* (hasse ℤ ≃g hasse ℤ) :=
  translation.comp ((_root_.Manifold3.TreeActionSanity.windingHom f x₀).fromOpposite
    fun _ _ => Commute.all _ _)

/-- A map to the circle lifts to a function on the universal cover, which a loop changes by the
winding number of its image. -/
theorem exists_lift_circle [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    (f : C(M, Circle)) (x₀ : M) : ∃ L : UniversalCover M x₀ → ℝ, Continuous L ∧
      (∀ z, Circle.exp (L z) = f z.proj) ∧ ∀ (g : FundamentalGroup.Concat M x₀) z,
        L (z.loopTrans g) = L z +
          (_root_.Manifold3.TreeActionSanity.windingHom f x₀ g.unop).toAdd * (2 * Real.pi) := by
  have := hM.pathConnectedSpace
  have := hM.locallyPathConnectedSpace
  have hX := hM.semilocallySimplyConnected
  have cov := UniversalCover.isCoveringMap_proj (x₀ := x₀) hX
  have : SimplyConnectedSpace (UniversalCover M x₀) := UniversalCover.simplyConnectedSpace hX
  have : LocallyPathConnectedSpace (UniversalCover M x₀) := cov.locallyPathConnectedSpace
  obtain ⟨L, hL⟩ := Circle.exists_lift_of_forall_map_eq_one
    (f.comp (⟨proj, cov.continuous⟩ : C(UniversalCover M x₀, M))) (basepoint x₀) fun α => by
      rw [Subsingleton.elim α 1, map_one]
  refine ⟨L, L.continuous, hL, fun g => ?_⟩
  have h1 : Circle.exp ∘ (fun z => L (z.loopTrans g)) = Circle.exp ∘ fun z => L z +
      (_root_.Manifold3.TreeActionSanity.windingHom f x₀ g.unop).toAdd * (2 * Real.pi) := by
    funext z
    simp only [Function.comp_apply, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hL]
    rfl
  refine congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
    (L.continuous.comp (continuous_loopTrans hM g)) (by fun_prop) h1 (basepoint x₀) ?_)
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g.unop)
  obtain ⟨Γ, hΓ, h0, h1⟩ := exists_lift (x₀ := x₀) hM (Path.Homotopic.Quotient.refl x₀) γ
  rw [Path.Homotopic.Quotient.refl_trans, hγ] at h1
  have h2 : (basepoint x₀).loopTrans g = Γ 1 := by
    rw [h1]
    exact congrArg (Sigma.mk x₀) (Path.Homotopic.Quotient.trans_refl _)
  have h3 : g.unop = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := hγ.symm
  have h4 : basepoint x₀ = Γ 0 := h0.symm
  change L ((basepoint x₀).loopTrans g) = L (basepoint x₀) + _
  rw [h2, h4]
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map f.continuous) (L.comp Γ)
    (fun t => ?_) _).1 ?_
  · exact (hL (Γ t)).trans (congrArg f (hΓ t))
  · rw [h3]
    rfl

/-- **Fibres of maps to the circle.**  Let `f` be a map from a connected 3-manifold to the circle
whose fibre over `1` is a properly embedded surface, and let `f` pass through `1`, from one side
to the other, at every point of the fibre.  Then the fibre is dual to the action of the
fundamental group on the line by winding numbers. -/
theorem isDualSurface_preimage_one [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    (f : C(M, Circle)) (x₀ : M) (hS : TopManifold.IsProperSubmanifold 3 2 (f ⁻¹' {1}))
    (hS' : _root_.Manifold3.IsTwoSided (f ⁻¹' {1}))
    (hf : ∀ x, f x = 1 → (∃ᶠ y in 𝓝 x, 0 < (f y : ℂ).im) ∧ ∃ᶠ y in 𝓝 x, (f y : ℂ).im < 0) :
    IsDualSurface (hasse ℤ) (windingAction f x₀) (f ⁻¹' {1}) := by
  obtain ⟨L, hLc, hL, hLg⟩ := exists_lift_circle hM f x₀
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have him : ∀ z, (f z.proj : ℂ).im = Real.sin (L z) := fun z => by
    rw [← hL, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hmem : ∀ z, z.proj ∈ f ⁻¹' {1} ↔ ∃ k : ℤ, L z = k * (2 * Real.pi) := fun z => by
    rw [mem_preimage, mem_singleton_iff, ← hL]
    exact Circle.exp_eq_one
  refine isDualSurface_iff_exists_isDualLabelling.2 ⟨hM, hS, hS', fun z => ⌊L z / (2 * Real.pi)⌋,
    fun g z _ => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · show ⌊L (z.loopTrans g) / (2 * Real.pi)⌋ = _ + ⌊L z / (2 * Real.pi)⌋
    rw [hLg, add_div, mul_div_cancel_right₀ _ hpi.ne', Int.floor_add_intCast, add_comm]
    rfl
  · have h1 : (⌊L z / (2 * Real.pi)⌋ : ℝ) < L z / (2 * Real.pi) := by
      refine lt_of_le_of_ne (Int.floor_le _) fun h => hz ((hmem z).2
        ⟨⌊L z / (2 * Real.pi)⌋, ?_⟩)
      rw [h, div_mul_cancel₀ _ hpi.ne']
    have hc : Continuous fun y => L y / (2 * Real.pi) := hLc.div_const _
    filter_upwards [hc.continuousAt.eventually_const_lt h1,
      hc.continuousAt.eventually_lt_const (Int.lt_floor_add_one (L z / (2 * Real.pi)))]
      with y hy hy'
    exact Int.floor_eq_iff.2 ⟨hy.le, hy'⟩
  · obtain ⟨k, hk⟩ := (hmem z).1 hz
    -- near `z` the function stays within half a turn
    have hnear : ∀ᶠ y in 𝓝 z, k * (2 * Real.pi) - Real.pi < L y ∧
        L y < k * (2 * Real.pi) + Real.pi :=
      (hLc.continuousAt.eventually_const_lt (by rw [hk]; linarith [Real.pi_pos])).and
        (hLc.continuousAt.eventually_lt_const (by rw [hk]; linarith [Real.pi_pos]))
    have hup : ∀ {y}, k * (2 * Real.pi) ≤ L y → L y < k * (2 * Real.pi) + Real.pi →
        ⌊L y / (2 * Real.pi)⌋ = k := fun h h' => by
      rw [Int.floor_eq_iff, le_div_iff₀ hpi, div_lt_iff₀ hpi]
      constructor <;> nlinarith [Real.pi_pos]
    have hdown : ∀ {y}, k * (2 * Real.pi) - Real.pi < L y → L y < k * (2 * Real.pi) →
        ⌊L y / (2 * Real.pi)⌋ = k - 1 := fun h h' => by
      rw [Int.floor_eq_iff, le_div_iff₀ hpi, div_lt_iff₀ hpi]
      push_cast
      constructor <;> nlinarith [Real.pi_pos]
    have hsin : ∀ y, Real.sin (L y) = Real.sin (L y - k * (2 * Real.pi)) := fun y =>
      (Real.sin_sub_int_mul_two_pi _ _).symm
    have hoff : ∀ {y : UniversalCover M x₀}, (f y.proj : ℂ).im ≠ 0 → y.proj ∉ f ⁻¹' {1} := by
      intro y hy h
      rw [mem_preimage, mem_singleton_iff] at h
      simp [h] at hy
    obtain ⟨h1, h2⟩ := hf z.proj hz
    rw [← map_proj_nhds hM] at h1 h2
    refine ⟨s(k - 1, k), hasse_int_adj.2 (Or.inl (by ring)), ?_, fun v hv => ?_⟩
    · filter_upwards [hnear] with y hy _
      rcases lt_or_ge (L y) (k * (2 * Real.pi)) with h | h
      · rw [hdown hy.1 h]
        exact Sym2.mem_mk_left _ _
      · rw [hup h hy.2]
        exact Sym2.mem_mk_right _ _
    · rcases Sym2.mem_iff.1 hv with rfl | rfl
      · refine (hnear.and_frequently (frequently_map.1 h2)).mono
          fun y ⟨hy, hy'⟩ => ⟨hoff hy'.ne, ?_⟩
        rw [him, hsin] at hy'
        refine hdown hy.1 ?_
        by_contra! h
        exact hy'.not_ge (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
      · refine (hnear.and_frequently (frequently_map.1 h1)).mono
          fun y ⟨hy, hy'⟩ => ⟨hoff hy'.ne', ?_⟩
        rw [him, hsin] at hy'
        refine hup ?_ hy.2
        by_contra! h
        exact hy'.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))

/-- A surface that is dual to the action on the line by winding numbers has fixed vertices and
edges for it. -/
theorem hasFixedVerticesAndEdges_windingHom [ConnectedSpace M] {f : C(M, Circle)} {x₀ : M}
    {S : Set M} (h : IsDualSurface (hasse ℤ) (windingAction f x₀) S) :
    _root_.Manifold3.HasFixedVerticesAndEdges (hasse ℤ) x₀
      (_root_.Manifold3.TreeActionSanity.windingHom f x₀) S := by
  have key : ∀ (n : Multiplicative ℤ) (v : ℤ), translation n⁻¹ v = v → n • v = v := by
    intro n v hv
    have h1 : -n.toAdd + v = v := hv
    show n.toAdd + v = v
    omega
  obtain ⟨hM, hS, hT, -, -, h1, h2⟩ := hasFixedVerticesAndEdges h
    _root_.Manifold3.TreeActionSanity.isTree_line fun g v w hvw h =>
      _root_.Manifold3.TreeActionSanity.line_not_smul_swap _ v w hvw h
  refine ⟨hM, hS, hT, fun γ => _root_.Manifold3.TreeActionSanity.line_adj_smul _,
    fun γ => _root_.Manifold3.TreeActionSanity.line_not_smul_swap _, fun a p ha => ?_,
    fun a p ha => ?_⟩
  · obtain ⟨v, hv⟩ := h1 a p ha
    refine ⟨v, fun ℓ hℓ => key _ _ ?_⟩
    rw [← map_inv]
    exact hv ℓ hℓ
  · obtain ⟨v, w, hvw, hv⟩ := h2 a p ha
    refine ⟨v, w, hvw, fun ℓ hℓ => ⟨key _ _ ?_, key _ _ ?_⟩⟩
    · rw [← map_inv]
      exact (hv ℓ hℓ).1
    · rw [← map_inv]
      exact (hv ℓ hℓ).2

/-- **An essential surface in the 3-torus.**  The torus `(S¹ × S¹) × {1}` is an essential surface
in the 3-torus, and it is dual to the action of the fundamental group on the line by the winding
number around the last factor, which fixes no vertex. -/
theorem isDualSurface_torusSlice (x : (Circle × Circle) × Circle) :
    _root_.Manifold3.IsEssentialSystem (_root_.Manifold3.torusSlice 1) ∧
      (¬ ∃ v : ℤ, ∀ g,
        windingAction (ContinuousMap.snd : C((Circle × Circle) × Circle, Circle)) x g v = v) ∧
      IsDualSurface (hasse ℤ)
        (windingAction (ContinuousMap.snd : C((Circle × Circle) × Circle, Circle)) x)
        (_root_.Manifold3.torusSlice 1) := by
  have hS : _root_.Manifold3.torusSlice 1 =
      (ContinuousMap.snd : C((Circle × Circle) × Circle, Circle)) ⁻¹' {1} := by
    ext ⟨a, b⟩
    simp [_root_.Manifold3.torusSlice]
  refine ⟨_root_.Manifold3.isEssentialSystem_torusSlice 1, ?_, ?_⟩
  · rintro ⟨v, hv⟩
    obtain ⟨γ, hγ⟩ := _root_.Manifold3.TreeActionSanity.windingHom_snd_surjective x.1 x.2
      (Multiplicative.ofAdd 1)
    have h1 : (_root_.Manifold3.TreeActionSanity.windingHom
        (ContinuousMap.snd : C((Circle × Circle) × Circle, Circle)) x γ).toAdd + v = v :=
      hv (MulOpposite.op γ)
    rw [hγ] at h1
    have h2 : (1 : ℤ) + v = v := h1
    omega
  · have hsub := (_root_.Manifold3.isEssentialSystem_torusSlice 1).1
    have hside := (_root_.Manifold3.isEssentialSystem_torusSlice 1).2.2.1
    rw [hS] at hsub hside ⊢
    refine isDualSurface_preimage_one
      (TopManifold.isTopologicalManifold_prod_circle _root_.Manifold3.exists_chart_torus_plane)
      _ _ hsub hside ?_
    rintro ⟨a, b⟩ (rfl : b = 1)
    have ht : ∀ s : ℝ, Tendsto (fun t : ℝ => (a, Circle.exp (s * t))) (𝓝[>] 0) (𝓝 (a, 1)) := by
      intro s
      have h1 : Continuous fun t : ℝ => (a, Circle.exp (s * t)) := by fun_prop
      have h2 := h1.tendsto 0
      simp only [mul_zero, Circle.exp_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < Real.sin t := by
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
      exact Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    refine ⟨(ht 1).frequently (Eventually.frequently ?_),
      (ht (-1)).frequently (Eventually.frequently ?_)⟩
    · filter_upwards [hlt] with t h
      simpa [Complex.exp_ofReal_mul_I_im] using h
    · filter_upwards [hlt] with t h
      show ((Circle.exp (-1 * t) : Circle) : ℂ).im < 0
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, neg_one_mul, Real.sin_neg]
      linarith

/-- **Non-example.**  In the 3-torus neither the empty surface nor the torus `(S¹ × {w}) × S¹` is
dual to the action on the line by the winding number around the last factor. -/
theorem not_isDualSurface_windingAction {x : Circle × Circle} {w : Circle} (hx : x.2 ≠ w)
    (z : Circle) :
    ¬ IsDualSurface (hasse ℤ)
        (windingAction (ContinuousMap.snd : C((Circle × Circle) × Circle, Circle)) (x, z)) ∅ ∧
      ¬ IsDualSurface (hasse ℤ)
        (windingAction (ContinuousMap.snd : C((Circle × Circle) × Circle, Circle)) (x, z))
        (((univ : Set Circle) ×ˢ ({w} : Set Circle)) ×ˢ (univ : Set Circle)) :=
  ⟨fun h => _root_.Manifold3.TreeActionSanity.not_hasFixedVerticesAndEdges_empty_windingHom_snd x z
      (hasFixedVerticesAndEdges_windingHom h),
    fun h => _root_.Manifold3.TreeActionSanity.not_hasFixedVerticesAndEdges_torus_fst hx z
      (hasFixedVerticesAndEdges_windingHom h)⟩

end Fibre

end Published.Manifold3.DualSurfaceSanity
