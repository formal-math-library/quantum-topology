import Canon.Lemmas.Manifold.KleinBottle
import Canon.Lemmas.Manifold.Orientation.OfManifoldOrientation
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.SingularCohomology.Compare
import Canon.Lemmas.SingularCohomology.KroneckerTwo
import Canon.Lemmas.Manifold.SphereHalfPlane
import Canon.Skein.Foam.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

section FoamSanity

open Set Topology Polynomial CategoryTheory
open scoped Manifold ContDiff TensorProduct Simplicial

namespace PreFoam

variable (U : PreFoam)

/-- Two points of `U'` have the same image in `U` iff they are equal or glued. -/
theorem proj_eq_proj_iff {x y : U.S} : U.proj x = U.proj y ↔ x = y ∨ U.Rel x y := by
  constructor
  · intro h
    suffices key : ∀ a b, Relation.EqvGen U.Rel a b → a = b ∨ U.Rel a b from
      key _ _ (Quot.eqvGen_exact h)
    intro a b hab
    induction hab with
    | rel a b hab => exact Or.inr hab
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | ⟨ha, hb, hab⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hb, ha, hab.symm⟩
    | trans a b c _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ⟨ha, hb, hab⟩
      · exact ih₂
      · rcases ih₂ with rfl | ⟨_, hc, hbc⟩
        · exact Or.inr ⟨ha, hb, hab⟩
        · exact Or.inr ⟨ha, hc, hab.trans hbc⟩
  · rintro (rfl | h)
    · rfl
    · exact Quot.sound h

/-- A point with the same image as a boundary point is a boundary point glued to it. -/
theorem exists_glue_of_proj_eq {x : U.Boundary} {y : U.S} (h : U.proj y = U.proj x) :
    ∃ hy : y ∈ (𝓡∂ 2).boundary U.S, U.glue ⟨y, hy⟩ = U.glue x := by
  rcases (U.proj_eq_proj_iff).1 h with rfl | ⟨hy, _, hyx⟩
  · exact ⟨x.2, rfl⟩
  · exact ⟨hy, hyx⟩

/-- The Y-shape: every point of a singular circle of `U` is the image of exactly three points of
`U'`.
Catalogue: qt-def-pre-foam. -/
theorem card_proj_preimage (x : U.Boundary) : Nat.card {y : U.S // U.proj y = U.proj x} = 3 := by
  rw [← U.card_fiber (U.glue x)]
  exact Nat.card_congr
    { toFun := fun y => ⟨⟨y.1, (U.exists_glue_of_proj_eq y.2).1⟩,
        (U.exists_glue_of_proj_eq y.2).2⟩
      invFun := fun z => ⟨z.1.1, (U.proj_eq_proj_iff).2 (Or.inr ⟨z.1.2, x.2, z.2⟩)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The cyclic order at a singular circle is a `3`-cycle: it has no `2`-cycle.
Catalogue: qt-def-pre-foam. -/
theorem next_next_ne (a : ConnectedComponents U.Boundary) : U.next (U.next a) ≠ a := by
  intro h
  have := U.next_next_next a
  rw [h] at this
  exact U.next_ne a this

/-- The cyclic order runs through the three annuli at one singular circle: boundary points glued
to one singular point lie on boundary circles in one orbit of `next`. A cyclic order mixing the
annuli of two singular circles fails this.
Catalogue: qt-def-pre-foam. -/
theorem mk_mem_orbit_next_of_glue_eq {x y : U.Boundary} (h : U.glue x = U.glue y) :
    ConnectedComponents.mk y = ConnectedComponents.mk x ∨
      ConnectedComponents.mk y = U.next (ConnectedComponents.mk x) ∨
      ConnectedComponents.mk y = U.next (U.next (ConnectedComponents.mk x)) := by
  obtain ⟨x₁, h₁, m₁⟩ := U.next_glue x
  obtain ⟨x₂, h₂, m₂⟩ := U.next_glue x₁
  have h01 : x ≠ x₁ := fun e => U.next_ne (ConnectedComponents.mk x) (by rw [← m₁, ← e])
  have h12 : x₁ ≠ x₂ := fun e => U.next_ne (ConnectedComponents.mk x₁) (by rw [← m₂, ← e])
  have h02 : x ≠ x₂ := fun e =>
    U.next_next_ne (ConnectedComponents.mk x) (by rw [← m₁, ← m₂, ← e])
  have hF : (U.glue ⁻¹' {U.glue x}).ncard = 3 := by
    rw [← Nat.card_coe_set_eq]
    exact U.card_fiber _
  have hfin : (U.glue ⁻¹' {U.glue x}).Finite := Set.finite_of_ncard_ne_zero (by rw [hF]; norm_num)
  have hsub : ({x, x₁, x₂} : Set U.Boundary) ⊆ U.glue ⁻¹' {U.glue x} := by
    rintro z (rfl | rfl | rfl)
    · rfl
    · exact h₁
    · exact h₂.trans h₁
  have hc : ({x, x₁, x₂} : Set U.Boundary).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [h01, h02]), Set.ncard_pair h12]
  have hy : y ∈ ({x, x₁, x₂} : Set U.Boundary) := by
    rw [Set.eq_of_subset_of_ncard_le hsub (by rw [hF, hc]) hfin]
    exact h.symm
  rcases hy with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl m₁)
  · exact Or.inr (Or.inr (by rw [m₂, m₁]))

/-- The empty pre-foam (no facets, no singular circles). -/
noncomputable def emptyPreFoam : PreFoam :=
  letI : ChartedSpace (EuclideanHalfSpace 2) (Fin 0) := ChartedSpace.empty _ _
  { S := Fin 0
    chartedSpace := ChartedSpace.empty _ _
    orientable := ⟨⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩⟩
    Y := Fin 0
    chartedSpaceY := ChartedSpace.empty _ _
    glue := fun x => isEmptyElim x.1
    continuous_glue := continuous_of_discreteTopology
    contMDiffAt_glueCurve := fun x => isEmptyElim x.1
    mfderiv_glueCurve_ne := fun x => isEmptyElim x.1
    card_fiber := fun y => isEmptyElim y
    injOn_circle := fun x => isEmptyElim x.1
    image_circle := fun x => isEmptyElim x.1
    next := Equiv.refl _
    next_ne := fun a => by
      obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe a; exact isEmptyElim x.1
    next_next_next := fun _ => rfl
    next_glue := fun x => isEmptyElim x.1
    dots := fun _ => 0 }

theorem emptyPreFoam_dots : emptyPreFoam.dots = fun _ => 0 := rfl

instance : IsEmpty emptyPreFoam.S := inferInstanceAs (IsEmpty (Fin 0))

instance : IsEmpty (ConnectedComponents emptyPreFoam.S) :=
  ⟨fun a => by obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe a; exact isEmptyElim x⟩

/-- The empty surface with nothing glued is a pre-foam.
Catalogue: qt-def-pre-foam. -/
theorem exists_isEmpty : ∃ U : PreFoam, IsEmpty U.S :=
  ⟨emptyPreFoam, inferInstanceAs (IsEmpty (Fin 0))⟩

/-- The left end `1` or `1/2` of a chart window `(a, a + 1)` on the unit circle. -/
noncomputable def torusWindow (b : Bool) : ℝ := if b then 1 / 2 else 1

/-- Chart windows start at `1/2` or later. -/
theorem half_le_torusWindow (b : Bool) : 1 / 2 ≤ torusWindow b := by
  cases b <;> norm_num [torusWindow]

/-- The flat torus `ℝ² / ℤ²`. -/
abbrev FlatTorus : Type := UnitAddCircle × UnitAddCircle

/-- The right half-plane `{u > 0}` of `ℝ × ℝ` as an open subset of the half-space. -/
noncomputable def halfPlaneChart : OpenPartialHomeomorph (ℝ × ℝ) (EuclideanHalfSpace 2) where
  toFun p := ⟨WithLp.toLp 2 ![max p.1 0, p.2], by simp⟩
  invFun x := (x.1 0, x.1 1)
  source := {p | 0 < p.1}
  target := {x | 0 < x.1 0}
  map_source' p hp := by simpa using hp
  map_target' x hx := hx
  left_inv' p hp := by
    have : (0 : ℝ) < p.1 := hp
    simp [max_eq_left this.le]
  right_inv' x hx := by
    have h0 : (0 : ℝ) < x.1 0 := hx
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [max_eq_left h0.le]
  open_source := isOpen_lt continuous_const continuous_fst
  open_target := isOpen_lt continuous_const
    ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)
  continuousOn_toFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_fst.max continuous_const
      · exact continuous_snd)
  continuousOn_invFun := Continuous.continuousOn
    (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val).prodMk
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val))

/-- The chart of the flat torus on the window `(a, a + 1) × (b, b + 1)`. -/
noncomputable def torusChart (c : Bool × Bool) :
    OpenPartialHomeomorph FlatTorus (EuclideanHalfSpace 2) :=
  ((AddCircle.openPartialHomeomorphCoe (1 : ℝ) (torusWindow c.1)).symm.prod
    (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (torusWindow c.2)).symm).trans halfPlaneChart

/-- The window used at a point of the circle (avoiding the point `1 = 0`). -/
noncomputable def torusPick (t : UnitAddCircle) : Bool := by
  classical exact decide (t = ((1 : ℝ) : UnitAddCircle))

/-- A point of the circle avoids the end of its chosen window. -/
theorem ne_torusWindow_torusPick (t : UnitAddCircle) :
    t ≠ ((torusWindow (torusPick t) : ℝ) : UnitAddCircle) := by
  classical
  by_cases h : t = ((1 : ℝ) : UnitAddCircle)
  · have hp : torusPick t = true := by simp [torusPick, h]
    rw [hp, h, torusWindow, if_pos rfl]
    intro h'
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 1 / 2)
      (x := 1) (y := 1 / 2) (by norm_num) (by norm_num)).1 h'
    norm_num at this
  · have hp : torusPick t = false := by simp [torusPick, h]
    rw [hp, torusWindow, if_neg Bool.false_ne_true]
    exact h

/-- The source of a torus chart. -/
theorem mem_torusChart_source {c : Bool × Bool} {q : FlatTorus}
    (h1 : q.1 ≠ ((torusWindow c.1 : ℝ) : UnitAddCircle))
    (h2 : q.2 ≠ ((torusWindow c.2 : ℝ) : UnitAddCircle)) : q ∈ (torusChart c).source := by
  simp only [torusChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source,
    OpenPartialHomeomorph.symm_source, AddCircle.openPartialHomeomorphCoe_target]
  refine ⟨⟨h1, h2⟩, ?_⟩
  show 0 < (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (torusWindow c.1)).symm q.1
  have := (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (torusWindow c.1)).map_target
    (x := q.1) h1
  exact lt_trans (by linarith [half_le_torusWindow c.1]) this.1

/-- The flat torus as a surface charted on the half-plane. -/
noncomputable instance : ChartedSpace (EuclideanHalfSpace 2) FlatTorus where
  atlas := Set.range torusChart
  chartAt q := torusChart (torusPick q.1, torusPick q.2)
  mem_chart_source _ := mem_torusChart_source (ne_torusWindow_torusPick _)
    (ne_torusWindow_torusPick _)
  chart_mem_atlas _ := ⟨_, rfl⟩

/-- The circle chart reads `u` as `toIcoMod 1 a u`. -/
theorem circle_symm_coe (a u : ℝ) :
    (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm (u : UnitAddCircle) =
      toIcoMod one_pos a u := rfl

/-- The transition maps of the flat torus are locally translations. -/
theorem torusChart_transition_eventuallyEq (i j : Bool × Bool) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (𝓡∂ 2).symm ⁻¹' ((torusChart i).symm ≫ₕ torusChart j).source ∩ range (𝓡∂ 2)) :
    ∃ c, ((𝓡∂ 2) ∘ ((torusChart i).symm ≫ₕ torusChart j) ∘ (𝓡∂ 2).symm) =ᶠ[𝓝 x]
      fun y => y + c := by
  obtain ⟨⟨hxt, hxs⟩, -⟩ := hx
  have hx0 : 0 < x 0 := by
    have h : 0 < max (x 0) 0 := hxt.1
    exact (lt_max_iff.1 h).resolve_right (lt_irrefl 0)
  have h1 : ((max (x 0) 0 : ℝ) : UnitAddCircle) ≠ ((torusWindow j.1 : ℝ) : UnitAddCircle) :=
    hxs.1.1
  have h2 : ((x 1 : ℝ) : UnitAddCircle) ≠ ((torusWindow j.2 : ℝ) : UnitAddCircle) := hxs.1.2
  rw [max_eq_left hx0.le] at h1
  have e0 := eventuallyEq_toIcoDiv_nhds one_pos (torusWindow j.1)
    (AddCommGroup.not_modEq_iff_ne_mod_zmultiples.mpr h1)
  have e1 := eventuallyEq_toIcoDiv_nhds one_pos (torusWindow j.2)
    (AddCommGroup.not_modEq_iff_ne_mod_zmultiples.mpr h2)
  have c0 : Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin 2) => y 0) (𝓝 x) (𝓝 (x 0)) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.tendsto x
  have c1 : Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin 2) => y 1) (𝓝 x) (𝓝 (x 1)) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.tendsto x
  refine ⟨WithLp.toLp 2 ![-(toIcoDiv one_pos (torusWindow j.1) (x 0) : ℝ),
    -(toIcoDiv one_pos (torusWindow j.2) (x 1) : ℝ)], ?_⟩
  filter_upwards [c0.eventually e0, c1.eventually e1, c0.eventually (lt_mem_nhds hx0)]
    with y hy0 hy1 hpos
  change (WithLp.toLp 2 ![max (toIcoMod one_pos (torusWindow j.1) (max (y 0) 0)) 0,
    toIcoMod one_pos (torusWindow j.2) (y 1)] : EuclideanSpace ℝ (Fin 2)) = _
  have hm : 0 ≤ toIcoMod one_pos (torusWindow j.1) (y 0) :=
    le_trans (by linarith [half_le_torusWindow j.1]) (left_le_toIcoMod _ _ _)
  rw [max_eq_left hpos.le, max_eq_left hm, ← self_sub_toIcoDiv_zsmul,
    ← self_sub_toIcoDiv_zsmul, hy0, hy1]
  ext k
  fin_cases k <;> simp [sub_eq_add_neg]

/-- The flat torus is a smooth surface. -/
instance : IsManifold (𝓡∂ 2) ∞ FlatTorus :=
  isManifold_of_contDiffOn _ _ _ fun e e' he he' => by
    obtain ⟨i, rfl⟩ := he
    obtain ⟨j, rfl⟩ := he'
    intro x hx
    obtain ⟨c, hc⟩ := torusChart_transition_eventuallyEq i j hx
    exact ((contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq hc).contDiffWithinAt

/-- The change of charts of the flat torus has derivative the identity. -/
theorem tangentCoordChange_flatTorus {x y z : FlatTorus}
    (hx : z ∈ (chartAt (EuclideanHalfSpace 2) x).source)
    (hy : z ∈ (chartAt (EuclideanHalfSpace 2) y).source) :
    tangentCoordChange (𝓡∂ 2) x y z = ContinuousLinearMap.id ℝ _ := by
  have hp : extChartAt (𝓡∂ 2) x z ∈ (𝓡∂ 2).symm ⁻¹'
      ((chartAt (EuclideanHalfSpace 2) x).symm ≫ₕ chartAt (EuclideanHalfSpace 2) y).source ∩
        range (𝓡∂ 2) := by
    refine ⟨?_, mem_range_self _⟩
    simp only [extChartAt_coe, Function.comp_apply, ModelWithCorners.left_inv, mem_preimage,
      OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact ⟨(chartAt _ x).map_source hx, by rw [mem_preimage, (chartAt _ x).left_inv hx]; exact hy⟩
  obtain ⟨c, hc⟩ := torusChart_transition_eventuallyEq (torusPick x.1, torusPick x.2)
    (torusPick y.1, torusPick y.2) hp
  rw [tangentCoordChange_def]
  exact (((hasFDerivAt_id _).add_const c).hasFDerivWithinAt.congr_of_eventuallyEq
    (hc.filter_mono nhdsWithin_le_nhds) hc.eq_of_nhds).fderivWithin
    ((𝓡∂ 2).uniqueDiffOn _ hp.2)

/-- The derivative of a chart of the flat torus is the identity. -/
theorem mfderiv_extChartAt_flatTorus {x y : FlatTorus}
    (hy : y ∈ (chartAt (EuclideanHalfSpace 2) x).source) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) x) y =
      ContinuousLinearMap.id ℝ _ := by
  rw [(mdifferentiableAt_extChartAt hy).mfderiv]
  have h := tangentCoordChange_flatTorus (mem_chart_source _ y) hy
  rw [tangentCoordChange_def] at h
  exact h

/-- The orientation of the flat torus by its charts. -/
noncomputable def flatTorusOrientation : ManifoldOrientation (𝓡∂ 2) FlatTorus where
  toFun _ := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
  eventually_det_pos x := by
    filter_upwards [chart_source_mem_nhds (EuclideanHalfSpace 2) x] with y hy b b' hb hb'
    rw [mfderiv_extChartAt_flatTorus hy]
    exact (Module.Basis.orientation_eq_iff_det_pos b b').1 (hb.trans hb'.symm)

/-- The flat torus has no boundary. -/
theorem boundary_flatTorus : (𝓡∂ 2).boundary FlatTorus = ∅ := by
  rw [← ModelWithCorners.compl_interior, Set.compl_empty_iff]
  refine eq_univ_of_forall fun q => ?_
  show extChartAt (𝓡∂ 2) q q ∈ interior (range (𝓡∂ 2))
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  show 0 < max ((AddCircle.openPartialHomeomorphCoe (1 : ℝ)
    (torusWindow (torusPick q.1))).symm q.1) 0
  have h := (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (torusWindow (torusPick q.1))).map_target
    (x := q.1) (ne_torusWindow_torusPick q.1)
  exact lt_max_of_lt_left (lt_trans (by linarith [half_le_torusWindow (torusPick q.1)]) h.1)

/-- No point of the flat torus is a boundary point. -/
theorem not_mem_boundary_flatTorus (q : FlatTorus) : q ∉ (𝓡∂ 2).boundary FlatTorus := by
  rw [boundary_flatTorus]
  exact Set.notMem_empty q

/-- No point of `T ⊔ T` is a boundary point. -/
theorem not_mem_boundary_twoTori (q : FlatTorus ⊕ FlatTorus) :
    q ∉ (𝓡∂ 2).boundary (FlatTorus ⊕ FlatTorus) := by
  rw [ModelWithCorners.boundary_disjointUnion, boundary_flatTorus]
  simp

/-- The flat torus has empty boundary. -/
instance : IsEmpty ((𝓡∂ 2).boundary FlatTorus) := ⟨fun x => not_mem_boundary_flatTorus x.1 x.2⟩

/-- `T ⊔ T` has empty boundary. -/
instance : IsEmpty ((𝓡∂ 2).boundary (FlatTorus ⊕ FlatTorus)) :=
  ⟨fun x => not_mem_boundary_twoTori x.1 x.2⟩

/-- The derivative of a chart of `T ⊔ T` at a point of the first copy. -/
theorem mfderiv_extChartAt_inl {x y : FlatTorus}
    (hy : y ∈ (chartAt (EuclideanHalfSpace 2) x).source) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (extChartAt (𝓡∂ 2) (Sum.inl x : FlatTorus ⊕ FlatTorus)) (Sum.inl y) =
      ContinuousLinearMap.id ℝ _ := by
  have hy' : (Sum.inl y : FlatTorus ⊕ FlatTorus) ∈
      (chartAt (EuclideanHalfSpace 2) (Sum.inl x : FlatTorus ⊕ FlatTorus)).source := by
    rw [ChartedSpace.sum_chartAt_inl, OpenPartialHomeomorph.lift_openEmbedding_source]
    exact ⟨y, hy, rfl⟩
  rw [(mdifferentiableAt_extChartAt hy').mfderiv]
  have h := tangentCoordChange_flatTorus (mem_chart_source _ y) hy
  rw [tangentCoordChange_def] at h
  have hf : writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (Sum.inl y)
      (extChartAt (𝓡∂ 2) (Sum.inl x : FlatTorus ⊕ FlatTorus)) =
      extChartAt (𝓡∂ 2) x ∘ (extChartAt (𝓡∂ 2) y).symm := by
    funext v
    simp [writtenInExtChartAt, chartAt_self_eq, ChartedSpace.sum_chartAt_inl,
      OpenPartialHomeomorph.lift_openEmbedding_symm,
      Sum.inl_injective.extend_apply]
  have hpt : extChartAt (𝓡∂ 2) (Sum.inl y : FlatTorus ⊕ FlatTorus) (Sum.inl y) =
      extChartAt (𝓡∂ 2) y y := by
    simp
  rw [hf, hpt]
  exact h

/-- The derivative of a chart of `T ⊔ T` at a point of the second copy. -/
theorem mfderiv_extChartAt_inr {x y : FlatTorus}
    (hy : y ∈ (chartAt (EuclideanHalfSpace 2) x).source) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (extChartAt (𝓡∂ 2) (Sum.inr x : FlatTorus ⊕ FlatTorus)) (Sum.inr y) =
      ContinuousLinearMap.id ℝ _ := by
  have hy' : (Sum.inr y : FlatTorus ⊕ FlatTorus) ∈
      (chartAt (EuclideanHalfSpace 2) (Sum.inr x : FlatTorus ⊕ FlatTorus)).source := by
    rw [ChartedSpace.sum_chartAt_inr, OpenPartialHomeomorph.lift_openEmbedding_source]
    exact ⟨y, hy, rfl⟩
  rw [(mdifferentiableAt_extChartAt hy').mfderiv]
  have h := tangentCoordChange_flatTorus (mem_chart_source _ y) hy
  rw [tangentCoordChange_def] at h
  have hf : writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (Sum.inr y)
      (extChartAt (𝓡∂ 2) (Sum.inr x : FlatTorus ⊕ FlatTorus)) =
      extChartAt (𝓡∂ 2) x ∘ (extChartAt (𝓡∂ 2) y).symm := by
    funext v
    simp [writtenInExtChartAt, chartAt_self_eq, ChartedSpace.sum_chartAt_inr,
      OpenPartialHomeomorph.lift_openEmbedding_symm,
      Sum.inr_injective.extend_apply]
  have hpt : extChartAt (𝓡∂ 2) (Sum.inr y : FlatTorus ⊕ FlatTorus) (Sum.inr y) =
      extChartAt (𝓡∂ 2) y y := by
    simp
  rw [hf, hpt]
  exact h

/-- The orientation of `T ⊔ T` by the charts of both copies. -/
noncomputable def twoToriOrientation : ManifoldOrientation (𝓡∂ 2) (FlatTorus ⊕ FlatTorus) where
  toFun _ := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
  eventually_det_pos x := by
    filter_upwards [chart_source_mem_nhds (EuclideanHalfSpace 2) x] with p hp b b' hb hb'
    rcases x with x | x
    · rw [ChartedSpace.sum_chartAt_inl, OpenPartialHomeomorph.lift_openEmbedding_source] at hp
      obtain ⟨y, hy, rfl⟩ := hp
      rw [mfderiv_extChartAt_inl hy]
      exact (Module.Basis.orientation_eq_iff_det_pos b b').1 (hb.trans hb'.symm)
    · rw [ChartedSpace.sum_chartAt_inr, OpenPartialHomeomorph.lift_openEmbedding_source] at hp
      obtain ⟨y, hy, rfl⟩ := hp
      rw [mfderiv_extChartAt_inr hy]
      exact (Module.Basis.orientation_eq_iff_det_pos b b').1 (hb.trans hb'.symm)

/-- A closed pre-foam: the flat torus `T²` (one facet of genus `1`, no singular circle) carrying
`d` dots. -/
noncomputable def torusPreFoam (d : ℕ) : PreFoam where
  S := FlatTorus
  orientable := ⟨flatTorusOrientation⟩
  Y := Empty
  chartedSpaceY := ChartedSpace.empty _ _
  glue := isEmptyElim
  continuous_glue := continuous_def.2 fun s _ => by
    rw [Set.eq_empty_of_isEmpty (isEmptyElim ⁻¹' s)]; exact isOpen_empty
  contMDiffAt_glueCurve x := isEmptyElim x
  mfderiv_glueCurve_ne x := isEmptyElim x
  card_fiber y := y.elim
  injOn_circle x := isEmptyElim x
  image_circle x := isEmptyElim x
  next := Equiv.refl _
  next_ne a := by obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe a; exact isEmptyElim x
  next_next_next _ := rfl
  next_glue x := isEmptyElim x
  dots _ := d

/-- The dot count on `T ⊔ T` is locally constant. -/
theorem continuous_twoToriDots (d e : ℕ) :
    Continuous (Sum.elim (fun _ => d) (fun _ => e) : FlatTorus ⊕ FlatTorus → ℕ) :=
  continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩

/-- A closed pre-foam with two facets: two flat tori carrying `d` and `e` dots. -/
noncomputable def twoToriPreFoam (d e : ℕ) : PreFoam where
  S := FlatTorus ⊕ FlatTorus
  orientable := ⟨twoToriOrientation⟩
  Y := Empty
  chartedSpaceY := ChartedSpace.empty _ _
  glue := isEmptyElim
  continuous_glue := continuous_def.2 fun s _ => by
    rw [Set.eq_empty_of_isEmpty (isEmptyElim ⁻¹' s)]; exact isOpen_empty
  contMDiffAt_glueCurve x := isEmptyElim x
  mfderiv_glueCurve_ne x := isEmptyElim x
  card_fiber y := y.elim
  injOn_circle x := isEmptyElim x
  image_circle x := isEmptyElim x
  next := Equiv.refl _
  next_ne a := by obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe a; exact isEmptyElim x
  next_next_next _ := rfl
  next_glue x := isEmptyElim x
  dots := (continuous_twoToriDots d e).connectedComponentsLift

/-- Instance: the dotted torus `T²` is included in `T² ⊔ T²` as the first of its two facets,
with its `d` dots. -/
noncomputable def torusInclusion (d e : ℕ) : Inclusion (torusPreFoam d) (twoToriPreFoam d e) where
  toFun := Sum.inl
  isOpenEmbedding := IsOpenEmbedding.inl
  mem_boundary_iff x := iff_of_false (not_mem_boundary_flatTorus x) (not_mem_boundary_twoTori _)
  glue_iff x := (not_mem_boundary_flatTorus x.1 x.2).elim
  next_iff x := (not_mem_boundary_flatTorus x.1 x.2).elim
  dots_eq x := (continuous_twoToriDots d e).connectedComponentsLift_apply_coe (Sum.inl x)

/-- Instance: the torus with one dot is the first facet of the pre-foam `T² ⊔ T²` whose facets
carry one and two dots.
Catalogue: qt-def-isomorphism-of-pre-foams. -/
noncomputable def torusInclusionOneTwo : Inclusion (torusPreFoam 1) (twoToriPreFoam 1 2) :=
  torusInclusion 1 2

/-- The inclusion `T² → T² ⊔ T²` is proper: it misses the second facet, so it is not an
isomorphism of pre-foams.
Catalogue: qt-def-isomorphism-of-pre-foams. -/
theorem torusInclusion_not_surjective (d e : ℕ) :
    ¬ Function.Surjective (torusInclusion d e).toFun := fun h => by
  obtain ⟨x, hx⟩ := h (Sum.inr 0)
  exact Sum.inl_ne_inr hx

/-- A boundary circle lies on the facet of its annulus. -/
theorem annulusFacet_mk (x : U.Boundary) :
    U.annulusFacet (ConnectedComponents.mk x) = ConnectedComponents.mk (x : U.S) := by
  simp [annulusFacet]

/-- A singular circle lies in the facets of its three annuli: the image in `U` of the boundary
circle through `y` is contained in the facet of every annulus glued to it.
Catalogue: qt-def-facet. -/
theorem image_circle_subset_facet {x y : U.Boundary} (h : U.glue x = U.glue y) :
    U.proj '' ((Subtype.val : U.Boundary → U.S) ''
        {z | ConnectedComponents.mk z = ConnectedComponents.mk y}) ⊆
      U.facet (U.annulusFacet (ConnectedComponents.mk x)) := by
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  obtain ⟨w', hw', hg⟩ : U.glue w ∈ U.glue '' {z | ConnectedComponents.mk z =
      ConnectedComponents.mk x} := by
    rw [U.image_circle x y h]; exact ⟨w, hw, rfl⟩
  refine ⟨w', ?_, Quot.sound ⟨w'.2, w.2, hg⟩⟩
  change ConnectedComponents.mk (w' : U.S) = _
  rw [← annulusFacet_mk]
  exact congrArg _ hw'

/-- Distinct facets meet only in singular circles.
Catalogue: qt-def-facet. -/
theorem facet_inter_subset {i j : ConnectedComponents U.S} (hij : i ≠ j) :
    U.facet i ∩ U.facet j ⊆ ⋃ c, U.singularCircle c := by
  rintro _ ⟨⟨x, rfl, rfl⟩, ⟨y, hyj, hxy⟩⟩
  rcases (U.proj_eq_proj_iff).1 hxy with rfl | ⟨hb, -, -⟩
  · exact absurd hyj hij
  · exact mem_iUnion.2 ⟨_, y, ⟨hb, rfl⟩, hxy⟩

/-- Distinct singular circles are disjoint.
Catalogue: qt-def-singular-circle. -/
theorem singularCircle_disjoint {c c' : ConnectedComponents U.Y} (h : c ≠ c') :
    Disjoint (U.singularCircle c) (U.singularCircle c') := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, ⟨hx, rfl⟩, rfl⟩ ⟨y, ⟨hy, hyc⟩, hxy⟩
  rcases (U.proj_eq_proj_iff).1 hxy with rfl | ⟨_, _, hyx⟩
  · exact h hyc
  · exact h (by rw [← hyc]; exact congrArg ConnectedComponents.mk hyx.symm)

/-- Every singular circle is nonempty.
Catalogue: qt-def-singular-circle. -/
theorem singularCircle_nonempty (c : ConnectedComponents U.Y) : (U.singularCircle c).Nonempty := by
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨⟨x, hx⟩⟩ := (Nat.card_pos_iff.1 (by rw [U.card_fiber]; norm_num :
    0 < Nat.card (U.glue ⁻¹' {y}))).1
  exact ⟨U.proj x, x, ⟨x.2, congrArg ConnectedComponents.mk hx⟩, rfl⟩

/-- Every pre-foam is isomorphic to itself.
Catalogue: qt-def-isomorphism-of-pre-foams. -/
theorem isomorphic_refl : U.Isomorphic U :=
  ⟨{ toFun := id
     isOpenEmbedding := IsOpenEmbedding.id
     mem_boundary_iff := fun _ => Iff.rfl
     glue_iff := fun x y x' y' hx hy => by
       rw [show x' = x from Subtype.ext hx, show y' = y from Subtype.ext hy]
     next_iff := fun x y x' y' hx hy => by
       rw [show x' = x from Subtype.ext hx, show y' = y from Subtype.ext hy]
     dots_eq := fun _ => rfl
     surjective := Function.surjective_id }⟩

/-- Isomorphisms match dots: the identity of `U'` is an isomorphism from `U` to `U` with the dots
`d` only if `d` is the dots of `U`.
Catalogue: qt-def-isomorphism-of-pre-foams. -/
theorem Iso.dots_eq_of_id {d : ConnectedComponents U.S → ℕ} (e : U.Iso { U with dots := d })
    (he : ∀ x, e.toFun x = x) : d = U.dots := by
  funext i
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe i
  have := e.dots_eq x
  rw [he] at this
  exact this

/-- The empty pre-foam has Euler characteristic `0`.
Catalogue: qt-def-euler-characteristic. -/
theorem eulerChar_empty : emptyPreFoam.eulerChar = 0 := by
  have hE : IsEmpty emptyPreFoam.Space := ⟨fun q => Quot.inductionOn q fun x => isEmptyElim x⟩
  have hsub : ∀ n, Subsingleton ((TopCat.of emptyPreFoam.Space).singularCohomology ℤ n) := by
    intro n
    have : IsEmpty ((TopCat.toSSet.obj (TopCat.of emptyPreFoam.Space)) _⦋n⦌) :=
      ⟨fun σ => hE.false ((TopCat.toSSetObjEquiv _ _ σ) (Classical.arbitrary _))⟩
    constructor
    intro a b
    induction a using QuotientAddGroup.induction_on
    induction b using QuotientAddGroup.induction_on
    exact congrArg _ (Subtype.ext (funext fun σ => isEmptyElim σ))
  have := hsub 0; have := hsub 1; have := hsub 2
  simp [eulerChar, Module.finrank_zero_of_subsingleton, emptyPreFoam_dots]

/-- Each dot, punctured out, lowers the Euler characteristic by one.
Catalogue: qt-def-euler-characteristic. -/
theorem eulerChar_withDots (d : ConnectedComponents U.S → ℕ) :
    ({ U with dots := d } : PreFoam).eulerChar =
      U.eulerChar + ∑ᶠ i, (U.dots i : ℤ) - ∑ᶠ i, (d i : ℤ) := by
  show (∑ n ∈ Finset.range 3, (-1) ^ n *
      (Module.finrank ℤ ((TopCat.of U.Space).singularCohomology ℤ n) : ℤ)) - ∑ᶠ i, (d i : ℤ) = _
  simp only [eulerChar]
  ring

/-- Theta foams: `θ(a, b, c) ≅ θ(b, c, a)` (hence `≅ θ(c, a, b)`).
Catalogue: qt-def-theta-foam. -/
theorem IsTheta.rotate {a b c : ℕ} (h : U.IsTheta a b c) : U.IsTheta b c a := by
  obtain ⟨e, he, hf, hn, hd, ha, hb, hc⟩ := h
  exact ⟨e ∘ (Equiv.addRight (1 : Fin 3)), he.comp (Equiv.addRight 1).bijective,
    hf.comp (Equiv.addRight 1).bijective, fun k => hn (k + 1), hd, hb, hc, ha⟩

/-- The cyclic order is part of a theta-foam: no pre-foam is both `θ(0, 1, 2)` and `θ(0, 2, 1)`.
Catalogue: qt-def-theta-foam. -/
theorem not_isTheta_012_and_021 : ¬ (U.IsTheta 0 1 2 ∧ U.IsTheta 0 2 1) := by
  rintro ⟨⟨e, he, -, hn, -, h0, h1, h2⟩, ⟨e', -, -, hn', -, h0', h1', -⟩⟩
  have hg : ∀ k : Fin 3, U.dots (U.annulusFacet (e k)) = k := by
    intro k; fin_cases k <;> assumption
  have hk : ∀ j k, e k = e' j → (k : ℕ) = U.dots (U.annulusFacet (e' j)) :=
    fun j k h => by rw [← h, hg]
  obtain ⟨k₀, hk₀⟩ := he.2 (e' 0)
  obtain ⟨k₁, hk₁⟩ := he.2 (e' 1)
  have e0 : k₀ = 0 := Fin.ext (by rw [hk 0 k₀ hk₀, h0']; rfl)
  have e1 : k₁ = 2 := Fin.ext (by rw [hk 1 k₁ hk₁, h1']; rfl)
  subst e0 e1
  have := hn' 0
  rw [← hk₀, hn 0] at this
  exact absurd (he.1 (this.trans hk₁.symm)) (by decide)

/-- Rule (4): `F(θ(0, 1, 2)) = 1`.
Catalogue: qt-def-pre-foam-evaluation. -/
theorem hasEvaluation_theta_012 (h : U.IsTheta 0 1 2) : U.HasEvaluation 1 := by
  simpa [thetaValue] using HasEvaluation.theta h

/-- Rule (4): `F(θ(2, 1, 0)) = -1`.
Catalogue: qt-def-pre-foam-evaluation. -/
theorem hasEvaluation_theta_210 (h : U.IsTheta 2 1 0) : U.HasEvaluation (-1) := by
  simpa [thetaValue] using HasEvaluation.theta h

/-- Rule (4): `F(θ(1, 1, 1)) = 0`.
Catalogue: qt-def-pre-foam-evaluation. -/
theorem hasEvaluation_theta_111 (h : U.IsTheta 1 1 1) : U.HasEvaluation 0 := by
  simpa [thetaValue] using HasEvaluation.theta h

/-- The empty pre-foam evaluates to `1` (the empty product of rule (1)).
Catalogue: qt-def-pre-foam-evaluation. -/
theorem hasEvaluation_empty : emptyPreFoam.HasEvaluation 1 := by
  have := HasEvaluation.surface (U := emptyPreFoam) (inferInstanceAs (IsEmpty (Fin 0)))
  rwa [finprod_of_isEmpty] at this

end PreFoam

namespace KhovanovSl3

local notation "ρ" => AdjoinRoot.root (X ^ 3 : ℤ[X])

/-- `ε(Xᵏ)` for `k < 3`. -/
theorem counit_root_pow {k : ℕ} (hk : k < 3) : counit (ρ ^ k) = if k = 2 then -1 else 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow]
  simp only [counit, trace, LinearMap.neg_apply, LinearMap.comp_apply,
    AdjoinRoot.modByMonicHom_mk, lcoeff_apply]
  rw [(modByMonic_eq_self_iff (monic_X_pow 3)).2
    (by rw [degree_X_pow, degree_X_pow]; exact_mod_cast hk), coeff_X_pow]
  by_cases h : k = 2
  · subst h; simp
  · simp [h, Ne.symm h]

/-- The trace: `ε(X²) = -1`, `ε(X) = 0`, `ε(1) = 0`.
Catalogue: qt-def-pre-foam-evaluation. -/
theorem counit_values : counit (ρ ^ 2) = -1 ∧ counit ρ = 0 ∧ counit 1 = 0 := by
  refine ⟨by simpa using counit_root_pow (k := 2) (by norm_num), ?_, ?_⟩
  · simpa using counit_root_pow (k := 1) (by norm_num)
  · simpa using counit_root_pow (k := 0) (by norm_num)

/-- A twice-dotted annulus is multiplication by `X²`.
Catalogue: qt-def-pre-foam-evaluation. -/
theorem dot_comp_dot : dot ∘ₗ dot = LinearMap.mulLeft ℤ (ρ ^ 2) :=
  LinearMap.ext fun a => by simp [dot, pow_two]

/-- `ε(Xⁿ)` for every `n` (`X³ = 0`). -/
theorem counit_root_pow' (n : ℕ) : counit (ρ ^ n) = if n = 2 then -1 else 0 := by
  rcases lt_or_ge n 3 with hn | hn
  · exact counit_root_pow hn
  · rw [pow_eq_zero_of_le hn (by rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]), map_zero,
      if_neg (by omega)]

/-- Two `ℤ`-linear maps out of `A` agreeing on `1, X, X²` are equal. -/
theorem linearMap_ext_root_pow {M : Type*} [AddCommGroup M] {f g : FrobeniusRing →ₗ[ℤ] M}
    (h : ∀ k < 3, f (ρ ^ k) = g (ρ ^ k)) : f = g := by
  have h3 : ρ ^ 3 = 0 := by rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]
  have hk : ∀ k : ℕ, f (ρ ^ k) = g (ρ ^ k) := fun k => by
    rcases lt_or_ge k 3 with hk | hk
    · exact h k hk
    · rw [pow_eq_zero_of_le hk h3, map_zero, map_zero]
  ext a
  induction a using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, AdjoinRoot.mk_C, map_pow, AdjoinRoot.mk_X,
        eq_intCast, ← zsmul_eq_mul, map_zsmul, map_zsmul, hk]

/-- The left snake of the trace pairing and the copairing `1 ↦ Δ(1)` is the identity. -/
theorem leftSnake_counit :
    LinearMap.leftSnake ((LinearMap.mul ℤ FrobeniusRing).compr₂ counit)
      (LinearMap.toSpanSingleton ℤ _ comulOne) = LinearMap.id := by
  refine linearMap_ext_root_pow fun k hk => ?_
  simp only [LinearMap.leftSnake, comulOne, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.rid_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.toSpanSingleton_apply, one_smul, TensorProduct.tmul_neg, TensorProduct.tmul_add,
    map_neg, map_add, TensorProduct.assoc_symm_tmul, TensorProduct.lift.tmul,
    LinearMap.compr₂_apply, LinearMap.mul_apply', TensorProduct.lid_tmul]
  rw [mul_one, ← pow_succ, ← pow_add, ← pow_zero ρ, counit_root_pow', counit_root_pow',
    counit_root_pow']
  interval_cases k <;> simp

/-- The right snake of the trace pairing and the copairing `1 ↦ Δ(1)` is the identity. -/
theorem rightSnake_counit :
    LinearMap.rightSnake ((LinearMap.mul ℤ FrobeniusRing).compr₂ counit)
      (LinearMap.toSpanSingleton ℤ _ comulOne) = LinearMap.id := by
  refine linearMap_ext_root_pow fun k hk => ?_
  simp only [LinearMap.rightSnake, comulOne, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.lid_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.toSpanSingleton_apply, one_smul, TensorProduct.neg_tmul, TensorProduct.add_tmul,
    map_neg, map_add, TensorProduct.assoc_tmul, TensorProduct.lift.tmul,
    LinearMap.compr₂_apply, LinearMap.mul_apply', TensorProduct.rid_tmul]
  rw [one_mul, ← pow_succ', ← pow_add, ← pow_zero ρ, counit_root_pow', counit_root_pow',
    counit_root_pow']
  interval_cases k <;> simp

/-- The copairing chosen for `(A, ε)` is `1 ↦ Δ(1)`. Any copairing `γ` with identity left
snake equals it: expanding `γ(1)` against the right snake of `Δ(1)` and then contracting with the
left snake of `γ` gives `γ(1) = Δ(1)`. -/
theorem frobeniusCopairing_trace :
    LinearMap.frobeniusCopairing trace = LinearMap.toSpanSingleton ℤ _ comulOne := by
  have h : ((LinearMap.mul ℤ FrobeniusRing).compr₂ counit).IsNondegenerate :=
    ⟨⟨_, leftSnake_counit⟩, ⟨_, rightSnake_counit⟩⟩
  obtain ⟨γ, hγs, hγ⟩ : ∃ γ, LinearMap.leftSnake ((LinearMap.mul ℤ FrobeniusRing).compr₂ counit)
      γ = LinearMap.id ∧ LinearMap.frobeniusCopairing trace = γ :=
    ⟨h.1.choose, h.1.choose_spec, dif_pos h⟩
  have hR : ∀ w : FrobeniusRing,
      -(counit (ρ ^ 2 * w) • (1 : FrobeniusRing) + counit (ρ * w) • ρ + counit (1 * w) • ρ ^ 2) =
        w := fun w => by
    have := LinearMap.congr_fun rightSnake_counit w
    simpa only [LinearMap.rightSnake, comulOne, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.lid_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.toSpanSingleton_apply, one_smul, TensorProduct.neg_tmul, TensorProduct.add_tmul,
      map_neg, map_add, TensorProduct.assoc_tmul, TensorProduct.lift.tmul,
      LinearMap.compr₂_apply, LinearMap.mul_apply', TensorProduct.rid_tmul, smul_neg,
      smul_add] using this
  let Φ : FrobeniusRing ⊗[ℤ] FrobeniusRing → FrobeniusRing → FrobeniusRing := fun t v =>
    TensorProduct.lid ℤ FrobeniusRing (TensorProduct.map
      (TensorProduct.lift ((LinearMap.mul ℤ FrobeniusRing).compr₂ counit)) LinearMap.id
        ((TensorProduct.assoc ℤ FrobeniusRing FrobeniusRing FrobeniusRing).symm (v ⊗ₜ t)))
  have hL : ∀ v, Φ (γ 1) v = v := fun v => by
    have := LinearMap.congr_fun hγs v
    simpa only [LinearMap.leftSnake, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.rid_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply] using this
  have key : ∀ t, t = -((1 : FrobeniusRing) ⊗ₜ[ℤ] Φ t (ρ ^ 2) + ρ ⊗ₜ[ℤ] Φ t ρ +
      (ρ ^ 2) ⊗ₜ[ℤ] Φ t 1) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp only [Φ, TensorProduct.tmul_zero, map_zero, add_zero, neg_zero]
    | tmul w v =>
      simp only [Φ, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul,
        TensorProduct.lift.tmul, LinearMap.compr₂_apply, LinearMap.mul_apply',
        LinearMap.id_apply, TensorProduct.lid_tmul, ← TensorProduct.smul_tmul]
      conv_lhs => rw [← hR w]
      rw [TensorProduct.neg_tmul, TensorProduct.add_tmul, TensorProduct.add_tmul]
    | add x y hx hy =>
      conv_lhs => rw [hx, hy]
      simp only [Φ, TensorProduct.tmul_add, map_add]
      abel
  refine LinearMap.ext_ring ?_
  rw [hγ, key (γ 1), hL, hL, hL]
  exact (one_smul ℤ comulOne).symm

/-- The comultiplication of a Frobenius algebra is `a ↦ (a ⊗ 1) γ(1)`. -/
theorem frobeniusComul_apply_eq_mul {k : Type*} [CommSemiring k] {B : Type*} [Semiring B]
    [Algebra k B] (ε : B →ₗ[k] k) (a : B) :
    LinearMap.frobeniusComul ε a = (a ⊗ₜ[k] (1 : B)) * LinearMap.frobeniusCopairing ε 1 := by
  simp only [LinearMap.frobeniusComul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.rid_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply]
  induction LinearMap.frobeniusCopairing ε 1 using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, map_zero, mul_zero]
  | tmul w v =>
    simp only [TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
      LinearMap.id_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, mul_add, hx, hy]

/-- Agreement of the two sl(3) Frobenius structures on `A = ℤ[X]/(X³)`: Khovanov's explicit
`Δ(a) = (a ⊗ 1) Δ(1)`, `Δ(1) = -(1 ⊗ X² + X ⊗ X + X² ⊗ 1)`, is the comultiplication of the
Frobenius algebra `(A, ε)` (the transpose of the product under the trace pairing). 
the owner's `KhovanovSl3.trace`, of which `counit` is an alias.
Catalogue: qt-def-pre-foam-evaluation, qt-def-truncated-polynomial-frobenius-algebra-z-x-x-3. -/
theorem frobeniusComul_trace :
    LinearMap.frobeniusComul KhovanovSl3.trace = KhovanovSl3.comul :=
  rfl

/-- `Δ(1)` is the copairing. -/
theorem comul_one : comul 1 = comulOne := by
  have hc : LinearMap.frobeniusCopairing trace 1 = comulOne := by
    rw [frobeniusCopairing_trace]
    exact one_smul ℤ comulOne
  show LinearMap.frobeniusComul trace 1 = comulOne
  rw [frobeniusComul_apply_eq_mul, hc]
  show (1 : FrobeniusRing ⊗[ℤ] FrobeniusRing) * comulOne = comulOne
  exact one_mul _

/-- The neck-cutting (counit) identity at `1`: `(ε ⊗ id)(Δ(1)) = 1`, i.e. `(-X², -X, -1)` is the
dual basis of `(1, X, X²)`.
Catalogue: qt-def-pre-foam-evaluation. -/
theorem counit_comul_one :
    TensorProduct.lid ℤ FrobeniusRing (TensorProduct.map counit LinearMap.id (comul 1)) = 1 := by
  obtain ⟨h2, h1, h0⟩ := counit_values
  rw [comul_one, comulOne]
  simp [TensorProduct.map_tmul, h2, h1, h0]

/-- The handle element is `-3X²`. -/
theorem handle_eq : handle = -(1 * ρ ^ 2 + ρ * ρ + ρ ^ 2 * 1) := by
  rw [handle, comul_one, comulOne]
  simp only [map_neg, map_add, TensorProduct.lift.tmul, LinearMap.mul_apply']

/-- The dotless torus evaluates to `3` and the sphere with two dots to `-1`.
Catalogue: qt-def-pre-foam-evaluation. -/
theorem closedSurfaceValue_torus_sphere :
    closedSurfaceValue 1 0 = 3 ∧ closedSurfaceValue 0 2 = -1 := by
  obtain ⟨h2, -, -⟩ := counit_values
  refine ⟨?_, ?_⟩
  · simp [closedSurfaceValue, handle_eq, ← pow_two, h2]
  · simp [closedSurfaceValue, h2]

end KhovanovSl3

namespace PreFoam

variable (U : PreFoam)

/-- A closed dotless surface with one facet of genus `1` (a torus) evaluates to `3`.
Catalogue: qt-def-pre-foam-evaluation. -/
theorem hasEvaluation_torus [Unique (ConnectedComponents U.S)] (hY : IsEmpty U.Y)
    (hg : ∀ i, U.facetGenus i = 1) (hd : ∀ i, U.dots i = 0) : U.HasEvaluation 3 := by
  have := HasEvaluation.surface hY
  rwa [finprod_unique, hg, hd, KhovanovSl3.closedSurfaceValue_torus_sphere.1] at this

/-- Reversing the three vectors' order negates the sign count. -/
theorem reversed_sign_sum (t a b c : Fin 3 → ℝ) (h : 0 < cyclicSignSum t a b c) :
    ¬ 0 < cyclicSignSum t a c b := by
  have e : ∀ u v : Fin 3 → ℝ,
      Matrix.det (Matrix.of ![t, u, v]) = -Matrix.det (Matrix.of ![t, v, u]) := by
    intro u v
    simp [Matrix.det_fin_three]; ring
  intro h'
  rw [cyclicSignSum] at h h'
  rw [e a c, e c b, e b a] at h'
  simp only [Left.sign_neg, SignType.coe_neg] at h'
  linarith

end PreFoam

namespace ClosedFoam

variable (U : ClosedFoam)

/-- Compatibly oriented: at glued boundary points the induced orientations of the singular circle
agree (the boundary tangents are never opposite).
Catalogue: qt-def-closed-foam. -/
theorem boundaryTangent_ne_neg (x y : U.toPreFoam.Boundary)
    (h : U.toPreFoam.glue x = U.toPreFoam.glue y) :
    U.toPreFoam.boundaryTangent U.orientation (U.embed ∘ U.toPreFoam.proj) y ≠
      -U.toPreFoam.boundaryTangent U.orientation (U.embed ∘ U.toPreFoam.proj) x := by
  intro hyx
  have hc := U.compatible x y h
  rw [hyx] at hc
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at hc
  have : 0 ≤ ∑ i, U.toPreFoam.boundaryTangent U.orientation (U.embed ∘ U.toPreFoam.proj) x i *
      U.toPreFoam.boundaryTangent U.orientation (U.embed ∘ U.toPreFoam.proj) x i :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  linarith

/-- The embedding determines the cyclic order: the reversed order at a singular circle of a closed
foam is never the one induced by its orientation and `ℝ³`.
Catalogue: qt-def-closed-foam. -/
theorem reversed_not_induced (x y z : U.toPreFoam.Boundary)
    (hxy : U.toPreFoam.glue x = U.toPreFoam.glue y) (hxz : U.toPreFoam.glue x = U.toPreFoam.glue z)
    (hy : ConnectedComponents.mk y = U.toPreFoam.next (ConnectedComponents.mk x))
    (hz : ConnectedComponents.mk z = U.toPreFoam.next (ConnectedComponents.mk y)) :
    (let t := U.toPreFoam.boundaryTangent U.orientation (U.embed ∘ U.toPreFoam.proj) x
    let n := U.toPreFoam.inwardVector (U.embed ∘ U.toPreFoam.proj)
    ¬ 0 < PreFoam.cyclicSignSum t (n x) (n z) (n y)) := by
  intro t n
  exact PreFoam.reversed_sign_sum t (n x) (n y) (n z) (U.cyclic x y z hxy hxz hy hz)

end ClosedFoam

namespace PreFoam

variable (U : PreFoam)

/-- The orientation convention of closed foams (left-hand rule, Khovanov's convention): for
`t = e₃` and inward vectors `e₁`, `(-1/2, -√3/2, 0)`, `(-1/2, √3/2, 0)` turning clockwise seen
from `+t`, the sign sum of `InducesCyclicOrder` is positive.
Catalogue: qt-def-closed-foam. -/
theorem cyclicSignSum_pos_leftHand :
    0 < cyclicSignSum ![0, 0, 1] ![1, 0, 0] ![-1 / 2, -(√3 / 2), 0] ![-1 / 2, √3 / 2, 0] := by
  have h3 : -(√3 / 2) < (0 : ℝ) := by
    have : (0 : ℝ) < √3 / 2 := by positivity
    linarith
  have d1 : Matrix.det (Matrix.of ![![0, 0, 1], ![1, 0, 0], ![-1 / 2, -(√3 / 2), 0]]) =
      -(√3 / 2) := by
    simp [Matrix.det_fin_three]
  have d2 : Matrix.det (Matrix.of ![![0, 0, 1], ![-1 / 2, -(√3 / 2), 0],
      ![-1 / 2, √3 / 2, 0]]) = -(√3 / 2) := by
    simp [Matrix.det_fin_three]; ring
  have d3 : Matrix.det (Matrix.of ![![0, 0, 1], ![-1 / 2, √3 / 2, 0], ![1, 0, 0]]) =
      -(√3 / 2) := by
    simp [Matrix.det_fin_three]
  rw [cyclicSignSum, d1, d2, d3, sign_neg h3]
  norm_num

/-- The space of the empty pre-foam is empty. -/
instance : IsEmpty emptyPreFoam.Space := ⟨fun q => Quot.inductionOn q fun x => isEmptyElim x⟩

/-- The empty pre-foam, embedded in `ℝ³` by the empty map, is a closed foam.
Catalogue: qt-def-closed-foam. -/
theorem nonempty_closedFoam : Nonempty ClosedFoam :=
  ⟨{ toPreFoam := emptyPreFoam
     embed := fun p => isEmptyElim p
     isEmbedding_embed := .of_subsingleton _
     contMDiff_embed := fun x => isEmptyElim x
     injective_mfderiv := fun x => isEmptyElim x
     orientation := emptyPreFoam.orientable.some
     compatible := fun x => isEmptyElim x.1
     cyclic := fun x => isEmptyElim x.1 }⟩

/-- Every value the rules give a pre-foam with empty surface is `1`. -/
theorem eq_one_of_hasEvaluation_of_isEmpty {V : PreFoam} {v : ℤ} (h : V.HasEvaluation v) :
    IsEmpty V.S → v = 1 := by
  induction h with
  | @surface V _ =>
    intro hS
    have : IsEmpty (ConnectedComponents V.S) := ⟨fun c => by
      obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe c; exact isEmptyElim x⟩
    exact finprod_of_isEmpty _
  | disjointUnion f₁ f₂ _ _ _ ih₁ ih₂ =>
    intro hS
    rw [ih₁ ⟨fun x => isEmptyElim (f₁.toFun x)⟩, ih₂ ⟨fun x => isEmptyElim (f₂.toFun x)⟩]
    norm_num
  | surgery e _ _ _ _ _ _ _ =>
    intro hS
    exact isEmptyElim (e (1, ⟨0, by norm_num⟩))
  | theta h =>
    intro hS
    obtain ⟨e, -⟩ := h
    obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe (e 0)
    exact isEmptyElim (x : _)

/-- The evaluation of the empty pre-foam is `1`.
Catalogue: qt-def-pre-foam-evaluation. -/
theorem evaluation_emptyPreFoam : emptyPreFoam.evaluation = 1 := by
  have h := hasEvaluation_empty
  unfold evaluation
  rw [dif_pos ⟨_, h⟩]
  exact eq_one_of_hasEvaluation_of_isEmpty (Exists.choose_spec ⟨_, h⟩)
    (inferInstanceAs (IsEmpty (Fin 0)))

/-- The genus formula inverts `b₁ = 2g + b - 1` (`b ≥ 1` boundary circles) and `b₁ = 2g`
(`b = 0`): a facet with these Betti numbers has genus `g`.
Catalogue: qt-def-pre-foam-evaluation. -/
theorem facetGenus_eq {i : ConnectedComponents U.S} {g : ℕ}
    (h : Module.finrank ℤ ((TopCat.of {x : U.S // ConnectedComponents.mk x = i}).singularCohomology
      ℤ 1) + min (Nat.card {a // U.annulusFacet a = i}) 1 =
        2 * g + Nat.card {a // U.annulusFacet a = i}) :
    U.facetGenus i = g := by
  unfold facetGenus
  omega

/-- Dot bookkeeping of a surgery: the facets of the two caps carry the `F` dots of the cut facet
and the `m + n` new ones, in total if they are distinct and on the single facet otherwise.
Catalogue: qt-def-pre-foam-evaluation. -/
theorem IsSurgery.dots_caps {e : Circle × Icc (-1 : ℝ) 1 → U.S} {k : ℕ} {U' : PreFoam} {m n : ℕ}
    (hs : U.IsSurgery e k U' m n) :
    ∃ d₁ d₂ : Metric.closedBall (0 : ℂ) 1 → U'.S, ∀ q z₁ z₂,
      (ConnectedComponents.mk (d₁ z₁) = ConnectedComponents.mk (d₂ z₂) →
        U'.dots (ConnectedComponents.mk (d₁ z₁)) = U.dots (ConnectedComponents.mk (e q)) + m + n) ∧
      (ConnectedComponents.mk (d₁ z₁) ≠ ConnectedComponents.mk (d₂ z₂) →
        U'.dots (ConnectedComponents.mk (d₁ z₁)) + U'.dots (ConnectedComponents.mk (d₂ z₂)) =
          U.dots (ConnectedComponents.mk (e q)) + m + n) := by
  obtain ⟨-, -, d₁, d₂, h, hs⟩ := hs
  dsimp only at hs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hd⟩ := hs
  refine ⟨d₁, d₂, fun q z₁ z₂ => ?_⟩
  obtain ⟨h₁, h₂⟩ := hd q z₁ z₂
  refine ⟨h₁, fun hne => ?_⟩
  obtain ⟨hk, ha, hb⟩ := h₂ hne
  omega

end PreFoam

namespace PreFoam

/-- Pulling cochains back along a map commutes with the coboundary. -/
theorem pullCochain_coboundary {X Y : TopCat} (f : X ⟶ Y) (n : ℕ) (c : Y.SimplexCochain ℤ n) :
    X.singularCoboundary ℤ n (TopCat.pullCochain ℤ f n c) =
      TopCat.pullCochain ℤ f (n + 1) (Y.singularCoboundary ℤ n c) := by
  funext σ
  simp only [TopCat.singularCoboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, TopCat.pullCochain]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2

/-- Pulling cochains back along the composite of an isomorphism and its inverse. -/
theorem pullCochain_hom_inv {X Y : TopCat} (e : X ≅ Y) (n : ℕ) (c : Y.SimplexCochain ℤ n) :
    TopCat.pullCochain ℤ e.inv n (TopCat.pullCochain ℤ e.hom n c) = c := by
  funext σ
  simp only [TopCat.pullCochain]
  congr 1
  rw [← NatTrans.comp_app_apply, ← Functor.map_comp, e.inv_hom_id, CategoryTheory.Functor.map_id]
  rfl

/-- An isomorphism of spaces identifies their singular cochains. -/
noncomputable def cochainEquiv {X Y : TopCat} (e : X ≅ Y) (n : ℕ) :
    Y.SimplexCochain ℤ n ≃+ X.SimplexCochain ℤ n where
  toFun := TopCat.pullCochain ℤ e.hom n
  invFun := TopCat.pullCochain ℤ e.inv n
  left_inv c := pullCochain_hom_inv e n c
  right_inv c := pullCochain_hom_inv e.symm n c
  map_add' _ _ := rfl

theorem cochainEquiv_apply {X Y : TopCat} (e : X ≅ Y) (n : ℕ) (c : Y.SimplexCochain ℤ n) :
    cochainEquiv e n c = TopCat.pullCochain ℤ e.hom n c := rfl

theorem mem_cocycles_iff {X Y : TopCat} (e : X ≅ Y) (n : ℕ) (c : Y.SimplexCochain ℤ n) :
    cochainEquiv e n c ∈ X.singularCocycles ℤ n ↔ c ∈ Y.singularCocycles ℤ n := by
  change X.singularCoboundary ℤ n (TopCat.pullCochain ℤ e.hom n c) = 0 ↔
    Y.singularCoboundary ℤ n c = 0
  rw [pullCochain_coboundary, ← cochainEquiv_apply]
  exact (cochainEquiv e (n + 1)).map_eq_zero_iff

theorem mem_coboundaries_iff {X Y : TopCat} (e : X ≅ Y) (n : ℕ) (c : Y.SimplexCochain ℤ n) :
    cochainEquiv e n c ∈ X.singularCoboundaries ℤ n ↔ c ∈ Y.singularCoboundaries ℤ n := by
  cases n with
  | zero =>
    change cochainEquiv e 0 c ∈ (⊥ : AddSubgroup _) ↔ c ∈ (⊥ : AddSubgroup _)
    rw [AddSubgroup.mem_bot, AddSubgroup.mem_bot]
    exact (cochainEquiv e 0).map_eq_zero_iff
  | succ m =>
    change _ ∈ (X.singularCoboundary ℤ m).range ↔ _ ∈ (Y.singularCoboundary ℤ m).range
    simp only [AddMonoidHom.mem_range]
    constructor
    · rintro ⟨d, hd⟩
      refine ⟨(cochainEquiv e m).symm d, (cochainEquiv e (m + 1)).injective ?_⟩
      rw [← hd, cochainEquiv_apply, ← pullCochain_coboundary, ← cochainEquiv_apply,
        AddEquiv.apply_symm_apply]
    · rintro ⟨d, rfl⟩
      exact ⟨cochainEquiv e m d, pullCochain_coboundary _ _ _⟩

/-- Homeomorphic spaces have singular cohomology groups of the same rank. -/
theorem finrank_singularCohomology_eq {X Y : TopCat} (e : X ≅ Y) (n : ℕ) :
    Module.finrank ℤ (X.singularCohomology ℤ n) = Module.finrank ℤ (Y.singularCohomology ℤ n) := by
  let φ : Y.singularCocycles ℤ n ≃+ X.singularCocycles ℤ n :=
    { toFun c := ⟨cochainEquiv e n c, (mem_cocycles_iff e n c).2 c.2⟩
      invFun c := ⟨(cochainEquiv e n).symm c, (mem_cocycles_iff e n _).1 (by simp)⟩
      left_inv c := Subtype.ext ((cochainEquiv e n).symm_apply_apply c)
      right_inv c := Subtype.ext ((cochainEquiv e n).apply_symm_apply c)
      map_add' _ _ := Subtype.ext (map_add _ _ _) }
  have hφ : ((Y.singularCoboundaries ℤ n).addSubgroupOf (Y.singularCocycles ℤ n)).map
      φ.toAddMonoidHom = (X.singularCoboundaries ℤ n).addSubgroupOf (X.singularCocycles ℤ n) := by
    ext c
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf]
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact (mem_coboundaries_iff e n d).2 hd
    · intro hc
      refine ⟨φ.symm c, ?_, φ.apply_symm_apply c⟩
      exact (mem_coboundaries_iff e n _).1 (by simpa [φ] using hc)
  exact ((QuotientAddGroup.congr _ _ φ hφ).toIntLinearEquiv.finrank_eq).symm

/-- The homeomorphism of surfaces underlying an isomorphism of pre-foams. -/
noncomputable def Iso.homeomorph {U V : PreFoam} (i : U.Iso V) : U.S ≃ₜ V.S :=
  Equiv.toHomeomorphOfContinuousOpen
    (Equiv.ofBijective i.toFun ⟨i.isOpenEmbedding.injective, i.surjective⟩)
    i.isOpenEmbedding.continuous i.isOpenEmbedding.isOpenMap

/-- An isomorphism of pre-foams preserves the gluing relation. -/
theorem Iso.rel_iff {U V : PreFoam} (i : U.Iso V) (x y : U.S) :
    V.Rel (i.toFun x) (i.toFun y) ↔ U.Rel x y := by
  constructor
  · rintro ⟨hx, hy, h⟩
    have hx' := (i.mem_boundary_iff x).2 hx
    have hy' := (i.mem_boundary_iff y).2 hy
    exact ⟨hx', hy', (i.glue_iff ⟨x, hx'⟩ ⟨y, hy'⟩ ⟨_, hx⟩ ⟨_, hy⟩ rfl rfl).2 h⟩
  · rintro ⟨hx, hy, h⟩
    have hx' := (i.mem_boundary_iff x).1 hx
    have hy' := (i.mem_boundary_iff y).1 hy
    exact ⟨hx', hy', (i.glue_iff ⟨x, hx⟩ ⟨y, hy⟩ ⟨_, hx'⟩ ⟨_, hy'⟩ rfl rfl).1 h⟩

/-- An isomorphism of pre-foams induces a homeomorphism of their CW-complexes. -/
noncomputable def Iso.spaceHomeomorph {U V : PreFoam} (i : U.Iso V) : U.Space ≃ₜ V.Space where
  toFun := Quot.lift (V.proj ∘ i.toFun) fun _ _ h => Quot.sound ((i.rel_iff _ _).2 h)
  invFun := Quot.lift (U.proj ∘ i.homeomorph.symm) fun a b h => Quot.sound <| (i.rel_iff _ _).1
    (by
      change V.Rel (i.homeomorph (i.homeomorph.symm a)) (i.homeomorph (i.homeomorph.symm b))
      simpa using h)
  left_inv := fun q => Quot.inductionOn q fun x =>
    congrArg U.proj (i.homeomorph.symm_apply_apply x)
  right_inv := fun q => Quot.inductionOn q fun x =>
    congrArg V.proj (i.homeomorph.apply_symm_apply x)
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp i.isOpenEmbedding.continuous)
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp i.homeomorph.symm.continuous)

/-- An isomorphism of pre-foams preserves the total number of dots. -/
theorem Iso.finsum_dots {U V : PreFoam} (i : U.Iso V) :
    ∑ᶠ j, (V.dots j : ℤ) = ∑ᶠ j, (U.dots j : ℤ) := by
  let g : ConnectedComponents U.S ≃ ConnectedComponents V.S :=
    { toFun := i.homeomorph.continuous.connectedComponentsMap
      invFun := i.homeomorph.symm.continuous.connectedComponentsMap
      left_inv := fun c => by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
        simp
      right_inv := fun c => by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
        simp }
  rw [← finsum_comp_equiv g]
  refine finsum_congr fun c => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  exact congrArg _ (i.dots_eq x)

/-- The Euler characteristic is an invariant of pre-foams: isomorphic pre-foams have the same `χ`.
Catalogue: qt-def-euler-characteristic. -/
theorem eulerChar_eq_of_isomorphic {U V : PreFoam} (h : U.Isomorphic V) :
    U.eulerChar = V.eulerChar := by
  obtain ⟨i⟩ := h
  unfold eulerChar
  rw [i.finsum_dots]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [finrank_singularCohomology_eq (X := TopCat.of U.Space) (Y := TopCat.of V.Space)
    (TopCat.isoOfHomeo i.spaceHomeomorph) n]

end PreFoam

namespace PreFoam

/-- Three annuli `S¹ × [0, 1]`, indexed by `Fin 3`. -/
abbrev Annuli : Type := UnitAddCircle × (Fin 3 × Icc (0 : ℝ) 1)

/-- The sign of the end chart (`1` at `t = 0`, `-1` at `t = 1`). -/
def annSign (e : Bool) : ℝ := if e then -1 else 1

/-- The end of the annulus read by an end chart. -/
def annEnd (e : Bool) : ℝ := if e then 1 else 0

theorem annSign_mul_self (e : Bool) : annSign e * annSign e = 1 := by
  cases e <;> norm_num [annSign]

theorem annSign_mul_nonneg (e : Bool) (t : Icc (0 : ℝ) 1) :
    0 ≤ annSign e * ((t : ℝ) - annEnd e) := by
  obtain ⟨t, h0, h1⟩ := t
  cases e <;> simp [annSign, annEnd] <;> linarith

theorem annEnd_add_mem (e : Bool) {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    annEnd e + annSign e * u ∈ Icc (0 : ℝ) 1 := by
  cases e <;> simp [annSign, annEnd] <;> constructor <;> linarith

/-- The circle coordinate on the window `(a, a + 1)`. -/
noncomputable def circ (a : ℝ) (θ : UnitAddCircle) : ℝ :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm θ

theorem circ_mem {a : ℝ} {θ : UnitAddCircle} (h : θ ≠ (a : UnitAddCircle)) :
    circ a θ ∈ Ioo a (a + 1) :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).map_target (x := θ) h

theorem coe_circ {a : ℝ} {θ : UnitAddCircle} (h : θ ≠ (a : UnitAddCircle)) :
    ((circ a θ : ℝ) : UnitAddCircle) = θ :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).right_inv (x := θ) h

theorem circ_coe {a v : ℝ} (h : v ∈ Ioo a (a + 1)) : circ a (v : UnitAddCircle) = v :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).left_inv (x := v) h

theorem coe_ne_of_mem {a v : ℝ} (h : v ∈ Ioo a (a + 1)) :
    (v : UnitAddCircle) ≠ (a : UnitAddCircle) :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).map_source (x := v) h

/-- The end chart of the annulus `k` on the circle window `w`, at the end `e`. -/
noncomputable def annulusChart (c : Bool × Fin 3 × Bool) :
    OpenPartialHomeomorph Annuli (EuclideanHalfSpace 2) where
  toFun p := ⟨WithLp.toLp 2 ![annSign c.2.2 * ((p.2.2 : ℝ) - annEnd c.2.2),
    annSign c.2.2 * circ (torusWindow c.1) p.1], by simpa using annSign_mul_nonneg c.2.2 p.2.2⟩
  invFun x := (((annSign c.2.2 * x.1 1 : ℝ) : UnitAddCircle),
    (c.2.1, projIcc 0 1 zero_le_one (annEnd c.2.2 + annSign c.2.2 * x.1 0)))
  source := {p | p.1 ≠ ((torusWindow c.1 : ℝ) : UnitAddCircle) ∧ p.2.1 = c.2.1 ∧
    annSign c.2.2 * ((p.2.2 : ℝ) - annEnd c.2.2) < 1}
  target := {x | x.1 0 < 1 ∧ annSign c.2.2 * x.1 1 ∈ Ioo (torusWindow c.1) (torusWindow c.1 + 1)}
  map_source' p hp := by
    refine ⟨by simpa using hp.2.2, ?_⟩
    simpa [← mul_assoc, annSign_mul_self] using circ_mem hp.1
  map_target' x hx := by
    have h0 : (0 : ℝ) ≤ x.1 0 := x.2
    refine ⟨coe_ne_of_mem hx.2, rfl, ?_⟩
    rw [projIcc_of_mem _ (annEnd_add_mem c.2.2 h0 hx.1)]
    simpa [← mul_assoc, annSign_mul_self] using hx.1
  left_inv' p hp := by
    obtain ⟨θ, k, t⟩ := p
    obtain ⟨h1, rfl, -⟩ := hp
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simpa [← mul_assoc, annSign_mul_self] using coe_circ h1
    · have e : annEnd c.2.2 + annSign c.2.2 * (annSign c.2.2 * ((t : ℝ) - annEnd c.2.2)) = t := by
        rw [← mul_assoc, annSign_mul_self]; ring
      change projIcc 0 1 zero_le_one (annEnd c.2.2 + annSign c.2.2 *
        (annSign c.2.2 * ((t : ℝ) - annEnd c.2.2))) = t
      rw [e, projIcc_val]
  right_inv' x hx := by
    have h0 : (0 : ℝ) ≤ x.1 0 := x.2
    apply Subtype.ext
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [projIcc_of_mem _ (annEnd_add_mem c.2.2 h0 hx.1)]
      simp only [add_sub_cancel_left, ← mul_assoc, annSign_mul_self, one_mul]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [circ_coe hx.2, ← mul_assoc, annSign_mul_self, one_mul]
  open_source := by
    refine (isOpen_compl_singleton.preimage continuous_fst).inter
      (((isOpen_discrete {c.2.1}).preimage (continuous_fst.comp continuous_snd)).inter ?_)
    exact isOpen_lt (continuous_const.mul ((continuous_subtype_val.comp
      (continuous_snd.comp continuous_snd)).sub continuous_const)) continuous_const
  open_target := by
    have c0 := (EuclideanSpace.proj (0 : Fin 2)).continuous.comp
      (continuous_subtype_val (p := fun x : EuclideanSpace ℝ (Fin 2) => 0 ≤ x 0))
    have c1 : Continuous fun x : EuclideanHalfSpace 2 => annSign c.2.2 * x.1 1 :=
      continuous_const.mul ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
        continuous_subtype_val)
    exact (isOpen_lt c0 continuous_const).inter (isOpen_Ioo.preimage c1)
  continuousOn_toFun := by
    have hc : ContinuousOn (fun p : Annuli => circ (torusWindow c.1) p.1)
        {p | p.1 ≠ ((torusWindow c.1 : ℝ) : UnitAddCircle) ∧ p.2.1 = c.2.1 ∧
          annSign c.2.2 * ((p.2.2 : ℝ) - annEnd c.2.2) < 1} :=
      (AddCircle.openPartialHomeomorphCoe (1 : ℝ) _).continuousOn_invFun.comp
        continuous_fst.continuousOn fun p hp => hp.1
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    exact (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => by
      fin_cases i
      · exact (continuous_const.mul ((continuous_subtype_val.comp
          (continuous_snd.comp continuous_snd)).sub continuous_const)).continuousOn
      · exact continuousOn_const.mul hc)
  continuousOn_invFun := by
    refine Continuous.continuousOn (Continuous.prodMk ?_ (continuous_const.prodMk ?_))
    · exact (AddCircle.continuous_mk' 1).comp (continuous_const.mul
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val))
    · exact continuous_projIcc.comp (continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)))

theorem annPick_lt_one {t : ℝ} (_h0 : 0 ≤ t) (_h1 : t ≤ 1) :
    annSign (decide (1 / 2 < t)) * (t - annEnd (decide (1 / 2 < t))) < 1 := by
  by_cases h : 1 / 2 < t
  · rw [decide_eq_true h]; simp only [annSign, annEnd, ↓reduceIte]; linarith
  · rw [decide_eq_false h]; simp only [annSign, annEnd, Bool.false_eq_true, ↓reduceIte]; linarith

theorem annPick_boundary {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ¬ 0 < annSign (decide (1 / 2 < t)) * (t - annEnd (decide (1 / 2 < t))) ↔ t = 0 ∨ t = 1 := by
  by_cases h : 1 / 2 < t
  · rw [decide_eq_true h]; simp only [annSign, annEnd, ↓reduceIte]
    constructor
    · intro h'; right; by_contra h''; exact h' (by have := lt_of_le_of_ne h1 h''; linarith)
    · rintro (h' | h') <;> (subst h'; norm_num at *)
  · rw [decide_eq_false h]; simp only [annSign, annEnd, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h'; left; by_contra h''; exact h' (by have := lt_of_le_of_ne h0 (Ne.symm h''); linarith)
    · rintro (h' | h') <;> (subst h'; norm_num at *)

/-- The chart used at a point of the annuli. -/
noncomputable def annPick (p : Annuli) : Bool × Fin 3 × Bool :=
  (torusPick p.1, p.2.1, decide (1 / 2 < (p.2.2 : ℝ)))

theorem mem_annulusChart_source (p : Annuli) : p ∈ (annulusChart (annPick p)).source := by
  exact ⟨ne_torusWindow_torusPick _, rfl, annPick_lt_one p.2.2.2.1 p.2.2.2.2⟩

/-- The annuli as a surface charted on the half-plane. -/
noncomputable instance : ChartedSpace (EuclideanHalfSpace 2) Annuli where
  atlas := Set.range annulusChart
  chartAt p := annulusChart (annPick p)
  mem_chart_source := mem_annulusChart_source
  chart_mem_atlas _ := ⟨_, rfl⟩

/-- The boundary of the annuli is their two ends. -/
theorem mem_boundary_annuli (p : Annuli) :
    p ∈ (𝓡∂ 2).boundary Annuli ↔ (p.2.2 : ℝ) = 0 ∨ (p.2.2 : ℝ) = 1 := by
  rw [← ModelWithCorners.compl_interior, mem_compl_iff]
  change ¬ extChartAt (𝓡∂ 2) p p ∈ interior (range (𝓡∂ 2)) ↔ _
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  change ¬ 0 < annSign (decide (1 / 2 < (p.2.2 : ℝ))) *
    ((p.2.2 : ℝ) - annEnd (decide (1 / 2 < (p.2.2 : ℝ)))) ↔ _
  exact annPick_boundary p.2.2.2.1 p.2.2.2.2

/-- The transition maps of the annuli are locally `y ↦ ±y + c`. -/
theorem annulusChart_transition (i j : Bool × Fin 3 × Bool) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (𝓡∂ 2).symm ⁻¹' ((annulusChart i).symm ≫ₕ annulusChart j).source ∩
      range (𝓡∂ 2)) :
    ∃ c, ((𝓡∂ 2) ∘ ((annulusChart i).symm ≫ₕ annulusChart j) ∘ (𝓡∂ 2).symm) =ᶠ[𝓝[range (𝓡∂ 2)] x]
      fun y => (annSign j.2.2 * annSign i.2.2) • y + c := by
  obtain ⟨⟨hxt, hxs⟩, hxr⟩ := hx
  rw [range_modelWithCornersEuclideanHalfSpace] at hxr
  have hx0 : 0 ≤ x 0 := hxr
  have hx1 : max (x 0) 0 < 1 := hxt.1
  rw [max_eq_left hx0] at hx1
  have h2 : ((annSign i.2.2 * x 1 : ℝ) : UnitAddCircle) ≠ ((torusWindow j.1 : ℝ) : UnitAddCircle) :=
    hxs.1
  have e1 := eventuallyEq_toIcoDiv_nhds one_pos (torusWindow j.1)
    (AddCommGroup.not_modEq_iff_ne_mod_zmultiples.mpr h2)
  have c0 : Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin 2) => y 0) (𝓝 x) (𝓝 (x 0)) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.tendsto x
  have c1 : Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin 2) => annSign i.2.2 * y 1) (𝓝 x)
      (𝓝 (annSign i.2.2 * x 1)) :=
    (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous).tendsto x
  refine ⟨WithLp.toLp 2 ![annSign j.2.2 * (annEnd i.2.2 - annEnd j.2.2),
    -(annSign j.2.2 * (toIcoDiv one_pos (torusWindow j.1) (annSign i.2.2 * x 1) : ℝ))], ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (c1.eventually e1),
    nhdsWithin_le_nhds (c0.eventually (gt_mem_nhds hx1))] with y hyr hy1 hy0
  have hyr' : 0 ≤ y 0 := by rw [range_modelWithCornersEuclideanHalfSpace] at hyr; exact hyr
  change (WithLp.toLp 2 ![annSign j.2.2 * ((projIcc 0 1 zero_le_one
    (annEnd i.2.2 + annSign i.2.2 * max (y 0) 0) : ℝ) - annEnd j.2.2),
    annSign j.2.2 * circ (torusWindow j.1) ((annSign i.2.2 * y 1 : ℝ) : UnitAddCircle)] :
      EuclideanSpace ℝ (Fin 2)) = _
  rw [max_eq_left hyr', projIcc_of_mem _ (annEnd_add_mem i.2.2 hyr' hy0), circ, circle_symm_coe,
    ← self_sub_toIcoDiv_zsmul, hy1]
  ext k
  fin_cases k <;> simp <;> ring

/-- The annuli are a smooth surface. -/
instance : IsManifold (𝓡∂ 2) ∞ Annuli :=
  isManifold_of_contDiffOn _ _ _ fun e e' he he' => by
    obtain ⟨i, rfl⟩ := he
    obtain ⟨j, rfl⟩ := he'
    intro x hx
    obtain ⟨c, hc⟩ := annulusChart_transition i j hx
    exact (((contDiff_id.const_smul _).add contDiff_const).contDiffWithinAt.congr_of_eventuallyEq
      (hc.filter_mono (nhdsWithin_mono _ inter_subset_right)) (hc.eq_of_nhdsWithin hx.2))

/-- The change of charts of the annuli has derivative `±1`. -/
theorem tangentCoordChange_annuli {x y z : Annuli}
    (hx : z ∈ (chartAt (EuclideanHalfSpace 2) x).source)
    (hy : z ∈ (chartAt (EuclideanHalfSpace 2) y).source) :
    tangentCoordChange (𝓡∂ 2) x y z =
      (annSign (annPick y).2.2 * annSign (annPick x).2.2) • ContinuousLinearMap.id ℝ _ := by
  have hp : extChartAt (𝓡∂ 2) x z ∈ (𝓡∂ 2).symm ⁻¹'
      ((chartAt (EuclideanHalfSpace 2) x).symm ≫ₕ chartAt (EuclideanHalfSpace 2) y).source ∩
        range (𝓡∂ 2) := by
    refine ⟨?_, mem_range_self _⟩
    simp only [extChartAt_coe, Function.comp_apply, ModelWithCorners.left_inv, mem_preimage,
      OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact ⟨(chartAt _ x).map_source hx, by rw [mem_preimage, (chartAt _ x).left_inv hx]; exact hy⟩
  obtain ⟨c, hc⟩ := annulusChart_transition (annPick x) (annPick y) hp
  rw [tangentCoordChange_def]
  exact ((((hasFDerivAt_id _).const_smul _).add_const c).hasFDerivWithinAt.congr_of_eventuallyEq
    hc (hc.eq_of_nhdsWithin hp.2)).fderivWithin ((𝓡∂ 2).uniqueDiffOn _ hp.2)

/-- The derivative of a chart of the annuli is `±1`. -/
theorem mfderiv_extChartAt_annuli {x y : Annuli}
    (hy : y ∈ (chartAt (EuclideanHalfSpace 2) x).source) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) x) y =
      (annSign (annPick x).2.2 * annSign (annPick y).2.2) • ContinuousLinearMap.id ℝ _ := by
  rw [(mdifferentiableAt_extChartAt hy).mfderiv]
  have h := tangentCoordChange_annuli (mem_chart_source _ y) hy
  rw [tangentCoordChange_def] at h
  exact h

/-- The orientation of the annuli by their charts. -/
noncomputable def annuliOrientation : ManifoldOrientation (𝓡∂ 2) Annuli where
  toFun _ := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
  eventually_det_pos x := by
    filter_upwards [chart_source_mem_nhds (EuclideanHalfSpace 2) x] with y hy b b' hb hb'
    rw [mfderiv_extChartAt_annuli hy]
    have hσ : (annSign (annPick x).2.2 * annSign (annPick y).2.2) ^ 2 = 1 := by
      rw [mul_pow, sq, sq, annSign_mul_self, annSign_mul_self, one_mul]
    have hd := (Module.Basis.orientation_eq_iff_det_pos b b').1 (hb.trans hb'.symm)
    change 0 < b.det fun i => (annSign (annPick x).2.2 * annSign (annPick y).2.2) • b' i
    rw [(b.det).map_smul_univ (fun _ => _) b', Finset.prod_const, Finset.card_univ]
    simp only [finrank_euclideanSpace, Fintype.card_fin, hσ, one_smul]
    exact hd

/-- The end (`false` at `t = 0`, `true` at `t = 1`) of a boundary point of the annuli. -/
noncomputable def annB (x : (𝓡∂ 2).boundary Annuli) : Bool := decide (1 / 2 < (x.1.2.2 : ℝ))

theorem annT (x : (𝓡∂ 2).boundary Annuli) : (x.1.2.2 : ℝ) = if annB x then 1 else 0 := by
  rcases (mem_boundary_annuli _).1 x.2 with h | h <;> norm_num [annB, h]

theorem continuous_annB : Continuous annB := by
  have ct : Continuous fun x : (𝓡∂ 2).boundary Annuli => (x.1.2.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  refine continuous_discrete_rng.2 fun b => ?_
  cases b
  · have : annB ⁻¹' {false} = {x | (x.1.2.2 : ℝ) < 1 / 2} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, annB, decide_eq_false_iff_not,
        not_lt]
      rcases (mem_boundary_annuli _).1 x.2 with h | h <;> rw [h] <;> norm_num
    rw [this]; exact isOpen_lt ct continuous_const
  · have : annB ⁻¹' {true} = {x | 1 / 2 < (x.1.2.2 : ℝ)} := by
      ext x; simp [annB]
    rw [this]; exact isOpen_lt continuous_const ct

theorem continuous_annK : Continuous fun x : (𝓡∂ 2).boundary Annuli => x.1.2.1 :=
  continuous_fst.comp (continuous_snd.comp continuous_subtype_val)

theorem boundary_ext {x y : (𝓡∂ 2).boundary Annuli} (h1 : x.1.1 = y.1.1) (h2 : x.1.2.1 = y.1.2.1)
    (h3 : annB x = annB y) : x = y :=
  Subtype.ext (Prod.ext h1 (Prod.ext h2 (Subtype.ext (by rw [annT x, annT y, h3]))))

/-- The point `(θ, k, b)` on the boundary of the annuli. -/
noncomputable def annPoint (θ : UnitAddCircle) (k : Fin 3) (b : Bool) : (𝓡∂ 2).boundary Annuli :=
  ⟨(θ, (k, ⟨if b then 1 else 0, by cases b <;> simp⟩)),
    (mem_boundary_annuli _).2 (by cases b <;> simp)⟩

theorem annB_annPoint (θ : UnitAddCircle) (k : Fin 3) (b : Bool) : annB (annPoint θ k b) = b := by
  cases b <;> norm_num [annB, annPoint]

/-- The glued point of a boundary point of the annuli. -/
noncomputable def annGlue (x : (𝓡∂ 2).boundary Annuli) : Bool × UnitAddCircle := (annB x, x.1.1)

theorem annGlue_annPoint (θ : UnitAddCircle) (k : Fin 3) (b : Bool) :
    annGlue (annPoint θ k b) = (b, θ) :=
  Prod.ext (annB_annPoint θ k b) rfl

theorem mk_eq_annK {x y : (𝓡∂ 2).boundary Annuli}
    (h : ConnectedComponents.mk x = ConnectedComponents.mk y) :
    x.1.2.1 = y.1.2.1 ∧ annB x = annB y := by
  have h1 := congrArg continuous_annK.connectedComponentsLift h
  have h2 := congrArg continuous_annB.connectedComponentsLift h
  simp only [Continuous.connectedComponentsLift_apply_coe] at h1 h2
  exact ⟨h1, h2⟩

theorem mk_annPoint (x : (𝓡∂ 2).boundary Annuli) (θ : UnitAddCircle) :
    ConnectedComponents.mk (annPoint θ x.1.2.1 (annB x)) = ConnectedComponents.mk x := by
  have hγ : Continuous fun θ' => annPoint θ' x.1.2.1 (annB x) :=
    Continuous.subtype_mk (continuous_id.prodMk continuous_const) _
  have hx : annPoint x.1.1 x.1.2.1 (annB x) = x :=
    boundary_ext rfl rfl (annB_annPoint _ _ _)
  have hs := (isConnected_range hγ).isPreconnected.subset_connectedComponent
    (x := x) ⟨x.1.1, hx⟩
  exact ConnectedComponents.coe_eq_coe'.2 (hs ⟨θ, rfl⟩)

theorem annGlue_image (x : (𝓡∂ 2).boundary Annuli) :
    annGlue '' {z | ConnectedComponents.mk z = ConnectedComponents.mk x} = {p | p.1 = annB x} := by
  ext ⟨b, θ⟩
  constructor
  · rintro ⟨z, hz, hzg⟩
    simp only [annGlue, Prod.mk.injEq] at hzg
    change b = annB x
    rw [← hzg.1, (mk_eq_annK hz).2]
  · intro hb
    refine ⟨annPoint θ x.1.2.1 (annB x), mk_annPoint x θ, ?_⟩
    simp only [annGlue, annB_annPoint]
    exact Prod.ext hb.symm rfl

/-- The shift to the next annulus. -/
noncomputable def annShift (x : (𝓡∂ 2).boundary Annuli) : (𝓡∂ 2).boundary Annuli :=
  ⟨((x.1.1, (x.1.2.1 + 1, x.1.2.2)) : Annuli),
    (mem_boundary_annuli ((x.1.1, (x.1.2.1 + 1, x.1.2.2)) : Annuli)).2
      ((mem_boundary_annuli x.1).1 x.2)⟩

theorem continuous_annShift : Continuous annShift :=
  Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
    (((continuous_of_discreteTopology (f := fun k : Fin 3 => k + 1)).comp continuous_annK).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))) _

theorem annShift_three (x : (𝓡∂ 2).boundary Annuli) : annShift (annShift (annShift x)) = x :=
  Subtype.ext (Prod.ext rfl (Prod.ext (by
    change x.1.2.1 + 1 + 1 + 1 = x.1.2.1
    generalize x.1.2.1 = k
    revert k; decide) rfl))

/-- The cyclic order, `k ↦ k + 1` on the three annuli. -/
noncomputable def annNext : Equiv.Perm (ConnectedComponents ((𝓡∂ 2).boundary Annuli)) where
  toFun := continuous_annShift.connectedComponentsMap
  invFun := (continuous_annShift.comp continuous_annShift).connectedComponentsMap
  left_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    simp only [Continuous.connectedComponentsMap_mk, Function.comp_apply, annShift_three]
  right_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    simp only [Continuous.connectedComponentsMap_mk, Function.comp_apply, annShift_three]

/-- The two singular circles of the annuli, the ends `t = 0` and `t = 1`, as two copies
of the unit circle. -/
noncomputable def annY (p : Bool × UnitAddCircle) : Circle ⊕ Circle :=
  Sum.map AddCircle.toCircle AddCircle.toCircle (Equiv.boolProdEquivSum UnitAddCircle p)

theorem annY_injective : Function.Injective annY :=
  (Sum.map_injective.2 ⟨AddCircle.injective_toCircle one_ne_zero,
    AddCircle.injective_toCircle one_ne_zero⟩).comp (Equiv.injective _)

theorem annY_surjective : Function.Surjective annY := by
  have h : Function.Surjective (@AddCircle.toCircle (1 : ℝ)) := fun z => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    refine ⟨((s / (2 * Real.pi) : ℝ) : UnitAddCircle), ?_⟩
    rw [AddCircle.toCircle_apply_mk]
    congr 1
    rw [div_one]
    exact mul_div_cancel₀ s (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  exact (Sum.map_surjective.2 ⟨h, h⟩).comp (Equiv.surjective _)

theorem continuous_annY : Continuous annY := by
  refine continuous_prod_of_discrete_left.2 fun b => ?_
  cases b
  · exact continuous_inl.comp AddCircle.continuous_toCircle
  · exact continuous_inr.comp AddCircle.continuous_toCircle

/-- The chart of the annuli at a boundary point, moved by `t` along the boundary. -/
theorem annuli_extChartAt_symm (x : (𝓡∂ 2).boundary Annuli) (t : ℝ) :
    (extChartAt (𝓡∂ 2) x.1).symm (extChartAt (𝓡∂ 2) x.1 x.1 + t • EuclideanSpace.single 1 1) =
      ((((circ (torusWindow (torusPick x.1.1)) x.1.1 + annSign (annB x) * t : ℝ) :
        UnitAddCircle)), x.1.2) := by
  have hE : (x.1.2.2 : ℝ) = annEnd (annB x) := by rw [annT x]; cases annB x <;> rfl
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · change ((annSign (annB x) * (annSign (annB x) * circ (torusWindow (torusPick x.1.1)) x.1.1 +
      t * 1) : ℝ) : UnitAddCircle) = _
    rw [mul_add, ← mul_assoc, annSign_mul_self, one_mul, mul_one]
  · apply Subtype.ext
    change ((projIcc 0 1 zero_le_one (annEnd (annB x) + annSign (annB x) *
      max (annSign (annB x) * ((x.1.2.2 : ℝ) - annEnd (annB x)) + t * 0) 0) : ℝ)) = x.1.2.2
    rw [hE]
    simp only [sub_self, mul_zero, add_zero, max_self]
    generalize annB x = e
    cases e
    · simp only [annEnd, Bool.false_eq_true, ↓reduceIte, projIcc_left, Icc.mk_zero, Icc.coe_zero]
    · simp only [annEnd, ↓reduceIte, projIcc_right, Icc.mk_one, Icc.coe_one]

/-- The glued boundary curves of the annuli run along their singular circles at speed
`±1`. -/
theorem annuli_glueCurve (x : (𝓡∂ 2).boundary Annuli) (t : ℝ) :
    PreFoam.glueCurve (fun x => annY (annGlue x)) x t =
      annY (annB x, ((circ (torusWindow (torusPick x.1.1)) x.1.1 + annSign (annB x) * t : ℝ) :
        UnitAddCircle)) := by
  have hm : ((((circ (torusWindow (torusPick x.1.1)) x.1.1 + annSign (annB x) * t : ℝ) :
      UnitAddCircle)), x.1.2) ∈ (𝓡∂ 2).boundary Annuli :=
    (mem_boundary_annuli _).2 ((mem_boundary_annuli x.1).1 x.2)
  simp only [PreFoam.glueCurve]
  rw [annuli_extChartAt_symm, dif_pos hm]
  rfl

/-- The singular circles of the annuli, read from the line. -/
theorem contMDiff_annY (b : Bool) :
    ContMDiff 𝓘(ℝ) (𝓡 1) ∞ fun u : ℝ => annY (b, (u : UnitAddCircle)) := by
  have h : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ fun u : ℝ => AddCircle.toCircle (u : UnitAddCircle) := by
    simp only [AddCircle.toCircle_apply_mk]
    exact contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  cases b
  · exact ContMDiff.inl.comp h
  · exact ContMDiff.inr.comp h

/-- The coordinate of the two circles in `ℂ`. -/
theorem contMDiff_annYCoe :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Sum.elim (fun z : Circle => (z : ℂ)) fun z : Circle => (z : ℂ)) := by
  have := finrank_real_complex_fact'
  exact ContMDiff.sumElim contMDiff_coe_sphere contMDiff_coe_sphere

theorem annYCoe_annY (b : Bool) (u : ℝ) :
    Sum.elim (fun z : Circle => (z : ℂ)) (fun z : Circle => (z : ℂ))
      (annY (b, (u : UnitAddCircle))) =
      Complex.exp ((2 * Real.pi / 1 * u : ℝ) * Complex.I) := by
  cases b
  · simp only [annY, Equiv.boolProdEquivSum, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte,
      Sum.map_inl, AddCircle.toCircle_apply_mk, div_one, Sum.elim_inl, Circle.coe_exp,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
  · simp only [annY, Equiv.boolProdEquivSum, Equiv.coe_fn_mk, ↓reduceIte, Sum.map_inr,
      AddCircle.toCircle_apply_mk, div_one, Sum.elim_inr, Circle.coe_exp, Complex.ofReal_mul,
      Complex.ofReal_ofNat]

/-- The glued boundary curves of the annuli have nonzero velocity. -/
theorem mfderiv_annY_ne (b : Bool) (c s : ℝ) (hs : s ≠ 0) :
    mfderiv 𝓘(ℝ) (𝓡 1) (fun t : ℝ => annY (b, ((c + s * t : ℝ) : UnitAddCircle))) 0 (1 : ℝ) ≠
      0 := by
  intro h
  have hγ : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ fun t : ℝ => annY (b, ((c + s * t : ℝ) : UnitAddCircle)) :=
    (contMDiff_annY b).comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
  have h8 : (∞ : WithTop ℕ∞) ≠ 0 := by
    simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]
  have hc := mfderiv_comp (I' := 𝓡 1) (x := (0 : ℝ))
    ((contMDiff_annYCoe.mdifferentiable h8) _) ((hγ.mdifferentiable h8) _)
  have h1 : mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (Sum.elim (fun z : Circle => (z : ℂ)) fun z : Circle => (z : ℂ))
      (annY (b, ((c + s * 0 : ℝ) : UnitAddCircle)))
      (mfderiv 𝓘(ℝ) (𝓡 1) (fun t : ℝ => annY (b, ((c + s * t : ℝ) : UnitAddCircle))) 0 (1 : ℝ)) =
        0 := by
    rw [h]; exact map_zero _
  have h0 : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) ((Sum.elim (fun z : Circle => (z : ℂ)) fun z : Circle => (z : ℂ)) ∘
      fun t : ℝ => annY (b, ((c + s * t : ℝ) : UnitAddCircle))) 0 (1 : ℝ) = 0 := by
    rw [hc]; exact h1
  rw [mfderiv_eq_fderiv] at h0
  have hf : HasDerivAt (fun t : ℝ => Complex.exp ((2 * Real.pi / 1 * (c + s * t) : ℝ) * Complex.I))
      (Complex.exp ((2 * Real.pi / 1 * (c + s * 0) : ℝ) * Complex.I) *
        ((2 * Real.pi / 1 * s : ℝ) * Complex.I)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => ((2 * Real.pi / 1 * (c + s * t) : ℝ) : ℂ) * Complex.I)
        ((2 * Real.pi / 1 * s : ℝ) * Complex.I) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).const_mul s).const_add c).const_mul
        (2 * Real.pi / 1)).ofReal_comp.mul_const Complex.I
      simpa only [div_one, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_add, id_eq,
        mul_one] using this
    exact h1.cexp
  have he : (Sum.elim (fun z : Circle => (z : ℂ)) fun z : Circle => (z : ℂ)) ∘
      (fun t : ℝ => annY (b, ((c + s * t : ℝ) : UnitAddCircle))) =
      fun t : ℝ => Complex.exp ((2 * Real.pi / 1 * (c + s * t) : ℝ) * Complex.I) := by
    funext t; exact annYCoe_annY b _
  rw [he, hf.hasFDerivAt.fderiv] at h0
  have h2 : Complex.exp ((2 * Real.pi / 1 * (c + s * 0) : ℝ) * Complex.I) *
      ((2 * Real.pi / 1 * s : ℝ) * Complex.I) = 0 := (one_smul ℝ _).symm.trans h0
  refine mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero ?_ Complex.I_ne_zero) h2
  exact_mod_cast mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) one_ne_zero) hs

theorem annSign_ne_zero (e : Bool) : annSign e ≠ 0 := by cases e <;> norm_num [annSign]

/-- A pre-foam with two singular circles: three annuli `S¹ × [0, 1]`, the three circles at
`t = 0` glued to one singular circle and those at `t = 1` to another, with the cyclic order
`0 → 1 → 2 → 0` of the annuli at both. -/
noncomputable def annuliPreFoam : PreFoam where
  S := Annuli
  orientable := ⟨annuliOrientation⟩
  Y := Circle ⊕ Circle
  glue x := annY (annGlue x)
  continuous_glue :=
    continuous_annY.comp (continuous_annB.prodMk (continuous_fst.comp continuous_subtype_val))
  contMDiffAt_glueCurve x := by
    rw [show PreFoam.glueCurve (fun x => annY (annGlue x)) x = fun t => annY (annB x,
      ((circ (torusWindow (torusPick x.1.1)) x.1.1 + annSign (annB x) * t : ℝ) : UnitAddCircle))
      from funext (annuli_glueCurve x)]
    exact ((contMDiff_annY _).comp
      (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff).contMDiffAt
  mfderiv_glueCurve_ne x := by
    rw [show PreFoam.glueCurve (fun x => annY (annGlue x)) x = fun t => annY (annB x,
      ((circ (torusWindow (torusPick x.1.1)) x.1.1 + annSign (annB x) * t : ℝ) : UnitAddCircle))
      from funext (annuli_glueCurve x)]
    exact mfderiv_annY_ne _ _ _ (annSign_ne_zero _)
  card_fiber y := by
    obtain ⟨⟨b, θ⟩, rfl⟩ := annY_surjective y
    have e : (fun x => annY (annGlue x)) ⁻¹' {annY (b, θ)} = annGlue ⁻¹' {(b, θ)} := by
      ext z; simp only [mem_preimage, mem_singleton_iff, annY_injective.eq_iff]
    rw [e]
    refine (Nat.card_congr (β := Fin 3)
      { toFun := fun z => z.1.1.2.1
        invFun := fun k => ⟨annPoint θ k b, annGlue_annPoint θ k b⟩
        left_inv := fun z => by
          obtain ⟨z, hz⟩ := z
          have hz' : annGlue z = (b, θ) := hz
          simp only [annGlue, Prod.mk.injEq] at hz'
          exact Subtype.ext (boundary_ext hz'.2.symm rfl (by rw [annB_annPoint, hz'.1]))
        right_inv := fun k => rfl }).trans (Nat.card_fin 3)
  injOn_circle x y hmk hg := by
    have hg' : annGlue x = annGlue y := annY_injective hg
    simp only [annGlue, Prod.mk.injEq] at hg'
    exact boundary_ext hg'.2 (mk_eq_annK hmk).1 hg'.1
  image_circle x y h := by
    have h' : annGlue x = annGlue y := annY_injective h
    simp only [annGlue, Prod.mk.injEq] at h'
    change (annY ∘ annGlue) '' _ = (annY ∘ annGlue) '' _
    rw [image_comp, image_comp, annGlue_image, annGlue_image, h'.1]
  next := annNext
  next_ne a := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    intro h
    have := (mk_eq_annK h).1
    change x.1.2.1 + 1 = x.1.2.1 at this
    revert this
    generalize x.1.2.1 = k
    revert k; decide
  next_next_next a := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    change ConnectedComponents.mk (annShift (annShift (annShift x))) = _
    rw [annShift_three]
  next_glue x := ⟨annShift x, rfl, rfl⟩
  dots _ := 0

/-- Pre-foams with singular circles exist: three annuli glued along both boundary triples have a
nonempty singular set.
Catalogue: qt-def-pre-foam. -/
theorem exists_nonempty_Y : ∃ U : PreFoam, Nonempty U.Y :=
  ⟨annuliPreFoam, ⟨Sum.inl 1⟩⟩

/-- The glued boundary curves of the three annuli run along their singular circles at speed `±1`.
Catalogue: qt-def-pre-foam. -/
theorem glueCurve_annuliPreFoam (x : annuliPreFoam.Boundary) (t : ℝ) :
    PreFoam.glueCurve annuliPreFoam.glue x t =
      annY (annB x, ((circ (torusWindow (torusPick x.1.1)) x.1.1 + annSign (annB x) * t : ℝ) :
        UnitAddCircle)) :=
  annuli_glueCurve x t

/-- The circles of a triple are identified via diffeomorphisms: every glued boundary curve of every
pre-foam has nonzero velocity, so a gluing homeomorphism of circles with a critical point is
excluded.
Catalogue: qt-def-pre-foam. -/
theorem mfderiv_glueCurve_ne_zero : ∀ (U : PreFoam) (x : U.Boundary),
    mfderiv 𝓘(ℝ) (𝓡 1) (PreFoam.glueCurve U.glue x) 0 (1 : ℝ) ≠ 0 :=
  fun U x => U.mfderiv_glueCurve_ne x

/-- The gluing is smooth: every glued boundary curve of every pre-foam is smooth at `0`, so a
gluing homeomorphism of circles that is `C¹` but not `C^∞` is excluded.
Catalogue: qt-def-pre-foam. -/
theorem contMDiffAt_glueCurve_zero : ∀ (U : PreFoam) (x : U.Boundary),
    ContMDiffAt 𝓘(ℝ) (𝓡 1) ∞ (PreFoam.glueCurve U.glue x) 0 :=
  fun U x => U.contMDiffAt_glueCurve x

/-- Instance: the swap of the two facets of `T² ⊔ T²` is an isomorphism of pre-foams from the one
whose facets carry `(d, e)` dots to the one whose facets carry `(e, d)` dots. -/
noncomputable def twoToriSwap (d e : ℕ) : Iso (twoToriPreFoam d e) (twoToriPreFoam e d) where
  toFun := Sum.swap
  isOpenEmbedding := (Homeomorph.sumComm FlatTorus FlatTorus).isOpenEmbedding
  mem_boundary_iff x := iff_of_false (not_mem_boundary_twoTori x) (not_mem_boundary_twoTori _)
  glue_iff x := (not_mem_boundary_twoTori x.1 x.2).elim
  next_iff x := (not_mem_boundary_twoTori x.1 x.2).elim
  dots_eq x := by
    rw [show (twoToriPreFoam e d).dots (ConnectedComponents.mk (Sum.swap x)) =
        Sum.elim (fun _ => e) (fun _ => d) (Sum.swap x) from
      (continuous_twoToriDots e d).connectedComponentsLift_apply_coe _,
      show (twoToriPreFoam d e).dots (ConnectedComponents.mk x) =
        Sum.elim (fun _ => d) (fun _ => e) x from
      (continuous_twoToriDots d e).connectedComponentsLift_apply_coe _]
    cases x <;> rfl
  surjective := Sum.swap_leftInverse.surjective

/-- Instance: the pre-foam `T² ⊔ T²` with one and two dots on its facets is isomorphic to the one
with two and one, by exchanging the two tori.
Catalogue: qt-def-isomorphism-of-pre-foams. -/
noncomputable def twoToriSwapOneTwo : Iso (twoToriPreFoam 1 2) (twoToriPreFoam 2 1) :=
  twoToriSwap 1 2

end PreFoam

namespace PreFoam

/-- Triple points exist: some pre-foam has a singular point over which exactly three boundary
points are glued. Catches a gluing two at a time (double curves instead of Y-circles), where the fibres of `glue` have two points.
Catalogue: qt-def-pre-foam. -/
theorem exists_card_glue_fiber_eq_three :
    ∃ (U : PreFoam) (y : U.Y), Nat.card (U.glue ⁻¹' {y}) = 3 :=
  ⟨annuliPreFoam, Sum.inl 1, annuliPreFoam.card_fiber _⟩

/-- A facet is closed: some pre-foam has a facet meeting a singular circle. Catches an open facet
(the image of the interior of the component only), which meets no singular circle.
A definition whose facet drops its boundary circles fails here.
Catalogue: qt-def-facet. -/
theorem exists_facet_inter_singularCircle_nonempty :
    ∃ (U : PreFoam) (i : ConnectedComponents U.S) (c : ConnectedComponents U.Y),
      (U.facet i ∩ U.singularCircle c).Nonempty := by
  let x : annuliPreFoam.Boundary := annPoint 0 0 false
  exact ⟨annuliPreFoam, ConnectedComponents.mk (x : annuliPreFoam.S),
    ConnectedComponents.mk (annuliPreFoam.glue x), annuliPreFoam.proj x, ⟨x, rfl, rfl⟩,
    ⟨x, ⟨x.2, rfl⟩, rfl⟩⟩

/-- Singular circles are told apart: some pre-foam has two distinct, disjoint singular circles.
Catches a singular circle that ignores its index (the whole singular set).
Catalogue: qt-def-singular-circle. -/
theorem exists_two_disjoint_singularCircles :
    ∃ (U : PreFoam) (c c' : ConnectedComponents U.Y), c ≠ c' ∧
      Disjoint (U.singularCircle c) (U.singularCircle c') := by
  have hne : (ConnectedComponents.mk (Sum.inl 1 : Circle ⊕ Circle)) ≠
      ConnectedComponents.mk (Sum.inr 1 : Circle ⊕ Circle) := fun h => by
    have hc : Continuous (Sum.elim (fun _ : Circle => true) fun _ : Circle => false) :=
      continuous_const.sumElim continuous_const
    have := congrArg hc.connectedComponentsLift h
    rw [hc.connectedComponentsLift_apply_coe, hc.connectedComponentsLift_apply_coe] at this
    exact Bool.noConfusion this
  exact ⟨annuliPreFoam, _, _, hne, annuliPreFoam.singularCircle_disjoint hne⟩

/-- The three annuli at a singular point follow one another in a cycle: some pre-foam has three
boundary points `x`, `y`, `z` glued to one singular point, on three different boundary circles,
with the circle of `y` next after that of `x`, that of `z` next after that of `y`, and that of `x`
next after that of `z` (the annuli `0`, `1`, `2` of the three-annuli pre-foam at the point of angle
`0` of the end `t = 0`). Catches a cyclic order that closes after two steps.
Catalogue: qt-def-pre-foam. -/
theorem exists_cyclic_triple :
    ∃ (U : PreFoam) (x y z : U.Boundary), U.glue x = U.glue y ∧ U.glue y = U.glue z ∧
      ConnectedComponents.mk x ≠ ConnectedComponents.mk y ∧
      ConnectedComponents.mk y ≠ ConnectedComponents.mk z ∧
      ConnectedComponents.mk z ≠ ConnectedComponents.mk x ∧
      U.next (ConnectedComponents.mk x) = ConnectedComponents.mk y ∧
      U.next (ConnectedComponents.mk y) = ConnectedComponents.mk z ∧
      U.next (ConnectedComponents.mk z) = ConnectedComponents.mk x := by
  let x : annuliPreFoam.Boundary := annPoint 0 0 false
  refine ⟨annuliPreFoam, x, annShift x, annShift (annShift x), rfl, rfl, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · exact fun h => annuliPreFoam.next_ne (ConnectedComponents.mk x)
      (show annuliPreFoam.next (ConnectedComponents.mk x) = ConnectedComponents.mk x from h.symm)
  · exact fun h => annuliPreFoam.next_ne (ConnectedComponents.mk (annShift x))
      (show annuliPreFoam.next (ConnectedComponents.mk (annShift x)) =
        ConnectedComponents.mk (annShift x) from h.symm)
  · exact fun h => annuliPreFoam.next_next_ne (ConnectedComponents.mk x)
      (show annuliPreFoam.next (annuliPreFoam.next (ConnectedComponents.mk x)) =
        ConnectedComponents.mk x from h)
  · exact annuliPreFoam.next_next_next (ConnectedComponents.mk x)

/-- Isomorphisms match dots, on a dotted example: some pre-foam carrying a dot is such that the
identity is an isomorphism onto a re-dotted copy only when the dots agree. Catches inclusions that
only bound the dots.
A definition in which `dots_eq` is an inequality fails here: the identity maps onto the dotless copy.
Catalogue: qt-def-isomorphism-of-pre-foams. -/
theorem exists_dots_eq_of_iso_id : ∃ U : PreFoam, (∃ i, U.dots i ≠ 0) ∧
    ∀ (d : ConnectedComponents U.S → ℕ) (e : U.Iso { U with dots := d }),
      (∀ x, e.toFun x = x) → d = U.dots :=
  ⟨torusPreFoam 1, ⟨ConnectedComponents.mk (0 : FlatTorus), one_ne_zero⟩,
    fun _ e he => Iso.dots_eq_of_id _ e he⟩

/-- One dot punctured out lowers `χ` by one: on a dotless pre-foam with a facet `c`, one dot on `c`
gives `χ - 1`. Catches dots added instead of punctured out (`χ + 1`).
Catalogue: qt-def-euler-characteristic. -/
theorem exists_eulerChar_one_dot : ∃ (U : PreFoam) (c : ConnectedComponents U.S),
    (∀ i, U.dots i = 0) ∧
      ({ U with dots := Set.indicator {c} fun _ => 1 } : PreFoam).eulerChar = U.eulerChar - 1 := by
  refine ⟨torusPreFoam 0, ConnectedComponents.mk (0 : FlatTorus), fun _ => rfl, ?_⟩
  rw [eulerChar_withDots]
  have h0 : ∑ᶠ i, ((torusPreFoam 0).dots i : ℤ) = 0 := finsum_zero
  have h1 : ∀ {α : Type} (c : α), ∑ᶠ i, ((Set.indicator {c} (fun _ => 1) i : ℕ) : ℤ) = 1 := by
    intro α c
    rw [finsum_eq_single _ c
      (fun i hi => by simp [Set.indicator_of_notMem (Set.notMem_singleton_iff.2 hi)])]
    simp
  rw [h0, h1]
  ring

/-- Zero boundary tangents are not compatibly oriented: on a pre-foam with glued boundary points,
the constant map has zero tangents and does not orient the annuli compatibly. Catches a
non-strict compatibility condition.
A condition with `0 ≤` instead of `0 <` accepts zero tangents.
Catalogue: qt-def-closed-foam. -/
theorem exists_not_isCompatiblyOriented_of_zero :
    ∃ (U : PreFoam) (o : ManifoldOrientation (𝓡∂ 2) U.S) (f : U.S → Fin 3 → ℝ),
      (∃ x y : U.Boundary, U.glue x = U.glue y) ∧
      (∀ x y : U.Boundary, U.glue x = U.glue y →
        ∑ i, U.boundaryTangent o f x i * U.boundaryTangent o f y i = 0) ∧
      ¬ U.IsCompatiblyOriented o f := by
  have h0 : ∀ (o : ManifoldOrientation (𝓡∂ 2) annuliPreFoam.S) (x : annuliPreFoam.S),
      annuliPreFoam.boundaryTangent o (fun _ => 0) x = 0 := by
    intro o x
    simp only [boundaryTangent, mfderiv_const]
    rfl
  let x : annuliPreFoam.Boundary := annPoint 0 0 false
  refine ⟨annuliPreFoam, annuliPreFoam.orientable.some, fun _ => 0, ⟨x, x, rfl⟩,
    fun _ _ _ => by simp [h0], fun h => ?_⟩
  have := h x x rfl
  simp [h0] at this

/-- Rule (1) on the empty surface: some empty pre-foam evaluates to `1` (the empty product).
Catches a sum over components, which gives `0`.
Catalogue: qt-def-pre-foam-evaluation. -/
theorem exists_isEmpty_hasEvaluation_one : ∃ U : PreFoam, IsEmpty U.S ∧ U.HasEvaluation 1 :=
  ⟨emptyPreFoam, inferInstanceAs (IsEmpty (Fin 0)), hasEvaluation_empty⟩

/-- Rule (4) values: `F(θ(0, 1, 2)) = 1`, `F(θ(2, 1, 0)) = -1`, `F(θ(1, 1, 1)) = 0`. Catches the
opposite sign convention.
Catalogue: qt-def-pre-foam-evaluation. -/
theorem thetaValue_test :
    thetaValue 0 1 2 = 1 ∧ thetaValue 2 1 0 = -1 ∧ thetaValue 1 1 1 = 0 := by
  decide

end PreFoam

namespace KhovanovSl3

/-- The handle of the copairing evaluates to the rank: `ε(m(Δ(1))) = 3`. Catches the opposite sign
of `Δ(1)` (dual basis `(X², X, 1)`), which gives `-3`.
Catalogue: qt-def-pre-foam-evaluation. -/
theorem counit_mul_comulOne :
    counit (TensorProduct.lift (LinearMap.mul ℤ FrobeniusRing) comulOne) = 3 := by
  obtain ⟨h2, -, -⟩ := counit_values
  simp only [comulOne, map_neg, map_add, TensorProduct.lift.tmul, LinearMap.mul_apply', one_mul,
    mul_one, ← pow_two, h2]
  norm_num

end KhovanovSl3

namespace PreFoam

/-- The lift `t ↦ t - sin (2πt) / (2π)` of a circle homeomorphism with critical points at
the integers. -/
noncomputable def critLift (t : ℝ) : ℝ := t - Real.sin (2 * Real.pi * t) / (2 * Real.pi)

theorem critLift_add_int (t : ℝ) (n : ℤ) : critLift (t + n) = critLift t + n := by
  have h : 2 * Real.pi * (t + n) = 2 * Real.pi * t + n * (2 * Real.pi) := by ring
  simp only [critLift]
  rw [h, Real.sin_add_int_mul_two_pi]
  ring

theorem contDiff_critLift : ContDiff ℝ ∞ critLift :=
  contDiff_id.sub ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _)

theorem hasDerivAt_critLift (t : ℝ) :
    HasDerivAt critLift (1 - Real.cos (2 * Real.pi * t)) t := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have h := ((hasDerivAt_id t).const_mul (2 * Real.pi)).sin.div_const (2 * Real.pi)
  refine ((hasDerivAt_id t).sub h).congr_deriv ?_
  rw [id, mul_one, mul_div_assoc, div_self hπ, mul_one]

theorem critLift_strictMono : StrictMono critLift := by
  intro s t hst
  have hπ := Real.pi_pos
  obtain ⟨d, hd⟩ : ∃ d, d = Real.pi * (t - s) := ⟨_, rfl⟩
  have hd0 : 0 < d := hd ▸ mul_pos hπ (sub_pos.2 hst)
  have h1 : Real.sin d < d := Real.sin_lt hd0
  have h2 : -d < Real.sin d := by
    rcases le_or_gt d 1 with h | h
    · have := Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith [Real.two_le_pi])
      linarith
    · linarith [Real.neg_one_le_sin d]
  have e1 : (2 * Real.pi * t - 2 * Real.pi * s) / 2 = d := by rw [hd]; ring
  have hc1 := Real.cos_le_one ((2 * Real.pi * t + 2 * Real.pi * s) / 2)
  have hc2 := Real.neg_one_le_cos ((2 * Real.pi * t + 2 * Real.pi * s) / 2)
  have hk : Real.sin d * Real.cos ((2 * Real.pi * t + 2 * Real.pi * s) / 2) < d := by
    rcases le_or_gt 0 (Real.sin d) with hs | hs
    · have := mul_le_of_le_one_right hs hc1
      linarith
    · have := mul_nonpos_of_nonpos_of_nonneg hs.le (by linarith : (0 : ℝ) ≤
        Real.cos ((2 * Real.pi * t + 2 * Real.pi * s) / 2) + 1)
      linarith
  have e2 : (t - s) * (2 * Real.pi) = 2 * d := by rw [hd]; ring
  have key : (Real.sin (2 * Real.pi * t) - Real.sin (2 * Real.pi * s)) / (2 * Real.pi) < t - s := by
    rw [div_lt_iff₀ (by positivity), Real.sin_sub_sin, e1, e2]
    linarith
  simp only [critLift]
  rw [sub_div] at key
  linarith

theorem critLift_surjective : Function.Surjective critLift := by
  intro u
  have hb : ∀ t, abs (Real.sin (2 * Real.pi * t) / (2 * Real.pi)) ≤ 1 / 2 := by
    intro t
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), div_le_iff₀ (by positivity)]
    nlinarith [Real.abs_sin_le_one (2 * Real.pi * t), Real.two_le_pi]
  have h1 := abs_le.1 (hb (u - 1))
  have h2 := abs_le.1 (hb (u + 1))
  have hm : u ∈ Icc (critLift (u - 1)) (critLift (u + 1)) :=
    ⟨by simp only [critLift]; linarith, by simp only [critLift]; linarith⟩
  obtain ⟨t, ht⟩ := intermediate_value_univ (u - 1) (u + 1) contDiff_critLift.continuous hm
  exact ⟨t, ht⟩

theorem periodic_critLift : Function.Periodic (fun t => ((critLift t : ℝ) : UnitAddCircle)) 1 := by
  intro t
  have h := critLift_add_int t 1
  rw [Int.cast_one] at h
  change ((critLift (t + 1) : ℝ) : UnitAddCircle) = ((critLift t : ℝ) : UnitAddCircle)
  rw [h]
  exact AddCircle.coe_add_period (p := (1 : ℝ)) (critLift t)

/-- The circle homeomorphism `t ↦ t - sin (2πt) / (2π)`. -/
noncomputable def critCircle (θ : UnitAddCircle) : UnitAddCircle := periodic_critLift.lift θ

theorem critCircle_coe (t : ℝ) : critCircle (t : UnitAddCircle) = (critLift t : UnitAddCircle) :=
  periodic_critLift.lift_coe t

theorem continuous_critCircle : Continuous critCircle := by
  have hc : Continuous fun t : ℝ => ((critLift t : ℝ) : UnitAddCircle) :=
    (AddCircle.continuous_mk' (1 : ℝ)).comp contDiff_critLift.continuous
  exact continuous_quot_lift _ hc

theorem coe_int (n : ℤ) : ((n : ℝ) : UnitAddCircle) = 0 :=
  (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).2 ⟨n, by rw [zsmul_eq_mul, mul_one]⟩

theorem critCircle_injective : Function.Injective critCircle := by
  intro θ θ' h
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ'
  change critCircle (s : UnitAddCircle) = critCircle (t : UnitAddCircle) at h
  rw [critCircle_coe, critCircle_coe, ← sub_eq_zero, ← AddCircle.coe_sub,
    AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  rw [zsmul_eq_mul, mul_one] at hn
  have hst : s = t + n := critLift_strictMono.injective (by rw [critLift_add_int]; linarith)
  change ((s : ℝ) : UnitAddCircle) = (t : UnitAddCircle)
  rw [hst, AddCircle.coe_add, coe_int, add_zero]

theorem critCircle_surjective : Function.Surjective critCircle := by
  intro θ
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective θ
  obtain ⟨t, ht⟩ := critLift_surjective u
  exact ⟨t, by rw [critCircle_coe, ht]⟩

/-- The glued boundary curve of any gluing of the annuli, read on the moved point. -/
theorem annuli_glueCurve_apply {Y : Type} (g : (𝓡∂ 2).boundary Annuli → Y)
    (x : (𝓡∂ 2).boundary Annuli) (t : ℝ) :
    PreFoam.glueCurve g x t =
      g ⟨((((circ (torusWindow (torusPick x.1.1)) x.1.1 + annSign (annB x) * t : ℝ) :
        UnitAddCircle)), x.1.2), (mem_boundary_annuli _).2 ((mem_boundary_annuli x.1).1 x.2)⟩ := by
  simp only [PreFoam.glueCurve]
  rw [annuli_extChartAt_symm]
  exact dif_pos _

theorem critGlue_glueCurve (x : (𝓡∂ 2).boundary Annuli) :
    PreFoam.glueCurve (fun x => annY (annB x, critCircle x.1.1)) x = fun t => annY (annB x,
      ((critLift (circ (torusWindow (torusPick x.1.1)) x.1.1 + annSign (annB x) * t) : ℝ) :
        UnitAddCircle)) := by
  funext t
  rw [annuli_glueCurve_apply, ← critCircle_coe]
  rfl

/-- A near miss of the immersion clause: on the three annuli, the gluing through the smooth circle
homeomorphism `t ↦ t - sin (2πt) / (2π)` has every field of a pre-foam but
`mfderiv_glueCurve_ne`: it is continuous, smooth along the boundary, `3`-to-`1`, injective on each
boundary circle, matches whole circles and admits the cyclic order of `annuliPreFoam`, yet the glued
boundary curve through `(0, 0, 0)` has velocity `0`.
All three annuli pass through the same map, so the induced identifications of the circles are
identities: the failure is relative to the atlas of `Y`.
Catalogue: qt-def-pre-foam. -/
theorem exists_nearMiss_mfderiv_glueCurve :
    ∃ glue : (𝓡∂ 2).boundary (UnitAddCircle × (Fin 3 × Icc (0 : ℝ) 1)) → Circle ⊕ Circle,
      Continuous glue ∧ (∀ x, ContMDiffAt 𝓘(ℝ) (𝓡 1) ∞ (PreFoam.glueCurve glue x) 0) ∧
      (∀ y, Nat.card (glue ⁻¹' {y}) = 3) ∧
      (∀ x y, ConnectedComponents.mk x = ConnectedComponents.mk y → glue x = glue y → x = y) ∧
      (∀ x y, glue x = glue y →
        glue '' {z | ConnectedComponents.mk z = ConnectedComponents.mk x} =
          glue '' {z | ConnectedComponents.mk z = ConnectedComponents.mk y}) ∧
      (∃ next : Equiv.Perm (ConnectedComponents
          ((𝓡∂ 2).boundary (UnitAddCircle × (Fin 3 × Icc (0 : ℝ) 1)))),
        (∀ a, next a ≠ a) ∧ (∀ a, next (next (next a)) = a) ∧
        ∀ x, ∃ y, glue y = glue x ∧ ConnectedComponents.mk y = next (ConnectedComponents.mk x)) ∧
      ∃ x, mfderiv 𝓘(ℝ) (𝓡 1) (PreFoam.glueCurve glue x) 0 (1 : ℝ) = 0 := by
  have hG : Function.Bijective critCircle := ⟨critCircle_injective, critCircle_surjective⟩
  let G := Equiv.ofBijective critCircle hG
  refine ⟨fun x => annY (annB x, critCircle x.1.1),
    continuous_annY.comp (continuous_annB.prodMk
      (continuous_critCircle.comp (continuous_fst.comp continuous_subtype_val))), ?_, ?_, ?_, ?_,
    ⟨annuliPreFoam.next, annuliPreFoam.next_ne, annuliPreFoam.next_next_next,
      fun x => ⟨annShift x, rfl, rfl⟩⟩, ?_⟩
  · intro x
    rw [critGlue_glueCurve]
    exact ((contMDiff_annY _).comp (contDiff_critLift.comp
      (contDiff_const.add (contDiff_const.mul contDiff_id))).contMDiff).contMDiffAt
  · intro y
    obtain ⟨⟨b, θ⟩, rfl⟩ := annY_surjective y
    have e : (fun x : (𝓡∂ 2).boundary Annuli => annY (annB x, critCircle x.1.1)) ⁻¹'
        {annY (b, θ)} = annGlue ⁻¹' {(b, G.symm θ)} := by
      ext z
      simp only [mem_preimage, mem_singleton_iff, annY_injective.eq_iff, annGlue, Prod.mk.injEq]
      rw [G.eq_symm_apply]
      rfl
    have e' : annuliPreFoam.glue ⁻¹' {annY (b, G.symm θ)} = annGlue ⁻¹' {(b, G.symm θ)} := by
      ext z
      simp only [mem_preimage]
      exact annY_injective.eq_iff
    rw [e, ← e']
    exact annuliPreFoam.card_fiber (annY (b, G.symm θ))
  · intro x y hmk hg
    have hg' := annY_injective hg
    simp only [Prod.mk.injEq] at hg'
    exact boundary_ext (critCircle_injective hg'.2) (mk_eq_annK hmk).1 hg'.1
  · intro x y h
    have h' := annY_injective h
    simp only [Prod.mk.injEq] at h'
    have e : ∀ w : (𝓡∂ 2).boundary Annuli,
        (fun x : (𝓡∂ 2).boundary Annuli => annY (annB x, critCircle x.1.1)) ''
          {z | ConnectedComponents.mk z = ConnectedComponents.mk w} =
        (annY ∘ Prod.map id critCircle) '' {p | p.1 = annB w} := by
      intro w
      rw [← annGlue_image, ← image_comp]
      rfl
    rw [e, e, h'.1]
  · let x : (𝓡∂ 2).boundary Annuli := annPoint 0 0 false
    refine ⟨x, ?_⟩
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1
      (coe_circ (ne_torusWindow_torusPick (0 : UnitAddCircle)))
    rw [zsmul_eq_mul, mul_one] at hn
    rw [critGlue_glueCurve]
    set c := circ (torusWindow (torusPick x.1.1)) x.1.1
    set σ := annSign (annB x)
    have hh : HasDerivAt (fun t => critLift (c + σ * t)) ((1 - Real.cos (2 * Real.pi * (c + σ * 0)))
        * σ) 0 := by
      have := (hasDerivAt_critLift (c + σ * 0)).comp (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add c)
      rwa [mul_one] at this
    have hc : c = n := hn.symm
    have h0 : (1 - Real.cos (2 * Real.pi * (c + σ * 0))) * σ = 0 := by
      rw [mul_zero, add_zero, hc, show 2 * Real.pi * (n : ℝ) = n * (2 * Real.pi) by ring,
        Real.cos_int_mul_two_pi, sub_self, zero_mul]
    have h8 : (∞ : WithTop ℕ∞) ≠ 0 := by
      simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]
    have hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun t => critLift (c + σ * t) :=
      (contDiff_critLift.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).contMDiff
    have hcomp := mfderiv_comp (x := (0 : ℝ))
      (((contMDiff_annY (annB x)).mdifferentiable h8) _) ((hγ.mdifferentiable h8) _)
    change mfderiv 𝓘(ℝ) (𝓡 1) ((fun u : ℝ => annY (annB x, (u : UnitAddCircle))) ∘
      fun t => critLift (c + σ * t)) 0 (1 : ℝ) = 0
    have hd : fderiv ℝ (fun t => critLift (c + σ * t)) 0 (1 : ℝ) = 0 := by
      change deriv (fun t => critLift (c + σ * t)) 0 = 0
      rw [hh.deriv, h0]
    have hm0 : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t => critLift (c + σ * t)) 0 (1 : ℝ) = 0 := by
      rw [mfderiv_eq_fderiv]
      exact hd
    rw [hcomp]
    exact (congrArg (mfderiv 𝓘(ℝ) (𝓡 1) (fun u : ℝ => annY (annB x, (u : UnitAddCircle)))
      (critLift (c + σ * 0))) hm0).trans (map_zero _)

end PreFoam

end FoamSanity

open Set Topology Real
open scoped Manifold ContDiff

namespace QT.Witnesses.Skein.Foam.Basic

open PreFoam

/-- The torus of revolution in coordinates. -/
noncomputable def torusCoord (u v : ℝ) : Fin 3 → ℝ :=
  ![(2 + cos (2 * π * v)) * cos (2 * π * u), (2 + cos (2 * π * v)) * sin (2 * π * u),
    sin (2 * π * v)]

/-- The torus of revolution on the flat torus. -/
noncomputable def torusMap (p : FlatTorus) : Fin 3 → ℝ :=
  ![(2 + (AddCircle.toCircle p.2 : ℂ).re) * (AddCircle.toCircle p.1 : ℂ).re,
    (2 + (AddCircle.toCircle p.2 : ℂ).re) * (AddCircle.toCircle p.1 : ℂ).im,
    (AddCircle.toCircle p.2 : ℂ).im]

theorem toCircle_re (u : ℝ) :
    (AddCircle.toCircle (u : UnitAddCircle) : ℂ).re = cos (2 * π * u) := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, div_one]

theorem toCircle_im (u : ℝ) :
    (AddCircle.toCircle (u : UnitAddCircle) : ℂ).im = sin (2 * π * u) := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, div_one]

theorem torusMap_coe (u v : ℝ) :
    torusMap ((u : UnitAddCircle), (v : UnitAddCircle)) = torusCoord u v := by
  simp only [torusMap, torusCoord, toCircle_re, toCircle_im]

theorem torusChart_symm_apply (c : Bool × Bool) (v : EuclideanHalfSpace 2) :
    (torusChart c).symm v = (((v.1 0 : ℝ) : UnitAddCircle), ((v.1 1 : ℝ) : UnitAddCircle)) :=
  rfl

theorem torusMap_extChartAt_symm (x : FlatTorus) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ range (𝓡∂ 2)) :
    torusMap ((extChartAt (𝓡∂ 2) x).symm y) = torusCoord (y 0) (y 1) := by
  rw [range_modelWithCornersEuclideanHalfSpace] at hy
  have hy0 : (0 : ℝ) ≤ y 0 := hy
  rw [extChartAt_coe_symm]
  change torusMap ((torusChart _).symm ((𝓡∂ 2).symm y)) = _
  rw [torusChart_symm_apply, torusMap_coe]
  simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left hy0]

/-- The torus of revolution in the coordinates of a chart. -/
noncomputable def torusInChart (y : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ := torusCoord (y 0) (y 1)

theorem contDiff_torusInChart : ContDiff ℝ ∞ torusInChart := by
  have h0 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) => y 0) :=
    contDiff_piLp_apply 2
  have h1 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) => y 1) :=
    contDiff_piLp_apply 2
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp only [torusInChart, torusCoord] <;> simp <;> fun_prop

theorem continuous_torusMap : Continuous torusMap := by
  have c1 : Continuous fun p : FlatTorus => (AddCircle.toCircle p.1 : ℂ) :=
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_fst)
  have c2 : Continuous fun p : FlatTorus => (AddCircle.toCircle p.2 : ℂ) :=
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_snd)
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [torusMap] <;> simp <;> fun_prop

theorem extChartAt_self_mem_range (x : FlatTorus) :
    extChartAt (𝓡∂ 2) x x ∈ range (𝓡∂ 2) := by
  rw [extChartAt_coe]; exact mem_range_self _

theorem contMDiff_torusMap : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ torusMap := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuous_torusMap.continuousAt, ?_⟩
  rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp]
  exact contDiff_torusInChart.contDiffWithinAt.congr (fun y hy => torusMap_extChartAt_symm x hy)
    (torusMap_extChartAt_symm x (extChartAt_self_mem_range x))

theorem mfderiv_torusMap (x : FlatTorus) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) torusMap x =
      fderiv ℝ torusInChart (extChartAt (𝓡∂ 2) x x) := by
  rw [((contMDiff_torusMap x).mdifferentiableAt (by simp)).mfderiv]
  have hpt := extChartAt_self_mem_range x
  rw [fderivWithin_congr (f := torusInChart)
    (fun y hy => by
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        Function.id_comp]
      exact torusMap_extChartAt_symm x hy)
    (by
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        Function.id_comp]
      exact torusMap_extChartAt_symm x hpt)]
  exact (contDiff_torusInChart.differentiable (by simp) _).fderivWithin
    ((𝓡∂ 2).uniqueDiffOn _ hpt)

/-- The partial derivative of the torus of revolution in `u`. -/
noncomputable def partialU (u v : ℝ) : Fin 3 → ℝ :=
  ![-(2 * π * (2 + cos (2 * π * v)) * sin (2 * π * u)),
    2 * π * (2 + cos (2 * π * v)) * cos (2 * π * u), 0]

/-- The partial derivative of the torus of revolution in `v`. -/
noncomputable def partialV (u v : ℝ) : Fin 3 → ℝ :=
  ![-(2 * π * sin (2 * π * v) * cos (2 * π * u)), -(2 * π * sin (2 * π * v) * sin (2 * π * u)),
    2 * π * cos (2 * π * v)]

theorem hasDerivAt_torusCoord_u (u v : ℝ) :
    HasDerivAt (fun t => torusCoord (u + t) v) (partialU u v) 0 := by
  have hl : HasDerivAt (fun t : ℝ => 2 * π * (u + t)) (2 * π * 1) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_add u).const_mul (2 * π)
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · refine (hl.cos.const_mul (2 + cos (2 * π * v))).congr_deriv ?_
    show _ = (-(2 * π * (2 + cos (2 * π * v)) * sin (2 * π * u)))
    simp only [add_zero, mul_one]; ring
  · refine (hl.sin.const_mul (2 + cos (2 * π * v))).congr_deriv ?_
    show _ = (2 * π * (2 + cos (2 * π * v)) * cos (2 * π * u))
    simp only [add_zero, mul_one]; ring
  · exact hasDerivAt_const (0 : ℝ) (sin (2 * π * v))

theorem hasDerivAt_torusCoord_v (u v : ℝ) :
    HasDerivAt (fun t => torusCoord u (v + t)) (partialV u v) 0 := by
  have hl : HasDerivAt (fun t : ℝ => 2 * π * (v + t)) (2 * π * 1) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_add v).const_mul (2 * π)
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · refine ((hl.cos.const_add 2).mul_const (cos (2 * π * u))).congr_deriv ?_
    show _ = (-(2 * π * sin (2 * π * v) * cos (2 * π * u)))
    simp only [add_zero, mul_one]; ring
  · refine ((hl.cos.const_add 2).mul_const (sin (2 * π * u))).congr_deriv ?_
    show _ = (-(2 * π * sin (2 * π * v) * sin (2 * π * u)))
    simp only [add_zero, mul_one]; ring
  · refine hl.sin.congr_deriv ?_
    show _ = 2 * π * cos (2 * π * v)
    simp only [add_zero, mul_one]; ring

theorem hasDerivAt_line (p : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    HasDerivAt (torusInChart ∘ fun t : ℝ => p + t • EuclideanSpace.single j (1 : ℝ))
      (fderiv ℝ torusInChart p (EuclideanSpace.single j 1)) 0 := by
  have hL := (contDiff_torusInChart.differentiable (by simp) p).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => p + t • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j 1) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add p
  exact hL.comp_hasDerivAt_of_eq 0 hline (by simp)

theorem fderiv_torusInChart_single_zero (p : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ torusInChart p (EuclideanSpace.single 0 1) = partialU (p 0) (p 1) := by
  have h1 := hasDerivAt_line p 0
  have e : (torusInChart ∘ fun t : ℝ => p + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      fun t => torusCoord (p 0 + t) (p 1) := by
    funext t; simp [torusInChart]
  rw [e] at h1
  exact h1.unique (hasDerivAt_torusCoord_u _ _)

theorem fderiv_torusInChart_single_one (p : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ torusInChart p (EuclideanSpace.single 1 1) = partialV (p 0) (p 1) := by
  have h1 := hasDerivAt_line p 1
  have e : (torusInChart ∘ fun t : ℝ => p + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      fun t => torusCoord (p 0) (p 1 + t) := by
    funext t; simp [torusInChart]
  rw [e] at h1
  exact h1.unique (hasDerivAt_torusCoord_v _ _)

theorem injective_fderiv_torusInChart (p : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (fderiv ℝ torusInChart p) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hw' : w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  rw [hw', map_add, map_smul, map_smul, fderiv_torusInChart_single_zero,
    fderiv_torusInChart_single_one] at hw
  have c0 := congrFun hw 0
  have c1 := congrFun hw 1
  have c2 := congrFun hw 2
  simp [partialU, partialV] at c0 c1 c2
  have hu := sin_sq_add_cos_sq (2 * π * p 0)
  have hv := sin_sq_add_cos_sq (2 * π * p 1)
  have hK : 0 < 2 * π * (2 + cos (2 * π * p 1)) :=
    mul_pos (by positivity) (by linarith [neg_one_le_cos (2 * π * p 1)])
  have ha : w 0 * (2 * π * (2 + cos (2 * π * p 1))) = 0 := by
    linear_combination (-sin (2 * π * p 0)) * c0 + cos (2 * π * p 0) * c1 -
      w 0 * (2 * π * (2 + cos (2 * π * p 1))) * hu
  have hb : w 1 * (2 * π * sin (2 * π * p 1)) = 0 := by
    linear_combination (-cos (2 * π * p 0)) * c0 + (-sin (2 * π * p 0)) * c1 -
      w 1 * (2 * π * sin (2 * π * p 1)) * hu
  have a0 : w 0 = 0 := (mul_eq_zero.1 ha).resolve_right hK.ne'
  have b0 : w 1 = 0 := by
    rcases c2 with h | h
    · exact h
    · rcases mul_eq_zero.1 hb with h' | h'
      · exact h'
      · rcases mul_eq_zero.1 h' with h'' | h''
        · exact absurd h'' (by positivity)
        · rw [h, h''] at hv; norm_num at hv
  ext i
  fin_cases i <;> simp [a0, b0]

theorem injective_mfderiv_torusMap (x : FlatTorus) :
    Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) torusMap x) := by
  rw [mfderiv_torusMap]
  exact injective_fderiv_torusInChart _

theorem circle_re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe z
  rw [Complex.normSq_apply] at this
  linear_combination this

theorem injective_torusMap : Function.Injective torusMap := by
  intro p q h
  have h0 : (2 + (AddCircle.toCircle p.2 : ℂ).re) * (AddCircle.toCircle p.1 : ℂ).re =
      (2 + (AddCircle.toCircle q.2 : ℂ).re) * (AddCircle.toCircle q.1 : ℂ).re := congrFun h 0
  have h1 : (2 + (AddCircle.toCircle p.2 : ℂ).re) * (AddCircle.toCircle p.1 : ℂ).im =
      (2 + (AddCircle.toCircle q.2 : ℂ).re) * (AddCircle.toCircle q.1 : ℂ).im := congrFun h 1
  have h2 : (AddCircle.toCircle p.2 : ℂ).im = (AddCircle.toCircle q.2 : ℂ).im := congrFun h 2
  have hz := circle_re_sq_add_im_sq (AddCircle.toCircle p.1)
  have hz' := circle_re_sq_add_im_sq (AddCircle.toCircle q.1)
  have hw := circle_re_sq_add_im_sq (AddCircle.toCircle p.2)
  have hw' := circle_re_sq_add_im_sq (AddCircle.toCircle q.2)
  set zr := (AddCircle.toCircle p.1 : ℂ).re
  set zi := (AddCircle.toCircle p.1 : ℂ).im
  set zr' := (AddCircle.toCircle q.1 : ℂ).re
  set zi' := (AddCircle.toCircle q.1 : ℂ).im
  set a := (AddCircle.toCircle p.2 : ℂ).re with ha
  set a' := (AddCircle.toCircle q.2 : ℂ).re with ha'
  have hA : 0 < 2 + a := by nlinarith [(AddCircle.toCircle p.2 : ℂ).im]
  have hA' : 0 < 2 + a' := by nlinarith [(AddCircle.toCircle q.2 : ℂ).im]
  have hsq : (2 + a - (2 + a')) * ((2 + a) + (2 + a')) = 0 := by
    linear_combination ((2 + a) * zr + (2 + a') * zr') * h0 +
      ((2 + a) * zi + (2 + a') * zi') * h1 - (2 + a) ^ 2 * hz + (2 + a') ^ 2 * hz'
  have hAA : 2 + a = 2 + a' := sub_eq_zero.1 ((mul_eq_zero.1 hsq).resolve_right (by linarith))
  rw [← hAA] at h0 h1
  have e1 : AddCircle.toCircle p.1 = AddCircle.toCircle q.1 :=
    Circle.ext (Complex.ext (mul_left_cancel₀ hA.ne' h0) (mul_left_cancel₀ hA.ne' h1))
  have e2 : AddCircle.toCircle p.2 = AddCircle.toCircle q.2 :=
    Circle.ext (Complex.ext (by linarith) h2)
  exact Prod.ext (AddCircle.injective_toCircle one_ne_zero e1)
    (AddCircle.injective_toCircle one_ne_zero e2)

/-- The torus of revolution on the CW-complex of the dotless torus pre-foam. -/
noncomputable def torusEmbed : (torusPreFoam 0).Space → Fin 3 → ℝ :=
  Quot.lift torusMap fun x _ h => by
    obtain ⟨hx, -⟩ := h
    exact (not_mem_boundary_flatTorus x hx).elim

theorem torusEmbed_comp_proj : torusEmbed ∘ (torusPreFoam 0).proj = torusMap := rfl

instance : CompactSpace (torusPreFoam 0).Space :=
  inferInstanceAs (CompactSpace (Quot (torusPreFoam 0).Rel))

theorem isEmbedding_torusEmbed : IsEmbedding torusEmbed := by
  refine (Continuous.isClosedEmbedding (continuous_quot_lift _ continuous_torusMap) ?_).isEmbedding
  intro a b h
  induction a using Quot.ind
  induction b using Quot.ind
  exact congrArg (torusPreFoam 0).proj (injective_torusMap h)

/-- Instance: the dotless torus of revolution `{(√(x² + y²) - 2)² + z² = 1}` in `ℝ³`, embedded by
`(u, v) ↦ ((2 + cos 2πv) cos 2πu, (2 + cos 2πv) sin 2πu, sin 2πv)` from the flat torus `ℝ² / ℤ²`
with its orientation by charts: a closed foam with one facet of genus `1` and no singular
circle (Khovanov's rule (1) evaluates it to `3`).
Catalogue: qt-def-closed-foam. -/
noncomputable def torusClosedFoam : ClosedFoam where
  toPreFoam := torusPreFoam 0
  embed := torusEmbed
  isEmbedding_embed := isEmbedding_torusEmbed
  contMDiff_embed := contMDiff_torusMap
  injective_mfderiv := injective_mfderiv_torusMap
  orientation := flatTorusOrientation
  compatible x := (not_mem_boundary_flatTorus x.1 x.2).elim
  cyclic x := (not_mem_boundary_flatTorus x.1 x.2).elim

end QT.Witnesses.Skein.Foam.Basic

namespace PreFoam

/-- The boundary of the three annuli is the two ends `t = 0` and `t = 1` of each annulus: the
point `(0, 0, 0)` (annulus `0`, end `t = 0`) and the point `(0, 0, 1)` lie on it, the midpoint
`(0, 0, 1/2)` of the same annulus does not, and the closed torus has no boundary at all. A
boundary read as the whole surface would take in the midpoint; an empty boundary would miss both
ends.
Catalogue: qt-def-pre-foam. -/
theorem annuliBoundary_ends_test :
    (((0 : UnitAddCircle), (0 : Fin 3), (0 : Icc (0 : ℝ) 1)) : Annuli) ∈
      range (Subtype.val : annuliPreFoam.Boundary → annuliPreFoam.S) ∧
    (((0 : UnitAddCircle), (0 : Fin 3), (1 : Icc (0 : ℝ) 1)) : Annuli) ∈
      range (Subtype.val : annuliPreFoam.Boundary → annuliPreFoam.S) ∧
    (((0 : UnitAddCircle), (0 : Fin 3), projIcc (0 : ℝ) 1 zero_le_one (1 / 2)) : Annuli) ∉
      range (Subtype.val : annuliPreFoam.Boundary → annuliPreFoam.S) ∧
    IsEmpty (torusPreFoam 0).Boundary := by
  have hh : ((projIcc (0 : ℝ) 1 zero_le_one (1 / 2) : Icc (0 : ℝ) 1) : ℝ) = 1 / 2 := by
    rw [projIcc_of_mem _ ⟨by norm_num, by norm_num⟩]
  refine ⟨⟨⟨_, (mem_boundary_annuli _).2 (Or.inl rfl)⟩, rfl⟩,
    ⟨⟨_, (mem_boundary_annuli _).2 (Or.inr rfl)⟩, rfl⟩, ?_,
    ⟨fun x => not_mem_boundary_flatTorus x.1 x.2⟩⟩
  rintro ⟨x, hx⟩
  have h := (mem_boundary_annuli x.1).1 x.2
  have hx' : (x.1 : Annuli) =
      ((0 : UnitAddCircle), (0 : Fin 3), projIcc (0 : ℝ) 1 zero_le_one (1 / 2)) := hx
  rw [hx'] at h
  simp only [hh] at h
  norm_num at h

/-- On the three annuli the circles at both ends of annulus `0` lie on one facet, and the boundary
circle at the end `t = 0` of annulus `1` lies on another facet: the
two ends of one annulus share a facet, two annuli do not. A constant map of boundary circles to
facets fails the second part.
Catalogue: qt-def-facet. -/
theorem annuliAnnulusFacet_test :
    annuliPreFoam.annulusFacet
        (ConnectedComponents.mk (annPoint 0 0 false : annuliPreFoam.Boundary)) =
      annuliPreFoam.annulusFacet
        (ConnectedComponents.mk (annPoint 0 0 true : annuliPreFoam.Boundary)) ∧
    annuliPreFoam.annulusFacet
        (ConnectedComponents.mk (annPoint 0 0 false : annuliPreFoam.Boundary)) ≠
      annuliPreFoam.annulusFacet
        (ConnectedComponents.mk (annPoint 0 1 false : annuliPreFoam.Boundary)) := by
  have hk : Continuous fun p : Annuli => p.2.1 := continuous_fst.comp continuous_snd
  have e0 := annuliPreFoam.annulusFacet_mk (annPoint 0 0 false)
  have e1 := annuliPreFoam.annulusFacet_mk (annPoint 0 0 true)
  have e2 := annuliPreFoam.annulusFacet_mk (annPoint 0 1 false)
  refine ⟨e0.trans (Eq.trans ?_ e1.symm), ?_⟩
  · have hI : IsPreconnected (univ : Set (Icc (0 : ℝ) 1)) :=
      haveI := Subtype.preconnectedSpace (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
      isPreconnected_univ
    have hc : IsPreconnected ({(0 : UnitAddCircle)} ×ˢ ({(0 : Fin 3)} ×ˢ univ) : Set Annuli) :=
      isPreconnected_singleton.prod (isPreconnected_singleton.prod hI)
    have h0 : (annPoint 0 0 false).1 ∈
        ({(0 : UnitAddCircle)} ×ˢ ({(0 : Fin 3)} ×ˢ univ) : Set Annuli) :=
      ⟨rfl, rfl, trivial⟩
    have h1 : (annPoint 0 0 true).1 ∈
        ({(0 : UnitAddCircle)} ×ˢ ({(0 : Fin 3)} ×ˢ univ) : Set Annuli) :=
      ⟨rfl, rfl, trivial⟩
    exact ConnectedComponents.coe_eq_coe'.2 (hc.subset_connectedComponent h1 h0)
  · intro h
    have h' : (ConnectedComponents.mk (annPoint 0 0 false).1 : ConnectedComponents Annuli) =
        ConnectedComponents.mk (annPoint 0 1 false).1 := e0.symm.trans (h.trans e2)
    have := (hk.connectedComponentsLift_apply_coe _).symm.trans
      ((congrArg hk.connectedComponentsLift h').trans (hk.connectedComponentsLift_apply_coe _))
    exact absurd this (by decide)

/-- On the three annuli the end points `(0, 0, 0)` of annulus `0` and `(0, 1, 0)` of annulus `1`
are glued (both go to the point `1` of the singular circle at `t = 0`), while the two ends
`(0, 0, 0)` and `(0, 0, 1)` of annulus `0` are not (they go to different singular circles). An
empty relation fails the first part; a relation that glues every pair of boundary points fails
the second.
Catalogue: qt-def-pre-foam. -/
theorem annuliRel_test :
    annuliPreFoam.Rel (annPoint 0 0 false).1 (annPoint 0 1 false).1 ∧
    ¬ annuliPreFoam.Rel (annPoint 0 0 false).1 (annPoint 0 0 true).1 := by
  refine ⟨⟨(annPoint 0 0 false).2, (annPoint 0 1 false).2,
    congrArg annY ((annGlue_annPoint 0 0 false).trans (annGlue_annPoint 0 1 false).symm)⟩, ?_⟩
  rintro ⟨_, _, h⟩
  have h' : annY (annGlue (annPoint 0 0 false)) = annY (annGlue (annPoint 0 0 true)) := h
  rw [annGlue_annPoint, annGlue_annPoint] at h'
  exact absurd (congrArg Prod.fst (annY_injective h')) (by decide)

/-- In the space `U = U'/~` of the three annuli the classes of the glued end points `(0, 0, 0)` and
`(0, 1, 0)` are one point, and the classes of the two ends `(0, 0, 0)` and `(0, 0, 1)` of
annulus `0` are two points. A space that glued nothing (the surface itself) fails the first part;
a space that collapsed everything (a point) fails the second.
Catalogue: qt-def-pre-foam. -/
theorem annuliSpace_test :
    (Quot.mk annuliPreFoam.Rel (annPoint 0 0 false).1 : annuliPreFoam.Space) =
      Quot.mk annuliPreFoam.Rel (annPoint 0 1 false).1 ∧
    (Quot.mk annuliPreFoam.Rel (annPoint 0 0 false).1 : annuliPreFoam.Space) ≠
      Quot.mk annuliPreFoam.Rel (annPoint 0 0 true).1 := by
  refine ⟨Quot.sound annuliRel_test.1, fun h => ?_⟩
  rcases (annuliPreFoam.proj_eq_proj_iff).1 h with h' | h'
  · exact absurd (congrArg annB (Subtype.ext h' : annPoint 0 0 false = annPoint 0 0 true))
      (by rw [annB_annPoint, annB_annPoint]; decide)
  · exact annuliRel_test.2 h'

/-- The quotient map of the three annuli is three-to-one over a singular point and one-to-one
off the singular circles: the fibre through the end point `(0, 0, 0)` has the three points
`(0, k, 0)`, `k = 0, 1, 2`, and the fibre through the midpoint `(0, 0, 1/2)` is that point alone.
A constant map has one uncountable fibre; an injective map has fibres of one point everywhere.
Catalogue: qt-def-pre-foam. -/
theorem annuliProj_fiber_test :
    (annuliPreFoam.proj ⁻¹' {annuliPreFoam.proj (annPoint 0 0 false).1}).ncard = 3 ∧
    (annuliPreFoam.proj ⁻¹' {annuliPreFoam.proj
      (((0 : UnitAddCircle), (0 : Fin 3), projIcc (0 : ℝ) 1 zero_le_one (1 / 2)) : Annuli)}).ncard =
      1 := by
  refine ⟨?_, ?_⟩
  · rw [← Nat.card_coe_set_eq]
    exact annuliPreFoam.card_proj_preimage (annPoint 0 0 false)
  · have hq := annuliBoundary_ends_test.2.2.1
    rw [Set.ncard_eq_one]
    refine ⟨(((0 : UnitAddCircle), (0 : Fin 3), projIcc (0 : ℝ) 1 zero_le_one (1 / 2)) : Annuli),
      ?_⟩
    ext y
    simp only [mem_preimage, mem_singleton_iff]
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    rcases (annuliPreFoam.proj_eq_proj_iff).1 h with h' | ⟨-, hb, -⟩
    · exact h'
    · exact absurd ⟨⟨_, hb⟩, rfl⟩ hq

/-- The facet of annulus `0` in the three annuli is closed: it holds the image of the end point
`(0, 1, 0)` of annulus `1`, glued to the end `(0, 0, 0)` of annulus `0`; it does not hold the
image of the midpoint `(0, 1, 1/2)` of annulus `1`. A facet read as the image of the interior of
the component only fails the first part; the whole space fails the second.
Catalogue: qt-def-facet. -/
theorem annuliFacet_test :
    annuliPreFoam.proj (annPoint 0 1 false).1 ∈
      annuliPreFoam.facet (ConnectedComponents.mk ((annPoint 0 0 false).1 : annuliPreFoam.S)) ∧
    annuliPreFoam.proj
        (((0 : UnitAddCircle), (1 : Fin 3), projIcc (0 : ℝ) 1 zero_le_one (1 / 2)) : Annuli) ∉
      annuliPreFoam.facet (ConnectedComponents.mk ((annPoint 0 0 false).1 : annuliPreFoam.S)) := by
  have hk : Continuous fun p : Annuli => p.2.1 := continuous_fst.comp continuous_snd
  have hh : ((projIcc (0 : ℝ) 1 zero_le_one (1 / 2) : Icc (0 : ℝ) 1) : ℝ) = 1 / 2 := by
    rw [projIcc_of_mem _ ⟨by norm_num, by norm_num⟩]
  refine ⟨⟨(annPoint 0 0 false).1, rfl, Quot.sound annuliRel_test.1⟩, ?_⟩
  rintro ⟨x, hx, hxp⟩
  rcases (annuliPreFoam.proj_eq_proj_iff).1 hxp with rfl | ⟨-, hb, -⟩
  · have hx' : (ConnectedComponents.mk
        (((0 : UnitAddCircle), (1 : Fin 3), projIcc (0 : ℝ) 1 zero_le_one (1 / 2)) : Annuli) :
          ConnectedComponents Annuli) = ConnectedComponents.mk (annPoint 0 0 false).1 := hx
    have := (hk.connectedComponentsLift_apply_coe _).symm.trans
      ((congrArg hk.connectedComponentsLift hx').trans (hk.connectedComponentsLift_apply_coe _))
    exact absurd this (by decide)
  · have h := (mem_boundary_annuli _).1 hb
    simp only [hh] at h
    norm_num at h

/-- The singular circle of the three annuli through `1` of the first circle (the ends `t = 0`)
holds the image of the end point `(0, 0, 0)` and not that of the other end `(0, 0, 1)`, which
goes to the second circle (the ends `t = 1`). A singular circle read as the whole singular set
fails the second part; an empty one fails the first.
Catalogue: qt-def-singular-circle. -/
theorem annuliSingularCircle_test :
    annuliPreFoam.proj (annPoint 0 0 false).1 ∈ annuliPreFoam.singularCircle
      (ConnectedComponents.mk (Sum.inl 1 : Circle ⊕ Circle) : ConnectedComponents annuliPreFoam.Y) ∧
    annuliPreFoam.proj (annPoint 0 0 true).1 ∉ annuliPreFoam.singularCircle
      (ConnectedComponents.mk (Sum.inl 1 : Circle ⊕ Circle) :
        ConnectedComponents annuliPreFoam.Y) := by
  have hg : ∀ b : Bool, annuliPreFoam.glue (annPoint 0 0 b) =
      (if b then Sum.inr 1 else Sum.inl 1 : Circle ⊕ Circle) := by
    intro b
    change annY (annGlue (annPoint 0 0 b)) = _
    rw [annGlue_annPoint]
    cases b <;> simp [annY, Equiv.boolProdEquivSum]
  have hne : (ConnectedComponents.mk (Sum.inr 1 : Circle ⊕ Circle)) ≠
      ConnectedComponents.mk (Sum.inl 1 : Circle ⊕ Circle) := fun h => by
    have hc : Continuous (Sum.elim (fun _ : Circle => true) fun _ : Circle => false) :=
      continuous_const.sumElim continuous_const
    have := congrArg hc.connectedComponentsLift h
    rw [hc.connectedComponentsLift_apply_coe, hc.connectedComponentsLift_apply_coe] at this
    exact Bool.noConfusion this
  refine ⟨⟨(annPoint 0 0 false).1, ⟨(annPoint 0 0 false).2, ?_⟩, rfl⟩, ?_⟩
  · exact congrArg ConnectedComponents.mk (hg false)
  · rintro ⟨x, ⟨hx, hc⟩, hxp⟩
    have hgx : annuliPreFoam.glue ⟨x, hx⟩ = annuliPreFoam.glue (annPoint 0 0 true) := by
      rcases (annuliPreFoam.proj_eq_proj_iff).1 hxp with rfl | ⟨_, _, h⟩
      · rfl
      · exact h
    rw [hgx, hg true] at hc
    exact hne hc

/-- The two tori with one and two dots are isomorphic to the two tori with two and one dots (swap
the tori), while the torus with no dot and the torus with one dot are not isomorphic either way
round (an isomorphism keeps the number of dots on each facet). A relation that always holds fails
the second and third parts; one that never holds fails the first; one that only bounds the dots
of the target by those of the source lets the identity carry the dotted torus onto the dotless
one and fails the third.
Catalogue: qt-def-isomorphism-of-pre-foams. -/
theorem toriIsomorphic_test :
    (twoToriPreFoam 1 2).Isomorphic (twoToriPreFoam 2 1) ∧
    ¬ (torusPreFoam 0).Isomorphic (torusPreFoam 1) ∧
    ¬ (torusPreFoam 1).Isomorphic (torusPreFoam 0) :=
  ⟨⟨twoToriSwap 1 2⟩, fun ⟨e⟩ => one_ne_zero (e.dots_eq (0 : FlatTorus)),
    fun ⟨e⟩ => zero_ne_one (e.dots_eq (0 : FlatTorus))⟩

/-- The junk value of the evaluation, said outright: on a pre-foam to which Rules (1)-(4) give no
value the evaluation is `0`. This `0` is also the true value of some foams (`θ(1, 1, 1)`), so a
value `0` alone does not show that the rules determined it.
Catalogue: qt-def-pre-foam-evaluation. -/
theorem evaluation_eq_zero_of_not_hasEvaluation (U : PreFoam)
    (h : ¬ ∃ v, U.HasEvaluation v) : U.evaluation = 0 := by
  rw [evaluation, dif_neg h]

end PreFoam

namespace PreFoam

/-- Two dots on the flat torus lower its Euler characteristic by two: `χ` of the torus with two
dots is `χ` of the dotless torus minus `2` (each dot subtracts one; the punctured space is not
formed; the torus is one facet).
A junk `χ` (a constant) gives a difference `0`, and a `χ` that adds the dots gives `+ 2`.
Catalogue: qt-def-euler-characteristic. -/
theorem torusEulerChar_twoDots_test :
    (torusPreFoam 2).eulerChar = (torusPreFoam 0).eulerChar - 2 := by
  have hc : ConnectedSpace UnitAddCircle :=
    (QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℝ))).connectedSpace
      continuous_quotient_mk'
  have hs : Subsingleton (ConnectedComponents (torusPreFoam 0).S) :=
    inferInstanceAs (Subsingleton (ConnectedComponents FlatTorus))
  let hu : Unique (ConnectedComponents (torusPreFoam 0).S) :=
    uniqueOfSubsingleton (ConnectedComponents.mk (0 : FlatTorus))
  have he : torusPreFoam 2 = { torusPreFoam 0 with dots := fun _ => 2 } := rfl
  have h0 : ∑ᶠ i, ((torusPreFoam 0).dots i : ℤ) = 0 := finsum_zero
  have h2 : ∑ᶠ _ : ConnectedComponents (torusPreFoam 0).S, ((2 : ℕ) : ℤ) = 2 := by
    rw [finsum_unique]
    rfl
  rw [he]
  show (∑ n ∈ Finset.range 3, (-1) ^ n *
      (Module.finrank ℤ ((TopCat.of (torusPreFoam 0).Space).singularCohomology ℤ n) : ℤ)) -
      ∑ᶠ _ : ConnectedComponents (torusPreFoam 0).S, ((2 : ℕ) : ℤ) = _
  rw [h2, eulerChar, h0]
  ring

end PreFoam

namespace KhovanovSl3

open Polynomial
open scoped TensorProduct

local notation "ρ" => AdjoinRoot.root (X ^ 3 : ℤ[X])

/-- The copairing is dual to the trace: applying `ε` to the left factor of
`Δ(1) = -(1 ⊗ X² + X ⊗ X + X² ⊗ 1)` gives `-(0 · X² + 0 · X + (-1) · 1) = 1`, and applying it to the
right factor gives `1` too. A junk copairing `0` gives `0`; the opposite sign gives `-1`.
Catalogue: qt-def-pre-foam-evaluation. -/
theorem comulOne_counit_test :
    TensorProduct.lid ℤ FrobeniusRing (TensorProduct.map counit LinearMap.id comulOne) = 1 ∧
      TensorProduct.rid ℤ FrobeniusRing (TensorProduct.map LinearMap.id counit comulOne) = 1 := by
  have hε : ∀ k < 3, counit (ρ ^ k) = if k = 2 then -1 else 0 := by
    intro k hk
    rw [← AdjoinRoot.mk_X, ← map_pow]
    simp only [counit, trace, LinearMap.neg_apply, LinearMap.comp_apply,
      AdjoinRoot.modByMonicHom_mk, lcoeff_apply]
    rw [(modByMonic_eq_self_iff (monic_X_pow 3)).2
      (by rw [degree_X_pow, degree_X_pow]; exact_mod_cast hk), coeff_X_pow]
    by_cases h : k = 2
    · subst h; simp
    · simp [h, Ne.symm h]
  have h0 := hε 0 (by norm_num)
  have h1 := hε 1 (by norm_num)
  have h2 := hε 2 (by norm_num)
  rw [pow_zero] at h0
  rw [pow_one] at h1
  simp only [if_true, if_neg (by norm_num : (0 : ℕ) ≠ 2), if_neg (by norm_num : (1 : ℕ) ≠ 2)]
    at h0 h1 h2
  refine ⟨?_, ?_⟩
  · simp [comulOne, TensorProduct.map_tmul, h2, h1, h0]
  · simp [comulOne, TensorProduct.map_tmul, h2, h1, h0]

/-- The comultiplication at `X` and `X²`: `Δ(X) = (X ⊗ 1) Δ(1) = -(X ⊗ X² + X² ⊗ X + X³ ⊗ 1)
= -(X ⊗ X² + X² ⊗ X)` and `Δ(X²) = -(X² ⊗ X²)` (as `X³ = 0`). A junk comultiplication `0` gives
`0`; `a ↦ a ⊗ 1` gives `X ⊗ 1`; the opposite sign of `Δ(1)` flips both.
Catalogue: qt-def-pre-foam-evaluation. -/
theorem comul_root_test :
    comul ρ = -(ρ ⊗ₜ[ℤ] (ρ ^ 2) + (ρ ^ 2) ⊗ₜ[ℤ] ρ) ∧
      comul (ρ ^ 2) = -((ρ ^ 2) ⊗ₜ[ℤ] (ρ ^ 2)) := by
  have h3 : (ρ : FrobeniusRing) ^ 3 = 0 := by
    rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]
  have h4 : (ρ : FrobeniusRing) ^ 4 = 0 := by
    rw [pow_succ (ρ : FrobeniusRing) 3, h3, zero_mul]
  have hc : LinearMap.frobeniusCopairing trace 1 = comulOne := by
    rw [frobeniusCopairing_trace]
    exact one_smul ℤ comulOne
  refine ⟨?_, ?_⟩
  · show LinearMap.frobeniusComul trace ρ = _
    rw [frobeniusComul_apply_eq_mul, hc, comulOne]
    simp only [mul_neg, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [← pow_two, ← pow_succ', h3, TensorProduct.zero_tmul, add_zero]
  · show LinearMap.frobeniusComul trace (ρ ^ 2) = _
    rw [frobeniusComul_apply_eq_mul, hc, comulOne]
    simp only [mul_neg, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [← pow_succ, ← pow_add, h3, h4, TensorProduct.zero_tmul, TensorProduct.zero_tmul,
      add_zero, add_zero]

/-- A dot multiplies by `X`: on `1 + X` it gives `X + X²`. A junk dot `0` gives `0`, the identity
gives `1 + X`, and multiplication by `X²` gives `X²`.
Catalogue: qt-def-pre-foam-evaluation. -/
theorem dot_one_add_root_test : dot (1 + ρ) = ρ + ρ ^ 2 := by
  simp [dot, mul_add, pow_two]

end KhovanovSl3

namespace PreFoam

/-- The glued boundary curve through `x` passes through `glue x` at time `0` (the chart
point plus `0 · e₁` is the chart point, which the chart sends back to `x`). -/
theorem glueCurve_zero {S Y : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] (glue : (𝓡∂ 2).boundary S → Y)
    (x : (𝓡∂ 2).boundary S) : glueCurve glue x 0 = glue x := by
  unfold glueCurve
  simp only [zero_smul, add_zero, extChartAt_to_inv]
  split <;> rfl

end PreFoam

namespace PreFoam

/-- The glued boundary curves through two glued points `x`, `y` differ near `0` by a change of
parameter `f` with `f 0 = 0`, smooth at `0` with nonzero derivative there: `f` is the curve
through `x` read in the chart of `Y` at the common point, followed by the local inverse (inverse
function theorem) of the curve through `y` read in the same chart. Exchanging `x` and `y` gives
the inverse change of parameter (not proved here).
Catalogue: qt-def-pre-foam. -/
theorem exists_transition (U : PreFoam) (x y : U.Boundary) (h : U.glue x = U.glue y) :
    ∃ f : ℝ → ℝ, ContDiffAt ℝ ∞ f 0 ∧ f 0 = 0 ∧ deriv f 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), glueCurve U.glue x t = glueCurve U.glue y (f t) := by
  set cx := glueCurve U.glue x with hcx
  set cy := glueCurve U.glue y with hcy
  have hx0 : cx 0 = U.glue x := glueCurve_zero _ _
  have hy0 : cy 0 = U.glue x := (glueCurve_zero _ _).trans h.symm
  set e := extChartAt (𝓡 1) (U.glue x) with he
  have hsrc : U.glue x ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) (U.glue x)).source :=
    mem_chart_source _ _
  have hesrc : (chartAt (EuclideanSpace ℝ (Fin 1)) (U.glue x)).source ∈ 𝓝 (U.glue x) :=
    (chartAt (EuclideanSpace ℝ (Fin 1)) (U.glue x)).open_source.mem_nhds hsrc
  have hsm : ∀ (z : U.Boundary), glueCurve U.glue z 0 = U.glue x →
      ContDiffAt ℝ ∞ (e ∘ glueCurve U.glue z) 0 ∧
      fderiv ℝ (e ∘ glueCurve U.glue z) 0 (1 : ℝ) ≠ 0 := by
    intro z hz
    have hc := U.contMDiffAt_glueCurve z
    have hm : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
        (e ∘ glueCurve U.glue z) 0 :=
      (contMDiffAt_extChartAt' (I := 𝓡 1) (n := ∞) (hz ▸ hsrc)).comp 0 hc
    refine ⟨contMDiffAt_iff_contDiffAt.mp hm, ?_⟩
    have hne := U.mfderiv_glueCurve_ne z
    have hmd : MDifferentiableAt 𝓘(ℝ) (𝓡 1) (glueCurve U.glue z) 0 := by
      by_contra hn
      exact hne (by simp only [mfderiv, hn, ↓reduceIte]; rfl)
    rw [hmd.mfderiv] at hne
    simp [writtenInExtChartAt, hz, he, Function.comp_def, chartAt_self_eq] at hne ⊢
    exact hne
  obtain ⟨hgx, hdx⟩ := hsm x hx0
  obtain ⟨hgy, hdy⟩ := hsm y hy0
  set D := fderiv ℝ (e ∘ cy) 0 with hD
  have key : ∀ a : ℝ, D a = a • D 1 := fun a => by rw [← D.map_smul, smul_eq_mul, mul_one]
  have hinj : Function.Injective D := by
    intro a b hab
    rw [key a, key b] at hab
    exact smul_left_injective ℝ hdy hab
  have hsurj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)
      (f := (D : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)))).mp hinj
  set f' : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr hsurj) with hf'
  have hsy : HasStrictFDerivAt (e ∘ cy) (f' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) 0 := by
    rw [hf', ContinuousLinearEquiv.coe_ofBijective]
    exact hgy.hasStrictFDerivAt (by simp)
  set φ := hsy.toOpenPartialHomeomorph (e ∘ cy) with hφ
  have hφc : (φ : ℝ → EuclideanSpace ℝ (Fin 1)) = e ∘ cy :=
    HasStrictFDerivAt.toOpenPartialHomeomorph_coe _
  have hφ0 : φ.symm ((e ∘ cy) 0) = 0 := hsy.localInverse_apply_image
  have htgt : (e ∘ cy) 0 ∈ φ.target := hsy.image_mem_toOpenPartialHomeomorph_target
  have hgxy : (e ∘ cx) 0 = (e ∘ cy) 0 := by
    show e (cx 0) = e (cy 0)
    rw [hx0, hy0]
  have hsymm : ContDiffAt ℝ ∞ φ.symm ((e ∘ cx) 0) := by
    rw [hgxy]
    apply φ.contDiffAt_symm htgt (f₀' := f')
    · rw [hφ0, hφc]
      exact hsy.hasFDerivAt
    · rw [hφ0, hφc]
      exact hgy
  have hf : ContDiffAt ℝ ∞ (φ.symm ∘ (e ∘ cx)) 0 := hsymm.comp 0 hgx
  have hf0 : (φ.symm ∘ (e ∘ cx)) 0 = 0 := by
    show φ.symm ((e ∘ cx) 0) = 0
    rw [hgxy, hφ0]
  refine ⟨φ.symm ∘ (e ∘ cx), hf, hf0, ?_, ?_⟩
  · have hinv : HasFDerivAt φ.symm
        ((f'.symm : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) ((e ∘ cx) 0) := by
      rw [hgxy]
      exact hsy.to_localInverse.hasFDerivAt
    have hcomp := hinv.comp (0 : ℝ) (hgx.differentiableAt (by simp)).hasFDerivAt
    rw [hcomp.hasDerivAt.deriv]
    intro h0
    exact hdx (f'.symm.map_eq_zero_iff.mp h0)
  · have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), (e ∘ cx) t ∈ φ.target :=
      hgx.continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds (hgxy ▸ htgt))
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), cx t ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) (U.glue x)).source :=
      (U.contMDiffAt_glueCurve x).continuousAt.preimage_mem_nhds (by
        have h0 : glueCurve U.glue x 0 = U.glue x := hx0
        rw [h0]
        exact hesrc)
    have hcy' : ∀ᶠ s in 𝓝 (0 : ℝ),
        cy s ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) (U.glue x)).source :=
      (U.contMDiffAt_glueCurve y).continuousAt.preimage_mem_nhds (by
        have h0 : glueCurve U.glue y 0 = U.glue x := hy0
        rw [h0]
        exact hesrc)
    have ht : Filter.Tendsto (φ.symm ∘ (e ∘ cx)) (𝓝 0) (𝓝 0) := by
      have := hf.continuousAt.tendsto
      rwa [hf0] at this
    filter_upwards [h1, h2, ht.eventually hcy'] with t ht1 ht2 ht3
    have hr := φ.right_inv ht1
    rw [hφc] at hr
    apply e.injOn (by rwa [he, extChartAt_source]) (by rwa [he, extChartAt_source])
    exact hr.symm

/-- The gluing is a local diffeomorphism along each boundary circle: near `glue x` the parameter
of the glued boundary curve through `x` is a smooth function on `Y`, the local inverse (inverse
function theorem) of the curve read in the chart of `Y` at `glue x`. So a boundary circle is
identified with its singular circle by a map with a smooth local inverse, as the source's
identification by diffeomorphisms asks; a gluing with a critical point has no such inverse.
Catalogue: qt-def-pre-foam. -/
theorem exists_smooth_parameter (U : PreFoam) (x : U.Boundary) :
    ∃ g : U.Y → ℝ, ContMDiffAt (𝓡 1) 𝓘(ℝ) ∞ g (U.glue x) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), g (glueCurve U.glue x t) = t := by
  have hx0 : glueCurve U.glue x 0 = U.glue x := glueCurve_zero _ _
  set e := extChartAt (𝓡 1) (U.glue x) with he
  have hsrc : U.glue x ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) (U.glue x)).source :=
    mem_chart_source _ _
  have hsm : ContDiffAt ℝ ∞ (e ∘ glueCurve U.glue x) 0 ∧
      fderiv ℝ (e ∘ glueCurve U.glue x) 0 (1 : ℝ) ≠ 0 := by
    have hc := U.contMDiffAt_glueCurve x
    have hm : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
        (e ∘ glueCurve U.glue x) 0 :=
      (contMDiffAt_extChartAt' (I := 𝓡 1) (n := ∞) (hx0 ▸ hsrc)).comp 0 hc
    refine ⟨contMDiffAt_iff_contDiffAt.mp hm, ?_⟩
    have hne := U.mfderiv_glueCurve_ne x
    have hmd : MDifferentiableAt 𝓘(ℝ) (𝓡 1) (glueCurve U.glue x) 0 := by
      by_contra hn
      exact hne (by simp only [mfderiv, hn, ↓reduceIte]; rfl)
    rw [hmd.mfderiv] at hne
    simp [writtenInExtChartAt, hx0, he, Function.comp_def, chartAt_self_eq] at hne ⊢
    exact hne
  obtain ⟨hgx, hdx⟩ := hsm
  set cx := glueCurve U.glue x with hcx
  set D := fderiv ℝ (e ∘ cx) 0 with hD
  have key : ∀ a : ℝ, D a = a • D 1 := fun a => by rw [← D.map_smul, smul_eq_mul, mul_one]
  have hinj : Function.Injective D := by
    intro a b hab
    rw [key a, key b] at hab
    exact smul_left_injective ℝ hdx hab
  have hsurj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)
      (f := (D : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)))).mp hinj
  set f' : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr hsurj) with hf'
  have hsx : HasStrictFDerivAt (e ∘ cx) (f' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) 0 := by
    rw [hf', ContinuousLinearEquiv.coe_ofBijective]
    exact hgx.hasStrictFDerivAt (by simp)
  set φ := hsx.toOpenPartialHomeomorph (e ∘ cx) with hφ
  have hφc : (φ : ℝ → EuclideanSpace ℝ (Fin 1)) = e ∘ cx :=
    HasStrictFDerivAt.toOpenPartialHomeomorph_coe _
  have hφ0 : φ.symm ((e ∘ cx) 0) = 0 := hsx.localInverse_apply_image
  have htgt : (e ∘ cx) 0 ∈ φ.target := hsx.image_mem_toOpenPartialHomeomorph_target
  have hsymm : ContDiffAt ℝ ∞ φ.symm ((e ∘ cx) 0) := by
    apply φ.contDiffAt_symm htgt (f₀' := f')
    · rw [hφ0, hφc]
      exact hsx.hasFDerivAt
    · rw [hφ0, hφc]
      exact hgx
  refine ⟨φ.symm ∘ e, ?_, ?_⟩
  · have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ) ∞ φ.symm (e (U.glue x)) := by
      have : (e ∘ cx) 0 = e (U.glue x) := by simp [hx0]
      rw [← this]
      exact hsymm.contMDiffAt
    exact h1.comp (U.glue x) (contMDiffAt_extChartAt' (I := 𝓡 1) (n := ∞) hsrc)
  · have hs : φ.source ∈ 𝓝 (0 : ℝ) :=
      φ.open_source.mem_nhds hsx.mem_toOpenPartialHomeomorph_source
    filter_upwards [hs] with t ht
    have := φ.left_inv ht
    rw [hφc] at this
    exact this

/-- The gluing map restricted to one boundary circle (a connected component of `∂U'`) is a
topological embedding into `Y`: `∂U'` is closed in the compact surface, so each of its components
is compact, `glue` is continuous and injective on it (`injOn_circle`), and `Y` is Hausdorff.
Catalogue: qt-def-pre-foam. -/
theorem isEmbedding_glue_circle (U : PreFoam) (a : ConnectedComponents U.Boundary) :
    Topology.IsEmbedding
      (fun z : {z : U.Boundary // ConnectedComponents.mk z = a} => U.glue z.1) := by
  have hB : IsClosed ((𝓡∂ 2).boundary U.S) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := U.S) (n := ∞) (by simp)
  have : CompactSpace U.Boundary := isCompact_iff_compactSpace.mp hB.isCompact
  obtain ⟨z₀, rfl⟩ := ConnectedComponents.surjective_coe a
  have hK : IsCompact {z : U.Boundary | ConnectedComponents.mk z = ConnectedComponents.mk z₀} := by
    refine IsClosed.isCompact ?_
    convert (isClosed_connectedComponent (x := z₀)) using 1
    ext z
    exact ConnectedComponents.coe_eq_coe'
  have : CompactSpace {z : U.Boundary // ConnectedComponents.mk z = ConnectedComponents.mk z₀} :=
    isCompact_iff_compactSpace.mp hK
  refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
  · exact U.continuous_glue.comp continuous_subtype_val
  · intro z w h
    exact Subtype.ext (U.injOn_circle _ _ (z.2.trans w.2.symm) h)

end PreFoam

section PreFoamTests

/-- An inclusion of pre-foams need not be an isomorphism: the dotless torus is included in the
pre-foam of two dotless tori as its first facet, and is not isomorphic to it, since the image of
the connected torus under a continuous map cannot meet both tori. Catches an isomorphism read as
an inclusion with surjectivity left out, under which the inclusion is one.
Catalogue: qt-def-isomorphism-of-pre-foams. -/
theorem PreFoam.exists_inclusion_not_isomorphic :
    ∃ U V : PreFoam, Nonempty (U.Inclusion V) ∧ ¬ U.Isomorphic V := by
  refine ⟨torusPreFoam 0, twoToriPreFoam 0 0, ⟨torusInclusion 0 0⟩, ?_⟩
  rintro ⟨e⟩
  have hc : ConnectedSpace UnitAddCircle :=
    (QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℝ))).connectedSpace
      continuous_quotient_mk'
  have hT : ConnectedSpace (torusPreFoam 0).S := inferInstanceAs (ConnectedSpace FlatTorus)
  have hsub : range e.toFun ⊆ range (Sum.inl : FlatTorus → FlatTorus ⊕ FlatTorus) :=
    (isPreconnected_range e.isOpenEmbedding.continuous).subset_isClopen isClopen_range_inl
      ⟨Sum.inl (0 : FlatTorus), e.surjective _, (0 : FlatTorus), rfl⟩
  obtain ⟨x, hx⟩ := hsub (e.surjective (Sum.inr (0 : FlatTorus)))
  exact Sum.inl_ne_inr hx

/-- Isomorphism of pre-foams is symmetric: the inverse of the homeomorphism of surfaces underlying
an isomorphism matches boundaries, gluing, cyclic orders and dots the other way round. Catches an
isomorphism that only bounds the dots of the target by those of the source, which carries the
torus with one dot onto the dotless torus by the identity and not back.
Catalogue: qt-def-isomorphism-of-pre-foams. -/
theorem PreFoam.isomorphic_symm {U V : PreFoam} (h : U.Isomorphic V) : V.Isomorphic U := by
  obtain ⟨i⟩ := h
  have hr : ∀ v, i.toFun (i.homeomorph.symm v) = v := fun v => i.homeomorph.apply_symm_apply v
  refine ⟨{ toFun := i.homeomorph.symm
            isOpenEmbedding := i.homeomorph.symm.isOpenEmbedding
            mem_boundary_iff := fun y => ?_
            glue_iff := fun x y x' y' hx hy => ?_
            next_iff := fun x y x' y' hx hy => ?_
            dots_eq := fun y => ?_
            surjective := i.homeomorph.symm.surjective }⟩
  · rw [i.mem_boundary_iff (i.homeomorph.symm y), hr]
  · exact (i.glue_iff x' y' x y (by rw [hx, hr]) (by rw [hy, hr])).symm
  · exact (i.next_iff x' y' x y (by rw [hx, hr]) (by rw [hy, hr])).symm
  · have hd := i.dots_eq (i.homeomorph.symm y)
    rw [hr] at hd
    exact hd.symm

open Simplicial in
/-- The degree-`0` term counts: some dotless pre-foam has Euler characteristic `1 - b₁ + b₂`,
`bₙ` the rank of `Hⁿ(U; ℤ)` of its CW-complex; the `1` is the rank of `H⁰` of a path-connected
complex, on which a `0`-cocycle is constant. The witness is the dotless torus. Catches an Euler
characteristic with the degree-`0` term left out (the ranks summed over degrees `1`, `2` only),
which is one less on every such pre-foam. The ranks `b₁`, `b₂` are not computed here.
Catalogue: qt-def-euler-characteristic. -/
theorem PreFoam.exists_eulerChar_eq_one_sub_add : ∃ U : PreFoam, (∀ i, U.dots i = 0) ∧
    U.eulerChar = 1 - (Module.finrank ℤ ((TopCat.of U.Space).singularCohomology ℤ 1) : ℤ) +
      (Module.finrank ℤ ((TopCat.of U.Space).singularCohomology ℤ 2) : ℤ) := by
  refine ⟨torusPreFoam 0, fun _ => rfl, ?_⟩
  let X : TopCat := TopCat.of (torusPreFoam 0).Space
  have hT : PathConnectedSpace (torusPreFoam 0).S :=
    inferInstanceAs (PathConnectedSpace FlatTorus)
  have hX : PathConnectedSpace X :=
    Function.Surjective.pathConnectedSpace (fun q => Quot.exists_rep q) continuous_quot_mk
  have hcoc : ∀ c : X.SimplexCochain ℤ 0, c ∈ X.singularCocycles ℤ 0 ↔
      ∀ σ : (TopCat.toSSet.obj X) _⦋1⦌,
        c ((TopCat.toSSet.obj X).δ 0 σ) = c ((TopCat.toSSet.obj X).δ 1 σ) := by
    intro c
    simp only [AddMonoidHom.mem_ker, TopCat.singularCoboundary, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, funext_iff, Pi.zero_apply]
    simp [← sub_eq_add_neg, sub_eq_zero]
  have hconst : ∀ c : X.SimplexCochain ℤ 0, c ∈ X.singularCocycles ℤ 0 →
      ∀ s t : (TopCat.toSSet.obj X) _⦋0⦌, c s = c t := by
    intro c hc s t
    rw [hcoc] at hc
    obtain ⟨x, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective s
    obtain ⟨y, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective t
    let p : X.Path x y := TopCat.pathEquiv.symm (PathConnectedSpace.somePath x y)
    have h := hc (TopCat.toSSetObj₁Equiv.symm p.hom)
    rw [TopCat.δ_zero_toSSetObj₁Equiv.symm, TopCat.δ_one_toSSetObj₁Equiv.symm, p.hom₀,
      p.hom₁] at h
    exact h.symm
  let φ : X.singularCocycles ℤ 0 ≃+ ℤ :=
    { toFun c := c.1 (TopCat.toSSetObj₀Equiv.symm (Classical.choice PathConnectedSpace.nonempty))
      invFun k := ⟨fun _ => k, (hcoc _).2 fun _ => rfl⟩
      left_inv c := Subtype.ext (funext fun s => hconst c.1 c.2 _ s)
      right_inv _ := rfl
      map_add' _ _ := rfl }
  have hb : (X.singularCoboundaries ℤ 0).addSubgroupOf (X.singularCocycles ℤ 0) = ⊥ :=
    AddSubgroup.bot_addSubgroupOf _
  let e0 : X.singularCohomology ℤ 0 ≃+ ℤ :=
    (QuotientAddGroup.quotientAddEquivOfEq hb).trans (QuotientAddGroup.quotientBot.trans φ)
  have h0 : Module.finrank ℤ (X.singularCohomology ℤ 0) = 1 := by
    rw [e0.toIntLinearEquiv.finrank_eq, Module.finrank_self]
  have hd : ∑ᶠ i, ((torusPreFoam 0).dots i : ℤ) = 0 := finsum_zero
  rw [eulerChar, hd, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0]
  push_cast
  ring

end PreFoamTests

namespace PreFoam

/-- The CW-complex of the torus pre-foam is the flat torus itself: the torus has empty boundary,
so no point is glued to another and the quotient map is a homeomorphism.
Catalogue: qt-def-euler-characteristic. -/
noncomputable def torusSpaceHomeomorph (d : ℕ) : (torusPreFoam d).Space ≃ₜ FlatTorus where
  toFun := Quot.lift id fun x _ ⟨hx, _, _⟩ => (not_mem_boundary_flatTorus x hx).elim
  invFun := (torusPreFoam d).proj
  left_inv q := Quot.inductionOn q fun _ => rfl
  right_inv _ := rfl
  continuous_toFun := continuous_quot_lift _ continuous_id
  continuous_invFun := continuous_quot_mk

/-- The ranks of the cohomology of the CW-complex of the torus pre-foam are those of the torus
`(ℝ/ℤ)²`.
Catalogue: qt-def-euler-characteristic. -/
theorem finrank_singularCohomology_torusPreFoam (d n : ℕ) :
    Module.finrank ℤ ((TopCat.of (torusPreFoam d).Space).singularCohomology ℤ n) =
      Module.finrank ℤ ((TopCat.of FlatTorus).singularCohomology ℤ n) :=
  finrank_singularCohomology_eq (TopCat.isoOfHomeo (torusSpaceHomeomorph d)) n

/-- The torus with `d` dots has Euler characteristic `-d`: the groups `Hⁿ(T²; ℤ)`, `n = 0, 1, 2`,
have the ranks `1, 2, 1`, with alternating sum `0`, and the `d` dots, all on the one facet, are
counted off. This is the Euler characteristic of the torus with `d` points deleted.
Catalogue: qt-def-euler-characteristic. -/
theorem eulerChar_torusPreFoam (d : ℕ) : (torusPreFoam d).eulerChar = -d := by
  have hc : ConnectedSpace UnitAddCircle :=
    (QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℝ))).connectedSpace
      continuous_quotient_mk'
  have hs : Subsingleton (ConnectedComponents (torusPreFoam d).S) :=
    inferInstanceAs (Subsingleton (ConnectedComponents FlatTorus))
  let hu : Unique (ConnectedComponents (torusPreFoam d).S) :=
    uniqueOfSubsingleton (ConnectedComponents.mk (0 : FlatTorus))
  have hd : ∑ᶠ i, ((torusPreFoam d).dots i : ℤ) = d := by
    rw [finsum_unique]
    rfl
  rw [eulerChar, hd, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    finrank_singularCohomology_torusPreFoam, finrank_singularCohomology_torusPreFoam,
    finrank_singularCohomology_torusPreFoam, TopCat.finrank_singularCohomology_zero,
    TopCat.finrank_singularCohomology_one_torus, TopCat.finrank_singularCohomology_two_torus]
  push_cast
  ring

/-- The torus with one dot has Euler characteristic `-1`, unlike the empty pre-foam, whose Euler
characteristic is `0`.
Catalogue: qt-def-euler-characteristic. -/
theorem eulerChar_torusPreFoam_one_ne_empty :
    (torusPreFoam 1).eulerChar = -1 ∧ (torusPreFoam 1).eulerChar ≠ emptyPreFoam.eulerChar := by
  rw [eulerChar_torusPreFoam, eulerChar_empty]
  norm_num

/-- Some dotless pre-foam with a path-connected CW-complex has Euler characteristic `0`: the
torus, whose cohomology groups have the ranks `1, 2, 1`. Catches an Euler characteristic with the
ranks added without signs, which is at least `1`, the rank of `H⁰`, on every such pre-foam.
Catalogue: qt-def-euler-characteristic. -/
theorem exists_pathConnectedSpace_eulerChar_eq_zero :
    ∃ U : PreFoam, (∀ i, U.dots i = 0) ∧ PathConnectedSpace U.Space ∧ U.eulerChar = 0 := by
  have hT : PathConnectedSpace FlatTorus := inferInstance
  refine ⟨torusPreFoam 0, fun _ => rfl, ?_, ?_⟩
  · exact (torusSpaceHomeomorph 0).symm.surjective.pathConnectedSpace
      (torusSpaceHomeomorph 0).symm.continuous
  · rw [eulerChar_torusPreFoam, Nat.cast_zero, neg_zero]

/-- The surface of a pre-foam is orientable: the field `orientable` holds an orientation of `U'`.
Catalogue: qt-def-pre-foam. -/
theorem exists_orientation_eq (U : PreFoam) :
    ∃ o : ManifoldOrientation (𝓡∂ 2) U.S, U.orientable = ⟨o⟩ :=
  U.orientable.elim fun o => ⟨o, rfl⟩

/-- The Klein bottle is the surface of no pre-foam: it is a closed surface, so it would glue
nothing, and only its being non-orientable excludes it.
Catalogue: qt-def-pre-foam. -/
theorem isEmpty_diffeomorph_kleinBottle (U : PreFoam) :
    IsEmpty (Manifold.KleinBottle ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ U.S) := by
  refine ⟨fun ψ => Manifold.KleinBottle.not_isOrientable ?_⟩
  obtain ⟨o⟩ := U.orientable
  have : IsManifold (𝓡∂ 2) 1 U.S := IsManifold.of_le (n := ∞) (by simp)
  have : Nonempty (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨⟨0, by rw [finrank_euclideanSpace_fin]; exact Nat.two_pos⟩⟩
  have hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 ψ := ψ.contMDiff.of_le (by simp)
  exact Manifold.IsOrientableB.of_bijective_mfderiv
    (Manifold.isOrientableB_of_manifoldOrientation o) hψ fun x =>
    (ψ.isLocalDiffeomorph x).bijective_mfderiv (by simp)

/-- The three annuli are oriented by the product orientation of their charts.
Catalogue: qt-def-pre-foam. -/
theorem orientable_annuliPreFoam : annuliPreFoam.orientable = ⟨annuliOrientation⟩ := rfl

/-- `U' → U'/~` is a topological quotient map: `U` carries the quotient topology of the gluing.
Catalogue: qt-def-pre-foam. -/
theorem isQuotientMap_proj (U : PreFoam) : Topology.IsQuotientMap U.proj :=
  isQuotientMap_quot_mk

end PreFoam

namespace PreFoam

/-- Rule (1) on a closed surface with a single facet, of genus `g` with `k` dots, and its values in
full: `3` on the undotted torus, `-1` on the sphere with two dots and `0` on every other surface.
Catalogue: qt-def-pre-foam-evaluation. -/
theorem hasEvaluation_closedSurfaceValue :
    (∀ (U : PreFoam) [Unique (ConnectedComponents U.S)], IsEmpty U.Y →
      U.HasEvaluation (KhovanovSl3.closedSurfaceValue (U.facetGenus default) (U.dots default))) ∧
    ∀ g k : ℕ, KhovanovSl3.closedSurfaceValue g k =
      if (g, k) = (1, 0) then 3 else if (g, k) = (0, 2) then -1 else 0 := by
  have h3 : AdjoinRoot.root (Polynomial.X ^ 3 : Polynomial ℤ) ^ 3 = 0 := by
    rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]
  have hh : KhovanovSl3.handle =
      (-3 : ℤ) • AdjoinRoot.root (Polynomial.X ^ 3 : Polynomial ℤ) ^ 2 := by
    rw [KhovanovSl3.handle_eq]; simp; ring
  refine ⟨fun U _ hY => ?_, fun g k => ?_⟩
  · have := HasEvaluation.surface hY
    rwa [finprod_unique] at this
  · unfold KhovanovSl3.closedSurfaceValue
    rcases g with _ | _ | g
    · rw [pow_zero, mul_one, KhovanovSl3.counit_root_pow']
      by_cases hk : k = 2 <;> simp [hk]
    · rw [pow_one, hh, mul_smul_comm, ← pow_add, map_smul, KhovanovSl3.counit_root_pow']
      by_cases hk : k = 0 <;> simp [hk]
    · have h0 : KhovanovSl3.handle ^ (g + 1 + 1) = 0 := by
        rw [hh, smul_pow, ← pow_mul, pow_eq_zero_of_le (by omega) h3, smul_zero]
      rw [h0, mul_zero, map_zero]
      simp

/-- The sphere with `d` dots: one facet, no singular circle. -/
noncomputable def spherePreFoam (d : ℕ) : PreFoam :=
  letI : ChartedSpace (EuclideanHalfSpace 2) SeifertSurface.Equator.Sphere2 :=
    SeifertSurface.Equator.sphereChartedSpace
  haveI : IsEmpty ((𝓡∂ 2).boundary SeifertSurface.Equator.Sphere2) :=
    ⟨fun x => by simpa [SeifertSurface.Equator.boundary_sphere] using x.2⟩
  { S := SeifertSurface.Equator.Sphere2
    isManifold := SeifertSurface.Equator.sphereIsManifold
    compactSpace := SeifertSurface.Equator.sphereCompactSpace
    orientable := ⟨SeifertSurface.Equator.sphereOrientationByCharts⟩
    Y := Empty
    chartedSpaceY := ChartedSpace.empty _ _
    glue := isEmptyElim
    continuous_glue := continuous_of_discreteTopology
    contMDiffAt_glueCurve := fun x => isEmptyElim x
    mfderiv_glueCurve_ne := fun x => isEmptyElim x
    card_fiber := fun y => y.elim
    injOn_circle := fun x => isEmptyElim x
    image_circle := fun x => isEmptyElim x
    next := Equiv.refl _
    next_ne := fun a => by
      obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe a; exact isEmptyElim x
    next_next_next := fun _ => rfl
    next_glue := fun x => isEmptyElim x
    dots := fun _ => d }

/-- Nothing is glued in the sphere pre-foam: its CW-complex is the unit sphere of `ℝ³`. -/
noncomputable def sphereSpaceHomeomorph (d : ℕ) :
    (spherePreFoam d).Space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  Homeomorph.trans
    { toFun := Quot.lift (id : (spherePreFoam d).S → SeifertSurface.Equator.Sphere2)
        fun x y h => by
          obtain ⟨hx, -, -⟩ := h
          exact absurd hx (by
            show x ∉ (𝓡∂ 2).boundary (spherePreFoam d).S
            erw [SeifertSurface.Equator.boundary_sphere]
            exact Set.notMem_empty _)
      invFun := (spherePreFoam d).proj
      left_inv := fun q => Quot.inductionOn q fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_quot_lift _ continuous_id
      continuous_invFun := continuous_quot_mk }
    SeifertSurface.Equator.homeomorphUnitSphere

/-- The sphere with `d` dots has Euler characteristic `2 - d`: the ranks of `Hⁿ(S²; ℤ)` are
`1, 0, 1`. So `χ` is neither the negated alternating sum nor minus the number of dots.
Catalogue: qt-def-euler-characteristic. -/
theorem eulerChar_spherePreFoam (d : ℕ) : (spherePreFoam d).eulerChar = 2 - d := by
  have hS := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have hS1 := AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℤ ℤ (n := 2) le_rfl
  have hc : PathConnectedSpace (spherePreFoam d).S :=
    SeifertSurface.Equator.homeomorphUnitSphere.symm.surjective.pathConnectedSpace
      SeifertSurface.Equator.homeomorphUnitSphere.symm.continuous
  let hu : Unique (ConnectedComponents (spherePreFoam d).S) :=
    uniqueOfSubsingleton (ConnectedComponents.mk (Classical.arbitrary _))
  have hd : ∑ᶠ i, ((spherePreFoam d).dots i : ℤ) = d := by
    rw [finsum_unique]
    rfl
  have hn : ∀ n, Module.finrank ℤ ((TopCat.of (spherePreFoam d).Space).singularCohomology ℤ n) =
      Module.finrank ℤ (AlgebraicTopology.singularCohomologyB ℤ
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ n) := fun n =>
    (finrank_singularCohomology_eq (TopCat.isoOfHomeo (sphereSpaceHomeomorph d)) n).trans
      (TopCat.finrank_singularCohomology_eq_finrank_singularCohomologyB _ _ n)
  rw [eulerChar, hd, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hn, hn, hn, ← TopCat.finrank_singularCohomology_eq_finrank_singularCohomologyB _ _ 0,
    TopCat.finrank_singularCohomology_zero, Module.finrank_zero_of_subsingleton,
    AlgebraicTopology.finrank_singularCohomology_two_sphere_two]
  norm_num

/-- An isomorphism which is the identity of the surface keeps every cyclic order.
Catalogue: qt-def-isomorphism-of-pre-foams. -/
theorem Iso.next_eq_of_id (U : PreFoam) {σ : Equiv.Perm (ConnectedComponents U.Boundary)}
    (h1 : ∀ a, σ a ≠ a) (h2 : ∀ a, σ (σ (σ a)) = a)
    (h3 : ∀ x, ∃ y, U.glue y = U.glue x ∧ ConnectedComponents.mk y = σ (ConnectedComponents.mk x))
    (e : U.Iso { U with next := σ, next_ne := h1, next_next_next := h2, next_glue := h3 })
    (he : ∀ x, e.toFun x = x) : σ = U.next := by
  refine Equiv.ext fun a => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
  obtain ⟨y, -, hy⟩ := U.next_glue x
  rw [← hy]
  exact ((e.next_iff x y x y (he _).symm (he _).symm).1 hy).symm

/-- The reversed cyclic orders differ from the given ones as soon as there is a singular circle,
so by `Iso.next_eq_of_id` the identity of the surface is no isomorphism onto the reversed
pre-foam.
Catalogue: qt-def-isomorphism-of-pre-foams. -/
theorem next_symm_ne (U : PreFoam) (x : U.Boundary) : U.next.symm ≠ U.next := fun h =>
  next_next_ne U (ConnectedComponents.mk x)
    ((congrArg U.next (DFunLike.congr_fun h.symm _)).trans (U.next.apply_symm_apply _))

end PreFoam
