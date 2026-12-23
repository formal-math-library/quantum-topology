/-
Tests for the curve graph.
-/
import Canon.Surface.CurveGraph
import Canon.Surface.CurveClass
import Canon.Surface.Punctured.Sanity
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Surface.TorusDisjointCurves
import Canon.Lemmas.Surface.PuncturedPlane
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for essential curves and the curve graph

The main example is the plane without the four points `±1`, `±3`, a sphere with five punctures.
The circles of radius `3 / 2` about `2` and about `-2` are essential, lie in different classes,
which are adjacent, and are exchanged by `z ↦ -z`; concentric circles give one class; circles
around no puncture and around one puncture are not essential.  On the torus, where
`3 g - 3 + n = 0`, there are several vertices and no edges, moved by a shear as their slopes say,
and the punctured plane, an open annulus, has no vertices at all.

The curve graph of a surface with boundary is that of its interior, where the curves parallel to a
boundary circle are peripheral: it is the graph of the surface whose boundary circles have become
punctures.
-/

namespace Surface.CurveGraphSanity

open Topology Set Metric

noncomputable section

/-- The plane without the points `±1` and `±3`. -/
def Five : Set ℂ := ({-3, -1, 1, 3} : Set ℂ)ᶜ

theorem finite_compl_five : Fiveᶜ.Finite := by
  rw [Five, compl_compl]
  exact (((finite_singleton _).insert _).insert _).insert _

/-- The example is a surface of genus zero with five punctures. -/
theorem exists_isPuncturedSurface_five :
    ∃ ι : ↥Five → standard 0, IsPuncturedSurface ι 0 5 := by
  classical
  obtain ⟨ι, hι, -⟩ := PuncturedSanity.exists_isPuncturedSurface_plane
  let e : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph
  let V : Finset (EuclideanSpace ℝ (Fin 2)) := ({-3, -1, 1, 3} : Finset ℂ).image e
  have hcard : V.card = 4 := by
    rw [Finset.card_image_of_injective _ e.injective]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;> norm_num
  have h5 := PuncturedSanity.IsPuncturedSurface.compl_finset hι V
  rw [hcard] at h5
  have hmem : ∀ z : ℂ, z ∈ Five ↔ e z ∉ V := fun z => by
    simp [Five, V, e.injective.eq_iff]
  let e' : ↥Five ≃ₜ {x // x ∉ V} := e.subtype hmem
  exact ⟨_, (PuncturedSanity.isPuncturedSurface_comp_homeomorph_iff e' _ 0 5).2 h5⟩

/-- A round circle as a subset of the example. -/
def roundCurve (c : ℂ) (r : ℝ) : Set ↥Five := {x | (x : ℂ) ∈ sphere c r}

theorem sphere_subset_five {c : ℂ} {r : ℝ}
    (h : ‖-3 - c‖ ≠ r ∧ ‖-1 - c‖ ≠ r ∧ ‖1 - c‖ ≠ r ∧ ‖3 - c‖ ≠ r) : sphere c r ⊆ Five := by
  intro z hz hmem
  rw [mem_sphere_iff_norm] at hz
  simp only [mem_insert_iff, mem_singleton_iff] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact h.1 hz
  · exact h.2.1 hz
  · exact h.2.2.1 hz
  · exact h.2.2.2 hz

theorem isEssentialCurve_roundCurve_iff {c : ℂ} {r : ℝ} (hr : 0 < r) (hS : sphere c r ⊆ Five) :
    IsEssentialCurve (roundCurve c r) ↔
      ¬ closedBall c r ⊆ Five ∧ ¬ ((∃ v, Fiveᶜ ∩ ball c r = {v}) ∨ Fiveᶜ ⊆ ball c r) := by
  constructor
  · rintro ⟨-, hd, hp⟩
    exact ⟨fun h => hd ((PuncturedPlane.exists_isEmbedding_closedBall_iff hr hS).2 h),
      fun h => hp ((PuncturedPlane.exists_isClosedEmbedding_iff finite_compl_five hr hS).2 h)⟩
  · rintro ⟨hd, hp⟩
    exact ⟨PuncturedPlane.exists_isEmbedding_circle hr hS,
      fun h => hd ((PuncturedPlane.exists_isEmbedding_closedBall_iff hr hS).1 h),
      fun h => hp ((PuncturedPlane.exists_isClosedEmbedding_iff finite_compl_five hr hS).1 h)⟩

theorem not_mem_five {z : ℂ} (h : z = -3 ∨ z = -1 ∨ z = 1 ∨ z = 3) : z ∈ Fiveᶜ := by
  rw [Five, compl_compl]
  simpa using h

theorem isEssentialCurve_right {r : ℝ} (h1 : 1 < r) (h3 : r < 3) :
    IsEssentialCurve (roundCurve 2 r) := by
  have hS : sphere (2 : ℂ) r ⊆ Five :=
    sphere_subset_five ⟨by norm_num; linarith, by norm_num; linarith, by norm_num; linarith,
      by norm_num; linarith⟩
  have hb1 : (1 : ℂ) ∈ ball 2 r := by rw [mem_ball_iff_norm]; norm_num; linarith
  have hb3 : (3 : ℂ) ∈ ball 2 r := by rw [mem_ball_iff_norm]; norm_num; linarith
  refine (isEssentialCurve_roundCurve_iff (by linarith) hS).2 ⟨fun h => ?_, ?_⟩
  · exact not_mem_five (by simp) (h (ball_subset_closedBall hb1))
  · rintro (⟨v, hv⟩ | h)
    · have e1 : (1 : ℂ) = v := by
        rw [← mem_singleton_iff, ← hv]
        exact ⟨not_mem_five (by simp), hb1⟩
      have e3 : (3 : ℂ) = v := by
        rw [← mem_singleton_iff, ← hv]
        exact ⟨not_mem_five (by simp), hb3⟩
      have h13 := e1.trans e3.symm
      norm_num at h13
    · have h' := h (not_mem_five (z := -3) (by simp))
      rw [mem_ball_iff_norm] at h'
      norm_num at h'
      linarith

/-- Negation, which permutes the punctures. -/
def negation : ↥Five ≃ₜ ↥Five :=
  (Homeomorph.neg ℂ).subtype fun z => by
    simp [Five, neg_eq_iff_eq_neg]
    tauto

theorem negation_image (c : ℂ) (r : ℝ) : negation '' roundCurve c r = roundCurve (-c) r := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : ‖(y : ℂ) - c‖ = r := mem_sphere_iff_norm.1 hy
    refine mem_sphere_iff_norm.2 ?_
    show ‖-(y : ℂ) - -c‖ = r
    rw [show -(y : ℂ) - -c = -((y : ℂ) - c) by ring, norm_neg, hy']
  · intro hx
    have hx' : ‖(x : ℂ) - -c‖ = r := mem_sphere_iff_norm.1 hx
    refine ⟨negation.symm x, mem_sphere_iff_norm.2 ?_, negation.apply_symm_apply x⟩
    show ‖-(x : ℂ) - c‖ = r
    rw [show -(x : ℂ) - c = -((x : ℂ) - -c) by ring, norm_neg, hx']

theorem isEssentialCurve_left {r : ℝ} (h1 : 1 < r) (h3 : r < 3) :
    IsEssentialCurve (roundCurve (-2) r) :=
  negation_image 2 r ▸ (isEssentialCurve_right h1 h3).image negation

/-- A circle around the two punctures `1` and `3` is essential. -/
theorem isEssentialCurve_right_pair : IsEssentialCurve (roundCurve 2 (3 / 2)) :=
  isEssentialCurve_right (by norm_num) (by norm_num)

/-- A circle around one puncture is not essential. -/
theorem not_isEssentialCurve_one_puncture : ¬ IsEssentialCurve (roundCurve 1 1) := by
  have hS : sphere (1 : ℂ) 1 ⊆ Five :=
    sphere_subset_five ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  refine fun h => ((isEssentialCurve_roundCurve_iff one_pos hS).1 h).2 (Or.inl ⟨1, ?_⟩)
  ext z
  simp only [Five, compl_compl, mem_inter_iff, mem_insert_iff, mem_singleton_iff,
    mem_ball_iff_norm]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, h⟩ <;> first | rfl | norm_num at h
  · rintro rfl
    norm_num

/-- A circle around no puncture is not essential. -/
theorem not_isEssentialCurve_trivial : ¬ IsEssentialCurve (roundCurve 0 (1 / 2)) := by
  have hS : sphere (0 : ℂ) (1 / 2) ⊆ Five :=
    sphere_subset_five ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  refine fun h => ((isEssentialCurve_roundCurve_iff (by norm_num) hS).1 h).1 fun z hz hmem => ?_
  rw [mem_closedBall_iff_norm] at hz
  simp only [mem_insert_iff, mem_singleton_iff] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> norm_num at hz

/-- A set that is no simple closed curve is not essential. -/
theorem not_isEssentialCurve_empty : ¬ IsEssentialCurve (∅ : Set ↥Five) := by
  rintro ⟨⟨γ, -, hγ⟩, -⟩
  exact (range_eq_empty_iff.1 hγ).false 1

/-- The class of the circle around `1` and `3`. -/
def rightClass : EssentialCurveClass ↥Five :=
  EssentialCurveClass.mk _ isEssentialCurve_right_pair

/-- The class of the circle around `-1` and `-3`. -/
def leftClass : EssentialCurveClass ↥Five :=
  EssentialCurveClass.mk (roundCurve (-2) (3 / 2))
    (isEssentialCurve_left (by norm_num) (by norm_num))

/-- Two classes are equal exactly when their representatives are isotopic. -/
theorem mk_eq_mk_iff {S : Type*} [TopologicalSpace S] {C D : Set S} (hC : IsEssentialCurve C)
    (hD : IsEssentialCurve D) :
    EssentialCurveClass.mk C hC = EssentialCurveClass.mk D hD ↔ IsotopicB C D := by
  refine ⟨fun h => ?_, fun h => Subtype.ext (Quot.sound h)⟩
  have he : Equivalence fun A B : {C : Set S // IsMulticurve C} => IsotopicB (A : Set S) B :=
    ⟨fun A => IsotopicB.refl A.1, fun h => h.symm, fun h h' => h.trans h'⟩
  exact he.eqvGen_iff.1 (Quot.eqvGen_exact (congrArg Subtype.val h))

/-- Curves with one class in the sense of ambient isotopy with compact support give one vertex. -/
theorem mk_eq_mk_of_curveClass_eq {S : Type*} [TopologicalSpace S] {C D : Set S}
    (hC : IsEssentialCurve C) (hD : IsEssentialCurve D)
    (h : CurveClass.mk C hC.1 = CurveClass.mk D hD.1) :
    EssentialCurveClass.mk C hC = EssentialCurveClass.mk D hD := by
  obtain ⟨f, hf, h0, -, h1⟩ := CurveClass.mk_eq_mk_iff.1 h
  refine (mk_eq_mk_iff hC hD).2 ⟨fun p => f p.1 p.2, hf.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd)),
    fun t => (f t).isEmbedding.comp IsEmbedding.subtypeVal, fun x => by simp [h0], ?_⟩
  rw [← h1]
  exact Set.ext fun y => ⟨fun ⟨x, hx⟩ => ⟨x, x.2, hx⟩, fun ⟨x, hx, hy⟩ => ⟨⟨x, hx⟩, hy⟩⟩

/-- Concentric circles around the same punctures are in one class. -/
theorem mk_concentric_eq :
    EssentialCurveClass.mk (roundCurve 2 (5 / 4))
      (isEssentialCurve_right (by norm_num) (by norm_num)) = rightClass := by
  refine Subtype.ext (Quot.sound ?_)
  let ρ : unitInterval → ℝ := fun t => 5 / 4 + (t : ℝ) / 4
  have hρ : ∀ t, 1 < ρ t ∧ ρ t < 3 := fun t => by
    have := t.2.1
    have := t.2.2
    constructor <;> simp only [ρ] <;> linarith
  have hS : ∀ t, sphere (2 : ℂ) (ρ t) ⊆ Five := fun t => by
    obtain ⟨h1, h3⟩ := hρ t
    exact sphere_subset_five ⟨by norm_num; linarith, by norm_num; linarith,
      by norm_num; linarith, by norm_num; linarith⟩
  have hmem : ∀ (t : unitInterval) (x : roundCurve 2 (5 / 4)),
      (2 : ℂ) + ((ρ t / (5 / 4) : ℝ) : ℂ) * ((x.1 : ℂ) - 2) ∈ Five := fun t x => hS t <| by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, mem_sphere_iff_norm.1 x.2,
      Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith [(hρ t).1]) (by norm_num))]
    field_simp
  have : CompactSpace (roundCurve 2 (5 / 4)) :=
    isCompact_iff_compactSpace.1
      (isEssentialCurve_right (r := 5 / 4) (by norm_num) (by norm_num)).1.isCompact
  refine ⟨fun p => ⟨_, hmem p.1 p.2⟩, by fun_prop, fun t => ?_, fun x => ?_, ?_⟩
  · refine (Continuous.isClosedEmbedding (by fun_prop) fun x y h => ?_).isEmbedding
    have h' : ((ρ t / (5 / 4) : ℝ) : ℂ) * ((x.1 : ℂ) - 2) =
        ((ρ t / (5 / 4) : ℝ) : ℂ) * ((y.1 : ℂ) - 2) :=
      add_left_cancel (congrArg Subtype.val h)
    have hne : ((ρ t / (5 / 4) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (ne_of_gt (div_pos (by linarith [(hρ t).1]) (by norm_num)))
    exact Subtype.ext (Subtype.ext (sub_left_injective (mul_left_cancel₀ hne h')))
  · exact Subtype.ext (by simp [ρ])
  · ext y
    have h1 : ρ 1 = 3 / 2 := by norm_num [ρ]
    constructor
    · rintro ⟨x, rfl⟩
      refine mem_sphere_iff_norm.2 ?_
      simp only [add_sub_cancel_left, norm_mul, mem_sphere_iff_norm.1 x.2, h1, Complex.norm_real]
      norm_num
    · intro hy
      have hy' : ‖(y : ℂ) - 2‖ = 3 / 2 := mem_sphere_iff_norm.1 hy
      have hn : ‖(5 / 6 : ℂ) * ((y : ℂ) - 2)‖ = 5 / 4 := by rw [norm_mul, hy']; norm_num
      have hx : (2 : ℂ) + (5 / 6 : ℂ) * ((y : ℂ) - 2) ∈ Five :=
        sphere_subset_five (c := 2) (r := 5 / 4) ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
          (mem_sphere_iff_norm.2 (by rw [add_sub_cancel_left, hn]))
      refine ⟨⟨⟨_, hx⟩, mem_sphere_iff_norm.2 (by rw [add_sub_cancel_left, hn])⟩,
        Subtype.ext ?_⟩
      simp only [h1]
      push_cast
      ring

/-- The direction of a non-zero complex number. -/
def direction (w : {w : ℂ // w ≠ 0}) : Circle :=
  ⟨(w : ℂ) / (‖(w : ℂ)‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [w.2])⟩

theorem continuous_direction : Continuous direction :=
  Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun w =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 w.2)) _

theorem direction_of_norm {w : {w : ℂ // w ≠ 0}} (h : ‖(w : ℂ)‖ = 1) :
    (direction w : ℂ) = w := by
  simp [direction, h]

/-- The direction from the puncture `3`. -/
def fromThree : C(↥Five, Circle) where
  toFun x := direction ⟨(x : ℂ) - 3, sub_ne_zero.2 fun h => x.2 (by simp [h])⟩
  continuous_toFun := continuous_direction.comp (by fun_prop)

/-- The standard parametrisation of the circle around `1` and `3`. -/
def rightLoop : C(Circle, ↥Five) where
  toFun z := ⟨2 + 3 / 2 * (z : ℂ),
    sphere_subset_five (c := 2) (r := 3 / 2)
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
      (mem_sphere_iff_norm.2 (by simp [Circle.norm_coe]))⟩

/-- Maps to the circle given by non-vanishing functions joined through such functions are
homotopic. -/
theorem homotopic_direction {Z : Type*} [TopologicalSpace Z] (f g : C(Z, Circle))
    (w : unitInterval × Z → ℂ) (hw : Continuous w) (hne : ∀ p, w p ≠ 0)
    (h0 : ∀ z, f z = direction ⟨w (0, z), hne _⟩) (h1 : ∀ z, g z = direction ⟨w (1, z), hne _⟩) :
    f.Homotopic g :=
  ⟨{ toFun := fun p => direction ⟨w p, hne p⟩
     continuous_toFun := continuous_direction.comp (hw.subtype_mk hne)
     map_zero_left := fun z => (h0 z).symm
     map_one_left := fun z => (h1 z).symm }⟩

theorem degree_fromThree_rightLoop : Circle.degree (fromThree.comp rightLoop) = 1 := by
  rw [← Circle.degree_id]
  refine Circle.degree_eq_of_homotopic (homotopic_direction _ _
    (fun p => (3 / 2 : ℂ) * (p.2 : ℂ) - ((1 - (p.1 : ℝ) : ℝ) : ℂ)) (by fun_prop)
    (fun p h => ?_) (fun z => ?_) fun z => ?_)
  · have h' := congrArg norm (sub_eq_zero.1 h)
    rw [norm_mul, Circle.norm_coe, Complex.norm_real, mul_one,
      Real.norm_of_nonneg (by linarith [p.1.2.2])] at h'
    norm_num at h'
    linarith [p.1.2.1]
  · refine congrArg direction (Subtype.ext ?_)
    show 2 + 3 / 2 * (z : ℂ) - 3 = 3 / 2 * (z : ℂ) - ((1 - (0 : ℝ) : ℝ) : ℂ)
    push_cast
    ring
  · refine Circle.ext ?_
    show (z : ℂ) = (3 / 2 * (z : ℂ) - ((1 - (1 : ℝ) : ℝ) : ℂ)) / (‖_‖ : ℂ)
    simp [Circle.norm_coe]

/-- A loop in the circle around `-1, -3` does not wind around `3`. -/
theorem degree_fromThree_left (δ : C(Circle, ↥Five)) (hδ : ∀ z, δ z ∈ roundCurve (-2) (3 / 2)) :
    Circle.degree (fromThree.comp δ) = 0 := by
  rw [← Circle.degree_const (direction ⟨-1, by norm_num⟩)]
  refine Circle.degree_eq_of_homotopic (homotopic_direction _ _
    (fun p => ((1 - (p.1 : ℝ) : ℝ) : ℂ) * ((δ p.2 : ℂ) - 3) - ((p.1 : ℝ) : ℂ)) (by fun_prop)
    (fun p h => ?_) (fun z => ?_) fun z => ?_)
  · have h2 : ‖(δ p.2 : ℂ) - -2‖ = 3 / 2 := mem_sphere_iff_norm.1 (hδ p.2)
    have h3 : ((δ p.2 : ℂ) - -2).re ≤ 3 / 2 := (Complex.re_le_norm _).trans h2.le
    have h' := congrArg Complex.re h
    have h0 := p.1.2.1
    have h1 := p.1.2.2
    simp at h3 h'
    nlinarith
  · refine congrArg direction (Subtype.ext ?_)
    show (δ z : ℂ) - 3 = ((1 - (0 : ℝ) : ℝ) : ℂ) * ((δ z : ℂ) - 3) - ((0 : ℝ) : ℂ)
    simp
  · refine congrArg direction (Subtype.ext ?_)
    show (-1 : ℂ) = ((1 - (1 : ℝ) : ℝ) : ℂ) * ((δ z : ℂ) - 3) - ((1 : ℝ) : ℂ)
    simp

/-- The circles around `1, 3` and around `-1, -3` give different classes. -/
theorem rightClass_ne_leftClass : rightClass ≠ leftClass := by
  intro h
  obtain ⟨δ, hδ, hhom⟩ := ((mk_eq_mk_iff _ _).1 h).exists_homotopic rightLoop fun z =>
    mem_sphere_iff_norm.2 (by simp [rightLoop, Circle.norm_coe])
  have hdeg := Circle.degree_eq_of_homotopic
    (ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl fromThree) hhom)
  rw [degree_fromThree_rightLoop, degree_fromThree_left δ hδ] at hdeg
  exact one_ne_zero hdeg

theorem disjoint_right_left :
    Disjoint (roundCurve 2 (3 / 2)) (roundCurve (-2) (3 / 2)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have hx' : ‖(x : ℂ) - 2‖ = 3 / 2 := mem_sphere_iff_norm.1 hx
  have hy' : ‖(x : ℂ) - -2‖ = 3 / 2 := mem_sphere_iff_norm.1 hy
  have h := norm_sub_le ((x : ℂ) - -2) ((x : ℂ) - 2)
  rw [hx', hy'] at h
  norm_num at h

/-- The two classes are adjacent: they have disjoint representatives. -/
theorem adj_rightClass_leftClass : (curveGraph ↥Five).Adj rightClass leftClass :=
  ⟨rightClass_ne_leftClass, _, _, ⟨_, rfl⟩, ⟨_, rfl⟩, disjoint_right_left⟩

/-- Negation exchanges the two classes. -/
theorem curveGraphMap_negation : curveGraphMap ↥Five negation rightClass = leftClass :=
  Subtype.ext (congrArg (Quot.mk _) (Subtype.ext (negation_image 2 (3 / 2))))

/-- Homeomorphisms act by isometries of the path metric. -/
theorem dist_curveGraphMap {S : Type*} [TopologicalSpace S] (e : S ≃ₜ S)
    (a b : EssentialCurveClass S) :
    (curveGraph S).dist (curveGraphMap S e a) (curveGraphMap S e b) = (curveGraph S).dist a b := by
  have key : ∀ (φ : curveGraph S ≃g curveGraph S) (x y : EssentialCurveClass S),
      (curveGraph S).Reachable x y →
        (curveGraph S).dist (φ x) (φ y) ≤ (curveGraph S).dist x y := fun φ x y h => by
    obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
    exact (SimpleGraph.dist_le (p.map φ.toHom)).trans (by simp [hp])
  by_cases h : (curveGraph S).Reachable a b
  · refine le_antisymm (key _ a b h) ?_
    have := key (curveGraphMap S e).symm _ _ (h.map (curveGraphMap S e).toHom)
    simpa using this
  · rw [SimpleGraph.dist_eq_zero_of_not_reachable h,
      SimpleGraph.dist_eq_zero_of_not_reachable]
    intro h'
    exact h (by simpa using h'.map (curveGraphMap S e).symm.toHom)

/-- The meridian of the torus is essential. -/
theorem isEssentialCurve_meridian : IsEssentialCurve {p : Circle × Circle | p.2 = 1} :=
  ⟨isSimpleClosedCurve_torus_meridian, not_boundsDisk_torus_meridian,
    not_isPeripheralLoop_of_compactSpace _⟩

/-- The longitude of the torus is essential. -/
theorem isEssentialCurve_longitude : IsEssentialCurve {p : Circle × Circle | p.1 = 1} := by
  have h := isEssentialCurve_meridian.image (Homeomorph.prodComm Circle Circle)
  have he : (Homeomorph.prodComm Circle Circle) '' {p : Circle × Circle | p.2 = 1} =
      {p : Circle × Circle | p.1 = 1} := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · exact fun hp => ⟨(p.2, p.1), hp, rfl⟩
  exact he ▸ h

/-- Meridian and longitude are different vertices. -/
theorem meridian_ne_longitude :
    EssentialCurveClass.mk _ isEssentialCurve_meridian ≠
      EssentialCurveClass.mk _ isEssentialCurve_longitude :=
  fun h => not_isotopic_torus_meridian_longitude ((mk_eq_mk_iff _ _).1 h)

/-- The homeomorphism exchanging the factors of the torus exchanges meridian and longitude. -/
theorem curveGraphMap_prodComm :
    curveGraphMap (Circle × Circle) (Homeomorph.prodComm Circle Circle)
        (EssentialCurveClass.mk _ isEssentialCurve_meridian) =
      EssentialCurveClass.mk _ isEssentialCurve_longitude := by
  refine Subtype.ext (congrArg (Quot.mk _) (Subtype.ext ?_))
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact hq
  · exact fun hp => ⟨(p.2, p.1), hp, rfl⟩

/-- The shear `(z, w) ↦ (z, z w)` of the torus, a Dehn twist. -/
def shear : Circle × Circle ≃ₜ Circle × Circle where
  toFun p := (p.1, p.1 * p.2)
  invFun p := (p.1, p.1⁻¹ * p.2)
  left_inv p := Prod.ext rfl (inv_mul_cancel_left p.1 p.2)
  right_inv p := Prod.ext rfl (mul_inv_cancel_left p.1 p.2)

theorem shear_image_meridian :
    shear '' {p : Circle × Circle | p.2 = 1} = {p : Circle × Circle | p.2 = p.1} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    show q.1 * q.2 = q.1
    rw [show q.2 = 1 from hq, mul_one]
  · intro hp
    exact ⟨(p.1, 1), rfl, Prod.ext rfl ((mul_one p.1).trans hp.symm)⟩

theorem shear_symm_image_meridian :
    shear.symm '' {p : Circle × Circle | p.2 = 1} = {p : Circle × Circle | p.2 = p.1⁻¹} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    show q.1⁻¹ * q.2 = q.1⁻¹
    rw [show q.2 = 1 from hq, mul_one]
  · intro hp
    exact ⟨(p.1, 1), rfl, Prod.ext rfl ((mul_one p.1⁻¹).trans hp.symm)⟩

/-- The curve of slope `1` is essential. -/
theorem isEssentialCurve_diagonal : IsEssentialCurve {p : Circle × Circle | p.2 = p.1} :=
  shear_image_meridian ▸ isEssentialCurve_meridian.image shear

/-- The curve of slope `-1` is essential. -/
theorem isEssentialCurve_antidiagonal : IsEssentialCurve {p : Circle × Circle | p.2 = p.1⁻¹} :=
  shear_symm_image_meridian ▸ isEssentialCurve_meridian.image shear.symm

/-- The shear takes the meridian to the curve of slope `1`. -/
theorem curveGraphMap_shear :
    curveGraphMap (Circle × Circle) shear (EssentialCurveClass.mk _ isEssentialCurve_meridian) =
      EssentialCurveClass.mk _ isEssentialCurve_diagonal :=
  Subtype.ext (congrArg (Quot.mk _) (Subtype.ext shear_image_meridian))

/-- The permutation of the classes that belongs to the shear takes the meridian to the curve of
slope `1`, and its inverse takes that curve back to the meridian. -/
theorem perm_shear_meridian :
    EssentialCurveClass.perm shear (EssentialCurveClass.mk _ isEssentialCurve_meridian) =
        EssentialCurveClass.mk _ isEssentialCurve_diagonal ∧
      (EssentialCurveClass.perm shear).symm (EssentialCurveClass.mk _ isEssentialCurve_diagonal) =
        EssentialCurveClass.mk _ isEssentialCurve_meridian :=
  ⟨curveGraphMap_shear, (Equiv.symm_apply_eq _).2 curveGraphMap_shear.symm⟩

/-- That class is not the class of the meridian: the shear moves a vertex. -/
theorem diagonal_ne_meridian :
    EssentialCurveClass.mk _ isEssentialCurve_meridian ≠
      EssentialCurveClass.mk _ isEssentialCurve_diagonal := by
  intro h
  obtain ⟨δ, hδ, hhom⟩ := ((mk_eq_mk_iff _ _).1 h).exists_homotopic
    (⟨fun z => (z, 1), by fun_prop⟩ : C(Circle, Circle × Circle)) fun z => rfl
  have h1 := ContinuousMap.Homotopic.comp
    (ContinuousMap.Homotopic.refl (⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle))) hhom
  have h2 := ContinuousMap.Homotopic.comp
    (ContinuousMap.Homotopic.refl (⟨Prod.snd, continuous_snd⟩ : C(Circle × Circle, Circle))) hhom
  have e : (⟨Prod.snd, continuous_snd⟩ : C(Circle × Circle, Circle)).comp δ =
      (⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle)).comp δ :=
    ContinuousMap.ext fun z => hδ z
  rw [e] at h2
  exact Circle.not_nullhomotopic_id ⟨1, h1.trans h2.symm⟩

/-- The inverse shear takes the meridian to the curve of slope `-1`, another vertex: the action
is by images, not by inverse images. -/
theorem curveGraphMap_shear_symm :
    curveGraphMap (Circle × Circle) shear.symm
        (EssentialCurveClass.mk _ isEssentialCurve_meridian) =
      EssentialCurveClass.mk _ isEssentialCurve_antidiagonal ∧
    EssentialCurveClass.mk _ isEssentialCurve_diagonal ≠
      EssentialCurveClass.mk _ isEssentialCurve_antidiagonal := by
  refine ⟨Subtype.ext (congrArg (Quot.mk _) (Subtype.ext shear_symm_image_meridian)), fun h => ?_⟩
  obtain ⟨δ, hδ, hhom⟩ := ((mk_eq_mk_iff _ _).1 h).exists_homotopic
    (⟨fun z => (z, z), by fun_prop⟩ : C(Circle, Circle × Circle)) fun z => rfl
  have h1 := ContinuousMap.Homotopic.comp
    (ContinuousMap.Homotopic.refl (⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle))) hhom
  have h2 := ContinuousMap.Homotopic.comp
    (ContinuousMap.Homotopic.refl (⟨Prod.snd, continuous_snd⟩ : C(Circle × Circle, Circle))) hhom
  have e : (⟨Prod.snd, continuous_snd⟩ : C(Circle × Circle, Circle)).comp δ =
      (⟨fun z => z⁻¹, continuous_inv⟩ : C(Circle, Circle)).comp
        ((⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle)).comp δ) :=
    ContinuousMap.ext fun z => hδ z
  rw [e] at h2
  have h3 := h2.trans (ContinuousMap.Homotopic.comp
    (ContinuousMap.Homotopic.refl (⟨fun z => z⁻¹, continuous_inv⟩ : C(Circle, Circle))) h1.symm)
  have hdeg := Circle.degree_eq_of_homotopic h3
  have e' : (⟨fun z => z⁻¹, continuous_inv⟩ : C(Circle, Circle)) =
      ⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow _⟩ := ContinuousMap.ext fun z => by simp
  simp only [e'] at hdeg
  have k : (1 : ℤ) = -1 :=
    (Circle.degree_id.symm.trans hdeg).trans (Circle.degree_zpow (-1))
  omega

/-- Isotopic homeomorphisms act equally on the classes, so that the action descends to the
mapping classes. -/
theorem curveGraphMap_eq_of_isotopy {S : Type*} [TopologicalSpace S] {f g : S ≃ₜ S}
    (F : C(unitInterval × S, S)) (h0 : ∀ x, F (0, x) = f x) (h1 : ∀ x, F (1, x) = g x)
    (hF : ∀ t, IsEmbedding fun x => F (t, x)) :
    curveGraphMap S f = curveGraphMap S g := by
  refine RelIso.ext fun a => ?_
  obtain ⟨C, hC, rfl⟩ := a.exists_mk
  refine Subtype.ext (Quot.sound ?_)
  refine ⟨fun p => F (p.1, f.symm p.2.1), by fun_prop, fun t =>
    (hF t).comp (f.symm.isEmbedding.comp IsEmbedding.subtypeVal), fun x => by simp [h0], ?_⟩
  ext y
  constructor
  · rintro ⟨⟨_, x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, by simp [h1]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨f x, x, hx, rfl⟩, by simp [h1]⟩

/-- A homeomorphism that maps a curve onto itself fixes its class. -/
theorem curveGraphMap_mk_eq_self {S : Type*} [TopologicalSpace S] (e : S ≃ₜ S) {C : Set S}
    (hC : IsEssentialCurve C) (h : e '' C = C) :
    curveGraphMap S e (EssentialCurveClass.mk C hC) = EssentialCurveClass.mk C hC :=
  Subtype.ext (congrArg (Quot.mk _) (Subtype.ext h))

/-- The stabiliser of a class consists of the homeomorphisms that carry the curve to an isotopic
one. -/
theorem curveGraphMap_mk_eq_self_iff {S : Type*} [TopologicalSpace S] (e : S ≃ₜ S) {C : Set S}
    (hC : IsEssentialCurve C) :
    curveGraphMap S e (EssentialCurveClass.mk C hC) = EssentialCurveClass.mk C hC ↔
      IsotopicB (e '' C) C :=
  mk_eq_mk_iff (hC.image e) hC

/-- A homeomorphism that is the identity on a curve, as a twist about a disjoint curve is, fixes
its class. -/
theorem curveGraphMap_mk_eq_self_of_eqOn {S : Type*} [TopologicalSpace S] (e : S ≃ₜ S) {C : Set S}
    (hC : IsEssentialCurve C) (h : EqOn e id C) :
    curveGraphMap S e (EssentialCurveClass.mk C hC) = EssentialCurveClass.mk C hC :=
  curveGraphMap_mk_eq_self e hC (h.image_eq.trans (image_id C))

/-- Every vertex of the torus is a translate of the meridian: there is a single orbit. -/
theorem exists_curveGraphMap_meridian_eq (a : EssentialCurveClass (Circle × Circle)) :
    ∃ e, curveGraphMap (Circle × Circle) e (EssentialCurveClass.mk _ isEssentialCurve_meridian) =
      a := by
  obtain ⟨C, hC, rfl⟩ := a.exists_mk
  obtain ⟨e, he⟩ := hC.1.exists_homeomorph_image_torus hC.2.1
  exact ⟨e, Subtype.ext (congrArg (Quot.mk _) (Subtype.ext he))⟩

/-- The shear `(z, w) ↦ (z, z ^ n * w)` of the torus, the `n`th power of the Dehn twist. -/
def shearPow (n : ℤ) : Circle × Circle ≃ₜ Circle × Circle where
  toFun p := (p.1, p.1 ^ n * p.2)
  invFun p := (p.1, (p.1 ^ n)⁻¹ * p.2)
  left_inv p := Prod.ext rfl (inv_mul_cancel_left (p.1 ^ n) p.2)
  right_inv p := Prod.ext rfl (mul_inv_cancel_left (p.1 ^ n) p.2)

/-- All powers of the twist fix the class of the longitude. -/
theorem curveGraphMap_shearPow_longitude (n : ℤ) :
    curveGraphMap (Circle × Circle) (shearPow n)
        (EssentialCurveClass.mk _ isEssentialCurve_longitude) =
      EssentialCurveClass.mk _ isEssentialCurve_longitude := by
  refine Subtype.ext (congrArg (Quot.mk _) (Subtype.ext ?_))
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact hq
  · intro hp
    refine ⟨p, hp, Prod.ext rfl ?_⟩
    show p.1 ^ n * p.2 = p.2
    rw [show p.1 = 1 from hp, one_zpow, one_mul]

/-- Different powers of the twist send the meridian to different vertices. -/
theorem injective_curveGraphMap_shearPow_meridian :
    Function.Injective fun n : ℤ => curveGraphMap (Circle × Circle) (shearPow n)
      (EssentialCurveClass.mk _ isEssentialCurve_meridian) := by
  intro m n h
  have hiso := (mk_eq_mk_iff (isEssentialCurve_meridian.image (shearPow m))
    (isEssentialCurve_meridian.image (shearPow n))).1 h
  obtain ⟨δ, hδ, hhom⟩ := hiso.exists_homotopic
    (⟨fun z => (z, z ^ m), by fun_prop⟩ : C(Circle, Circle × Circle)) fun z =>
      ⟨(z, 1), rfl, Prod.ext rfl (mul_one _)⟩
  have h1 := Circle.degree_eq_of_homotopic (ContinuousMap.Homotopic.comp
    (ContinuousMap.Homotopic.refl (⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle))) hhom)
  have h2 := Circle.degree_eq_of_homotopic (ContinuousMap.Homotopic.comp
    (ContinuousMap.Homotopic.refl (⟨Prod.snd, continuous_snd⟩ : C(Circle × Circle, Circle))) hhom)
  have e : (⟨Prod.snd, continuous_snd⟩ : C(Circle × Circle, Circle)).comp δ =
      (⟨fun z : Circle => z ^ n, continuous_zpow n⟩ : C(Circle, Circle)).comp
        ((⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle)).comp δ) :=
    ContinuousMap.ext fun z => by
      obtain ⟨q, hq, hqz⟩ := hδ z
      show (δ z).2 = (δ z).1 ^ n
      rw [← hqz]
      show q.1 ^ n * q.2 = q.1 ^ n
      rw [show q.2 = 1 from hq, mul_one]
  rw [e, Circle.degree_comp, Circle.degree_zpow, ← h1] at h2
  have hl : Circle.degree ((⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle)).comp
      (⟨fun z => (z, z ^ m), by fun_prop⟩ : C(Circle, Circle × Circle))) = 1 := Circle.degree_id
  have hr : Circle.degree ((⟨Prod.snd, continuous_snd⟩ : C(Circle × Circle, Circle)).comp
      (⟨fun z => (z, z ^ m), by fun_prop⟩ : C(Circle, Circle × Circle))) = m :=
    Circle.degree_zpow m
  rw [hl, hr, mul_one] at h2
  exact h2

/-- The curve of slope `n` is essential. -/
theorem isEssentialCurve_slope (n : ℤ) :
    IsEssentialCurve {p : Circle × Circle | p.2 = p.1 ^ n} := by
  have he : shearPow n '' {p : Circle × Circle | p.2 = 1} =
      {p : Circle × Circle | p.2 = p.1 ^ n} := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      show q.1 ^ n * q.2 = q.1 ^ n
      rw [show q.2 = 1 from hq, mul_one]
    · intro hp
      exact ⟨(p.1, 1), rfl, Prod.ext rfl ((mul_one (p.1 ^ n)).trans hp.symm)⟩
  exact he ▸ isEssentialCurve_meridian.image (shearPow n)

/-- The `n`th power of the twist takes the meridian to the curve of slope `n`. -/
theorem curveGraphMap_shearPow_meridian (n : ℤ) :
    curveGraphMap (Circle × Circle) (shearPow n)
        (EssentialCurveClass.mk _ isEssentialCurve_meridian) =
      EssentialCurveClass.mk _ (isEssentialCurve_slope n) := by
  refine Subtype.ext (congrArg (Quot.mk _) (Subtype.ext ?_))
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    show q.1 ^ n * q.2 = q.1 ^ n
    rw [show q.2 = 1 from hq, mul_one]
  · intro hp
    exact ⟨(p.1, 1), rfl, Prod.ext rfl ((mul_one (p.1 ^ n)).trans hp.symm)⟩

/-- The elliptic involution `x ↦ x⁻¹` of the torus fixes the class of every curve of integral
slope and that of the longitude. -/
theorem curveGraphMap_inv_slope (n : ℤ) :
    curveGraphMap (Circle × Circle) (Homeomorph.inv (Circle × Circle))
          (EssentialCurveClass.mk _ (isEssentialCurve_slope n)) =
        EssentialCurveClass.mk _ (isEssentialCurve_slope n) ∧
      curveGraphMap (Circle × Circle) (Homeomorph.inv (Circle × Circle))
          (EssentialCurveClass.mk _ isEssentialCurve_longitude) =
        EssentialCurveClass.mk _ isEssentialCurve_longitude := by
  have h : ∀ C : Set (Circle × Circle), (∀ p ∈ C, p⁻¹ ∈ C) →
      Homeomorph.inv (Circle × Circle) '' C = C := fun C hC => by
    refine Subset.antisymm ?_ fun p hp => ⟨p⁻¹, hC p hp, inv_inv p⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hC p hp
  refine ⟨curveGraphMap_mk_eq_self _ _ (h _ fun p hp => ?_),
    curveGraphMap_mk_eq_self _ _ (h _ fun p hp => ?_)⟩
  · show p.2⁻¹ = p.1⁻¹ ^ n
    rw [show p.2 = p.1 ^ n from hp, inv_zpow]
  · show p.1⁻¹ = 1
    rw [show p.1 = 1 from hp, inv_one]

/-- A vertex has an infinite stabiliser. -/
theorem infinite_stabilizer_longitude :
    {e : Circle × Circle ≃ₜ Circle × Circle | curveGraphMap (Circle × Circle) e
        (EssentialCurveClass.mk _ isEssentialCurve_longitude) =
      EssentialCurveClass.mk _ isEssentialCurve_longitude}.Infinite :=
  infinite_of_injective_forall_mem (f := shearPow)
    (fun _ _ h => injective_curveGraphMap_shearPow_meridian (congrArg
      (fun e => curveGraphMap (Circle × Circle) e
        (EssentialCurveClass.mk _ isEssentialCurve_meridian)) h))
    curveGraphMap_shearPow_longitude

/-- On the torus disjoint essential curves are isotopic, so the graph has no edges. -/
theorem curveGraph_torus : curveGraph (Circle × Circle) = ⊥ := by
  ext a b
  simp only [SimpleGraph.bot_adj, iff_false]
  rintro ⟨hne, C, D, ⟨hC, rfl⟩, ⟨hD, rfl⟩, hd⟩
  exact hne (Subtype.ext <| Quot.sound
    (IsotopicB.of_ambientIsotopic
      (Surface.ambientIsotopic_torus_of_disjoint hC.1 hC.2.1 hD.1 hD.2.1 hd)))

/-- The unit circle of the punctured plane goes once around the puncture. -/
theorem isPeripheralLoop_unit_circle :
    IsPeripheralLoop {x : {z : ℂ // z ≠ 0} | ‖(x : ℂ)‖ = 1} := by
  obtain ⟨f, hf, hC⟩ := PuncturedPlane.exists_isClosedEmbedding_of_subset_ball
    (U := ({0} : Set ℂ)ᶜ) (c := 0) (r := 1) one_pos (by simp)
  refine ⟨f, hf, hC.trans ?_⟩
  ext x
  exact mem_sphere_zero_iff_norm

/-- The punctured plane, an open annulus, has no vertices: its only curves that bound no disc are
parallel to the puncture. -/
theorem isEmpty_essentialCurveClass_puncturedPlane :
    IsEmpty (EssentialCurveClass {z : ℂ // z ≠ 0}) := by
  refine ⟨fun a => ?_⟩
  obtain ⟨C, hC, -⟩ := a.exists_mk
  obtain ⟨H, -, -, h1⟩ := hC.1.ambientIsotopic_punctured_plane_unit_circle hC.2.1
  have h := isPeripheralLoop_unit_circle.image_homeomorph (H 1).symm
  rw [← h1, ← image_comp, (H 1).symm_comp_self, image_id] at h
  exact hC.2.2 h

/-! ### Surfaces with boundary -/

/-- A surface with boundary enters through its interior.  There a curve is not essential when it
cuts off, together with a boundary circle, an annulus: for the embedding `f` of a closed annulus
that meets the boundary `B` exactly in its outer edge, the inner edge is peripheral off `B`. -/
theorem not_isEssentialCurve_of_parallel {S : Type*} [TopologicalSpace S] [T2Space S] {B : Set S}
    {f : Circle × unitInterval → S} (hf : IsEmbedding f) (hB : ∀ u t, f (u, t) ∈ B ↔ t = 1) :
    ¬ IsEssentialCurve {x : ↥Bᶜ | (x : S) ∈ f '' {p | p.2 = 0}} := by
  refine fun h => h.2.2 ?_
  let g : ↥(closedBall (0 : ℂ) 1 \ {0}) → Circle × unitInterval := fun z =>
    (direction ⟨z, z.2.2⟩, ⟨1 - ‖(z : ℂ)‖, by
      have := mem_closedBall_zero_iff.1 z.2.1
      constructor <;> linarith [norm_nonneg (z : ℂ)]⟩)
  have hg : IsEmbedding g := by
    refine .of_comp (g := fun p : Circle × unitInterval => ((1 - (p.2 : ℝ) : ℝ) : ℂ) * p.1)
      (.prodMk (continuous_direction.comp (by fun_prop)) (by fun_prop)) (by fun_prop) ?_
    convert (IsEmbedding.subtypeVal : IsEmbedding ((↑) : ↥(closedBall (0 : ℂ) 1 \ {0}) → ℂ)) using 1
    ext1 z
    have hz : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by simpa using z.2.2
    simp [g, direction]
    field_simp
  have hg2 : ∀ z, ((g z).2 : ℝ) = 1 - ‖(z : ℂ)‖ := fun z => rfl
  have hn : ∀ z : ↥(closedBall (0 : ℂ) 1 \ {0}), ‖(z : ℂ)‖ ≠ 0 := fun z => by simpa using z.2.2
  have hgB : ∀ z, f (g z) ∈ Bᶜ := fun z hz => by
    have h1 := congrArg Subtype.val ((hB _ _).1 hz)
    rw [hg2, Icc.coe_one, sub_eq_self] at h1
    exact hn z h1
  have hsurj : ∀ p : Circle × unitInterval, p.2 ≠ 1 → ∃ z, g z = p := fun p hp => by
    have h1 : 0 < 1 - (p.2 : ℝ) := sub_pos.2 (p.2.2.2.lt_of_ne fun e => hp (Subtype.ext e))
    have h2 : ‖((1 - (p.2 : ℝ) : ℝ) : ℂ) * (p.1 : ℂ)‖ = 1 - (p.2 : ℝ) := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg h1.le]
    refine ⟨⟨((1 - (p.2 : ℝ) : ℝ) : ℂ) * p.1, mem_closedBall_zero_iff.2 (by
      rw [h2]; linarith [p.2.2.1]), fun h0 => h1.ne' (by rw [← h2, h0, norm_zero])⟩, ?_⟩
    refine Prod.ext (Circle.ext ?_) (Subtype.ext (by rw [hg2, h2, sub_sub_cancel]))
    have h3 : ((1 - (p.2 : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1.ne'
    show _ / _ = _
    simp only [h2]
    rw [mul_div_cancel_left₀ _ h3]
  refine ⟨fun z => ⟨f (g z), hgB z⟩, ⟨(hf.comp hg).codRestrict _ _, ?_⟩, ?_⟩
  · have : range (fun z => (⟨f (g z), hgB z⟩ : ↥Bᶜ)) = Subtype.val ⁻¹' range f := by
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨g z, rfl⟩
      · rintro ⟨p, hp⟩
        obtain ⟨z, rfl⟩ := hsurj p fun h1 => x.2 (hp ▸ (hB p.1 p.2).2 h1)
        exact ⟨z, Subtype.ext hp⟩
    rw [this]
    exact (isCompact_range hf.continuous).isClosed.preimage continuous_subtype_val
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨g z, Subtype.ext (by rw [hg2, show ‖(z : ℂ)‖ = 1 from hz, sub_self]; rfl), rfl⟩
    · rintro ⟨p, hp, hx⟩
      obtain ⟨z, rfl⟩ := hsurj p (by rw [show p.2 = 0 from hp]; exact zero_ne_one)
      refine ⟨z, ?_, Subtype.ext hx⟩
      have := congrArg Subtype.val (show (g z).2 = 0 from hp)
      rw [hg2, Icc.coe_zero] at this
      exact (sub_eq_zero.1 this).symm

/-- The class of the image of a curve under a homeomorphism to another surface. -/
def transport {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] (e : S ≃ₜ T)
    (a : EssentialCurveClass S) : EssentialCurveClass T :=
  ⟨Quot.map (fun C => ⟨e '' C.1, C.2.image_homeomorph e⟩) (fun _ _ h => h.image e) a.1, by
    obtain ⟨C, ⟨h, hc⟩, hC⟩ := a.2
    exact ⟨e '' C, ⟨h.image_homeomorph e, by rw [← hc]; rfl⟩, hC.image e⟩⟩

theorem transport_symm {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] (e : S ≃ₜ T)
    (a : EssentialCurveClass S) : transport e.symm (transport e a) = a := by
  obtain ⟨C, hC, rfl⟩ := a.exists_mk
  refine Subtype.ext (congrArg (Quot.mk _) (Subtype.ext ?_))
  show e.symm '' (e '' C) = C
  rw [image_image]
  simp

theorem adj_transport {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] (e : S ≃ₜ T)
    {a b : EssentialCurveClass S} (h : (curveGraph S).Adj a b) :
    (curveGraph T).Adj (transport e a) (transport e b) := by
  obtain ⟨hne, C, D, ⟨hC, rfl⟩, ⟨hD, rfl⟩, hd⟩ := h
  exact ⟨fun h => hne (by rw [← transport_symm e (EssentialCurveClass.mk C hC), h, transport_symm]),
    e '' C, e '' D, ⟨hC.image e, rfl⟩, ⟨hD.image e, rfl⟩,
    hd.image e.injective.injOn (subset_univ _) (subset_univ _)⟩

/-- A homeomorphism of surfaces is an isomorphism of their curve graphs, which takes the class of a
curve to the class of its image. -/
theorem exists_curveGraph_iso {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] (e : S ≃ₜ T) :
    ∃ φ : curveGraph S ≃g curveGraph T, ∀ (C : Set S) (hC : IsEssentialCurve C),
      φ (EssentialCurveClass.mk C hC) = EssentialCurveClass.mk (e '' C) (hC.image e) :=
  ⟨{  toFun := transport e
      invFun := transport e.symm
      left_inv := transport_symm e
      right_inv := transport_symm e.symm
      map_rel_iff' := fun {a b} => ⟨fun h => by
        have h' := adj_transport e.symm h
        change (curveGraph S).Adj (transport e.symm (transport e a))
          (transport e.symm (transport e b)) at h'
        rwa [transport_symm, transport_symm] at h', adj_transport e⟩ }, fun _ _ => rfl⟩

open scoped Manifold in
/-- A surface with boundary and punctures has in its interior the curve graph of a punctured
surface: every boundary circle counts as a puncture. -/
theorem exists_curveGraph_interior_iso {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (hE : Module.finrank ℝ E = 2)
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {g n p : ℕ} (hS : IsOfType S g n p)
    {T Tbar : Type*} [TopologicalSpace T] [TopologicalSpace Tbar] {ι : T → Tbar}
    (hT : IsPuncturedSurface ι g (n + p)) :
    Nonempty (curveGraph (I.interior S) ≃g curveGraph T) := by
  obtain ⟨ι', hι'⟩ := PuncturedSanity.isOfType_iff_exists_isPuncturedSurface.1 (hS.interior I hE)
  obtain ⟨e⟩ := (PuncturedSanity.IsPuncturedSurface.nonempty_homeomorph_iff hι' hT).2 ⟨rfl, rfl⟩
  exact ⟨(exists_curveGraph_iso e).choose⟩

/-- The punctured plane is a sphere with two punctures. -/
theorem exists_isPuncturedSurface_puncturedPlane :
    ∃ ι : {z : ℂ // z ≠ 0} → standard 0, IsPuncturedSurface ι 0 2 := by
  classical
  obtain ⟨ι, hι, -⟩ := PuncturedSanity.exists_isPuncturedSurface_plane
  let e : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph
  have h := PuncturedSanity.IsPuncturedSurface.compl_finset hι {e 0}
  rw [Finset.card_singleton] at h
  let e' : {z : ℂ // z ≠ 0} ≃ₜ {x // x ∉ ({e 0} : Finset (EuclideanSpace ℝ (Fin 2)))} :=
    e.subtype fun z => by simp
  exact ⟨_, (PuncturedSanity.isPuncturedSurface_comp_homeomorph_iff e' _ 0 2).2 h⟩

open scoped Manifold in
/-- The curve graph of a closed annulus, that is of its interior, is empty: the core is parallel to
the boundary. -/
theorem isEmpty_essentialCurveClass_interior_annulus :
    IsEmpty (EssentialCurveClass
      (((𝓡 1).prod (𝓡∂ 1)).interior (Circle × Icc (0 : ℝ) 1))) := by
  obtain ⟨ι, hι⟩ := exists_isPuncturedSurface_puncturedPlane
  obtain ⟨φ⟩ := exists_curveGraph_interior_iso ((𝓡 1).prod (𝓡∂ 1)) (by simp) isOfType_cylinder hι
  have := isEmpty_essentialCurveClass_puncturedPlane
  exact φ.toEquiv.isEmpty

/-- Every vertex is the class of an essential curve. -/
theorem exists_isEssentialCurve_mem {S : Type*} [TopologicalSpace S] (a : EssentialCurveClass S) :
    ∃ C : Set S, IsEssentialCurve C ∧ C ∈ a.1 := by
  obtain ⟨C, hC, rfl⟩ := a.exists_mk
  exact ⟨C, hC, hC.isMulticurve, rfl⟩

end

end Surface.CurveGraphSanity
