import Canon.TangleGeneral.Higher.Proofs.Birth.LegChoices
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.DataPath

/-!
# Smooth marks near continuous ones

Natural continuous values with natural open neighbourhoods have natural smooth values so near that
the straight segments to them stay in the neighbourhoods: the values in some closed ball about the
given one inside the neighbourhood are allowed, which are open and convex.  Marks are vectors with
positive symmetric part of the product, so continuous marks in open sets of marks go straight to
smooth ones inside these sets, and the smooth ones commute with maps of vertices.

## Main definitions

* `TangleGeneral.SmoothMargins.around`: the values in balls inside the neighbourhoods.
* `TangleGeneral.Higher.markVector`, `markOfVector`: marks as vectors.
* `TangleGeneral.Higher.markMargins`, `smoothMark`: **the smooth marks.**

## Main results

* `TangleGeneral.SmoothMargins.segment_mem_of_allows`: the segments stay.
* `TangleGeneral.Higher.lineMark_smoothMark_mem`: **the straight paths of marks stay.**
* `TangleGeneral.Higher.exists_contDiff_smoothMark`: the smooth marks are smooth.
* `TangleGeneral.Higher.smoothMark_map`: they are natural.
-/

open CategoryTheory Opposite Set Filter Matrix HigherBord
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral

namespace SmoothMargins

variable {K : SSet.{0}} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  (c : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → C(ExtSimplex L.unop.len, X))
  (hc : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) (s : ExtSimplex L'.unop.len),
    c (K.map f x) s = c x (ExtSimplex.map f.unop.toOrderHom s))
  (U : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → Set (ExtSimplex L.unop.len × X))
  (hU : ∀ ⦃L⦄ (x : K.obj L), IsOpen (U x))
  (hUmap : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) (s : ExtSimplex L'.unop.len)
    (r : X), (s, r) ∈ U (K.map f x) ↔ (ExtSimplex.map f.unop.toOrderHom s, r) ∈ U x)
  (hmem : ∀ ⦃L⦄ (x : K.obj L) s, (s, c x s) ∈ U x)

/-- **The values in balls about given ones inside open sets**, as margins. -/
def around : SmoothMargins K X where
  Allows _ x s r := ∃ ε, ‖r - c x s‖ < ε ∧ ∀ r' ∈ Metric.closedBall (c x s) ε, (s, r') ∈ U x
  map_iff _ _ f x s r := by
    simp only [hc f x s, hUmap f x s]
  isOpen L x := by
    refine isOpen_iff_mem_nhds.2 fun q ⟨ε, hε, hball⟩ ↦ ?_
    obtain ⟨ε', hr, hε'⟩ := exists_between hε
    have h₁ : ∀ᶠ s in 𝓝 q.1, ∀ r' ∈ Metric.closedBall (c x q.1) ε, (s, r') ∈ U x :=
      (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun r' hr' ↦
        (hU x).mem_nhds (hball r' hr')
    have h₂ : ∀ᶠ s in 𝓝 q.1, dist (c x s) (c x q.1) < ε - ε' :=
      (c x).continuous.continuousAt.eventually (Metric.ball_mem_nhds _ (sub_pos.2 hε'))
    have h₃ : ∀ᶠ z : ExtSimplex L.unop.len × X in 𝓝 q, ‖z.2 - c x z.1‖ < ε' :=
      (continuous_norm.comp (continuous_snd.sub ((c x).continuous.comp
        continuous_fst))).continuousAt.eventually (Iio_mem_nhds hr)
    filter_upwards [continuous_fst.continuousAt.eventually h₁,
      continuous_fst.continuousAt.eventually h₂, h₃] with z hz₁ hz₂ hz₃
    refine ⟨ε', hz₃, fun r' hr' ↦ hz₁ r' (Metric.mem_closedBall.2 ?_)⟩
    linarith [dist_triangle r' (c x z.1) (c x q.1), Metric.mem_closedBall.1 hr']
  convex _ x s := by
    rintro r ⟨ε, hε, hb⟩ r' ⟨ε', hε', hb'⟩ a b ha hb₀ hab
    have key : ∀ {δ : ℝ}, ε ≤ δ → ε' ≤ δ → ‖a • r + b • r' - c x s‖ < δ := fun h h' ↦ by
      rw [← mem_ball_iff_norm]
      exact convex_ball _ _ (mem_ball_iff_norm.2 (hε.trans_le h))
        (mem_ball_iff_norm.2 (hε'.trans_le h')) ha hb₀ hab
    rcases le_total ε ε' with h | h
    · exact ⟨ε', key h le_rfl, hb'⟩
    · exact ⟨ε, key le_rfl h, hb⟩
  exists_allows _ x s := by
    obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (((hU x).preimage (Continuous.prodMk_right s)).mem_nhds (hmem x s))
    exact ⟨c x s, δ, by simpa using hδ, fun r' hr' ↦ hsub hr'⟩

/-- **The segment to an allowed value stays in the open set.** -/
theorem segment_mem_of_allows {L : SimplexCategoryᵒᵖ} {x : K.obj L} {s : ExtSimplex L.unop.len}
    {r : X} (h : (around c hc U hU hUmap hmem).Allows x s r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (s, (1 - t) • c x s + t • r) ∈ U x := by
  obtain ⟨ε, hε, hb⟩ := h
  exact hb _ ((convex_closedBall (c x s) ε) (Metric.mem_closedBall_self
    ((norm_nonneg _).trans hε.le)) (mem_closedBall_iff_norm.2 hε.le) (sub_nonneg.2 ht.2) ht.1
    (sub_add_cancel 1 t))

end SmoothMargins

namespace Higher

variable {k n : ℕ}

/-- Marks as vectors: covectors, a matrix and weights. -/
abbrev MarkVector (k n : ℕ) : Type :=
  (Fin (n + 1) → Fin (k + (n + 1)) → ℝ) ×
    ((Fin (k + (n + 1)) → Fin (k + (n + 1)) → ℝ) × (Fin (k + (n + 1)) → ℝ))

/-- A mark as a vector. -/
def markVector (w : Mark k n) : MarkVector k n :=
  (w.1, Matrix.of.symm w.2.1.1, w.2.2)

/-- It is continuous. -/
theorem continuous_markVector : Continuous (markVector (k := k) (n := n)) :=
  continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd.fst).prodMk
    continuous_snd.snd)

/-- The symmetric part of the matrix of a vector. -/
def productPart (r : MarkVector k n) : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ :=
  (2 : ℝ)⁻¹ • (Matrix.of r.2.1 + (Matrix.of r.2.1)ᵀ)

open Classical in
/-- The mark of a vector, with the standard product where the symmetric part is not positive. -/
def markOfVector (r : MarkVector k n) : Mark k n :=
  (r.1, if h : (productPart r).PosDef then ⟨productPart r, h⟩ else ⟨1, PosDef.one⟩, r.2.2)

/-- The symmetric part of a mark is its product. -/
theorem productPart_markVector (w : Mark k n) : productPart (markVector w) = w.2.1.1 := by
  have hs : w.2.1.1ᵀ = w.2.1.1 := by
    simpa [conjTranspose_eq_transpose_of_trivial] using w.2.1.2.1.eq
  simp [productPart, markVector, hs, ← two_smul ℝ]

/-- A mark is that of its vector. -/
theorem markOfVector_markVector (w : Mark k n) : markOfVector (markVector w) = w := by
  have h : (productPart (markVector w)).PosDef := (productPart_markVector w).symm ▸ w.2.1.2
  simp [markOfVector, dif_pos h, productPart_markVector]
  rfl

/-- The symmetric part is continuous. -/
theorem continuous_productPart : Continuous (productPart (k := k) (n := n)) :=
  have h : Continuous fun r : MarkVector k n ↦ Matrix.of r.2.1 := continuous_snd.fst
  (continuous_const (y := (2 : ℝ)⁻¹)).smul (h.add h.matrix_transpose)

/-- **Positive symmetric parts are an open condition.** -/
theorem isOpen_setOf_posDef_productPart :
    IsOpen {r : MarkVector k n | (productPart r).PosDef} := by
  refine isOpen_iff_mem_nhds.2 fun r hr ↦ ?_
  have hq : Continuous fun p : MarkVector k n × (Fin (k + (n + 1)) → ℝ) ↦
      p.2 ⬝ᵥ productPart p.1 *ᵥ p.2 :=
    continuous_snd.dotProduct ((continuous_productPart.comp continuous_fst).matrix_mulVec
      continuous_snd)
  have hev : ∀ᶠ r' in 𝓝 r, ∀ v ∈ Metric.sphere (0 : Fin (k + (n + 1)) → ℝ) 1,
      0 < v ⬝ᵥ productPart r' *ᵥ v :=
    (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun v hv ↦
      hq.continuousAt.eventually (Ioi_mem_nhds (show (0 : ℝ) < v ⬝ᵥ productPart r *ᵥ v by
        simpa using hr.dotProduct_mulVec_pos (ne_zero_of_mem_unit_sphere ⟨v, hv⟩)))
  filter_upwards [hev] with r' hr'
  refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun v hv ↦ ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext a b
    simp [productPart]
    ring
  · have hv' : (0 : ℝ) < ‖v‖ := norm_pos_iff.2 hv
    have h : (0 : ℝ) < ‖v‖⁻¹ * (‖v‖⁻¹ * (v ⬝ᵥ productPart r' *ᵥ v)) := by
      simpa [mulVec_smul, smul_dotProduct, dotProduct_smul] using
        hr' (‖v‖⁻¹ • v) (by simp [norm_smul, hv'.ne'])
    simpa [star_trivial] using
      pos_of_mul_pos_right (pos_of_mul_pos_right h (inv_nonneg.2 hv'.le)) (inv_nonneg.2 hv'.le)

/-- The mark of a vector is continuous where the symmetric part is positive. -/
theorem continuousOn_markOfVector :
    ContinuousOn markOfVector {r : MarkVector k n | (productPart r).PosDef} := by
  refine continuous_fst.continuousOn.prodMk (ContinuousOn.prodMk ?_ continuous_snd.snd.continuousOn)
  rw [continuousOn_iff_continuous_domRestrict]
  exact ((continuous_productPart.comp continuous_subtype_val).subtype_mk fun r ↦ r.2).congr
    fun r ↦ Subtype.ext (by
      have h : (productPart r.1).PosDef := r.2
      simp [domRestrict, dif_pos h])

/-- **The straight path of marks is that of their vectors.** -/
theorem lineMark_markOfVector (w : Mark k n) {r : MarkVector k n} (hr : (productPart r).PosDef)
    (t : ℝ) : lineMark w (markOfVector r) t =
      markOfVector ((1 - clampUnit t) • markVector w + clampUnit t • r) := by
  set u := clampUnit t
  have hp : productPart ((1 - u) • markVector w + u • r) =
      (1 - u) • w.2.1.1 + u • productPart r := by
    conv_rhs => rw [← productPart_markVector w]
    simp only [productPart, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst]
    ext a b
    simp
    ring
  have hpos : (productPart ((1 - u) • markVector w + u • r)).PosDef :=
    hp.symm ▸ posDef_line w.2.1.2 hr (clampUnit_mem t)
  refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)
  simp [lineMark, markOfVector, dif_pos hpos, dif_pos hr, hp, u]

variable {K : SSet.{0}}
  (w : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → C(ExtSimplex L.unop.len, Mark k n))
  (hw : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) (s : ExtSimplex L'.unop.len),
    w (K.map f x) s = w x (ExtSimplex.map f.unop.toOrderHom s))
  (P : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → Set (ExtSimplex L.unop.len × Mark k n))
  (hP : ∀ ⦃L⦄ (x : K.obj L), IsOpen (P x))
  (hPmap : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) (s : ExtSimplex L'.unop.len)
    (v : Mark k n), (s, v) ∈ P (K.map f x) ↔ (ExtSimplex.map f.unop.toOrderHom s, v) ∈ P x)
  (hmem : ∀ ⦃L⦄ (x : K.obj L) s, (s, w x s) ∈ P x)

/-- The vectors of marks in open sets of marks. -/
def vectorsIn {L : SimplexCategoryᵒᵖ} (S : Set (ExtSimplex L.unop.len × Mark k n)) :
    Set (ExtSimplex L.unop.len × MarkVector k n) :=
  {q | (productPart q.2).PosDef ∧ (q.1, markOfVector q.2) ∈ S}

/-- **The margins of marks near given ones inside open sets.** -/
def markMargins : SmoothMargins K (MarkVector k n) :=
  SmoothMargins.around (fun _ x ↦ (⟨markVector, continuous_markVector⟩ : C(_, _)).comp (w x))
    (fun _ _ f x s ↦ congrArg markVector (hw f x s)) (fun _ x ↦ vectorsIn (P x))
    (fun _ x ↦ (continuous_fst.continuousOn.prodMk (continuousOn_markOfVector.comp
      continuous_snd.continuousOn fun _ h ↦ h)).isOpen_inter_preimage
        (isOpen_setOf_posDef_productPart.preimage continuous_snd) (hP x))
    (fun _ _ f x s _ ↦ and_congr_right fun _ ↦ hPmap f x s _)
    fun _ x s ↦ ⟨(productPart_markVector (w x s)).symm ▸ (w x s).2.1.2,
      (markOfVector_markVector (w x s)).symm ▸ hmem x s⟩

/-- **The smooth marks.** -/
def smoothMark {L : SimplexCategoryᵒᵖ} (x : K.obj L) (s : ExtSimplex L.unop.len) : Mark k n :=
  markOfVector ((markMargins w hw P hP hPmap hmem).choice x s)

variable {L : SimplexCategoryᵒᵖ} (x : K.obj L) (s : ExtSimplex L.unop.len)

/-- The product of the vector of a smooth mark is positive. -/
theorem posDef_choice_markMargins :
    (productPart ((markMargins w hw P hP hPmap hmem).choice x s)).PosDef := by
  simpa using (SmoothMargins.segment_mem_of_allows _ _ _ _ _ _
    ((markMargins w hw P hP hPmap hmem).allows_choice x s) (t := 1) ⟨zero_le_one, le_rfl⟩).1

/-- **The straight path from a mark to its smooth one stays in the open set.** -/
theorem lineMark_smoothMark_mem (t : ℝ) :
    (s, lineMark (w x s) (smoothMark w hw P hP hPmap hmem x s) t) ∈ P x := by
  rw [smoothMark, lineMark_markOfVector _ (posDef_choice_markMargins w hw P hP hPmap hmem x s)]
  exact (SmoothMargins.segment_mem_of_allows _ _ _ _ _ _
    ((markMargins w hw P hP hPmap hmem).allows_choice x s) (clampUnit_mem t)).2

/-- **The smooth marks are smooth**: covectors, product and weights. -/
theorem exists_contDiff_smoothMark :
    (∀ a b, ExtSimplex.IsSmooth fun s ↦ (smoothMark w hw P hP hPmap hmem x s).1 a b) ∧
      (∀ a b, ExtSimplex.IsSmooth fun s ↦ (smoothMark w hw P hP hPmap hmem x s).2.1.1 a b) ∧
        ∀ a, ExtSimplex.IsSmooth fun s ↦ (smoothMark w hw P hP hPmap hmem x s).2.2 a := by
  obtain ⟨R, hR, hR'⟩ := (markMargins w hw P hP hPmap hmem).isSmooth_choice x
  have h₂ := (contDiff_fst.comp contDiff_snd).comp hR
  refine ⟨fun a b ↦ ⟨fun u ↦ (R u).1 a b, (contDiff_apply_apply ℝ ℝ a b).comp
      (contDiff_fst.comp hR), fun t ↦ ?_⟩,
    fun a b ↦ ⟨fun u ↦ 2⁻¹ * ((R u).2.1 a b + (R u).2.1 b a), contDiff_const.mul
      (((contDiff_apply_apply ℝ ℝ a b).comp h₂).add ((contDiff_apply_apply ℝ ℝ b a).comp h₂)),
      fun t ↦ ?_⟩,
    fun a ↦ ⟨fun u ↦ (R u).2.2 a, (contDiff_apply ℝ ℝ a).comp
      ((contDiff_snd.comp contDiff_snd).comp hR), fun t ↦ ?_⟩⟩
  · simp [smoothMark, markOfVector, hR' t]
  · simp only [smoothMark, markOfVector,
      dif_pos (posDef_choice_markMargins w hw P hP hPmap hmem x t)]
    simp [productPart, hR' t]
  · simp [smoothMark, markOfVector, hR' t]

/-- **They are natural.** -/
theorem smoothMark_map {L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (s : ExtSimplex L'.unop.len) :
    smoothMark w hw P hP hPmap hmem (K.map f x) s =
      smoothMark w hw P hP hPmap hmem x (ExtSimplex.map f.unop.toOrderHom s) :=
  congrArg markOfVector (SmoothMargins.choice_map _ f x s)

end Higher

end TangleGeneral
