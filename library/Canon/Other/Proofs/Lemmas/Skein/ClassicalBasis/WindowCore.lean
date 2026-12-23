import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Coords
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.StrandDirections
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SupportedMove
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The core of a crossing window

A planar window is a system of coordinates on its range. Outside a disc in the square the two
smoothings are the axes, so a resolution is determined by that disc, and a window may be shrunk
along its axes. The centre of a crossing window is a crossing, and a resolution removes it and
nothing else.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {φ : EuclideanSpace ℝ (Fin 2) → S.carrier}

/-- Scaling of the plane along the two axes. -/
def stretch (a : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 fun i => a i * z i
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun c x => by ext i; simp [mul_left_comm] }

@[simp]
lemma stretch_apply (a : Fin 2 → ℝ) (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    stretch a z i = a i * z i := rfl

lemma stretch_injective {a : Fin 2 → ℝ} (ha : ∀ i, a i ≠ 0) : Function.Injective (stretch a) :=
  fun x y e => by
    ext i
    exact mul_left_cancel₀ (ha i) (by simpa using congrArg (fun v => v i) e)

lemma stretch_mem_crossingShape {a : Fin 2 → ℝ} (ha : ∀ i, a i ≠ 0)
    {z : EuclideanSpace ℝ (Fin 2)} : stretch a z ∈ crossingShape ↔ z ∈ crossingShape := by
  simp [crossingShape, ha 0, ha 1]

lemma stretch_mem_modelSquare {a : Fin 2 → ℝ} (ha : ∀ i, a i ∈ Ioc 0 1)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ modelSquare) : stretch a z ∈ modelSquare := fun i => by
  rw [stretch_apply, abs_mul, abs_of_pos (ha i).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha i).2).trans_lt (hz i)

/-- A positive frame with its two vectors multiplied is positive if the product of the factors
  is. -/
lemma IsPositiveFrame.smul_smul_iff {x : S.carrier} {v w : EuclideanSpace ℝ (Fin 2)}
    (h : IsPositiveFrame x v w) (a b : ℝ) : IsPositiveFrame x (a • v) (b • w) ↔ 0 < a * b := by
  unfold IsPositiveFrame at h ⊢
  generalize S.orientation.orient x = o at h ⊢
  induction o using Module.Ray.ind with | h f hf =>
  rw [isPositiveFrame_rayOfNeZero] at h ⊢
  set c := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)
  have e : (fun i => ![a • v, b • w] (Fin.cast c i)) =
      fun i => ![a, b] (Fin.cast c i) • ![v, w] (Fin.cast c i) := by
    funext i
    obtain ⟨j, rfl⟩ : ∃ j, Fin.cast c.symm j = i := ⟨Fin.cast c i, by simp⟩
    fin_cases j <;> simp
  rw [e, f.map_smul_univ, smul_eq_mul, Fintype.prod_equiv (finCongr c)
    (fun i => ![a, b] (Fin.cast c i)) ![a, b] (fun _ => rfl), Fin.prod_univ_two]
  simp [mul_pos_iff_of_pos_right h]

namespace IsPlanarWindow

variable (hφ : IsPlanarWindow S φ)
include hφ

lemma mem_freePoints (z : EuclideanSpace ℝ (Fin 2)) : φ z ∈ S.freePoints :=
  ⟨(hφ.2.2 z).1, (hφ.2.2 z).2.1⟩

lemma contMDiffAt_invFun (z : EuclideanSpace ℝ (Fin 2)) :
    ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ (Function.invFun φ) (φ z) := by
  set κ := extChartAt (𝓡∂ 2) (φ z)
  set g := κ ∘ φ
  have hg : ContDiffAt ℝ ∞ g z :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt).comp z (hφ.1 z))
  have hd : fderiv ℝ g z = mfderiv (𝓡 2) (𝓡∂ 2) φ z := by
    rw [((hφ.1 z).mdifferentiableAt (by simp)).mfderiv]
    simp [g, κ, writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ g z).toLinearMap
      (by rw [hd]; exact hφ.injective_mfderiv z)).toContinuousLinearEquiv
  have hL : HasFDerivAt g (L : _ →L[ℝ] _) z := (hg.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hi : ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ (ContDiffAt.localInverse hg hL hn ∘ κ) (φ z) :=
    (ContDiffAt.to_localInverse hg hL hn).contMDiffAt.comp (φ z) contMDiffAt_extChartAt
  refine hi.congr_of_eventuallyEq ?_
  have hev := (ContDiffAt.hasStrictFDerivAt' hg hL hn).eventually_left_inverse
  filter_upwards [hφ.isOpenMap.image_mem_nhds hev] with x hx
  obtain ⟨w, hw, rfl⟩ := hx
  rw [Function.leftInverse_invFun hφ.2.1 w]
  exact hw.symm

/-- A window as plane coordinates on its range. -/
def coords : PlaneCoords S where
  toFun := Function.invFun φ
  invFun := φ
  source := range φ
  target := univ
  map_source' _ _ := trivial
  map_target' z _ := mem_range_self z
  left_inv' _ := fun ⟨z, hz⟩ => by rw [← hz, Function.leftInverse_invFun hφ.2.1 z]
  right_inv' z _ := Function.leftInverse_invFun hφ.2.1 z
  open_source := hφ.isOpenMap.isOpen_range
  contMDiffOn_toFun := fun _ ⟨z, hz⟩ => hz ▸ (hφ.contMDiffAt_invFun z).contMDiffWithinAt
  contMDiffOn_invFun := hφ.1.contMDiffOn

lemma coords_apply (z : EuclideanSpace ℝ (Fin 2)) : hφ.coords (φ z) = z :=
  Function.leftInverse_invFun hφ.2.1 z

/-- A window scaled along its axes by positive factors is a window. -/
lemma comp_stretch {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) : IsPlanarWindow S (φ ∘ stretch a) := by
  refine ⟨hφ.1.comp (stretch a).contDiff.contMDiff,
    hφ.2.1.comp (stretch_injective fun i => (ha i).ne'), fun z => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hφ.2.2 (stretch a z)
  refine ⟨h1, h2, ?_⟩
  have e : ∀ i, mfderiv (𝓡 2) (𝓡∂ 2) (φ ∘ stretch a) z (EuclideanSpace.single i 1) =
      a i • mfderiv (𝓡 2) (𝓡∂ 2) φ (stretch a z) (EuclideanSpace.single i 1) := fun i => by
    rw [mfderiv_comp z ((hφ.1 _).mdifferentiableAt (by simp))
      (stretch a).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, (stretch a).fderiv]
    refine Eq.trans (congrArg (mfderiv (𝓡 2) (𝓡∂ 2) φ (stretch a z)) ?_) (map_smul _ _ _)
    show stretch a (EuclideanSpace.single i (1 : ℝ)) = a i • EuclideanSpace.single i (1 : ℝ)
    ext j
    by_cases hj : j = i <;> simp [hj]
  rw [e, e]
  exact (h3.smul_smul_iff _ _).2 (mul_pos (ha 0) (ha 1))

end IsPlanarWindow

/-- The disc in the square outside which both smoothings are the axes. -/
def coreDisc : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 (13 / 20)

lemma coreDisc_subset_modelSquare : coreDisc ⊆ modelSquare := fun z hz i =>
  ((Real.norm_eq_abs (z i)).symm.le.trans ((PiLp.norm_apply_le z i).trans
    (mem_closedBall_zero_iff.1 hz))).trans_lt (by norm_num)

lemma zero_mem_coreDisc : (0 : EuclideanSpace ℝ (Fin 2)) ∈ coreDisc :=
  mem_closedBall_self (by norm_num)

lemma isOpen_modelSquare : IsOpen modelSquare := by
  rw [modelSquare, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

/-- Outside the disc the two smoothings are the axes. -/
lemma mem_smoothingShape_iff {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∉ coreDisc) :
    (z ∈ smoothingShapeA ↔ z ∈ crossingShape) ∧
      (z ∈ smoothingShapeB ↔ z ∈ crossingShape) := by
  have hn : (13 / 20 : ℝ) ^ 2 < z 0 ^ 2 + z 1 ^ 2 := by
    rw [coreDisc, mem_closedBall_zero_iff, not_le] at hz
    have := norm_sq_plane z
    nlinarith [norm_nonneg z]
  have key : ∀ ε : ℝ, ε ^ 2 = 1 →
      (z 0 * z 1 = -ε * Skein.bend ((z 0 + ε * z 1) ^ 2) ↔ z 0 * z 1 = 0) := by
    intro ε hε
    have e : (z 0 + ε * z 1) ^ 2 = z 0 ^ 2 + z 1 ^ 2 + 2 * ε * (z 0 * z 1) := by
      linear_combination z 1 ^ 2 * hε
    constructor <;> intro h
    · rw [h]
      suffices hb : Skein.bend ((z 0 + ε * z 1) ^ 2) = 0 by rw [hb, mul_zero]
      refine Skein.bend_eq_zero ?_
      have := Skein.bend_le ((z 0 + ε * z 1) ^ 2)
      have := Skein.bend_nonneg ((z 0 + ε * z 1) ^ 2)
      rw [h] at e
      nlinarith
    · rw [h, Skein.bend_eq_zero (by rw [e, h]; linarith), mul_zero]
  refine ⟨?_, ?_⟩
  · simpa [smoothingShapeA, crossingShape] using key 1 (one_pow 2)
  · simpa [smoothingShapeB, crossingShape, sub_eq_add_neg] using key (-1) (by norm_num)

namespace CurveDiagram

variable {D DA DB : CurveDiagram S}

lemma IsResolution.isCrossingWindow (h : IsResolution φ D DA DB) : D.IsCrossingWindow φ :=
  ⟨h.1, h.2.1⟩

namespace IsCrossingWindow

variable (h : D.IsCrossingWindow φ)
include h

lemma mem_image_iff {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ modelSquare) :
    φ z ∈ D.image ↔ z ∈ crossingShape := by
  refine ⟨fun hD => ?_, fun hc => (h.2.ge (mem_image_of_mem φ ⟨hc, hz⟩)).1⟩
  obtain ⟨y, hy, e⟩ := h.2.le ⟨hD, mem_image_of_mem φ hz⟩
  exact h.1.2.1 e ▸ hy.1

/-- A crossing window may be shrunk along its axes. -/
lemma comp_stretch {a : Fin 2 → ℝ} (ha : ∀ i, a i ∈ Ioc 0 1) :
    D.IsCrossingWindow (φ ∘ stretch a) := by
  refine ⟨h.1.comp_stretch fun i => (ha i).1, ?_⟩
  have hm : ∀ {z}, z ∈ modelSquare → (φ (stretch a z) ∈ D.image ↔ z ∈ crossingShape) :=
    fun hz => (h.mem_image_iff (stretch_mem_modelSquare ha hz)).trans
      (stretch_mem_crossingShape fun i => (ha i).1.ne')
  ext x
  constructor
  · rintro ⟨hD, z, hz, rfl⟩
    exact ⟨z, ⟨(hm hz).1 hD, hz⟩, rfl⟩
  · rintro ⟨z, ⟨hc, hz⟩, rfl⟩
    exact ⟨(hm hz).2 hc, z, hz, rfl⟩

/-- Points that are the diagram outside the square and a shape inside, which is the axes outside
the disc, are the diagram outside the disc and the shape inside. -/
lemma union_eq {T : Set (EuclideanSpace ℝ (Fin 2))}
    (hT : ∀ z ∉ coreDisc, z ∈ T ↔ z ∈ crossingShape) :
    D.image \ φ '' modelSquare ∪ φ '' (T ∩ modelSquare) =
      D.image \ φ '' coreDisc ∪ φ '' (T ∩ coreDisc) := by
  ext x
  constructor
  · rintro (⟨hD, hx⟩ | ⟨z, ⟨hzT, hz⟩, rfl⟩)
    · exact .inl ⟨hD, fun hc => hx (image_mono coreDisc_subset_modelSquare hc)⟩
    · by_cases hc : z ∈ coreDisc
      · exact .inr ⟨z, ⟨hzT, hc⟩, rfl⟩
      · exact .inl ⟨(h.mem_image_iff hz).2 ((hT z hc).1 hzT),
          fun hm => hc ((h.1.2.1.mem_set_image).1 hm)⟩
  · rintro (⟨hD, hx⟩ | ⟨z, ⟨hzT, hc⟩, rfl⟩)
    · by_cases hs : x ∈ φ '' modelSquare
      · obtain ⟨z, hz, rfl⟩ := hs
        exact .inr ⟨z, ⟨(hT z fun hc => hx (mem_image_of_mem φ hc)).2
          ((h.mem_image_iff hz).1 hD), hz⟩, rfl⟩
      · exact .inl ⟨hD, hs⟩
    · exact .inr ⟨z, ⟨hzT, coreDisc_subset_modelSquare hc⟩, rfl⟩

/-- A resolution is determined by the disc. -/
lemma isResolution_iff : IsResolution φ D DA DB ↔
    DA.image = D.image \ φ '' coreDisc ∪ φ '' (smoothingShapeA ∩ coreDisc) ∧
      DB.image = D.image \ φ '' coreDisc ∪ φ '' (smoothingShapeB ∩ coreDisc) := by
  rw [← h.union_eq fun z hz => (mem_smoothingShape_iff hz).1,
    ← h.union_eq fun z hz => (mem_smoothingShape_iff hz).2]
  constructor
  · rintro ⟨-, -, hA, hB, hA', hB'⟩
    exact ⟨by rw [← hA', ← hA, sdiff_union_inter], by rw [← hB', ← hB, sdiff_union_inter]⟩
  · rintro ⟨hA, hB⟩
    have key : ∀ {X : Set S.carrier} {T : Set (EuclideanSpace ℝ (Fin 2))},
        X = D.image \ φ '' modelSquare ∪ φ '' (T ∩ modelSquare) →
        X ∩ φ '' modelSquare = φ '' (T ∩ modelSquare) ∧
          X \ φ '' modelSquare = D.image \ φ '' modelSquare := by
      rintro X T rfl
      have hsub : φ '' (T ∩ modelSquare) ⊆ φ '' modelSquare := image_mono inter_subset_right
      constructor
      · ext x
        exact ⟨fun ⟨hx, hs⟩ => hx.resolve_left fun h => h.2 hs, fun hx => ⟨.inr hx, hsub hx⟩⟩
      · ext x
        exact ⟨fun ⟨hx, hs⟩ => hx.resolve_right fun h => hs (hsub h),
          fun hx => ⟨.inl hx, hx.2⟩⟩
    exact ⟨h.1, h.2, (key hA).1, (key hB).1, (key hA).2, (key hB).2⟩

end IsCrossingWindow

/-- Near a regular level of a function in coordinates a diagram inside the level has no crossing. -/
lemma notMem_crossingPoints_of_level (hφ : IsPlanarWindow S φ) {z : EuclideanSpace ℝ (Fin 2)}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : DifferentiableAt ℝ g z) (hne : fderiv ℝ g z ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hz : z ∈ U)
    (h : ∀ y ∈ U, φ y ∈ D.image → g y = g z) : φ z ∉ D.crossingPoints := by
  set κ := hφ.coords
  have hsrc : φ z ∈ κ.source := mem_range_self z
  have key : ∀ i, ∀ s ∈ innerDomain (D.isArc i), D.curve i s = φ z →
      fderiv ℝ g z (κ.differential (φ z) (curveVelocityWithin S (D.isArc i) (D.curve i) s)) = 0 :=
          by
    intro i s hs hsx
    have hs' := innerDomain_subset _ hs
    have hd := κ.hasDerivWithinAt_comp (D.isTransverse.contMDiffOn i) hs' (hsx ▸ hsrc)
    rw [hsx] at hd
    have h1 : HasDerivWithinAt (g ∘ (κ ∘ D.curve i)) _ (paramDomain (D.isArc i)) s :=
      hg.hasFDerivAt.comp_hasDerivWithinAt_of_eq s hd
        (by rw [Function.comp_apply, hsx, hφ.coords_apply])
    refine (uniqueDiffOn_paramDomain _ s hs').eq_deriv _ h1
      ((hasDerivWithinAt_const s _ (g z)).congr_of_eventuallyEq ?_
        (by rw [Function.comp_apply, Function.comp_apply, hsx, hφ.coords_apply]))
    filter_upwards [((D.isTransverse.continuousOn i) s hs').tendsto.eventually_mem
      ((hφ.isOpenMap U hU).mem_nhds (hsx.symm ▸ mem_image_of_mem φ hz)),
      self_mem_nhdsWithin] with u hu hu'
    obtain ⟨y, hy, e⟩ := hu
    rw [Function.comp_apply, Function.comp_apply, ← e, hφ.coords_apply]
    exact h y hy (e ▸ apply_mem_image i hu')
  rintro ⟨i, j, s, hs, t, ht, hsx, htx, hpl⟩
  have hli := (κ.linearIndependent_iff hsrc _ _).1
    (D.isTransverse.2.2.2.2.2.1 i j s hs t ht (hsx.trans htx.symm) hpl)
  refine hne (ContinuousLinearMap.coe_injective (LinearMap.ext_on
    (hli.span_eq_top_of_card_eq_finrank' (by simp)) ?_))
  rintro _ ⟨m, rfl⟩
  fin_cases m
  · simpa using key i s hs hsx
  · simpa using key j t ht htx

/-- A path in a diagram has at an interior point the direction of a strand. -/
lemma exists_strand_of_path {γ : ℝ → S.carrier} (hγ : IsRegularPath S γ)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D.image) (hm : γ (1 / 2) ∉ S.marked) :
    ∃ k, ∃ u ∈ innerDomain (D.isArc k), D.curve k u = γ (1 / 2) ∧ ∃ ρ : ℝ,
      curveVelocityWithin S true γ (1 / 2) =
        ρ • curveVelocityWithin S (D.isArc k) (D.curve k) u := by
  let σ : ℕ → ℝ := fun n => 1 / 2 + 1 / (n + 3)
  have hσI : ∀ n, σ n ∈ Icc (0 : ℝ) 1 := fun n => by
    have h1 : (1 : ℝ) / (n + 3) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])
    have h2 : (0 : ℝ) < 1 / (n + 3) := by positivity
    constructor <;> simp only [σ] <;> linarith
  have hσ : Tendsto σ atTop (𝓝 (1 / 2)) := by
    have := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 3)).const_add (1 / 2 : ℝ)
    simpa [σ, Function.comp_def] using this
  obtain ⟨k, u, hu, ψ, hψ, τ, hτ, hτu, he⟩ := exists_subseq_witness
    (P := fun n k u => D.curve k u = γ (σ n)) fun n => by
      have hx := hmem _ (hσI n)
      rw [← D.image_toStrands] at hx
      obtain ⟨k, u, hu, e⟩ := mem_iUnion.1 hx
      exact ⟨k, u, hu, e⟩
  obtain ⟨hx, ρ, -, hv, -, -⟩ := hγ.exists_smul_velocity (D.isRegularPath k)
    (fun n => hσI (ψ n)) hτ (fun n => by
      have : (0 : ℝ) < 1 / ((ψ n : ℝ) + 3) := by positivity
      simp only [σ]; linarith)
    (hσ.comp hψ.tendsto_atTop) hτu fun n => (he n).symm
  have hu' := D.Icc_subset_paramDomain k hu
  exact ⟨k, u, (mem_innerDomain_or_eq_endParam hu').resolve_right fun hh =>
    hm (hx ▸ (D.isTransverse.mem_marked_iff hu').2 hh), hx.symm, ρ,
    by rw [hv, D.curveVelocityWithin_true k hu]⟩

/-- The centre of a crossing window is a crossing. -/
theorem IsCrossingWindow.mem_crossingPoints (h : D.IsCrossingWindow φ) :
    φ 0 ∈ D.crossingPoints := by
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => EuclideanSpace.single i 1
  let γ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) := fun i t => (t - 1 / 2) • e i
  have hd : ∀ i t, deriv (γ i) t = e i := fun i t =>
    (((hasDerivAt_id t).sub_const (1 / 2)).smul_const (e i)).deriv.trans (one_smul _ _)
  have hreg : ∀ i, IsRegularPath S (φ ∘ γ i) := fun i =>
    h.1.isRegularPath_comp (by simp only [γ]; fun_prop) fun t _ => by
      rw [hd]; simp [e]
  have hmem : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (φ ∘ γ i) t ∈ D.image := fun i t ht => by
    refine (h.mem_image_iff fun m => ?_).2 ?_
    · by_cases hm : m = i
      · simp [γ, e, hm, abs_lt]; constructor <;> linarith [ht.1, ht.2]
      · simp [γ, e, hm]
    · fin_cases i <;> simp [γ, e, crossingShape]
  have h0 : ∀ i, (φ ∘ γ i) (1 / 2) = φ 0 := fun i => by simp [γ]
  have hvel : ∀ i, curveVelocityWithin S true (φ ∘ γ i) (1 / 2) =
      mfderiv (𝓡 2) (𝓡∂ 2) φ 0 (e i) := fun i => by
    have e0 : γ i (1 / 2) = 0 := by simp [γ]
    refine (h.1.velocity_comp (by simp only [γ]; fun_prop) (by norm_num)).trans ?_
    exact (congrArg (mfderiv (𝓡 2) (𝓡∂ 2) φ (γ i (1 / 2))) (hd i _)).trans (by rw [e0])
  choose k u hu hux ρ hρ using fun i => exists_strand_of_path (hreg i) (hmem i)
    (by rw [h0]; exact (h.1.2.2 0).2.1)
  refine ⟨k 0, k 1, u 0, hu 0, u 1, hu 1, (hux 0).trans (h0 0), (hux 1).trans (h0 1),
    not_samePlace_of_linearIndependent ?_ (hu 0) (hu 1) ⟨_, hρ 0⟩ ⟨_, hρ 1⟩⟩
  rw [hvel, hvel]
  let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (mfderiv (𝓡 2) (𝓡∂ 2) φ 0).toLinearMap
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h' : a • e 0 + b • e 1 = 0 := (injective_iff_map_eq_zero A).1 (h.1.injective_mfderiv 0) _ (by
    rw [map_add, map_smul, map_smul]; exact hab)
  exact ⟨by simpa [e] using congrArg (fun w => w 0) h',
    by simpa [e] using congrArg (fun w => w 1) h'⟩

lemma contDiff_bend_comp {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun y => Skein.bend (f y) := by
  simp only [Skein.bend]
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul hf))).div_const
      _

/-- A diagram that follows a smoothing in the square has no crossing there. -/
lemma notMem_crossingPoints_of_smoothing (hφ : IsPlanarWindow S φ) {ε : ℝ} (hε : ε ^ 2 = 1)
    (h : D.image ∩ φ '' modelSquare ⊆
      φ '' {p | p 0 * p 1 = -ε * Skein.bend ((p 0 + ε * p 1) ^ 2)})
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ modelSquare) : φ z ∉ D.crossingPoints := by
  intro hmem
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun p =>
    p 0 * p 1 + ε * Skein.bend ((p 0 + ε * p 1) ^ 2)
  have hlevel : ∀ y ∈ modelSquare, φ y ∈ D.image → g y = 0 := fun y hy hD => by
    obtain ⟨y', hy', e⟩ := h ⟨hD, mem_image_of_mem φ hy⟩
    rw [← hφ.2.1 e]
    simp only [g]
    rw [show y' 0 * y' 1 = _ from hy']
    ring
  have hgz : g z = 0 := hlevel z hz (by
    obtain ⟨i, -, s, hs, -, -, hsx, -, -⟩ := hmem
    exact hsx ▸ apply_mem_image i (innerDomain_subset _ hs))
  have hg : ContDiff ℝ ∞ g :=
    ((contDiff_euclidean.1 contDiff_id 0).mul (contDiff_euclidean.1 contDiff_id 1)).add
      (contDiff_const.mul (contDiff_bend_comp (((contDiff_euclidean.1 contDiff_id 0).add
        (contDiff_const.mul (contDiff_euclidean.1 contDiff_id 1))).pow 2)))
  have hgd := hg.differentiable (by simp) z
  refine notMem_crossingPoints_of_level hφ hgd (fun h0 => ?_) isOpen_modelSquare hz
    (fun y hy hD => (hlevel y hy hD).trans hgz.symm) hmem
  let v : EuclideanSpace ℝ (Fin 2) := planePoint (-ε) 1
  have hl : HasDerivAt (fun t : ℝ => g (z + t • v)) (fderiv ℝ g z v) 0 :=
    hgd.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z) (by simp)
  have he : (fun t : ℝ => g (z + t • v)) =
      fun t => (z 0 + t * -ε) * (z 1 + t) + ε * Skein.bend ((z 0 + ε * z 1) ^ 2) := by
    funext t
    simp only [g, v, PiLp.add_apply, PiLp.smul_apply, planePoint_zero, planePoint_one, smul_eq_mul,
      mul_one]
    ring_nf
  have hl' : HasDerivAt (fun t : ℝ => g (z + t • v)) (-ε * z 1 + z 0) 0 := by
    rw [he]
    simpa using (((((hasDerivAt_id (0 : ℝ)).mul_const (-ε)).const_add (z 0)).fun_mul
      ((hasDerivAt_id (0 : ℝ)).const_add (z 1))).add_const
        (ε * Skein.bend ((z 0 + ε * z 1) ^ 2)))
  have hd := hl.unique hl'
  rw [h0, zero_apply] at hd
  have hz0 : z 0 = ε * z 1 := by linarith
  simp only [g, hz0] at hgz
  have hb := Skein.bend_nonneg ((ε * z 1 + ε * z 1) ^ 2)
  have h2 : z 1 ^ 2 + Skein.bend ((ε * z 1 + ε * z 1) ^ 2) = 0 := by
    have hε0 : ε ≠ 0 := fun e => by rw [e] at hε; norm_num at hε
    refine mul_left_cancel₀ hε0 ?_
    linear_combination hgz
  have h1 : z 1 = 0 := by nlinarith [sq_nonneg (z 1)]
  rw [h1] at h2
  norm_num at h2
  linarith [Skein.bend_pos (show (0 : ℝ) < 1 / 4 by norm_num)]

/-- **A resolution removes its crossing and nothing else.** -/
theorem IsResolution.crossingPoints_eq (h : IsResolution φ D DA DB) :
    DA.crossingPoints = D.crossingPoints \ {φ 0} ∧ DB.crossingPoints = D.crossingPoints \ {φ 0} :=
        by
  have hW := h.isCrossingWindow
  obtain ⟨hA, hB⟩ := hW.isResolution_iff.1 h
  have hC : IsOpen (φ '' coreDisc)ᶜ :=
    ((isCompact_closedBall 0 _).image hW.1.1.continuous).isClosed.isOpen_compl
  have key : ∀ {X : CurveDiagram S} {T : Set (EuclideanSpace ℝ (Fin 2))},
      X.image = D.image \ φ '' coreDisc ∪ φ '' (T ∩ coreDisc) →
      (∀ z ∈ coreDisc, φ z ∉ X.crossingPoints) →
      X.crossingPoints = D.crossingPoints \ {φ 0} := by
    intro X T hX hno
    have hout : ∀ x, x ∉ φ '' coreDisc → (x ∈ X.crossingPoints ↔ x ∈ D.crossingPoints) := by
      intro x hx
      have h1 : X.image ∩ (φ '' coreDisc)ᶜ ⊆ D.image := fun y hy => by
        rcases hX.le hy.1 with h | h
        · exact h.1
        · exact absurd (image_mono inter_subset_right h) hy.2
      have h2 : D.image ∩ (φ '' coreDisc)ᶜ ⊆ X.image := fun y hy => hX.ge (.inl ⟨hy.1, hy.2⟩)
      exact ⟨mem_crossingPoints_of_inter_subset hC hx h1,
        mem_crossingPoints_of_inter_subset hC hx h2⟩
    ext x
    constructor
    · intro hx
      have hx' : x ∉ φ '' coreDisc := fun ⟨z, hz, e⟩ => hno z hz (e ▸ hx)
      exact ⟨(hout x hx').1 hx, fun e => hx' (e ▸ mem_image_of_mem φ zero_mem_coreDisc)⟩
    · rintro ⟨hx, hne⟩
      refine (hout x ?_).2 hx
      rintro ⟨z, hz, rfl⟩
      have hzD : φ z ∈ D.image := by
        obtain ⟨i, -, s, hs, -, -, hsx, -, -⟩ := hx
        exact hsx ▸ apply_mem_image i (innerDomain_subset _ hs)
      have hzc := (hW.mem_image_iff (coreDisc_subset_modelSquare hz)).1 hzD
      have hz0 : z ≠ 0 := fun e => hne (by rw [e]; rfl)
      have hax : ∀ i : Fin 2, z i = 0 → z (1 - i) ≠ 0 := fun i hi hj => hz0 (by
        fin_cases i <;> ext m <;> fin_cases m <;> simp_all)
      obtain ⟨i, hi⟩ : ∃ i : Fin 2, z i = 0 := by
        rcases mul_eq_zero.1 hzc with e | e
        exacts [⟨0, e⟩, ⟨1, e⟩]
      refine notMem_crossingPoints_of_level hW.1 (g := fun y => y i)
        (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt (fun h0 => ?_)
        (U := modelSquare ∩ {y | y (1 - i) ≠ 0})
        (isOpen_modelSquare.inter (isOpen_ne_fun (by fun_prop) continuous_const))
        ⟨coreDisc_subset_modelSquare hz, hax i hi⟩ (fun y hy hD => ?_) hx
      · have : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) => y i) z = EuclideanSpace.proj i :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).fderiv
        have := DFunLike.congr_fun (this.symm.trans h0) (EuclideanSpace.single i (1 : ℝ))
        simp at this
      · have hc : y 0 * y 1 = 0 := (hW.mem_image_iff hy.1).1 hD
        have h2 : y (1 - i) ≠ 0 := hy.2
        show y i = z i
        rw [hi]
        fin_cases i <;> simp_all
  refine ⟨key hA fun z hz => notMem_crossingPoints_of_smoothing hW.1 (one_pow 2) ?_
      (coreDisc_subset_modelSquare hz),
    key hB fun z hz => notMem_crossingPoints_of_smoothing hW.1 (ε := -1) (by norm_num) ?_
      (coreDisc_subset_modelSquare hz)⟩
  · rw [h.2.2.1]
    exact image_mono fun p hp => by simpa [smoothingShapeA] using hp.1
  · rw [h.2.2.2.1]
    exact image_mono fun p hp => by simpa [smoothingShapeB, sub_eq_add_neg] using hp.1

end CurveDiagram

end Canon.MarkedSurface

end
