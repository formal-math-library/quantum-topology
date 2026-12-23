import Canon.TangleGeneral.Higher.Proofs.Meets.Squeeze

/-!
# The slopes of squeezed meets in the coordinates of the flat births

The squeezed map of a meet first shears along the axis, so its covectors read the sheared
coordinates, and their slopes are those of the matrices conjugated by the shear.  The shear does
not see the factor of the coordinates off the rows, so again small factors make all these slopes
positive near the axes of the rows, and they are chosen smoothly in the frame.

## Main definitions

* `TangleGeneral.Higher.shiftedSlope g A`: the slope of a matrix after the map and its shear.

## Main results

* `TangleGeneral.Higher.slopeCoords_shiftedSlope`: its pairing with the rows.
* `TangleGeneral.Higher.exists_contDiffOn_shiftedSlope`: **a smooth choice of the map.**
-/

open Set Filter Matrix
open scoped Topology ContDiff Manifold

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {ι : Type*} {p : Fin (n + 2)}

/-- **The slope of a matrix after a map and its shear along the axis**, read in the sheared
coordinates. -/
def shiftedSlope (g : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)
    (A : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ :=
  (LinearMap.toMatrix' (axisShift A).toLinearMap)ᵀ *
    (g * LinearMap.toMatrix' (A.comp (axisShift A)).toLinearMap)

/-- Products of the rows are products with the coordinates of the rows. -/
theorem slopeCoords_dotProduct (x y : Fin (k + (n + 1)) → ℝ) :
    slopeCoords p x ⬝ᵥ slopeCoords p y = x ⬝ᵥ rowPart p y := by
  simp only [dotProduct, rowPart_apply, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun a _ ↦ slopeRow p a)
    (fun r _ ↦ ⟨(r : ℕ) + rowCount p - (k + (n + 1)),
      by have := rowCount_eq p; have := r.isLt; omega⟩)
    (fun a _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, isRow_slopeRow a⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun a _ ↦ Fin.ext ?_) (fun r hr ↦ Fin.ext ?_) fun a _ ↦ rfl
  · show k + (n + 1 + (a : ℕ) - rowCount p) + rowCount p - (k + (n + 1)) = a
    have := rowCount_eq p; have := a.isLt; omega
  · have h₁ := (Finset.mem_filter.1 hr).2.1; have h₂ := (Finset.mem_filter.1 hr).2.2
    show k + (n + 1 + ((r : ℕ) + rowCount p - (k + (n + 1))) - rowCount p) = r
    have := rowCount_eq p; have := r.isLt; omega

variable {A : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
  (hA : ∀ y, (∀ r, IsRow p r → y r = 0) → A y (Fin.last (k + n)) = 0)
include hA

/-- The shear keeps the coordinates of the rows apart. -/
theorem axisShift_rowPart (y : Fin (k + (n + 1)) → ℝ) :
    axisShift A (rowPart p y) = rowPart p (axisShift A y) := by
  have hoff : ∀ r, IsRow p r → offRowPart p y r = 0 := fun r hr ↦ by simp [offRowPart_apply, hr]
  have hU : axisShift A (offRowPart p y) = offRowPart p y := funext fun r ↦ by
    rcases eq_or_ne r (Fin.last (k + n)) with rfl | hr
    · simp [axisShift, hA _ hoff, hoff _ (isRow_last p)]
    · exact axisShift_apply_of_ne _ hr
  have e : offRowPart p (axisShift A y) = offRowPart p y := funext fun r ↦ by
    by_cases hr : IsRow p r
    · rw [offRowPart_apply, offRowPart_apply, if_pos hr, if_pos hr]
    · have hne : r ≠ Fin.last (k + n) := fun e ↦ hr (by rw [e]; exact isRow_last p)
      rw [offRowPart_apply, offRowPart_apply, if_neg hr, if_neg hr, axisShift_apply_of_ne y hne]
  calc axisShift A (rowPart p y) = axisShift A y - axisShift A (offRowPart p y) := by
        simp [rowPart, map_sub]
    _ = rowPart p (axisShift A y) := by simp [rowPart, hU, e]

/-- **The pairing of a shifted slope with the rows** is that of the matrix with the sheared
rows. -/
theorem slopeCoords_shiftedSlope
    (g : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)
    (y : Fin (k + (n + 1)) → ℝ) :
    slopeCoords p (shiftedSlope g A *ᵥ y) ⬝ᵥ slopeCoords p y =
      slopeCoords p (g *ᵥ A (axisShift A y)) ⬝ᵥ slopeCoords p (axisShift A y) := by
  rw [slopeCoords_dotProduct, slopeCoords_dotProduct, shiftedSlope, ← mulVec_mulVec,
    mulVec_transpose, ← dotProduct_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec,
    LinearMap.toMatrix'_mulVec]
  exact congrArg _ (axisShift_rowPart hA y)

omit hA

variable {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
  {L : (Fin (rowCount p) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)} {C : ℝ}

/-- The axis is read by the framing alone. -/
theorem meetLinear_last (δ : ℝ) (y : Fin (k + (n + 1)) → ℝ) :
    meetLinear p D L δ y (Fin.last (k + n)) = D (L (slopeCoords p y)) (Fin.last (k + n)) := by
  have h := congrArg (fun v ↦ δ * v) (offRowPart_apply (p := p) y (Fin.last (k + n)))
  simp only [if_pos (isRow_last p), mul_zero] at h
  simpa [meetLinear] using h

/-- So the shear does not see the factor. -/
theorem axisShift_meetLinear (δ δ' : ℝ) :
    axisShift (meetLinear (k := k) p D L δ) = axisShift (meetLinear p D L δ') := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  simp [axisShift, axisEntry, meetLinear_last]

/-- The map of a framing reads no axis where the rows vanish. -/
theorem meetLinear_last_eq_zero {y : Fin (k + (n + 1)) → ℝ} (hy : ∀ r, IsRow p r → y r = 0)
    (δ : ℝ) : meetLinear p D L δ y (Fin.last (k + n)) = 0 := by
  have hs : slopeCoords p y = 0 := funext fun a ↦ hy _ (isRow_slopeRow a)
  simp [meetLinear_last, hs]

/-- The pairing after the map and the shear: that of the dual framing, and the factor times that
of the other coordinates. -/
theorem slopeCoords_shiftedSlope_meetLinear
    (g : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ) (δ : ℝ)
    (y : Fin (k + (n + 1)) → ℝ) :
    slopeCoords p (shiftedSlope g (meetLinear p D L δ) *ᵥ y) ⬝ᵥ slopeCoords p y =
      meetPairing p g D L (slopeCoords p (axisShift (meetLinear p D L 1) y)) +
        δ * (slopeCoords p (g *ᵥ offRowPart p (axisShift (meetLinear p D L 1) y)) ⬝ᵥ
          slopeCoords p (axisShift (meetLinear p D L 1) y)) := by
  rw [slopeCoords_shiftedSlope (fun z hz ↦ meetLinear_last_eq_zero hz δ),
    axisShift_meetLinear δ 1,
    slopeCoords_mulVec_meetLinear]

variable (h1 : ∀ z, z ≠ 0 → 0 < meetPairing (k := k) p 1 D L z)
include h1

/-- In the cones the sheared rows do not vanish. -/
theorem slopeCoords_axisShift_ne_zero {y : Fin (k + (n + 1)) → ℝ} (hy : y ≠ 0)
    (hcone : offRowPart p y ⬝ᵥ offRowPart p y ≤ C * (slopeCoords p y ⬝ᵥ slopeCoords p y)) :
    slopeCoords p (axisShift (meetLinear p D L 1) y) ≠ 0 := by
  intro h
  have hc := (isRowPositive_meetLinear h1 one_pos).axisEntry_pos.ne'
  have hlast : meetLinear p D L 1 (axisShift (meetLinear p D L 1) y) (Fin.last (k + n)) = 0 := by
    rw [meetLinear_last, h, map_zero, map_zero, Pi.zero_apply]
  rw [apply_axisShift_last hc] at hlast
  have haxis := (mul_eq_zero.1 hlast).resolve_left hc
  have hz : slopeCoords p y = 0 := funext fun a ↦ by
    by_cases ha : (slopeRow p a : Fin (k + (n + 1))) = Fin.last (k + n)
    · simp [slopeCoords, ha, haxis]
    · have e := congrFun h a
      simp only [slopeCoords, ContinuousLinearMap.coe_pi', ContinuousLinearMap.proj_apply,
        axisShift_apply_of_ne y ha] at e
      exact e
  rw [hz, dotProduct_zero, mul_zero] at hcone
  exact hy (eq_zero_of_slopeCoords_of_offRowPart hz
    (dotProduct_self_eq_zero.1 (le_antisymm hcone (dotProduct_self_star_nonneg _))))

/-- Smaller factors keep the shifted slopes of a dual framing positive near the rows. -/
theorem isPositiveNearRows_shiftedSlope_of_le
    {g : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
    (hL : ∀ z, z ≠ 0 → 0 < meetPairing p g D L z) {δ δ' : ℝ} (hδ' : 0 ≤ δ') (hle : δ' ≤ δ)
    (h : IsPositiveNearRows p (shiftedSlope g (meetLinear p D L δ)) C) :
    IsPositiveNearRows p (shiftedSlope g (meetLinear p D L δ')) C := by
  intro y hy hcone
  have h' := h y hy hcone
  rw [slopeCoords_shiftedSlope_meetLinear] at h' ⊢
  have h₀ := hL _ (slopeCoords_axisShift_ne_zero h1 hy hcone)
  rcases le_or_gt 0 (slopeCoords p (g *ᵥ offRowPart p (axisShift (meetLinear p D L 1) y)) ⬝ᵥ
      slopeCoords p (axisShift (meetLinear p D L 1) y)) with hb | hb
  · nlinarith [mul_nonneg hδ' hb]
  · nlinarith [mul_le_mul_of_nonpos_right hle hb.le]

omit h1

/-- The shifted slopes depend continuously on frame, framing and factor where unchanged
coordinates pair positively with the framing. -/
theorem continuous_shiftedSlope_meetLinear (g : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)
    {X : Type*} [TopologicalSpace X]
    {D : X → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    {L : X → (Fin (rowCount p) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)} {δ : X → ℝ} (hD : Continuous D)
    (hL : Continuous L) (hδ : Continuous δ)
    (h1 : ∀ x z, z ≠ 0 → 0 < meetPairing (k := k) p 1 (D x) (L x) z) :
    Continuous fun x ↦ shiftedSlope g (meetLinear p (D x) (L x) (δ x)) := by
  have hA : Continuous fun x ↦ meetLinear p (D x) (L x) (δ x) :=
    ((hD.clm_comp hL).clm_comp continuous_const).add (hδ.smul continuous_const)
  have hc : Continuous fun x ↦ axisEntry (meetLinear p (D x) (L x) (δ x)) :=
    (continuous_apply _).comp (hA.clm_apply continuous_const)
  have hne : ∀ x, axisEntry (meetLinear p (D x) (L x) (δ x)) ≠ 0 := fun x ↦ by
    have := (isRowPositive_meetLinear (h1 x) one_pos).axisEntry_pos.ne'
    simpa [axisEntry, meetLinear_last] using this
  have hU : Continuous fun x ↦ axisShift (meetLinear p (D x) (L x) (δ x)) :=
    continuous_const.add (((ContinuousLinearMap.smulRightL ℝ (Fin (k + (n + 1)) → ℝ)
      (Fin (k + (n + 1)) → ℝ)).flip (Pi.single (Fin.last (k + n)) 1)).continuous.comp
        (continuous_const.sub ((hc.inv₀ hne).smul (continuous_const.clm_comp hA))))
  have hM : ∀ {F : X → (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}, Continuous F →
      Continuous fun x ↦ LinearMap.toMatrix' (F x).toLinearMap := fun hF ↦
    continuous_matrix fun a b ↦ by
      simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
      exact (continuous_apply a).comp (hF.clm_apply continuous_const)
  exact (hM hU).matrix_transpose.matrix_mul (continuous_const.matrix_mul (hM (hA.clm_comp hU)))

/-- Small factors make every shifted slope of the meet positive near the rows. -/
theorem exists_pos_shiftedSlope [Finite ι]
    {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} (hone : ∃ a, g a = 1)
    (hL : IsMeetDual p g D L) (C : ℝ) :
    ∃ δ > 0, ∀ i, IsPositiveNearRows p (shiftedSlope (g i) (meetLinear p D L δ)) C := by
  obtain ⟨a, ha⟩ := hone
  have h1 : ∀ z, z ≠ 0 → 0 < meetPairing (k := k) p 1 D L z := ha ▸ hL a
  have hc : ∀ i, Continuous fun δ : ℝ ↦ shiftedSlope (g i) (meetLinear p D L δ) := fun i ↦
    continuous_shiftedSlope_meetLinear (g i) continuous_const continuous_const continuous_id
      fun _ ↦ h1
  have h₀ : ∀ i, IsPositiveNearRows p (shiftedSlope (g i) (meetLinear p D L 0)) C :=
    fun i y hy hcone ↦ by
      rw [slopeCoords_shiftedSlope_meetLinear, zero_mul, add_zero]
      exact hL i _ (slopeCoords_axisShift_ne_zero h1 hy hcone)
  obtain ⟨δ, hδ, hpos⟩ := (((eventually_all.2 fun i ↦
    eventually_isPositiveNearRows C (hc i) (h₀ i)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨δ, hpos, hδ⟩

/-- **The meet has a map which is smooth in the frame**: a dual framing and a factor after which,
read in the sheared coordinates, every slope pairs positively near the rows. -/
theorem exists_contDiffOn_shiftedSlope [Finite ι]
    {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} (hone : ∃ a, g a = 1) (C : ℝ) :
    ∃ (L : ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) →
        (Fin (rowCount p) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ))
      (δ : ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) → ℝ),
      ContDiffOn ℝ ∞ L (meetFrames p g) ∧ ContDiffOn ℝ ∞ δ (meetFrames p g) ∧
        ∀ D ∈ meetFrames p g, IsMeetDual p g D (L D) ∧ 0 < δ D ∧ ∀ i, IsPositiveNearRows p
          (shiftedSlope (g i) (meetLinear p D (L D) (δ D))) C := by
  classical
  obtain ⟨L, hLs, hL⟩ := exists_contDiffOn_isMeetDual p g
  obtain ⟨a, ha⟩ := hone
  let U : TopologicalSpace.Opens ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :=
    ⟨meetFrames p g, isOpen_meetFrames p g⟩
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  have h1 : ∀ x : U, ∀ z, z ≠ 0 → 0 < meetPairing (k := k) p 1 x.1 (L x.1) z := fun x ↦
    ha ▸ hL _ x.2 a
  let T : U → Set ℝ := fun x ↦ {δ | 0 < δ ∧ ∀ i, IsPositiveNearRows p
    (shiftedSlope (g i) (meetLinear p x.1 (L x.1) δ)) C}
  have hT : ∀ x, Convex ℝ (T x) := fun x ↦ convex_iff_ordConnected.2
    ⟨fun a' ha' b hb c hc ↦ ⟨ha'.1.trans_le hc.1, fun i ↦
      isPositiveNearRows_shiftedSlope_of_le (h1 x) (fun z hz ↦ hL _ x.2 i z hz)
        (ha'.1.le.trans hc.1) hc.2 (hb.2 i)⟩⟩
  have hLc : Continuous fun x : U ↦ L x.1 :=
    hLs.continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2
  have hloc : ∀ x : U, ∃ c, ∀ᶠ y in 𝓝 x, c ∈ T y := fun x ↦ by
    obtain ⟨δ, hδ, hpos⟩ := exists_pos_shiftedSlope ⟨a, ha⟩ (hL _ x.2) C
    refine ⟨δ, (eventually_all.2 fun i ↦ eventually_isPositiveNearRows (X := U) C
      (continuous_shiftedSlope_meetLinear (g i) continuous_subtype_val hLc continuous_const h1)
      (hpos i)).mono fun y hy ↦ ⟨hδ, hy⟩⟩
  obtain ⟨s, hs⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    𝓘(ℝ, (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) (n := (⊤ : ℕ∞)) hT hloc
  refine ⟨L, fun D ↦ if h : D ∈ meetFrames p g then s ⟨D, h⟩ else 0, hLs, fun D hD ↦ ?_,
    fun D hD ↦ ⟨hL D hD, by simp only [dif_pos hD]; exact hs ⟨D, hD⟩⟩⟩
  refine ContDiffAt.contDiffWithinAt (contMDiffAt_iff_contDiffAt.1 ?_)
  refine (contMDiffAt_subtype_iff (U := U) (x := ⟨D, hD⟩)).1 ?_
  exact s.contMDiff.contMDiffAt.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ dif_pos x.2)

end TangleGeneral.Higher
