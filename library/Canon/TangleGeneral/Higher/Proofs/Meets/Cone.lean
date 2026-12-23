import Canon.TangleGeneral.Higher.Proofs.Meets.Param
import Canon.TangleGeneral.Higher.Proofs.Pairs.Shear

/-!
# Carrying the axes of the rows to a dual framing

The flat models pair the rows with themselves near the axes of the rows, in a cone given by a
bound.  A dual framing of a meet and a factor give a linear map of the horizontal coordinates: the
axes of the rows go to the dual framing and the other coordinates are multiplied by the factor.
After this map, with a small factor, the slope of every matrix pairs positively in the cone; the
small factors form intervals, so they are chosen smoothly in the frame.

## Main definitions

* `TangleGeneral.Higher.IsPositiveNearRows p g C`: matrices pairing positively near the rows.
* `TangleGeneral.Higher.meetLinear p D L δ`: the map of a dual framing and a factor.

## Main results

* `TangleGeneral.Higher.injective_segment_meetLinear`: its straight path from the identity.
* `TangleGeneral.Higher.slopeCoords_mulVec_meetLinear`: the pairing after it.
* `TangleGeneral.Higher.eventually_isPositiveNearRows`: positive matrices are open.
-/

open Set Filter Matrix
open scoped Topology ContDiff Manifold

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {ι : Type*}

/-- The coordinates of the rows up to the axis. -/
def slopeCoords (p : Fin (n + 2)) :
    (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (rowCount p) → ℝ) :=
  ContinuousLinearMap.pi fun a ↦ ContinuousLinearMap.proj (slopeRow p a)

/-- **The rows of a matrix pair positively near the axes of the rows**: where the squares of the
other coordinates are at most `C` times those of the rows. -/
def IsPositiveNearRows (p : Fin (n + 2)) (g : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)
    (C : ℝ) : Prop :=
  ∀ y, y ≠ 0 → offRowPart p y ⬝ᵥ offRowPart p y ≤ C * (slopeCoords p y ⬝ᵥ slopeCoords p y) →
    0 < slopeCoords p (g *ᵥ y) ⬝ᵥ slopeCoords p y

/-- **The map of a dual framing and a factor**: the axes of the rows go to the framing, the other
coordinates are multiplied. -/
def meetLinear (p : Fin (n + 2)) (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (L : (Fin (rowCount p) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)) (δ : ℝ) :
    (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  (D.comp L).comp (slopeCoords p) + δ • offRowPart p

variable {p : Fin (n + 2)} {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
  {L : (Fin (rowCount p) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)} {C : ℝ}

/-- The directions of the rows up to the axis are rows. -/
theorem isRow_slopeRow (a : Fin (rowCount p)) :
    IsRow p (slopeRow p a : Fin (k + (n + 1))) := by
  have := rowCount_eq p
  exact ⟨by simp [slopeRow], by simp [slopeRow]; omega⟩

/-- Every row is that of a slope. -/
theorem exists_slopeRow_eq {r : Fin (k + (n + 1))} (hr : IsRow p r) :
    ∃ a, (slopeRow p a : Fin (k + (n + 1))) = r := by
  have := rowCount_eq p
  refine ⟨⟨r + rowCount p - (k + (n + 1)), by have := hr.1; have := hr.2; omega⟩,
    Fin.ext ?_⟩
  show k + (n + 1 + ((r : ℕ) + rowCount p - (k + (n + 1))) - rowCount p) = r
  have := hr.1
  have := hr.2
  omega

/-- A vector without rows and other coordinates is zero. -/
theorem eq_zero_of_slopeCoords_of_offRowPart {y : Fin (k + (n + 1)) → ℝ}
    (h₁ : slopeCoords p y = 0) (h₂ : offRowPart p y = 0) : y = 0 := by
  funext r
  by_cases hr : IsRow p r
  · obtain ⟨a, e⟩ := exists_slopeRow_eq hr
    rw [← e]
    exact congrFun h₁ _
  · simpa [offRowPart_apply, hr] using congrFun h₂ r

/-- The pairing after the map: that of the dual framing, and the factor times that of the other
coordinates. -/
theorem slopeCoords_mulVec_meetLinear (g : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)
    (δ : ℝ) (y : Fin (k + (n + 1)) → ℝ) :
    slopeCoords p (g *ᵥ meetLinear p D L δ y) ⬝ᵥ slopeCoords p y =
      meetPairing p g D L (slopeCoords p y) +
        δ * (slopeCoords p (g *ᵥ offRowPart p y) ⬝ᵥ slopeCoords p y) := by
  simp only [meetLinear, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    mulVec_add, mulVec_smul, map_add, map_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]
  rfl

/-- The map keeps the coordinates which are not rows up to the factor, on top of the framing. -/
theorem slopeCoords_meetLinear (δ : ℝ) (y : Fin (k + (n + 1)) → ℝ) :
    slopeCoords p (meetLinear p D L δ y) = slopeCoords p (D (L (slopeCoords p y))) := by
  have h : slopeCoords p (offRowPart p y) = 0 := funext fun a ↦ by
    simp [slopeCoords, offRowPart_apply, isRow_slopeRow (k := k) a]
  simp [meetLinear, h]

/-- **The straight path from the identity to the map is invertible**, when unchanged coordinates
pair positively with the framing. -/
theorem injective_segment_meetLinear
    (h1 : ∀ z, z ≠ 0 → 0 < meetPairing p 1 D L z) {δ t : ℝ} (hδ : 0 < δ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Function.Injective ((1 - t) • ContinuousLinearMap.id ℝ (Fin (k + (n + 1)) → ℝ) +
      t • meetLinear p D L δ) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply] at hy
  have hz : slopeCoords p y = 0 := by
    by_contra hne
    have h := congrArg (fun w ↦ slopeCoords p w ⬝ᵥ slopeCoords p y) hy
    simp only [map_add, map_smul, map_zero, slopeCoords_meetLinear, add_dotProduct,
      smul_dotProduct, smul_eq_mul, zero_dotProduct] at h
    have hpos := h1 _ hne
    rw [meetPairing] at hpos
    simp only [one_mulVec] at hpos
    have e : slopeCoords p (D (L (slopeCoords p y))) ⬝ᵥ slopeCoords p y =
        ∑ a, D (L (slopeCoords p y)) (slopeRow p a) * slopeCoords p y a := rfl
    rw [← e] at hpos
    have hsq : 0 < slopeCoords p y ⬝ᵥ slopeCoords p y :=
      (dotProduct_self_star_nonneg _).lt_of_ne fun e' ↦ hne (dotProduct_self_eq_zero.1 e'.symm)
    rcases ht.1.lt_or_eq with ht0 | rfl
    · nlinarith [mul_pos ht0 hpos, mul_nonneg (sub_nonneg.2 ht.2) hsq.le]
    · exact hne (by simpa using h)
  refine eq_zero_of_slopeCoords_of_offRowPart hz (funext fun r ↦ ?_)
  have h := congrFun hy r
  simp only [meetLinear, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, hz,
    map_zero, zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
  by_cases hr : IsRow p r
  · simp [offRowPart_apply, hr]
  · simp [offRowPart_apply, hr] at h ⊢
    have hpos : 0 < (1 - t) + t * δ := by
      rcases ht.1.lt_or_eq with ht0 | rfl
      · nlinarith [mul_pos ht0 hδ, ht.2]
      · norm_num
    exact (mul_eq_zero.1 (show ((1 - t) + t * δ) * y r = 0 by linear_combination h)).resolve_left
      hpos.ne'

/-- The slopes of dual framings near the rows are open in frame, framing and factor. -/
theorem eventually_isPositiveNearRows (C : ℝ) {X : Type*} [TopologicalSpace X]
    {G : X → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} (hG : Continuous G) {x₀ : X}
    (h : IsPositiveNearRows p (G x₀) C) : ∀ᶠ x in 𝓝 x₀, IsPositiveNearRows p (G x) C := by
  let K : Set (Fin (k + (n + 1)) → ℝ) := Metric.sphere 0 1 ∩
    {y | offRowPart p y ⬝ᵥ offRowPart p y ≤ C * (slopeCoords p y ⬝ᵥ slopeCoords p y)}
  have hK : IsCompact K := (isCompact_sphere _ _).inter_right (isClosed_le
    ((offRowPart p).continuous.dotProduct (offRowPart p).continuous)
    (continuous_const.mul ((slopeCoords p).continuous.dotProduct (slopeCoords p).continuous)))
  have hc : Continuous fun q : X × (Fin (k + (n + 1)) → ℝ) ↦
      slopeCoords p (G q.1 *ᵥ q.2) ⬝ᵥ slopeCoords p q.2 :=
    ((slopeCoords p).continuous.comp ((hG.comp continuous_fst).matrix_mulVec continuous_snd))
      |>.dotProduct ((slopeCoords p).continuous.comp continuous_snd)
  refine (hK.eventually_forall_of_forall_eventually
    (P := fun x y ↦ 0 < slopeCoords p (G x *ᵥ y) ⬝ᵥ slopeCoords p y) fun y hy ↦
      (isOpen_lt continuous_const hc).mem_nhds
        (h y (ne_zero_of_mem_unit_sphere ⟨y, hy.1⟩) hy.2)).mono fun x hx y hy hcone ↦ ?_
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  have h' := hx (‖y‖⁻¹ • y) ⟨by simp [norm_smul, hn.ne'], ?_⟩
  · simp only [mulVec_smul, map_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h'
    nlinarith [pos_of_mul_pos_right h' (inv_pos.2 hn).le, inv_pos.2 hn]
  · simp only [Set.mem_ofPred_eq, map_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hcone (mul_self_nonneg ‖y‖⁻¹)]

end TangleGeneral.Higher
