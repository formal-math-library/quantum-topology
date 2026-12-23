import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DiagramOctahedra.CornerMatrix
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DiagramOctahedra.Frames

/-!
# Solutions of the equations of a diagram

Numbers on the regions and at the crossings of a diagram have an equation at every crossing and
round every region.  A solution gives changes of frame at the corners, with product one round the
crossings and round the regions.

## Main definitions and results

* `KashaevVolumeConjecture.DiagramOctahedra.IsRegionSolution`
* `KashaevVolumeConjecture.DiagramOctahedra.IsRegionSolution.exists_corners`
-/

noncomputable section

open Diagram Diagram.PD Matrix
open scoped MatrixGroups

namespace KashaevVolumeConjecture.DiagramOctahedra

variable {P : PD} {d₀ : P.Dart} {x : P.Dart → ℂ} {δ : P.Crossing → ℂ}

/-- A corner is inner if neither it nor a corner beside it at its crossing is in the base region. -/
def IsInner (d₀ d : P.Dart) : Prop :=
  ¬P.nextCorner.SameCycle d₀ (P.rotPerm.symm d) ∧ ¬P.nextCorner.SameCycle d₀ d ∧
    ¬P.nextCorner.SameCycle d₀ (P.rot d)

/-- The determinant of the change of frame at a corner. -/
def crossingFactor (x : P.Dart → ℂ) (δ : P.Crossing → ℂ) (d : P.Dart) : ℂ :=
  (1 - δ d.1 * x d) * (1 - δ d.1 / x d)

/-- It depends on the trace of the region only. -/
theorem crossingFactor_eq {d : P.Dart} (hd : x d ≠ 0) :
    crossingFactor x δ d = δ d.1 ^ 2 - δ d.1 * (x d + (x d)⁻¹) + 1 := by
  rw [crossingFactor]
  field_simp
  ring

open Classical in
/-- **The equations of a diagram.** The regions have numbers `x`, which become eigenvalues of the
loops that go down through the region and up through the base region, the one of the corner `d₀`;
the crossings have numbers `δ`.  All these numbers are `1` at the base region. -/
structure IsRegionSolution (P : PD) (d₀ : P.Dart) (x : P.Dart → ℂ) (δ : P.Crossing → ℂ) :
    Prop where
  /-- The number `x` belongs to the region. -/
  apply_nextCorner (d) : x (P.nextCorner d) = x d
  ne_zero (d) : x d ≠ 0
  /-- At the base region and at the regions beside it all numbers are `1`. -/
  base (d) : P.nextCorner.SameCycle d₀ d → δ d.1 = 1 ∧ x d = 1 ∧ x (P.rot d) = 1
  /-- The base region has at most one corner at every crossing. -/
  not_base (d) : P.nextCorner.SameCycle d₀ d →
    ¬P.nextCorner.SameCycle d₀ (P.rot d) ∧ ¬P.nextCorner.SameCycle d₀ (P.opp d)
  corner (d) : IsInner d₀ d → crossingFactor x δ d ≠ 0
  /-- The equation of a crossing. -/
  crossing (d) : (∀ i, ¬P.nextCorner.SameCycle d₀ (d.1, i)) →
    CrossingEquation (δ d.1) (x d + (x d)⁻¹) (x (P.rot d) + (x (P.rot d))⁻¹)
      (x (P.opp d) + (x (P.opp d))⁻¹) (x (P.rot (P.opp d)) + (x (P.rot (P.opp d)))⁻¹)
  /-- The equation of a region away from the base region. -/
  region (d) : (∀ y, P.nextCorner.SameCycle d y → IsInner d₀ y) →
    ∏ y with P.nextCorner.SameCycle d y, ((1 - δ y.1 / x y) / (1 - δ y.1 * x y)) ^ sign y = 1
  /-- Where `x` is `1` or `-1`, the derivative of this equation. -/
  region_of_sq (d) : (∀ y, P.nextCorner.SameCycle d y → IsInner d₀ y) → x d ^ 2 = 1 →
    ∑ y with P.nextCorner.SameCycle d y, sign y * (δ y.1 / (1 - x y * δ y.1)) = 0

namespace IsRegionSolution

variable (h : IsRegionSolution P d₀ x δ)

include h

/-- The number `x` is the same at all corners of a region. -/
theorem apply_eq {d y : P.Dart} (hy : P.nextCorner.SameCycle d y) : x y = x d :=
  apply_eq_of_sameCycle (fun z _ => h.apply_nextCorner z) hy

/-- The region before a corner of the base region has the number `1` too. -/
theorem apply_rotPerm_symm {d : P.Dart} (hd : P.nextCorner.SameCycle d₀ d) :
    x (P.rotPerm.symm d) = 1 := by
  have h1 : P.nextCorner (P.edge (P.rotPerm.symm d)) = d :=
    (congrArg P.rot (P.edge_edge _)).trans (rot_rotPerm_symm d)
  have h2 := (h.base _ (Equiv.Perm.sameCycle_apply_right.1 (h1 ▸ hd))).2.2
  rwa [← h.apply_nextCorner, show P.nextCorner (P.rotPerm.symm d) = P.rot (P.edge _) from rfl]

/-- At a corner that is not inner the region is the base region or beside it. -/
theorem apply_eq_one {d : P.Dart} (hd : ¬IsInner d₀ d) : x d = 1 := by
  simp only [IsInner, not_and_or, not_not] at hd
  rcases hd with hd | hd | hd
  · simpa only [rot_rotPerm_symm] using (h.base _ hd).2.2
  · exact (h.base _ hd).2.1
  · simpa only [rotPerm_symm_rot] using h.apply_rotPerm_symm hd

/-- **The changes of frame of a solution.** -/
theorem exists_corners : ∃ K : P.Dart → PSL(2, ℂ),
    (∀ d, IsInner d₀ d →
      Represents (cornerMatrix (P.isOver d) (δ d.1) (x d + (x d)⁻¹)) (K d)) ∧
    (∀ d, ¬P.nextCorner.SameCycle d₀ d → ¬IsInner d₀ d →
      ∃ a, K d = QuotientGroup.mk (shearMatrix 1 a)) ∧
    (∀ c : P.Crossing, K (c, 1) * K (c, 2) * K (c, 3) * K (c, 0) = 1) ∧
    ∀ d, ¬P.nextCorner.SameCycle d₀ d → ∃ B : P.Dart → PSL(2, ℂ),
      ∀ y, P.nextCorner.SameCycle d y → K (P.nextCorner y) = (B y)⁻¹ * B (P.nextCorner y) := by
  classical
  have hdet : ∀ d, IsInner d₀ d → (cornerMatrix (P.isOver d) (δ d.1) (x d + (x d)⁻¹)).det ≠ 0 :=
    fun d hd => by rw [det_cornerMatrix, ← crossingFactor_eq (h.ne_zero d)]; exact h.corner d hd
  -- where `x` is `1` or `-1` the changes of frame are shears
  have hshear : ∀ d, IsInner d₀ d → ∀ ε : ℤˣ, x d = ε →
      Represents (cornerMatrix (P.isOver d) (δ d.1) (x d + (x d)⁻¹))
        (QuotientGroup.mk (shearMatrix ε (sign d * (ε * δ d.1 / (1 - ε * δ d.1))))) :=
    fun d hd ε hx => by
    have h1 := (mul_ne_zero_iff.1 (h.corner d hd)).1
    rw [hx, mul_comm] at h1
    exact ⟨_, _, by rw [hx]; exact cornerMatrix_eq_smul_shearMatrix h1 d, rfl⟩
  -- the parameters of the corners of the regions beside the base region
  obtain ⟨b, hb⟩ := exists_apply_eq_mul P.nextCorner {d | ¬IsInner d₀ d} fun d =>
    Multiplicative.ofAdd ((sign d : ℂ) * (δ d.1 / (1 - δ d.1)))
  choose k hk using fun d => show ∃ w, IsInner d₀ d →
      Represents (cornerMatrix (P.isOver d) (δ d.1) (x d + (x d)⁻¹)) w by
    by_cases hd : IsInner d₀ d
    · exact (exists_represents (hdet d hd)).imp fun w hw _ => hw
    · exact ⟨1, fun h => (hd h).elim⟩
  let I : P.Dart → Prop := fun d => ∀ y, P.nextCorner.SameCycle d y → IsInner d₀ y
  have hI : ∀ d y, P.nextCorner.SameCycle d y → (I y ↔ I d) := fun d y hy =>
    ⟨fun h1 z hz => h1 z (hy.symm.trans hz), fun h1 z hz => h1 z (hy.trans hz)⟩
  let K₀ : P.Dart → PSL(2, ℂ) := fun d =>
    if I d then k d else QuotientGroup.mk (shearMatrix 1 (b d / b (P.nextCorner.symm d)).toAdd)
  have hK₀ : ∀ d, IsInner d₀ d →
      Represents (cornerMatrix (P.isOver d) (δ d.1) (x d + (x d)⁻¹)) (K₀ d) := fun d hd => by
    by_cases hId : I d
    · simp only [K₀, if_pos hId]
      exact hk d hd
    · obtain ⟨y, hy, hy'⟩ : ∃ y, P.nextCorner.SameCycle d y ∧ ¬IsInner d₀ y := by
        simpa [I] using hId
      have h1 := hb (P.nextCorner.symm d) (by simpa using hd)
        ⟨y, hy', Equiv.Perm.sameCycle_symm_apply_right.2 hy.symm⟩
      rw [Equiv.apply_symm_apply] at h1
      have h2 := hshear d hd 1 (by rw [← h.apply_eq hy, h.apply_eq_one hy']; simp)
      simp only [K₀, if_neg hId, h1, mul_div_cancel_left, toAdd_ofAdd]
      simpa using h2
  let K : P.Dart → PSL(2, ℂ) := fun d =>
    if P.nextCorner.SameCycle d₀ d then (K₀ (P.rot d) * K₀ (P.opp d) * K₀ (P.rot (P.opp d)))⁻¹
    else K₀ d
  have hK : ∀ d, ¬P.nextCorner.SameCycle d₀ d → K d = K₀ d := fun d hd => if_neg hd
  -- the four factors at a crossing may be turned
  let C : P.Dart → Prop := fun d => K (P.rot d) * K (P.opp d) * K (P.rot (P.opp d)) * K d = 1
  have hrot : ∀ d, P.opp (P.rot d) = P.rot (P.opp d) := fun d => by rw [← P.rot_rot, ← P.rot_rot]
  have hC : ∀ d, C d → ∀ i, C (d.1, i) := fun d hd i => by
    have h1 : ∀ n : ℕ, C (d.1, d.2 + n) := fun n => by
      induction n with
      | zero => simpa using hd
      | succ n ih =>
        have h2 : (d.1, d.2 + (n + 1 : ℕ)) = P.rot (d.1, d.2 + n) := by simp [rot, add_assoc]
        simp only [C] at ih
        rw [h2]
        simp only [C]
        rw [hrot, P.rot_rot, P.rot_rot, P.opp_opp, mul_eq_one_iff_inv_eq, eq_comm,
          ← mul_eq_one_iff_eq_inv, ← mul_assoc, ← mul_assoc, ← ih]
    simpa using h1 (i - d.2).val
  have hcross : ∀ d, C d := fun d => by
    by_cases hbase : ∃ i, P.nextCorner.SameCycle d₀ (d.1, i)
    · obtain ⟨i, hi⟩ := hbase
      have h1 := h.not_base _ hi
      refine hC (d.1, i) ?_ d.2
      simp only [C]
      rw [hK _ h1.1, hK _ h1.2, hK (P.rot (P.opp (d.1, i))) fun h2 => ?_]
      · simp only [K, if_pos hi, mul_inv_cancel]
      · have h3 := (h.not_base _ h2).1
        rw [P.rot_rot, P.opp_opp] at h3
        exact h3 hi
    · have hin : ∀ i, IsInner d₀ (d.1, i) := fun i =>
        ⟨fun h1 => hbase ⟨_, h1⟩, fun h1 => hbase ⟨_, h1⟩, fun h1 => hbase ⟨_, h1⟩⟩
      obtain ⟨i, hi⟩ : ∃ i, P.isOver (d.1, i) = true := by
        by_cases h1 : P.isOver d
        · exact ⟨d.2, h1⟩
        · refine ⟨d.2 + 1, ?_⟩
          rw [show (d.1, d.2 + 1) = P.rot d from rfl, isOver_rot_eq_not]
          simpa using h1
      refine hC (d.1, i) ?_ d.2
      have hrep : ∀ y : P.Dart, y.1 = d.1 →
          Represents (cornerMatrix (P.isOver y) (δ d.1) (x y + (x y)⁻¹)) (K y) := fun y hy => by
        have h1 : IsInner d₀ y := by
          obtain ⟨v, j⟩ := y
          obtain rfl : v = d.1 := hy
          exact hin j
        rw [hK _ h1.2.1, ← hy]
        exact hK₀ _ h1
      have h1 := h.crossing (d.1, i) fun j h1 => hbase ⟨j, h1⟩
      have h2 := hrep (P.rot (d.1, i)) rfl
      have h3 := hrep (P.opp (d.1, i)) rfl
      have h4 := hrep (P.rot (P.opp (d.1, i))) rfl
      have h5 := hrep (d.1, i) rfl
      have h6 : P.isOver (P.opp (d.1, i)) = true := by
        rw [← P.rot_rot, isOver_rot_eq_not, isOver_rot_eq_not, hi]
        rfl
      rw [isOver_rot_eq_not, hi] at h2
      rw [h6] at h3
      rw [isOver_rot_eq_not, h6] at h4
      rw [hi] at h5
      exact (((h2.mul h3).mul h4).mul h5).eq_of_smul ⟨1, 1, (one_smul _ _).symm, rfl⟩
        (cornerMatrix_mul_eq_smul_one h1)
  refine ⟨K, fun d hd => hK d hd.2.1 ▸ hK₀ d hd,
    fun d hd hd' => ⟨_, (hK d hd).trans (if_neg fun h1 => hd' (h1 d (.refl _ _)))⟩,
    fun c => hcross (c, 0), fun d hd => ?_⟩
  have hnext : ∀ y, P.nextCorner.SameCycle d y → K (P.nextCorner y) = K₀ (P.nextCorner y) :=
    fun y hy => hK _ fun h1 => hd (h1.trans (Equiv.Perm.sameCycle_apply_right.2 hy).symm)
  by_cases hId : I d
  · have h0 := h.ne_zero d
    by_cases hx : x d ^ 2 = 1
    · obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, x d = ε := by
        rcases sq_eq_one_iff.1 hx with hx | hx
        exacts [⟨1, by simp [hx]⟩, ⟨-1, by simp [hx]⟩]
      obtain ⟨l, hl⟩ := exists_apply_eq_mul_of_prod_eq_one P.nextCorner (x := d)
        (fun y => Multiplicative.ofAdd ((sign y : ℂ) * (ε * δ y.1 / (1 - ε * δ y.1)))) (by
          rw [← ofAdd_sum, ofAdd_eq_one, ← mul_zero (ε : ℂ), ← h.region_of_sq d hId hx,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [h.apply_eq (Finset.mem_filter.1 hy).2, hε]
          ring)
      refine ⟨fun y => QuotientGroup.mk (shearMatrix ε (l y).toAdd), fun y hy => ?_⟩
      have hy' := Equiv.Perm.sameCycle_apply_right.2 hy
      beta_reduce
      rw [hnext y hy, hl y hy, toAdd_mul, shearMatrix_add, QuotientGroup.mk_mul,
        inv_mul_cancel_left]
      exact (hK₀ _ (hId _ hy')).eq_of_smul
        (hshear _ (hId _ hy') ε (by rw [h.apply_eq hy', hε])) (one_smul _ _).symm
    · have hne : ∀ y, P.nextCorner.SameCycle d y → 1 - δ y.1 * x y ≠ 0 ∧ 1 - δ y.1 / x y ≠ 0 :=
        fun y hy => mul_ne_zero_iff.1 (h.corner y (hId y hy))
      let r : P.Dart → ℂˣ := fun y => if hy : (1 - δ y.1 / x y) / (1 - δ y.1 * x y) ≠ 0
        then Units.mk0 _ hy ^ sign y else 1
      have hr : ∀ y, P.nextCorner.SameCycle d y →
          (r y : ℂ) = ((1 - δ y.1 / x y) / (1 - δ y.1 * x y)) ^ sign y := fun y hy => by
        simp only [r]
        rw [dif_pos (div_ne_zero (hne y hy).2 (hne y hy).1), Units.val_zpow_eq_zpow_val,
          Units.val_mk0]
      obtain ⟨l, hl⟩ := exists_apply_eq_mul_of_prod_eq_one P.nextCorner r (x := d) (Units.ext (by
        rw [Units.coe_prod, Units.val_one, ← h.region d hId]
        exact Finset.prod_congr rfl fun y hy => hr y (Finset.mem_filter.1 hy).2))
      choose B hB using fun y => exists_represents (A := axisMatrix (x d) (l y)) (by
        rw [det_axisMatrix h0]
        refine mul_ne_zero (l y).ne_zero (pow_ne_zero 2 fun h1 => hx ?_)
        rw [sq]
        nth_rw 2 [sub_eq_zero.1 h1]
        exact mul_inv_cancel₀ h0)
      refine ⟨B, fun y hy => ?_⟩
      have hy' := Equiv.Perm.sameCycle_apply_right.2 hy
      have h1 := hK₀ _ (hId _ hy')
      have h2 := hne _ hy'
      rw [hnext y hy, eq_inv_mul_iff_mul_eq]
      rw [h.apply_eq hy'] at h1 h2
      have h3 := axisMatrix_mul_cornerMatrix (l := l y) h0 h2.1 h2.2 (P.nextCorner y)
      have h4 := hr _ hy'
      rw [h.apply_eq hy'] at h4
      rw [← h4, ← Units.val_mul, ← hl y hy] at h3
      exact ((hB y).mul h1).eq_of_smul (hB _) h3
  · refine ⟨fun y => QuotientGroup.mk (shearMatrix 1 (b y).toAdd), fun y hy => ?_⟩
    rw [hnext y hy]
    simp only [K₀]
    rw [if_neg (mt (hI d _ (Equiv.Perm.sameCycle_apply_right.2 hy)).1 hId), eq_inv_mul_iff_mul_eq,
      ← QuotientGroup.mk_mul, ← shearMatrix_add, Equiv.symm_apply_apply, toAdd_div, add_sub_cancel]

end IsRegionSolution

end KashaevVolumeConjecture.DiagramOctahedra

end
