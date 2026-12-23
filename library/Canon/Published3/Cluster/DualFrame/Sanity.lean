/-
Tests for the dual of a decorated flag.
-/
import Canon.Cluster.UpperAlgebras
import Canon.Lemmas.FockGoncharov.DualFlag
import Canon.Lemmas.Links3.Cluster.DualFrame
import Canon.Published3.Cluster.DualFrame
import Canon.Published3.Cluster.TriangleInvolution
import Canon.Published3.Cluster.TriangleMinor

/-!
# Tests for `Published3.dualFrame`

* It gives a frame of the dual flag, and twice it gives the first frame up to a sign.
* Frames of the same decorated flag have dual frames of the same decorated flag.
* For `m = 3` it exchanges the vector and the covector of a decorated flag, and the mutation of
  `Published3.TriangleInvolution` carries the vertex function of three flags to that of the dual
  ones.
-/

namespace Published3.DualFrameSanity

open Cluster FockGoncharov HigherTeichmuller Matrix
open scoped MatrixGroups

variable {K : Type*} [Field K] {m : ℕ}

/-- The products of the vectors of a frame with those of the dual frame. -/
theorem pairing (g : GL (Fin m) K) (i j : Fin m) :
    ((g : Matrix (Fin m) (Fin m) K)ᵀ * (dualFrame g : Matrix (Fin m) (Fin m) K)) i j =
      if i = j.rev then (-1) ^ (j : ℕ) else 0 := by
  have h : ∑ k, g⁻¹.val j.rev k * g.val k i = (1 : Matrix (Fin m) (Fin m) K) j.rev i := by
    rw [← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h' : (g.valᵀ * (dualFrame g).val) i j = (-1) ^ (j : ℕ) * ∑ k, g⁻¹.val j.rev k * g.val k i := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change g.val k i * ((-1) ^ (j : ℕ) * g⁻¹.val j.rev k) = _
    ring
  rw [h', h, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  simp only [eq_comm]

/-- The class of the dual frame is the dual flag. -/
theorem isDualFlag (g : GL (Fin m) K) : IsDualFlag (g : Flag K m) (dualFrame g : Flag K m) := by
  refine (isDualFlag_mk_iff _ _).2 fun i j hij => ?_
  rw [pairing, if_neg]
  rintro rfl
  have := Fin.val_rev j
  omega

/-- The dual of the dual frame is the frame, up to a sign. -/
theorem twice (g : GL (Fin m) K) :
    (dualFrame (dualFrame g) : Matrix (Fin m) (Fin m) K) = (-1 : K) ^ (m - 1) • g := by
  ext i j
  have h : (dualFrame g)⁻¹.val j.rev i = (-1) ^ (j.rev : ℕ) * g.val i j := by
    show (-1) ^ (j.rev : ℕ) * g.val i j.rev.rev = _
    rw [Fin.rev_rev]
  change (-1) ^ (j : ℕ) * (dualFrame g)⁻¹.val j.rev i = (-1) ^ (m - 1) * g.val i j
  rw [h, ← mul_assoc, ← pow_add]
  congr 2
  have := Fin.val_rev j
  omega

/-- A unipotent change of the frame changes the dual frame by a unipotent matrix, so the dual of a
decorated flag does not depend on the frame. -/
theorem unipotent (g u : GL (Fin m) K) (hu : u ∈ borelUpper m K) (hu1 : ∀ i, u i i = 1) :
    ∃ u' ∈ borelUpper m K, (∀ i, u' i i = 1) ∧ dualFrame (g * u) = dualFrame g * u' := by
  have hinv := (borelUpper m K).inv_mem hu
  have hfac (g : GL (Fin m) K) : dualFrame g = contragredientGL g * dualFrame 1 := by
    ext i j
    change (-1) ^ (j : ℕ) * g⁻¹.val j.rev i =
      (g⁻¹.valᵀ * Matrix.of fun i j : Fin m => (-1) ^ (j : ℕ) * (1 : GL (Fin m) K)⁻¹.val j.rev i) i j
    simp [Matrix.mul_apply, Matrix.one_apply, mul_comm]
  have hval (i j : Fin m) : ((dualFrame 1)⁻¹ * dualFrame u : GL (Fin m) K).val i j =
      (-1) ^ (i : ℕ) * (-1) ^ (j : ℕ) * u⁻¹.val j.rev i.rev := by
    change ((Matrix.of fun i j : Fin m => (-1) ^ (i : ℕ) * (1 : GL (Fin m) K).val j i.rev) *
      Matrix.of fun i j : Fin m => (-1) ^ (j : ℕ) * u⁻¹.val j.rev i) i j = _
    simp [Matrix.mul_apply, Matrix.one_apply, mul_assoc]
  refine ⟨(dualFrame 1)⁻¹ * dualFrame u, ?_, fun i => ?_, ?_⟩
  · intro i j hij
    have h0 : u⁻¹.val j.rev i.rev = 0 :=
      hinv (show id i.rev < id j.rev from Fin.rev_lt_rev.2 hij)
    rw [hval, h0, mul_zero]
  · have h1 : ∑ k, u.val i.rev k * u⁻¹.val k i.rev = 1 := by
      rw [← Matrix.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
    rw [Finset.sum_eq_single i.rev (fun k _ hk => ?_) (by simp), hu1, one_mul] at h1
    · rw [hval, h1, ← mul_pow]
      simp
    · rcases lt_or_gt_of_ne hk with h | h
      · have h0 : u.val i.rev k = 0 := hu (show id k < id i.rev from h)
        rw [h0, zero_mul]
      · have h0 : u⁻¹.val k i.rev = 0 := hinv (show id i.rev < id k from h)
        rw [h0, mul_zero]
  · rw [hfac (g * u), hfac g, hfac u, map_mul]
    group

/-- For `m = 3` a decorated flag is given by the first vector `v` of a frame of determinant `1` and
the covector `φ`, the vector product of the first two; the dual one is given by `φ` and `v`. -/
theorem three (g : GL (Fin 3) K) (hg : (g : Matrix (Fin 3) (Fin 3) K).det = 1) :
    (dualFrame g).valᵀ 0 = crossProduct (g.valᵀ 0) (g.valᵀ 1) ∧
      crossProduct ((dualFrame g).valᵀ 0) ((dualFrame g).valᵀ 1) = g.valᵀ 0 :=
  dualFrame_three hg

/-! ### The duality of three flags as a mutation -/

/-- The arrows of the quiver of an `m`-triangulated triangle as an integer matrix, which leaves out
the half arrows on the sides. -/
def arrows (m : ℕ) : Matrix (TriangleVertex m) (TriangleVertex m) ℤ :=
  Matrix.of fun p r => (triangleArrow p r - triangleArrow r p) / 2

/-- The vertex and edge functions for `m = 3`. -/
theorem minor_three (x : Fin 3 → Fin 3 → Fin 3 → K) :
    triangleMinor x ⟨1, 1, 1, by decide⟩ = (Matrix.of ![x 0 0, x 1 0, x 2 0]).det ∧
    triangleMinor x ⟨2, 1, 0, by decide⟩ = (Matrix.of ![x 0 0, x 0 1, x 2 0]).det ∧
    triangleMinor x ⟨1, 2, 0, by decide⟩ = (Matrix.of ![x 0 0, x 2 0, x 2 1]).det ∧
    triangleMinor x ⟨2, 0, 1, by decide⟩ = (Matrix.of ![x 0 0, x 0 1, x 1 0]).det ∧
    triangleMinor x ⟨1, 0, 2, by decide⟩ = (Matrix.of ![x 0 0, x 1 0, x 1 1]).det ∧
    triangleMinor x ⟨0, 1, 2, by decide⟩ = (Matrix.of ![x 1 0, x 1 1, x 2 0]).det ∧
    triangleMinor x ⟨0, 2, 1, by decide⟩ = (Matrix.of ![x 1 0, x 2 0, x 2 1]).det := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [triangleMinor, HigherTeichmuller.wedgeMinor, dif_pos (by decide)]
    congr 1; ext j c; fin_cases j <;> rfl

/-- The vertices for `m = 3`. -/
theorem univ_three : (Finset.univ : Finset (TriangleVertex 3)) =
    {⟨1, 1, 1, by decide⟩, ⟨2, 1, 0, by decide⟩, ⟨1, 2, 0, by decide⟩, ⟨2, 0, 1, by decide⟩,
      ⟨1, 0, 2, by decide⟩, ⟨0, 1, 2, by decide⟩, ⟨0, 2, 1, by decide⟩} := by
  decide

/-- For `m = 3` the mutation of Goncharov and Shen carries the vertex function of three decorated
flags to that of the dual flags. -/
theorem dual_three (g : Fin 3 → GL (Fin 3) K) (hg : ∀ i, (g i).val.det = 1)
    (h0 : triangleMinor (fun i => (g i).valᵀ) ⟨1, 1, 1, by decide⟩ ≠ 0) :
    triangleMinor (fun i => (dualFrame (g i)).valᵀ) ⟨1, 1, 1, by decide⟩ =
      principalARun (arrows 3) (TriangleInvolution.mutations 3)
        (Sum.elim (triangleMinor fun i => (g i).valᵀ) 1) (.inl ⟨1, 1, 1, by decide⟩) := by
  have hrun : TriangleInvolution.mutations 3 = [⟨1, 1, 1, by decide⟩] := by decide
  have e1 (A : TriangleVertex 3 → K) :
      ∏ p, A p ^ (arrows 3 ⟨1, 1, 1, by decide⟩ p).toNat =
        A ⟨2, 1, 0, by decide⟩ * A ⟨1, 0, 2, by decide⟩ * A ⟨0, 2, 1, by decide⟩ := by
    have h : ∀ p : TriangleVertex 3, (arrows 3 ⟨1, 1, 1, by decide⟩ p).toNat =
        if p = ⟨2, 1, 0, by decide⟩ ∨ p = ⟨1, 0, 2, by decide⟩ ∨ p = ⟨0, 2, 1, by decide⟩ then 1
        else 0 := by decide
    simp only [h, univ_three]
    simp [mul_assoc]
  have e2 (A : TriangleVertex 3 → K) :
      ∏ p, A p ^ (-arrows 3 ⟨1, 1, 1, by decide⟩ p).toNat =
        A ⟨1, 2, 0, by decide⟩ * A ⟨2, 0, 1, by decide⟩ * A ⟨0, 1, 2, by decide⟩ := by
    have h : ∀ p : TriangleVertex 3, (-arrows 3 ⟨1, 1, 1, by decide⟩ p).toNat =
        if p = ⟨1, 2, 0, by decide⟩ ∨ p = ⟨2, 0, 1, by decide⟩ ∨ p = ⟨0, 1, 2, by decide⟩ then 1
        else 0 := by decide
    simp only [h, univ_three]
    simp [mul_assoc]
  rw [hrun]
  simp only [principalARun, principalAMutation, Sum.elim_inl, Sum.elim_comp_inl,
    Function.update_self, Sum.elim_inr, e1, e2]
  rw [eq_inv_mul_iff_mul_eq₀ h0]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := minor_three fun i => (g i).valᵀ
  rw [a1, a2, a3, a4, a5, a6, a7, (minor_three fun i => (dualFrame (g i)).valᵀ).1]
  rw [(dualFrame_three (hg 0)).1, (dualFrame_three (hg 1)).1, (dualFrame_three (hg 2)).1]
  simp [det_fin_three, cross_apply]
  ring

/-- On the sides the values on the dual flags are those on the flags at the vertex exchanged by `σ`.
-/
theorem dual_three_side (g : Fin 3 → GL (Fin 3) K) (hg : ∀ i, (g i).val.det = 1) :
    ∀ p : TriangleVertex 3, p ≠ ⟨1, 1, 1, by decide⟩ →
      triangleMinor (fun i => (dualFrame (g i)).valᵀ) p =
        triangleMinor (fun i => (g i).valᵀ) (TriangleInvolution.permutation 3 p) := by
  have d1 (a b c : Fin 3 → K) : (Matrix.of ![a, b, c]).det = crossProduct a b ⬝ᵥ c := by
    simp [det_fin_three, cross_apply, dotProduct, Fin.sum_univ_three]; ring
  have d2 (a b c : Fin 3 → K) : (Matrix.of ![a, b, c]).det = a ⬝ᵥ crossProduct b c := by
    simp [det_fin_three, cross_apply, dotProduct, Fin.sum_univ_three]; ring
  intro p hp
  obtain ⟨-, a2, a3, a4, a5, a6, a7⟩ := minor_three fun i => (g i).valᵀ
  obtain ⟨-, b2, b3, b4, b5, b6, b7⟩ := minor_three fun i => (dualFrame (g i)).valᵀ
  have hu := Finset.mem_univ p
  simp only [univ_three, Finset.mem_insert, Finset.mem_singleton, hp, false_or] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [b2, d1, (dualFrame_three (hg 0)).2, (dualFrame_three (hg 2)).1, ← d2, ← a3]; rfl
  · rw [b3, d2, (dualFrame_three (hg 2)).2, (dualFrame_three (hg 0)).1, ← d1, ← a2]; rfl
  · rw [b4, d1, (dualFrame_three (hg 0)).2, (dualFrame_three (hg 1)).1, ← d2, ← a5]; rfl
  · rw [b5, d2, (dualFrame_three (hg 1)).2, (dualFrame_three (hg 0)).1, ← d1, ← a4]; rfl
  · rw [b6, d1, (dualFrame_three (hg 1)).2, (dualFrame_three (hg 2)).1, ← d2, ← a7]; rfl
  · rw [b7, d2, (dualFrame_three (hg 2)).2, (dualFrame_three (hg 1)).1, ← d1, ← a6]; rfl

end Published3.DualFrameSanity
