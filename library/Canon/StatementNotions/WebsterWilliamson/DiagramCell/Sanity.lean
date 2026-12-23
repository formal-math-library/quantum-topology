import Canon.Lemmas.Supplements.WebsterWilliamson.BigCell
import Canon.StatementNotions.WebsterWilliamson.DiagramCell
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Tests of the big Bruhat cell

* Over a field the cell consists of the matrices `g` for which the span `V i` of the first `i`
  coordinate vectors and `g (V j)` meet in zero.
* The cell is the complement of a divisor: one minor is a unit.
* The cell is one orbit under the block triangular matrices with the blocks `i`, `j` on the left and
  with the blocks `j`, `i` on the right. It contains the matrix that reverses the coordinates.
* The unit matrix does not lie in the cell of positive labels.
-/

namespace WebsterWilliamson.bigCell.Sanity

open Matrix Supplements.WebsterWilliamson

noncomputable section

variable {i j : ℕ} {A : Type} [CommRing A]

/-- The cell is the complement of a divisor. Its equation is the minor of the last `j` rows and the
first `j` columns. -/
theorem mem_iff_isUnit (g : GL (Fin (i + j)) A) : g ∈ bigCell i j A ↔
    IsUnit (g.1.submatrix (Fin.natAdd i) (Fin.castLE (Nat.le_add_left j i))).det :=
  isCompl_flag_map_iff g

/-- Over a field the cell consists of the matrices `g` for which `V i` and `g (V j)` meet in
zero. -/
theorem mem_iff_forall_eq_zero {K : Type} [Field K] (g : GL (Fin (i + j)) K) :
    g ∈ bigCell i j K ↔ ∀ v : Fin (i + j) → K, (∀ a, j ≤ a.1 → v a = 0) →
      (∀ a, i ≤ a.1 → (g.1 *ᵥ v) a = 0) → g.1 *ᵥ v = 0 := by
  rw [mem_iff_isUnit, isUnit_iff_ne_zero, ← disjoint_flag_map_iff, Submodule.disjoint_def]
  simp_rw [Submodule.mem_map, mem_flag_basisFun]
  refine ⟨fun h v hv hv' ↦ h _ hv' ⟨v, hv, rfl⟩, ?_⟩
  rintro h _ hv' ⟨v, hv, rfl⟩
  exact h v hv hv'

/-- The unit matrix does not lie in the cell of positive labels. -/
theorem one_notMem [Nontrivial A] (hi : 0 < i) (hj : 0 < j) : 1 ∉ bigCell i j A := fun h ↦
  ((mem_iff_isUnit 1).1 h).ne_zero <| det_eq_zero_of_column_eq_zero ⟨0, hj⟩ fun _ ↦
    one_apply_ne fun h ↦ (Nat.le_add_right .. |>.trans_lt' hi).ne' congr(($h).1)

/-- The permutation matrix that reverses the order of the coordinates. -/
def reversal (A : Type) [CommRing A] (n : ℕ) : GL (Fin n) A :=
  .mk'' (Fin.revPerm.permMatrix A) (by
    rw [det_permutation]
    exact (Units.isUnit _).map (Int.castRingHom A))

theorem reversal_mulVec {n : ℕ} (v : Fin n → A) : (reversal A n).1 *ᵥ v = v ∘ Fin.rev :=
  permMatrix_mulVec _

theorem reversal_mem : reversal A (i + j) ∈ bigCell i j A := by
  refine (mem_iff_isUnit _).2 ?_
  convert (reversal A j).isUnit.map detMonoidHom using 1
  refine congrArg det (Matrix.ext fun a b ↦ ?_)
  change ite _ _ _ = ite _ _ _
  refine if_congr ?_ rfl rfl
  simp [Fin.ext_iff]
  lia

theorem map_flag_le {n : ℕ} {p : Matrix (Fin n) (Fin n) A} {k : Fin (n + 1)}
    (h : p.BlockTriangular (k.1 ≤ ·.1)) :
    ((Pi.basisFun A (Fin n)).flag k).map (toLin' p) ≤ (Pi.basisFun A (Fin n)).flag k := by
  rintro _ ⟨v, hv, rfl⟩
  refine mem_flag_basisFun.2 fun a ha ↦ ?_
  rw [toLin'_apply, mulVec, dotProduct]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases hb : k.1 ≤ b.1
  · rw [mem_flag_basisFun.1 hv b hb, mul_zero]
  · rw [h ⟨fun _ ↦ ha, fun h ↦ hb (h ha)⟩, zero_mul]

/-- The block triangular matrices preserve the span of the first coordinate vectors. -/
theorem map_flag {n : ℕ} (p : GL (Fin n) A) {k : Fin (n + 1)}
    (h : p.1.BlockTriangular (k.1 ≤ ·.1)) :
    ((Pi.basisFun A (Fin n)).flag k).map (toLin' p.1) = (Pi.basisFun A (Fin n)).flag k := by
  refine (map_flag_le h).antisymm fun v hv ↦ ?_
  have := p.invertible
  refine ⟨_, map_flag_le (blockTriangular_inv_of_blockTriangular h) ⟨v, hv, rfl⟩, ?_⟩
  simp

/-- The cell is one orbit under the block triangular matrices with the blocks `i`, `j` on the left
and with the blocks `j`, `i` on the right. -/
theorem mem_iff_exists (g : GL (Fin (i + j)) A) : g ∈ bigCell i j A ↔
    ∃ p q : GL (Fin (i + j)) A, p.1.BlockTriangular (i ≤ ·.1) ∧ q.1.BlockTriangular (j ≤ ·.1) ∧
      g = p * reversal A (i + j) * q := by
  constructor
  · intro h
    let p : Matrix (Fin (i + j)) (Fin (i + j)) A :=
      of fun a b ↦ if i ≤ b then g.1 a b.rev else (1 : Matrix _ _ A) a b
    have h₁ (v) (hv : v ∈ (Pi.basisFun A (Fin (i + j))).flag ⟨i, by lia⟩) : p *ᵥ v = v := by
      conv_rhs => rw [← one_mulVec v]
      funext a
      simp only [mulVec, dotProduct]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hb : i ≤ b.1
      · rw [mem_flag_basisFun.1 hv b hb, mul_zero, mul_zero]
      · exact congrArg (· * _) (if_neg hb)
    have h₂ (v) (hv : v ∈ (Pi.basisFun A (Fin (i + j))).flag ⟨j, by lia⟩) :
        p *ᵥ ((reversal A _).1 *ᵥ v) = g.1 *ᵥ v := by
      rw [reversal_mulVec]
      refine funext fun a ↦ (Finset.sum_congr rfl fun b _ ↦ ?_).trans
        (Equiv.sum_comp Fin.revPerm fun b ↦ g.1 a b * v b)
      by_cases hb : i ≤ b.1
      · exact congrArg (· * _) (if_pos hb)
      · have : v b.rev = 0 := mem_flag_basisFun.1 hv _ (Fin.le_def.2 (by simp; lia))
        simp [this]
    have hp : IsUnit p := by
      refine mulVec_surjective_iff_isUnit.1 fun v ↦ ?_
      obtain ⟨u, hu, _, ⟨w, hw, rfl⟩, rfl⟩ :=
        Submodule.mem_sup.1 (h.sup_eq_top ▸ Submodule.mem_top (x := v))
      exact ⟨u + (reversal A _).1 *ᵥ w, by rw [mulVec_add, h₁ u hu, h₂ w hw]; rfl⟩
    obtain ⟨P, hP⟩ := hp
    set w := reversal A (i + j)
    refine ⟨P, w⁻¹ * P⁻¹ * g, fun a b hab ↦ ?_, fun a b hab ↦ ?_, by group⟩
    · rw [hP]
      refine (if_neg fun h ↦ hab.2 fun _ ↦ h).trans (one_apply_ne ?_)
      rintro rfl
      exact hab.2 id
    · have h₃ := h₂ (Pi.single b 1) (Pi.basisFun_apply A _ b ▸ (Pi.basisFun A _).self_mem_flag
        (Fin.lt_def.2 (not_le.1 fun h ↦ hab.2 fun _ ↦ h)))
      have h₄ : (w⁻¹ * P⁻¹).1 * P.1 * w.1 = 1 :=
        congrArg Units.val (by group : w⁻¹ * P⁻¹ * P * w = 1)
      have h₅ : (w⁻¹ * P⁻¹ * g).1 *ᵥ Pi.single b 1 = Pi.single b 1 := by
        rw [Units.val_mul, ← mulVec_mulVec, ← h₃, ← hP, mulVec_mulVec, mulVec_mulVec, h₄,
          one_mulVec]
      rw [mulVec_single_one] at h₅
      refine (congrFun h₅ a).trans (Pi.single_eq_of_ne ?_ _)
      rintro rfl
      exact hab.2 id
  · rintro ⟨p, q, hp, hq, rfl⟩
    have h := (Submodule.orderIsoMapComapOfBijective (toLin' p.1)
      ((Module.End.isUnit_iff _).1 (isUnit_toLin'_iff.2 p.isUnit))).isCompl_iff.1 <|
        reversal_mem (i := i) (j := j) (A := A)
    rw [Submodule.orderIsoMapComapOfBijective_apply, Submodule.orderIsoMapComapOfBijective_apply,
      map_flag p hp, ← map_flag q (k := ⟨j, by lia⟩) hq, ← Submodule.map_comp,
      ← Submodule.map_comp, ← toLin'_mul, ← toLin'_mul] at h
    exact h

end

end WebsterWilliamson.bigCell.Sanity
