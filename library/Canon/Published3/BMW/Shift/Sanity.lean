/-
Tests for the shift of the Birman–Wenzl–Murakami algebras.
-/
import Canon.Lemmas.BMW.Generation
import Canon.Lemmas.BMW.MinusPlus
import Canon.Lemmas.BMW.TowerInjective
import Canon.Lemmas.Braid.NatFamily
import Canon.Lemmas.Braid.ShuffleTwist
import Canon.Lemmas.Links3.BMW.Shift
import Canon.Published3.BMW.Shift
import Canon.Published3.Braid.Shift

/-!
# Tests for the shift of the Birman–Wenzl–Murakami algebras

The values on the generators, shifts of shifts, elements on disjoint blocks of strands, the images
of braids, the shift by one strand as a conjugation, and the shift in the plus form of the algebra.
-/

namespace Published3.BWMAlgebra.ShiftSanity

open _root_.BWMAlgebra _root_.Braid.BraidGroup _root_.Braid

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R) {k l m n N : ℕ}

/-- The shift by one strand takes the generators with the index `i` to those with the index
`i + 1`. -/
theorem shift_one (i : Fin n) :
    shift lam δ z 1 (m := n + 1) (n := n + 2) (by omega) (g lam δ z (n := n + 1) i) =
        g lam δ z (n := n + 2) i.succ ∧
      shift lam δ z 1 (m := n + 1) (n := n + 2) (by omega) (e lam δ z (n := n + 1) i) =
        e lam δ z (n := n + 2) i.succ := by
  have h : (⟨1 + i, by omega⟩ : Fin (n + 2 - 1)) = i.succ := Fin.ext (Nat.add_comm 1 i)
  exact ⟨(shift_g lam δ z (m := n + 1) (n := n + 2) _ i).trans (by rw [h]),
    (shift_e lam δ z (m := n + 1) (n := n + 2) _ i).trans (by rw [h])⟩

/-- The shift by no strand is the standard map to more strands. -/
theorem shift_zero (h : m ≤ n) :
    shift lam δ z 0 ((Nat.zero_add m).trans_le h) = incl lam δ z h :=
  algHom_ext
    (fun i => by
      rw [shift_g, incl_g]
      exact congrArg (fun j => (g lam δ z (n := n) j : BWMAlgebra R lam δ z n))
        (Fin.ext (Nat.zero_add i)))
    fun i => by
      rw [shift_e, incl_e]
      exact congrArg (e lam δ z (n := n)) (Fin.ext (Nat.zero_add i))

/-- A shift of a shift is a shift. -/
theorem shift_shift (h : k + m ≤ n) (h' : l + n ≤ N) (x : BWMAlgebra R lam δ z m) :
    shift lam δ z l h' (shift lam δ z k h x) = shift lam δ z (l + k) (by omega) x := by
  have e : (shift lam δ z l h').comp (shift lam δ z k h) = shift lam δ z (l + k) (by omega) :=
    algHom_ext (fun i => by simp [Nat.add_assoc]) fun i => by simp [Nat.add_assoc]
  exact DFunLike.congr_fun e x

/-- Elements on the first `m` and on the last `n` of `m + n` strands commute. -/
theorem commute_incl_shift (x : BWMAlgebra R lam δ z m) (y : BWMAlgebra R lam δ z n) :
    Commute (incl lam δ z (Nat.le_add_right m n) x) (shift lam δ z m le_rfl y) := by
  rw [← shift_zero]
  exact commute_shift lam δ z _ _ (Nat.zero_add m).le x y

/-- The image of a braid is shifted as the braid is. -/
theorem shift_ofBraid (h : k + m ≤ n) (β : _root_.Braid.BraidGroup m) :
    shift lam δ z k h (ofBraid lam δ z m β) = ofBraid lam δ z n (Braid.shift k h β) := by
  have e : (Units.map (shift lam δ z k h : _ →* BWMAlgebra R lam δ z n)).comp (ofBraid lam δ z m) =
      (ofBraid lam δ z n).comp (Braid.shift k h) :=
    _root_.Braid.BraidGroup.hom_ext fun i => Units.ext <| by
      simp [ofBraid, Braid.shift, _root_.Braid.BraidGroup.lift_σ]
  exact congrArg Units.val (DFunLike.congr_fun e β)

/-- The product `g (k - 1) * ⋯ * g 1 * g 0` of crossings of `n + 1` strands. -/
abbrev sweep (n k : ℕ) : BWMAlgebra R lam δ z (n + 1) :=
  ofBraid lam δ z (n + 1) (Garside.descRun (σNat (n + 1)) 0 k)

/-- One more crossing. -/
theorem sweep_succ (i : Fin n) :
    sweep lam δ z n (i + 1) = g lam δ z (n := n + 1) i * sweep lam δ z n i := by
  rw [sweep, sweep, Garside.descRun_succ, Nat.zero_add, σNat_val (n := n + 1) i, map_mul,
    Units.val_mul, ofBraid, lift_σ]

/-- The product commutes with the generators of the strands after it. -/
theorem commute_sweep {k : ℕ} (hk : k ≤ n) (i : Fin n) (hi : k < i) :
    Commute (sweep lam δ z n k) (g lam δ z (n := n + 1) i) ∧
      Commute (sweep lam δ z n k) (e lam δ z (n := n + 1) i) := by
  have r := relations lam δ z (n := n + 1)
  induction k with
  | zero => simp [sweep]
  | succ k ih =>
    have hd : 2 ≤ Nat.dist k i := by
      rw [Nat.dist_eq_sub_of_le (by omega)]
      omega
    have h := ih (by omega) (by omega)
    have hk' := sweep_succ lam δ z (⟨k, hk⟩ : Fin n)
    rw [hk']
    exact ⟨Commute.mul_left (r.g_comm_of_dist ⟨k, hk⟩ i hd) h.1,
      Commute.mul_left (r.g_e_comm ⟨k, hk⟩ i hd) h.2⟩

/-- A generator on the left of the product is the next generator on its right. -/
theorem mul_sweep {k : ℕ} (hk : k ≤ n) (i j : Fin n) (hij : (j : ℕ) = i + 1) (hj : (j : ℕ) < k) :
    g lam δ z (n := n + 1) i * sweep lam δ z n k = sweep lam δ z n k * g lam δ z (n := n + 1) j ∧
      e lam δ z (n := n + 1) i * sweep lam δ z n k =
        sweep lam δ z n k * e lam δ z (n := n + 1) j := by
  have r := relations lam δ z (n := n + 1)
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
    · have hk' := sweep_succ lam δ z (⟨k, hk⟩ : Fin n)
      have hd : 2 ≤ Nat.dist i k := by
        rw [Nat.dist_eq_sub_of_le (by omega)]
        omega
      have h1 := ih (by omega) h
      have h2 := r.g_comm_of_dist i ⟨k, hk⟩ hd
      have h3 := r.g_e_comm ⟨k, hk⟩ i (by rwa [Nat.dist_comm])
      rw [hk']
      constructor
      · rw [← mul_assoc, h2, mul_assoc, h1.1, mul_assoc]
      · rw [← mul_assoc, ← h3, mul_assoc, h1.2, mul_assoc]
    · subst h
      have hd : Nat.dist i j = 1 := by
        rw [Nat.dist_eq_sub_of_le (by omega)]
        omega
      have hi : sweep lam δ z n (j + 1) = g lam δ z (n := n + 1) j *
          (g lam δ z (n := n + 1) i * sweep lam δ z n i) := by
        rw [sweep_succ, hij, sweep_succ]
      have hc := commute_sweep lam δ z i.2.le j (by omega)
      rw [hi]
      constructor
      · rw [← mul_assoc, ← mul_assoc, r.braid i j hij.symm]
        simp only [mul_assoc, hc.1.eq]
      · rw [← mul_assoc, ← mul_assoc, r.e_g_g i j hd, ← r.g_g_e j i (by rwa [Nat.dist_comm])]
        simp only [mul_assoc, hc.2.eq]

/-- The shift by one strand is the conjugation with `u = g (n - 1) * ⋯ * g 1 * g 0`: it takes `x` to
`u⁻¹ * x * u`. -/
theorem sweep_mul_shift_one (x : BWMAlgebra R lam δ z n) :
    sweep lam δ z n n * shift lam δ z 1 (Nat.add_comm 1 n).le x =
      incl lam δ z (Nat.le_succ n) x * sweep lam δ z n n := by
  have h (i : Fin (n - 1)) := mul_sweep lam δ z le_rfl
    (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i) ⟨1 + i, by omega⟩ (Nat.add_comm 1 i)
    (by simp only; omega)
  induction x using BWMAlgebra.induction with
  | halg r => rw [AlgHom.commutes, AlgHom.commutes]; exact (Algebra.commutes r _).symm
  | hg i => rw [shift_g, incl_g]; exact (h i).1.symm
  | hginv i =>
    rw [shift_g_inv, incl_g_inv, Units.mul_inv_eq_iff_eq_mul, mul_assoc,
      Units.eq_inv_mul_iff_mul_eq]
    exact (h i).1
  | he i => rw [shift_e, incl_e]; exact (h i).2.symm
  | hadd a b ha hb => rw [map_add, map_add, mul_add, add_mul, ha, hb]
  | hmul a b ha hb => rw [map_mul, map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]

section plusForm

variable (a z : Rˣ) {j : Rˣ} (hj : (j : R) * j = -1)

/-- In the plus form of the algebra the shift by one strand is `BMWAlgebraB.shift`. -/
theorem toPlus_shift (x : BWMAlgebra R (j⁻¹ * a) (-BMWAlgebraB.delta a z) (j⁻¹ * z : Rˣ) n) :
    toPlus a z j hj (n + 1) (shift _ _ _ 1 (Nat.add_comm 1 n).le x) =
      BMWAlgebraB.shift a z n (toPlus a z j hj n x) := by
  have h (i : Fin (n - 1)) : (⟨1 + i, by omega⟩ : Fin (n + 1 - 1)) = BMWAlgebraB.shiftIdx i :=
    Fin.ext (Nat.add_comm 1 i)
  have e : (toPlus a z j hj (n + 1)).comp (shift _ _ _ 1 (Nat.add_comm 1 n).le) =
      (BMWAlgebraB.shift a z n).comp (toPlus a z j hj n) :=
    algHom_ext
      (fun i => by
        simp only [AlgHom.comp_apply, shift_g, toPlus_g, map_smul, BMWAlgebraB.shift_g, h])
      fun i => by simp only [AlgHom.comp_apply, shift_e, toPlus_e, map_neg, BMWAlgebraB.shift_e, h]
  exact DFunLike.congr_fun e x

include hj in
/-- The shift by one strand is injective. -/
theorem shift_one_injective : Function.Injective
    (shift (j⁻¹ * a) (-BMWAlgebraB.delta a z) (j⁻¹ * z : Rˣ) (m := n) 1 (Nat.add_comm 1 n).le) := by
  have e : (toPlus a z j hj (n + 1)).comp (incl _ _ _ (Nat.le_succ n)) =
      (BMWAlgebraB.incl a z (Nat.le_succ n)).comp (toPlus a z j hj n) :=
    algHom_ext
      (fun i => by simp only [AlgHom.comp_apply, incl_g, toPlus_g, map_smul, BMWAlgebraB.incl_g])
      fun i => by simp only [AlgHom.comp_apply, incl_e, toPlus_e, map_neg, BMWAlgebraB.incl_e]
  have hinj : Function.Injective (toPlus a z j hj n) := (plusFormEquiv a z j hj n).injective
  intro x y h
  have h' := congrArg (sweep _ _ _ n n * ·) h
  simp only [sweep_mul_shift_one] at h'
  have h'' := congrArg (toPlus a z j hj (n + 1)) ((Units.mul_left_inj _).1 h')
  have hx := DFunLike.congr_fun e x
  have hy := DFunLike.congr_fun e y
  simp only [AlgHom.comp_apply] at hx hy
  rw [hx, hy] at h''
  exact hinj (BMWAlgebraB.incl_injective a z _ h'')

end plusForm

end Published3.BWMAlgebra.ShiftSanity
