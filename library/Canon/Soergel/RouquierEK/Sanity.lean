import Canon.Soergel.RouquierEK
import Canon.Soergel.Rouquier.Sanity
import Canon.Soergel.CartanRouquier.Sanity
import Canon.Lemmas.Soergel.Normalisation
import Canon.Lemmas.Soergel.Crossing
import Canon.Lemmas.Braid.ExponentSum

/-!
# Tests for the Rouquier complex in the normalisation of Elias and Khovanov

The tests give the complex of the empty word; the complexes of a generator and of its inverse
with their terms, degrees and differentials, the differential of the generator in both ways of
writing its value at `1`; the tensor product formula for a concatenation of words; the
comparison with the complex of Elias and Hogancamp (`Soergel.rouquierEH`), which takes the word
with all letters inverted and shifts the internal degree by the number of inverses minus the
number of generators; the comparison with the complex of Hogancamp and Mellit
(`Soergel.rouquierHM`), which takes the word with all letters inverted and shifts the
homological degree by the same number; the comparison with the complexes of a Coxeter system
(`Soergel.rouquierCartan`) for the symmetric group; the invertibility of the complex of a generator;
the invariance under the relations of the braid group; and the triply graded homology of the two
crossings on two strands, which tells them apart from each other, from the polynomial ring and
from the complex of Hogancamp and Mellit of the same word.
-/

namespace Soergel

open TensorProduct BimoduleComplex

/-! ### The empty word and the letters -/

/-- The Rouquier complex of the empty word is the polynomial ring, in homological degree zero
with zero differential. -/
theorem rouquierEK_nil (k : Type) [CommRing k] (n : ℕ) : rouquierEK k n [] = regular k n :=
  rfl

/-- The two ways of writing the value at `1` of the differential of the complex of a generator
agree: `x_i ⊗ 1 - 1 ⊗ x_(i+1) = 1 ⊗ x_i - x_(i+1) ⊗ 1` in `R ⊗ R` over the polynomials
symmetric in the two variables. -/
theorem unitElement_eq_one_tmul_sub (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    unitElement k n i =
      (1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
          (MvPolynomial.X (lo n i) : MvPolynomial (Fin n) k) -
        (MvPolynomial.X (hi n i) : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
          (1 : MvPolynomial (Fin n) k) := by
  have h1 := tmul_one_eq_one_tmul k n i _ (X_add_X_mem_invariants k n i)
  rw [TensorProduct.add_tmul, TensorProduct.tmul_add (R := invariants k n i)] at h1
  rw [unitElement, sub_eq_sub_iff_add_eq_add, add_comm _ (_ ⊗ₜ[invariants k n i] _), ← h1,
    add_comm]

/-- The complex `F_i = (R → B_i{-1})` of a generator: its differential sends a polynomial `f` of
`R` to `(f ⊗ 1) (1 ⊗ x_i - x_(i+1) ⊗ 1)` and vanishes on `B_i{-1}`. -/
theorem generatorEK_d_apply (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))
    (f : MvPolynomial (Fin n) k)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    (generatorEK k n i).d (f, t) =
      (0, (f ⊗ₜ[invariants k n i] 1) *
        ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
            (MvPolynomial.X (lo n i) : MvPolynomial (Fin n) k) -
          (MvPolynomial.X (hi n i) : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
            (1 : MvPolynomial (Fin n) k))) := by
  change (((0 : ℤ).negOnePow : ℤ) : k) • (negativeEH k n i).d (f, t) = _
  rw [Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul,
    RouquierSanity.negativeEH_d_apply, unitElement_eq_one_tmul_sub]

/-- The terms of the complex `F_i = (R → B_i{-1})` of a generator: the part of bidegree `(a, b)`
consists of the polynomials of degree `a` for `b = -1`, of the part of degree `a + 2` of `R ⊗ R`
(without shift) for `b = 0`, and is zero otherwise. -/
theorem generatorEK_piece (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) (a b : ℤ) :
    (generatorEK k n i).piece a b =
      (if b = -1 then polyPiece k n a else ⊥).prod
        (if b = 0 then soergelPiece k n i (a + 2) else ⊥) := by
  change (negativeEH k n i).piece (a - -1) (b - 0) = _
  rw [RouquierSanity.negativeEH_piece, sub_zero, sub_neg_eq_add, add_sub_cancel_right,
    show a + 1 + 1 = a + 2 by ring]

/-- The complex `F_i⁻¹ = (B_i{1} → R)` of the inverse of a generator: its differential is the
multiplication map on `B_i{1}` and zero on `R`. -/
theorem inverseEK_d_apply (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
    (f : MvPolynomial (Fin n) k) :
    (inverseEK k n i).d (t, f) = (0, mulMap k n i t) := by
  change (((0 : ℤ).negOnePow : ℤ) : k) • (positiveEH k n i).d (t, f) = _
  rw [Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul,
    RouquierSanity.positiveEH_d_apply]

/-- The terms of the complex `F_i⁻¹ = (B_i{1} → R)` of the inverse of a generator: the part of
bidegree `(a, b)` is the part of degree `a` of `R ⊗ R` (without shift) for `b = 0`, the
polynomials of degree `a` for `b = 1`, and zero otherwise. -/
theorem inverseEK_piece (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) (a b : ℤ) :
    (inverseEK k n i).piece a b =
      (if b = 0 then soergelPiece k n i a else ⊥).prod
        (if b = 1 then polyPiece k n a else ⊥) := by
  change (positiveEH k n i).piece (a - 1) (b - 0) = _
  rw [RouquierSanity.positiveEH_piece, sub_zero, sub_add_cancel]

/-- The complexes of the letters are those of Elias and Hogancamp for the inverse letters, with
the internal degree shifted: the generator has the shape `R → B_i` of the negative crossing there
with all degrees lowered by one, and the inverse the shape `B_i → R` of the positive crossing
with all degrees raised by one. -/
theorem generatorEK_eq_shift_negativeEH (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    generatorEK k n i = (negativeEH k n i).shift (-1) 0 ∧
      inverseEK k n i = (positiveEH k n i).shift 1 0 :=
  ⟨rfl, rfl⟩

/-- The Rouquier complex of a word beginning with a generator is `F_i ⊗ F(rest)`, and that of a
word beginning with the inverse of a generator is `F_i⁻¹ ⊗ F(rest)`. -/
theorem rouquierEK_cons (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))
    (w : List (Fin (n - 1) × Bool)) :
    rouquierEK k n ((i, true) :: w) = (generatorEK k n i).tensor (rouquierEK k n w) ∧
      rouquierEK k n ((i, false) :: w) = (inverseEK k n i).tensor (rouquierEK k n w) :=
  ⟨rfl, rfl⟩

/-! ### Concatenation and the comparison with the complex of Elias and Hogancamp -/

/-- The Rouquier complex of a concatenation of two words is the tensor product of their Rouquier
complexes, up to homotopy equivalence. -/
theorem rouquierEK_append_homotopyEquivalent (k : Type) [CommRing k] (n : ℕ)
    (w w' : List (Fin (n - 1) × Bool)) :
    (rouquierEK k n (w ++ w')).HomotopyEquivalent
      ((rouquierEK k n w).tensor (rouquierEK k n w')) := by
  refine HtpyEquiv.homotopyEquivalent ?_
  induction w with
  | nil => exact (HtpyEquiv.leftUnit (M := rouquierEK k n w')).symm
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    cases b
    · exact ((HtpyEquiv.refl (inverseEK k n i)).tensor ih).trans
        (HtpyEquiv.assoc (M := inverseEK k n i) (N := rouquierEK k n w)
          (P := rouquierEK k n w')).symm
    · exact ((HtpyEquiv.refl (generatorEK k n i)).tensor ih).trans
        (HtpyEquiv.assoc (M := generatorEK k n i) (N := rouquierEK k n w)
          (P := rouquierEK k n w')).symm

/-- The complex of Elias and Khovanov is the complex of Elias and Hogancamp of the word with all
letters inverted, with the internal degree raised by the number of inverses of generators in the
word minus the number of generators. -/
theorem rouquierEK_htpyEquiv_shift_rouquierEH (k : Type) [CommRing k] (n : ℕ)
    (w : List (Fin (n - 1) × Bool)) :
    HtpyEquiv (rouquierEK k n w)
      ((rouquierEH k n (w.map fun x => (x.1, !x.2))).shift
        (w.map fun x => if x.2 then (-1 : ℤ) else 1).sum 0) := by
  induction w with
  | nil =>
    have h1 : rouquierEK k n [] = regular k n := rfl
    have h2 : rouquierEH k n [] = regular k n := rfl
    rw [List.map_nil, List.map_nil, List.sum_nil, h1, h2]
    exact (HtpyEquiv.shift_zero _).symm
  | cons x w ih =>
    obtain ⟨i, e⟩ := x
    cases e
    · have h1 : rouquierEK k n ((i, false) :: w) =
          ((positiveEH k n i).shift 1 0).tensor (rouquierEK k n w) := rfl
      have h2 : rouquierEH k n (((i, false) :: w).map fun x => (x.1, !x.2)) =
          (positiveEH k n i).tensor (rouquierEH k n (w.map fun x => (x.1, !x.2))) := rfl
      have h3 : (((i, false) :: w).map fun x => if x.2 then (-1 : ℤ) else 1).sum =
          1 + (w.map fun x => if x.2 then (-1 : ℤ) else 1).sum := rfl
      rw [h1, h2, h3]
      exact (HtpyEquiv.tensor (HtpyEquiv.refl _) ih).trans
        (HtpyEquiv.shift_tensor_shift _ _ _ _ _ _ (add_comm _ _) (add_zero _))
    · have h1 : rouquierEK k n ((i, true) :: w) =
          ((negativeEH k n i).shift (-1) 0).tensor (rouquierEK k n w) := rfl
      have h2 : rouquierEH k n (((i, true) :: w).map fun x => (x.1, !x.2)) =
          (negativeEH k n i).tensor (rouquierEH k n (w.map fun x => (x.1, !x.2))) := rfl
      have h3 : (((i, true) :: w).map fun x => if x.2 then (-1 : ℤ) else 1).sum =
          -1 + (w.map fun x => if x.2 then (-1 : ℤ) else 1).sum := rfl
      rw [h1, h2, h3]
      exact (HtpyEquiv.tensor (HtpyEquiv.refl _) ih).trans
        (HtpyEquiv.shift_tensor_shift _ _ _ _ _ _ (add_comm _ _) (add_zero _))

/-- The comparison with the complex of Elias and Hogancamp, as a homotopy equivalence of
complexes of graded bimodules. -/
theorem rouquierEK_homotopyEquivalent_shift_rouquierEH (k : Type) [CommRing k] (n : ℕ)
    (w : List (Fin (n - 1) × Bool)) :
    (rouquierEK k n w).HomotopyEquivalent
      ((rouquierEH k n (w.map fun x => (x.1, !x.2))).shift
        (w.map fun x => if x.2 then (-1 : ℤ) else 1).sum 0) :=
  (rouquierEK_htpyEquiv_shift_rouquierEH k n w).homotopyEquivalent

/-- The comparison with the complex of Hogancamp and Mellit: the complex of Elias and Khovanov
is their complex of the word with all letters inverted, with the homological degree raised by
the number of inverses of generators in the word minus the number of generators. For one
generator this reads `(R → B_i{-1}) ≃ T⁻¹ (R → B_i(1))`, with `R` in homological degree `-1` on
the left and in homological degree zero inside the shift on the right. -/
theorem rouquierEK_homotopyEquivalent_shift_rouquierHM (k : Type) [CommRing k] (n : ℕ)
    (w : List (Fin (n - 1) × Bool)) :
    (rouquierEK k n w).HomotopyEquivalent
      ((rouquierHM k n (w.map fun x => (x.1, !x.2))).shift 0
        (w.map fun x => if x.2 then (-1 : ℤ) else 1).sum) := by
  have hs : ((w.map fun x => (x.1, !x.2)).map fun x => if x.2 then (1 : ℤ) else -1).sum =
      (w.map fun x => if x.2 then (-1 : ℤ) else 1).sum := by
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    obtain ⟨i, b⟩ := x
    cases b <;> rfl
  have e1 := rouquierEK_htpyEquiv_shift_rouquierEH k n w
  have e2 := rouquierHM_htpyEquiv_shift_rouquierEH k n (w.map fun x => (x.1, !x.2))
  rw [hs] at e2
  exact (e1.trans ((HtpyEquiv.shift_shift _ _ _ _ _ (add_zero _) (neg_add_cancel _)).symm.trans
    (e2.shift 0 _).symm)).homotopyEquivalent

/-- The comparison with the complexes of a Coxeter system (`Soergel.rouquierCartan`): for the
symmetric group that permutes the coordinates of `kᵐ⁺¹`, with the coroots `e_i - e_(i+1)` and the
roots `x_i - x_(i+1)`, the complex of Elias and Khovanov of a word is that of the word with all
letters inverted, with the internal degree raised by the number of inverses of generators in the
word minus the number of generators. -/
theorem exists_rouquierEK_homotopyEquivalent_shift_rouquierCartan (k : Type) [Field k] [CharZero k]
    (m : ℕ) :
    ∃ P : (CoxeterMatrix.A m).Realization k (Fin (m + 1) → k),
      (∀ i, P.coroot i = Pi.single i.castSucc 1 - Pi.single i.succ 1) ∧
      (∀ i v, P.root i v = v i.castSucc - v i.succ) ∧
      ∀ w : List (Fin m × Bool), (rouquierEK k (m + 1) w).HomotopyEquivalent
        ((rouquierCartan k P (w.map fun x => (x.1, !x.2))).shift
          (w.map fun x => if x.2 then (-1 : ℤ) else 1).sum 0) := by
  obtain ⟨P, hc, hr, h⟩ :=
    CartanRouquierTests.exists_rouquierCartan_homotopyEquivalent_rouquierEH k m
  exact ⟨P, hc, hr, fun w => ((rouquierEK_htpyEquiv_shift_rouquierEH k (m + 1) w).trans
    ((htpyEquiv_iff_homotopyEquivalent.2 (h _)).symm.shift _ _)).homotopyEquivalent⟩

/-! ### Invertibility and the relations of the braid group -/

/-- The complexes of a generator and of its inverse are inverse to each other up to homotopy:
`F_i ⊗ F_i⁻¹ ≃ R` and `F_i⁻¹ ⊗ F_i ≃ R`. -/
theorem rouquierEK_letters_homotopyEquivalent (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    ((generatorEK k n i).tensor (inverseEK k n i)).HomotopyEquivalent (regular k n) ∧
      ((inverseEK k n i).tensor (generatorEK k n i)).HomotopyEquivalent (regular k n) :=
  ⟨(((HtpyEquiv.shift_tensor_shift (negativeEH k n i) (positiveEH k n i) (-1) 0 1 0 (e := 0)
      (f := 0) (by norm_num) (by norm_num)).trans (HtpyEquiv.shift_zero _)).trans
      (htpyEquiv_negativeEH_tensor_positiveEH k n i)).homotopyEquivalent,
    (((HtpyEquiv.shift_tensor_shift (positiveEH k n i) (negativeEH k n i) 1 0 (-1) 0 (e := 0)
      (f := 0) (by norm_num) (by norm_num)).trans (HtpyEquiv.shift_zero _)).trans
      (htpyEquiv_positiveEH_tensor_negativeEH k n i)).homotopyEquivalent⟩

namespace RouquierEKSanity

/-- Inverting all letters of two words of the same braid gives two words of the same braid. -/
theorem mk_map_not_eq_of_mk_eq {n : ℕ} {w w' : List (Fin (n - 1) × Bool)}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w')) :
    Braid.BraidGroup.mk n (FreeGroup.mk (w.map fun x => (x.1, !x.2))) =
      Braid.BraidGroup.mk n (FreeGroup.mk (w'.map fun x => (x.1, !x.2))) := by
  have hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val →
      (Braid.BraidGroup.σ i)⁻¹ * (Braid.BraidGroup.σ j)⁻¹ =
        (Braid.BraidGroup.σ j)⁻¹ * (Braid.BraidGroup.σ i)⁻¹ := fun i j hij => by
    rw [← mul_inv_rev, ← mul_inv_rev, Braid.BraidGroup.σ_comm hij]
  have hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val →
      (Braid.BraidGroup.σ i)⁻¹ * (Braid.BraidGroup.σ j)⁻¹ * (Braid.BraidGroup.σ i)⁻¹ =
        (Braid.BraidGroup.σ j)⁻¹ * (Braid.BraidGroup.σ i)⁻¹ * (Braid.BraidGroup.σ j)⁻¹ :=
    fun i j hij => by
      have h1 := congrArg Inv.inv (Braid.BraidGroup.σ_braid hij)
      simpa [mul_inv_rev, mul_assoc] using h1
  have key : ∀ v : List (Fin (n - 1) × Bool),
      Braid.BraidGroup.lift (fun i => (Braid.BraidGroup.σ i)⁻¹) hcomm hbraid
          (Braid.BraidGroup.mk n (FreeGroup.mk v)) =
        Braid.BraidGroup.mk n (FreeGroup.mk (v.map fun x => (x.1, !x.2))) := by
    intro v
    rw [Braid.BraidGroup.lift_mk, Braid.BraidGroup.mk_eq_lift, FreeGroup.lift_mk,
      FreeGroup.lift_mk, List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    obtain ⟨i, b⟩ := x
    cases b <;> simp
  rw [← key w, ← key w', h]

/-- The number of inverses of generators minus the number of generators is the same for two
words of the same braid. -/
theorem sum_letters_eq_of_mk_eq {n : ℕ} {w w' : List (Fin (n - 1) × Bool)}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w')) :
    (w.map fun x => if x.2 then (-1 : ℤ) else 1).sum =
      (w'.map fun x => if x.2 then (-1 : ℤ) else 1).sum := by
  have key : ∀ v : List (Fin (n - 1) × Bool),
      (v.map fun x => if x.2 then (-1 : ℤ) else 1).sum =
        -Multiplicative.toAdd (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk v))) := by
    intro v
    rw [Braid.BraidGroup.toAdd_exponentSum_mk]
    induction v with
    | nil => simp
    | cons x v ih =>
      obtain ⟨i, b⟩ := x
      cases b
      · simp only [List.map_cons, List.sum_cons, ih, List.countP_cons]
        simp
        ring
      · simp only [List.map_cons, List.sum_cons, ih, List.countP_cons]
        simp
        ring
  rw [key w, key w', h]

end RouquierEKSanity

/-- Rouquier's theorem in the normalisation of Elias and Khovanov: two words that represent the
same element of the braid group have homotopy equivalent Rouquier complexes. In particular the
complexes of the generators satisfy the braid relations up to homotopy equivalence. -/
theorem rouquierEK_homotopyEquivalent_of_mk_eq (k : Type) [CommRing k] (n : ℕ)
    (w w' : List (Fin (n - 1) × Bool))
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w')) :
    (rouquierEK k n w).HomotopyEquivalent (rouquierEK k n w') := by
  have e1 := rouquierEK_htpyEquiv_shift_rouquierEH k n w
  have e2 := rouquierEK_htpyEquiv_shift_rouquierEH k n w'
  rw [← RouquierEKSanity.sum_letters_eq_of_mk_eq h] at e2
  exact ((e1.trans ((rouquierEH_htpyEquiv_of_mk_eq k n _ _ (RouquierEKSanity.mk_map_not_eq_of_mk_eq h)).shift
    _ _)).trans e2.symm).homotopyEquivalent

/-- The braid relation for the complexes of two adjacent generators, and the commutation of the
complexes of two distant generators, up to homotopy equivalence. -/
theorem rouquierEK_braid_relations (k : Type) [CommRing k] (n : ℕ) (i j : Fin (n - 1)) :
    (i.val + 1 = j.val → (rouquierEK k n [(i, true), (j, true), (i, true)]).HomotopyEquivalent
        (rouquierEK k n [(j, true), (i, true), (j, true)])) ∧
      (i.val + 2 ≤ j.val → (rouquierEK k n [(i, true), (j, true)]).HomotopyEquivalent
        (rouquierEK k n [(j, true), (i, true)])) := by
  refine ⟨fun hij => rouquierEK_homotopyEquivalent_of_mk_eq k n _ _ ?_,
    fun hij => rouquierEK_homotopyEquivalent_of_mk_eq k n _ _ ?_⟩
  · have h := Braid.BraidGroup.σ_braid hij
    simpa [Braid.BraidGroup.mk_eq_lift, FreeGroup.lift_mk, mul_assoc] using h
  · have h := Braid.BraidGroup.σ_comm hij
    simpa [Braid.BraidGroup.mk_eq_lift, FreeGroup.lift_mk] using h

/-! ### Triply graded homology on two strands -/

/-- The triply graded homology of the Rouquier complexes of the two crossings on two strands:
for the generator `T_1` it has rank one in homological degree zero, Hochschild degrees one and
two and the even internal degrees `a ≥ -2 - 2 j`; for `T_1⁻¹` it has rank one in homological
degree one, Hochschild degrees zero and one and the even internal degrees `a ≥ -2 j`; both
vanish in all other tridegrees. -/
theorem finrank_HHH_rouquierEK_crossing (k : Type) [CommRing k] [Nontrivial k] (a j b : ℤ) :
    Module.finrank k (HHH (rouquierEK k 2 [(0, true)]) a j b) =
        (if b = 0 ∧ (j = 1 ∨ j = 2) ∧ 0 ≤ a + 2 + 2 * j ∧ Even a then 1 else 0) ∧
      Module.finrank k (HHH (rouquierEK k 2 [(0, false)]) a j b) =
        (if b = 1 ∧ (j = 0 ∨ j = 1) ∧ 0 ≤ a + 2 * j ∧ Even a then 1 else 0) := by
  constructor
  · have h1 : rouquierEK k 2 [(0, true)] =
        ((negativeEH k 2 0).shift (-1) 0).tensor (regular k 2) := rfl
    have h2 : (negativeEH k 2 0).tensor (regular k 2) = rouquierEH k 2 [(0, false)] := rfl
    rw [h1, (HtpyEquiv.homotopyEquivalent
        ⟨HtpyData.shiftTensor (negativeEH k 2 0) (regular k 2) (-1) 0⟩).finrank_HHH_eq a j b,
      Crossing.finrank_HHH_shift, h2, Crossing.finrank_HHH_rouquierEH_inverse_crossing]
    have hpar : Odd (a + 1) ↔ Even a := by
      rw [Int.odd_iff, Int.even_iff]
      omega
    refine if_congr ?_ rfl rfl
    rw [sub_zero, sub_neg_eq_add, hpar, show a + 1 + 1 + 2 * j = a + 2 + 2 * j by ring]
  · have h1 : rouquierEK k 2 [(0, false)] =
        ((positiveEH k 2 0).shift 1 0).tensor (regular k 2) := rfl
    have h2 : (positiveEH k 2 0).tensor (regular k 2) = rouquierEH k 2 [(0, true)] := rfl
    rw [h1, (HtpyEquiv.homotopyEquivalent
        ⟨HtpyData.shiftTensor (positiveEH k 2 0) (regular k 2) 1 0⟩).finrank_HHH_eq a j b,
      Crossing.finrank_HHH_shift, h2, Crossing.finrank_HHH_rouquierEH_crossing]
    have hpar : Odd (a - 1) ↔ Even a := by
      rw [Int.odd_iff, Int.even_iff]
      omega
    refine if_congr ?_ rfl rfl
    rw [sub_zero, sub_add_cancel, hpar]

/-- The Rouquier complexes of a generator and of its inverse are not homotopy equivalent, and
neither is homotopy equivalent to the polynomial ring: the triply graded homologies differ in
the tridegrees `T` and `1`. -/
theorem not_homotopyEquivalent_rouquierEK_crossing (k : Type) [CommRing k] [Nontrivial k] :
    ¬ (rouquierEK k 2 [(0, true)]).HomotopyEquivalent (rouquierEK k 2 [(0, false)]) ∧
      ¬ (rouquierEK k 2 [(0, true)]).HomotopyEquivalent (regular k 2) ∧
      ¬ (rouquierEK k 2 [(0, false)]).HomotopyEquivalent (regular k 2) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h0 := h.finrank_HHH_eq 0 0 1
    rw [(finrank_HHH_rouquierEK_crossing k 0 0 1).1,
      (finrank_HHH_rouquierEK_crossing k 0 0 1).2] at h0
    norm_num at h0
  · have h0 := h.finrank_HHH_eq 0 0 0
    rw [(finrank_HHH_rouquierEK_crossing k 0 0 0).1, HHH.finrank_regular_eq] at h0
    norm_num [Nat.multichoose] at h0
  · have h0 := h.finrank_HHH_eq 0 0 0
    rw [(finrank_HHH_rouquierEK_crossing k 0 0 0).2, HHH.finrank_regular_eq] at h0
    norm_num [Nat.multichoose] at h0

/-- The normalisation of Elias and Khovanov is not that of Hogancamp and Mellit: on two strands
the complex of Hogancamp and Mellit of the generator is homotopy equivalent neither to the
complex of Elias and Khovanov of the generator, whose homology lies in other Hochschild degrees,
nor to that of the inverse of the generator, whose homology lies in homological degree one. The
two agree only after the letters are inverted and the homological degree is shifted. -/
theorem not_homotopyEquivalent_rouquierEK_rouquierHM (k : Type) [CommRing k] [Nontrivial k] :
    ¬ (rouquierEK k 2 [(0, true)]).HomotopyEquivalent (rouquierHM k 2 [(0, true)]) ∧
      ¬ (rouquierEK k 2 [(0, false)]).HomotopyEquivalent (rouquierHM k 2 [(0, true)]) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h0 := h.finrank_HHH_eq 0 0 0
    rw [(finrank_HHH_rouquierEK_crossing k 0 0 0).1,
      Crossing.finrank_HHH_rouquierHM_crossing] at h0
    norm_num at h0
  · have h0 := h.finrank_HHH_eq 0 0 0
    rw [(finrank_HHH_rouquierEK_crossing k 0 0 0).2,
      Crossing.finrank_HHH_rouquierHM_crossing] at h0
    norm_num at h0

end Soergel
