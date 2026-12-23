import Canon.Lemmas.Soergel.TwoStrandTorus
import Canon.Lemmas.Soergel.TwoStrandUnknot
import Canon.Published3.Soergel.Parity

/-!
# Tests for parity complexes

* homotopy equivalent complexes have the same parity, and a homological shift changes it;
* even complexes: the polynomial ring, which is not odd, and the torus links on two strands;
* an odd complex: a negative crossing on two strands;
* the sum of the polynomial ring and its shift by one homological degree is not parity.
-/

namespace Published3.ParitySanity

open Soergel BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- Homotopy equivalent complexes have the same parity. -/
theorem isParityComplex_congr {M N : BimoduleComplex k n} (h : M.HomotopyEquivalent N) {r : ZMod 2}
    (hM : IsParityComplex M r) : IsParityComplex N r := fun a j b hb => by
  have := hM a j b hb
  obtain ⟨e⟩ := h.nonempty_linearEquiv_HHH a j b
  exact e.symm.injective.subsingleton

/-- A shift by `b` homological degrees adds `b` to the parity. -/
theorem isParityComplex_shift (M : BimoduleComplex k n) {r : ZMod 2} (hM : IsParityComplex M r)
    (a b : ℤ) : IsParityComplex (M.shift a b) (r + b) := fun p j q hq => by
  have := hM (p - a) j (q - b) fun h => hq (by rw [← h, Int.cast_sub, sub_add_cancel])
  obtain ⟨e⟩ := Crossing.HHH_shift_nonempty_linearEquiv M a b p j q
  exact e.injective.subsingleton

/-- The even and the odd complexes. -/
theorem isParityComplex_iff (M : BimoduleComplex k n) :
    (IsParityComplex M 0 ↔ ∀ a j b : ℤ, Odd b → Subsingleton (HHH M a j b)) ∧
      (IsParityComplex M 1 ↔ ∀ a j b : ℤ, Even b → Subsingleton (HHH M a j b)) := by
  have h0 : ∀ b : ℤ, (b : ZMod 2) ≠ 0 ↔ Odd b := fun b => by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.not_even_iff_odd, even_iff_two_dvd]
    rfl
  have h1 : ∀ b : ℤ, (b : ZMod 2) ≠ 1 ↔ Even b := fun b => by
    rw [← Int.not_odd_iff_even, ← h0]
    generalize (b : ZMod 2) = c
    decide +revert
  exact ⟨forall₃_congr fun _ _ b => imp_congr_left (h0 b),
    forall₃_congr fun _ _ b => imp_congr_left (h1 b)⟩

/-- The polynomial ring is even and not odd. -/
theorem isParityComplex_regular [Nontrivial k] :
    IsParityComplex (regular k n) 0 ∧ ¬ IsParityComplex (regular k n) 1 := by
  refine ⟨fun a j b hb => HHH.regular_subsingleton k n a j ?_, fun h => ?_⟩
  · rintro rfl
    exact hb Int.cast_zero
  · have h1 := h 0 0 0 (by decide)
    have h2 := HHH.finrank_regular k n 0 0
    have h3 := Module.finrank_zero_of_subsingleton (R := k) (M := HHH (regular k n) 0 0 0)
    simp_all

/-- The torus links on two strands are even. -/
theorem isParityComplex_replicate [Nontrivial k] (m : ℕ) :
    IsParityComplex (rouquierHM k 2 (List.replicate m (0, true))) 0 := by
  refine (isParityComplex_iff _).1.mpr fun a j b hb => ?_
  have h1 := TwoStrand.free_HHH_rouquierHM_replicate k m a j b
  have h2 := TwoStrand.finite_HHH_rouquierHM_replicate k m a j b
  refine (Module.finrank_eq_zero_iff_of_free k _).mp ?_
  have h : ∀ (r : ℕ) (a j c : ℤ), Odd c → Module.finrank k (HHH (regular k r) a j c) = 0 :=
    fun r a j c hc => by
      have := HHH.regular_subsingleton k r a j (b := c) (by rintro rfl; simp at hc)
      exact Module.finrank_zero_of_subsingleton
  have h' : ∀ l : ℤ, Odd (b + 2 * l) := fun l => hb.add_even (even_two_mul l)
  obtain _ | m := m
  · exact h 2 a j b hb
  obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [TwoStrand.finrank_HHH_rouquierHM_replicate_odd]
    simp only [h _ _ _ _ (h' _), h _ _ _ _ ((h' _).add_even even_two), Finset.sum_const_zero,
      add_zero]
  · rw [TwoStrand.finrank_HHH_rouquierHM_replicate_even]
    simp only [h _ _ _ _ (h' _), h _ _ _ _ ((h' _).add_even even_two), Finset.sum_const_zero,
      add_zero]

/-- In the normalisation of Hogancamp and Mellit a negative crossing on two strands is odd and not
even: its homology is in the Hochschild degrees `1` and `2`. -/
theorem isParityComplex_negativeHM [Nontrivial k] :
    IsParityComplex (negativeHM k 2 0) 1 ∧ ¬ IsParityComplex (negativeHM k 2 0) 0 := by
  refine ⟨fun _ _ _ hb => Crossing.HHH_negativeHM_subsingleton k fun h =>
    hb (by rw [h.1, Int.cast_one]), fun h => ?_⟩
  have := h 0 1 1 (by decide)
  have h1 := Crossing.finrank_HHH_negativeHM k 0 1 1
  rw [Module.finrank_zero_of_subsingleton, if_pos (by decide)] at h1
  exact zero_ne_one h1

/-- The sum of the polynomial ring and of its shift by one homological degree. -/
noncomputable def twoDegrees (k : Type) [CommRing k] (n : ℕ) : BimoduleComplex k n :=
  cone (regular k n) ((regular k n).shift 0 1) 0
    ⟨fun _ => by simp, fun _ => by simp, fun _ _ _ _ => zero_mem _⟩ (by simp)

/-- The differential of this sum is zero. -/
theorem twoDegrees_d (k : Type) [CommRing k] (n : ℕ) : (twoDegrees k n).d = 0 :=
  LinearMap.ext fun m => Prod.ext rfl ((zero_add _).trans
    (LinearMap.congr_fun (shift_d_eq_zero (regular k n) 0 1 rfl) m.2))

/-- This sum is not parity. -/
theorem not_isParityComplex_twoDegrees [Nontrivial k] (r : ZMod 2) :
    ¬ IsParityComplex (twoDegrees k n) r := by
  intro h
  have key : ∀ (b : ℤ) (m : (twoDegrees k n).carrier), m ≠ 0 → m ∈ (twoDegrees k n).center 0 b →
      (b : ZMod 2) = r := fun b m hm hb => by
    by_contra hr
    have := h 0 0 b hr
    have e := (HHH.equivOfD (twoDegrees k n) (twoDegrees_d k n) 0 0 b).trans
      ((twoDegrees k n).hochschildCohomologyZeroEquiv 0 b)
    have := e.symm.injective.subsingleton
    exact hm (congrArg Subtype.val (Subsingleton.elim
      (⟨m, hb⟩ : (twoDegrees k n).center 0 b) 0))
  have h1 : (1 : MvPolynomial (Fin n) k) ∈ (regular k n).piece 0 0 := by
    rw [regular_piece_zero]
    exact one_mem_polyPiece k n
  have h0 := key 0 ((1 : MvPolynomial (Fin n) k), (0 : MvPolynomial (Fin n) k))
    (fun h => one_ne_zero (α := MvPolynomial (Fin n) k) (congrArg Prod.fst h))
    ((twoDegrees k n).mem_center.mpr ⟨⟨h1, zero_mem _⟩, fun _ => rfl⟩)
  have h2 := key 1 ((0 : MvPolynomial (Fin n) k), (1 : MvPolynomial (Fin n) k))
    (fun h => one_ne_zero (α := MvPolynomial (Fin n) k) (congrArg Prod.snd h))
    ((twoDegrees k n).mem_center.mpr ⟨⟨zero_mem _, h1⟩, fun _ => rfl⟩)
  exact absurd (h0.trans h2.symm) (by decide)

end Published3.ParitySanity
