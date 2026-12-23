import Canon.Published2.QuantumTorus.Frobenius
import Canon.Skein.ChekhovFock.Frobenius
import Canon.Lemmas.Skein.ChekhovFock
import Canon.Lemmas.Skein.QuantumTorusCentralGenerators
import Canon.Lemmas.Skein.QuantumTorusLattice
import Canon.Lemmas.Skein.QuantumTorusRankTwo
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests of the Frobenius homomorphism of a quantum torus

* Values: `e a` goes to `e (N • a)`, which is the power `e a ^ N` for a skew-symmetric form; in
  the quantum torus with the generators `l`, `m` and `l * m = A ^ 2 • (m * l)` they go to `l ^ N`
  and `m ^ N`.
* Properties: on a lattice with a basis it is the only algebra map sending the generators to their
  `N`-th powers; it is injective for `N ≥ 1`; its image is central when `q ^ (2 * N) = 1`.
* The library's neighbour: for the form of a triangulated surface it is the Frobenius homomorphism
  of the Chekhov–Fock algebra.
* What fails: the source algebra cannot have the parameter `q` instead of `q ^ N ^ 2`.
-/

namespace Published2.QuantumTorus.FrobeniusSanity

open Skein Skein.QuantumTorus

variable {R : Type*} [CommRing R] {Λ : Type*} [AddCommGroup Λ] (q : Rˣ) (ω : Λ →+ Λ →+ ℤ)

/-! ### Values -/

/-- The Frobenius homomorphism sends `e a` to `e (N • a)`. -/
theorem frobenius_e (N : ℕ) (a : Λ) :
    frobenius q ω N (e (R := R) (q ^ N ^ 2) ω a) = e q ω (N • a) :=
  lift_e _ _ _ a

/-- For a form with `ω a a = 0` the powers of a basis element are basis elements. -/
theorem e_pow (a : Λ) (h : ω a a = 0) (N : ℕ) : e (R := R) q ω a ^ N = e q ω (N • a) := by
  induction N with
  | zero => rw [pow_zero, zero_smul, e_zero]
  | succ N ih => rw [pow_succ, ih, e_mul_e, map_nsmul, AddMonoidHom.nsmul_apply, h, smul_zero,
      zpow_zero, Units.val_one, one_smul, succ_nsmul]

/-- For a form with `ω a a = 0`, such as a skew-symmetric one, the Frobenius homomorphism sends
`e a` to the power `e a ^ N`. -/
theorem frobenius_e_eq_pow (N : ℕ) (a : Λ) (h : ω a a = 0) :
    frobenius q ω N (e (R := R) (q ^ N ^ 2) ω a) = e q ω a ^ N := by
  rw [frobenius_e, e_pow q ω a h]

/-- In the quantum torus with the generators `l = e (1, 0)` and `m = e (0, 1)`, which satisfy
`l * m = A ^ 2 • (m * l)`, the Frobenius homomorphism sends `l` to `l ^ 3` and `m` to `m ^ 3`. -/
theorem frobenius_l_and_m (A : Rˣ) :
    frobenius A detForm 3 (e (R := R) (A ^ 3 ^ 2) detForm (1, 0)) = e A detForm (1, 0) ^ 3 ∧
      frobenius A detForm 3 (e (R := R) (A ^ 3 ^ 2) detForm (0, 1)) = e A detForm (0, 1) ^ 3 :=
  ⟨frobenius_e_eq_pow A detForm 3 _ (detForm_self _),
    frobenius_e_eq_pow A detForm 3 _ (detForm_self _)⟩

/-- For `N = 0`, which the sources exclude, every basis element goes to `1`. -/
theorem frobenius_zero_e (a : Λ) : frobenius q ω 0 (e (R := R) (q ^ 0 ^ 2) ω a) = 1 := by
  rw [frobenius_e, zero_smul, e_zero]

/-! ### Properties -/

/-- For a lattice with a finite basis `b` and a skew-symmetric form, the Frobenius homomorphism is
the only algebra map sending the generator `e (b i)` of every basis vector to its `N`-th power. -/
theorem eq_frobenius_of_basis {ι : Type*} (b : Module.Basis ι ℤ Λ) (hω : ∀ a, ω a a = 0) (N : ℕ)
    (φ : Skein.QuantumTorus R (q ^ N ^ 2) ω →ₐ[R] Skein.QuantumTorus R q ω)
    (h : ∀ i, φ (e (q ^ N ^ 2) ω (b i)) = e q ω (b i) ^ N) : φ = frobenius q ω N := by
  have hmul (a c : Λ) : e (R := R) (q ^ N ^ 2) ω (a + c) =
      (((q ^ N ^ 2) ^ (-ω a c) : Rˣ) : R) • (e (q ^ N ^ 2) ω a * e (q ^ N ^ 2) ω c) := by
    rw [e_mul_e, zpow_smul_zpow_smul, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
  have hneg (a : Λ) (ha : φ (e (q ^ N ^ 2) ω a) = frobenius q ω N (e (q ^ N ^ 2) ω a)) :
      φ (e (q ^ N ^ 2) ω (-a)) = frobenius q ω N (e (q ^ N ^ 2) ω (-a)) := by
    have h1 : e (R := R) (q ^ N ^ 2) ω (-a) * e (q ^ N ^ 2) ω a = 1 := by
      rw [e_neg_mul_e, hω, neg_zero, zpow_zero, Units.val_one, one_smul]
    have h2 : e (R := R) (q ^ N ^ 2) ω a * e (q ^ N ^ 2) ω (-a) = 1 := by
      rw [e_mul_e_neg, hω, neg_zero, zpow_zero, Units.val_one, one_smul]
    have h3 : φ (e (q ^ N ^ 2) ω (-a)) * φ (e (q ^ N ^ 2) ω a) = 1 := by
      rw [← map_mul, h1, map_one]
    have h4 : frobenius q ω N (e (q ^ N ^ 2) ω a) * frobenius q ω N (e (q ^ N ^ 2) ω (-a)) = 1 := by
      rw [← map_mul, h2, map_one]
    exact left_inv_eq_right_inv h3 (ha ▸ h4)
  refine algHom_ext fun a => ?_
  have key : a ∈ Submodule.span ℤ (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
  refine Submodule.span_induction (p := fun a _ => φ (e (q ^ N ^ 2) ω a) =
    frobenius q ω N (e (q ^ N ^ 2) ω a)) ?_ ?_ ?_ ?_ key
  · rintro _ ⟨i, rfl⟩
    rw [h, frobenius_e_eq_pow q ω N _ (hω _)]
  · rw [e_zero, map_one, map_one]
  · intro a c _ _ ha hc
    rw [hmul, map_smul, map_smul, map_mul, map_mul, ha, hc]
  · intro n a _ ha
    have hnat (m : ℕ) :
        φ (e (q ^ N ^ 2) ω (m • a)) = frobenius q ω N (e (q ^ N ^ 2) ω (m • a)) := by
      rw [← e_pow _ _ a (hω a), map_pow, map_pow, ha]
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [natCast_zsmul]; exact hnat m
    · rw [neg_smul, natCast_zsmul]; exact hneg _ (hnat m)

/-- On a group without torsion the Frobenius homomorphism is injective for `N ≥ 1`. -/
theorem frobenius_injective [IsAddTorsionFree Λ] (N : ℕ) (hN : N ≠ 0) :
    Function.Injective (frobenius (R := R) q ω N) :=
  injective_of_forall_e (frobenius (R := R) q ω N).toLinearMap (fun a => N • a)
    (nsmul_right_injective hN) (fun a => frobenius_e q ω N a)

/-- For a skew-symmetric form and a parameter with `q ^ (2 * N) = 1` the image of the Frobenius
homomorphism lies in the centre. -/
theorem frobenius_mem_center (hω : ∀ a b, ω b a = -ω a b) (N : ℕ) (hq : q ^ (2 * N) = 1)
    (x : Skein.QuantumTorus R (q ^ N ^ 2) ω) :
    frobenius q ω N x ∈ Subalgebra.center R (Skein.QuantumTorus R q ω) := by
  have he (a : Λ) : frobenius q ω N (e (R := R) (q ^ N ^ 2) ω a) ∈
      Subalgebra.center R (Skein.QuantumTorus R q ω) := by
    rw [frobenius_e, e_mem_center_iff]
    intro b
    have h1 : ω (N • a) b - ω b (N • a) = ((2 * N : ℕ) : ℤ) * ω a b := by
      rw [hω (N • a) b, map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
      push_cast
      ring
    rw [h1, zpow_mul, zpow_natCast, hq, one_zpow]
  have hx : x ∈ Submodule.span R (Set.range (e (R := R) (q ^ N ^ 2) ω)) := by
    rw [span_e]; exact Submodule.mem_top
  refine Submodule.span_induction (p := fun x _ => frobenius q ω N x ∈
    Subalgebra.center R (Skein.QuantumTorus R q ω)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, rfl⟩
    exact he a
  · rw [map_zero]; exact Subalgebra.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]; exact Subalgebra.add_mem _ hx hy
  · intro r x _ hx
    rw [map_smul]; exact Subalgebra.smul_mem _ hx r

/-! ### The Chekhov–Fock algebra -/

/-- For the edge form of a triangulated surface the Frobenius homomorphism is the one of the
Chekhov–Fock algebra. -/
theorem frobenius_edgeForm {F E : Type*} [Fintype F] (side : F → Fin 3 → E) (N : ℕ) :
    frobenius q (Surface.edgeForm side) N = Skein.ChekhovFock.frobenius (R := R) q side N :=
  rfl

/-! ### What fails -/

/-- The source algebra has the parameter `q ^ N ^ 2` and not `q`: for the rational parameter `2`
no algebra map from the quantum torus of rank two to itself sends every `e a` to `e (2 • a)`. -/
theorem not_exists_algHom_same_parameter (q : ℚˣ) (hq : (q : ℚ) = 2) :
    ¬ ∃ φ : Skein.QuantumTorus ℚ q detForm →ₐ[ℚ] Skein.QuantumTorus ℚ q detForm,
      ∀ a, φ (e q detForm a) = e q detForm (2 • a) := by
  rintro ⟨φ, h⟩
  have h1 : φ (e q detForm (1, 0) * e q detForm (0, 1)) =
      φ (((q ^ detForm (1, 0) (0, 1) : ℚˣ) : ℚ) • e q detForm ((1, 0) + (0, 1))) := by
    rw [e_mul_e]
  rw [map_mul, map_smul, h, h, h, e_mul_e, ← smul_add] at h1
  have h2 := smul_e_injective (R := ℚ) (q := q) (ω := detForm) (2 • ((1, 0) + (0, 1))) h1
  have h3 : detForm (2 • ((1, 0) : ℤ × ℤ)) (2 • ((0, 1) : ℤ × ℤ)) = 4 := by decide
  have h4 : detForm ((1, 0) : ℤ × ℤ) ((0, 1) : ℤ × ℤ) = 1 := by decide
  rw [h3, h4] at h2
  norm_num [hq, Units.val_zpow_eq_zpow_val] at h2

end Published2.QuantumTorus.FrobeniusSanity
