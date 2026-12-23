/-
Tests for the antiinvolution `ρ` of the quantum group.
-/
import Canon.QuantumGroup.UqAntiInvolution
import Canon.QuantumGroup.Hopf
import Canon.QuantumGroup.Idempotented
import Canon.Lemmas.QuantumGroup.UqAntiInvolution
import Canon.Lemmas.QuantumGroup.UqBar
import Canon.Lemmas.QuantumGroup.AntipodeSquare

/-!
# Tests for the antiinvolution `ρ`

Let `U` be the quantum group over a field `k` at a unit `q`, for any lattice data, and write
`q_i = q ^ (d i)`, `K̃_i = K (root i)`, `K̃_{-i} = K (-root i)`.

* `ρ` fixes `1`, reverses products, is an involution and has the stated values on the
  generators; it is bijective, is an algebra map from `U` to its opposite algebra, and is the
  only linear map that fixes `1`, reverses products and has these values on the generators.
* Values: `ρ (E_i F_i) = E_i F_i`, `ρ (F_i E_i) = F_i E_i`, `ρ (K̃_i F_i) = q_i⁻¹ E_i`,
  `ρ (x ^ n) = ρ (x) ^ n`, `ρ (K_μ E_i) = q_i K̃_i F_i K_μ`.
* Link: with the antipode `S` of the Hopf algebra `Uq.hopfAlgebra`, `ρ (E_i) = -q_i S (F_i)` and
  `ρ (F_i) = -q_i⁻¹ S (E_i)`, while `ρ (K_μ) = S (K_{-μ})`.
* When `q_i ≠ q_i⁻¹`: `ρ` does not preserve products, `ρ (E_i F_i) ≠ ρ (E_i) ρ (F_i)`; when
  moreover `K̃_i ≠ K̃_{-i}`, `ρ (E_i) ≠ E_i`, so `ρ` is not the identity; the antipode, which
  also reverses products, is not `ρ`.

Over `ℚ(q)`, in `U_q(sl₂)`, the quantum group of a Cartan datum of rank one on its root lattice:
`ρ (E) = q_1 K F`, `ρ (E) ≠ E` and `ρ (E F) ≠ ρ (E) ρ (F)`.
-/

namespace QuantumGroup

namespace Uq

namespace AntiInvolutionSanity

section General

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k]
  (q : kˣ) (R : LatticeDatum C Λ)

/-! ### The defining properties -/

/-- Property: `ρ (1) = 1`. -/
theorem antiInvolution_one : antiInvolution k q R 1 = 1 :=
  (existsUnique_rho R).choose_spec.1.1

/-- Property: `ρ` reverses products, `ρ (x y) = ρ (y) ρ (x)`. -/
theorem antiInvolution_mul (x y : Uq k q R) :
    antiInvolution k q R (x * y) = antiInvolution k q R y * antiInvolution k q R x :=
  (existsUnique_rho R).choose_spec.1.2.1 x y

/-- Property: `ρ` is an involution, `ρ (ρ x) = x`. -/
theorem antiInvolution_antiInvolution (x : Uq k q R) :
    antiInvolution k q R (antiInvolution k q R x) = x :=
  (existsUnique_rho R).choose_spec.1.2.2.1 x

/-- Value: on the generators, `ρ (E_i) = q_i K̃_i F_i`, `ρ (F_i) = q_i K̃_{-i} E_i` and
`ρ (K_μ) = K_μ`. -/
theorem antiInvolution_generators :
    (∀ i, antiInvolution k q R (E k q R i) =
        ((q ^ C.d i : kˣ) : k) • (K k q R (R.root i) * F k q R i)) ∧
      (∀ i, antiInvolution k q R (F k q R i) =
        ((q ^ C.d i : kˣ) : k) • (K k q R (-R.root i) * E k q R i)) ∧
      ∀ μ, antiInvolution k q R (K k q R μ) = K k q R μ :=
  (existsUnique_rho R).choose_spec.1.2.2.2

/-- Property: `ρ` is bijective. -/
theorem antiInvolution_bijective : Function.Bijective (antiInvolution k q R) :=
  Function.Involutive.bijective (antiInvolution_antiInvolution q R)

/-- Property: `ρ` is an algebra map from `U` to its opposite algebra. -/
theorem exists_algHom_op :
    ∃ f : Uq k q R →ₐ[k] (Uq k q R)ᵐᵒᵖ, ∀ x, f x = MulOpposite.op (antiInvolution k q R x) :=
  ⟨{ toFun := fun x => MulOpposite.op (antiInvolution k q R x)
     map_one' := by rw [antiInvolution_one, MulOpposite.op_one]
     map_mul' := fun x y => by rw [antiInvolution_mul, MulOpposite.op_mul]
     map_zero' := by rw [map_zero, MulOpposite.op_zero]
     map_add' := fun x y => by rw [map_add, MulOpposite.op_add]
     commutes' := fun c => by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, antiInvolution_one,
        MulOpposite.algebraMap_apply, Algebra.algebraMap_eq_smul_one] }, fun _ => rfl⟩

/-- Property: `ρ` is the only linear map of `U` that fixes `1`, reverses products and has the
values of `ρ` on the generators; that it is an involution need not be asked. -/
theorem eq_antiInvolution (ρ : Uq k q R →ₗ[k] Uq k q R) (h1 : ρ 1 = 1)
    (hmul : ∀ x y, ρ (x * y) = ρ y * ρ x)
    (hE : ∀ i, ρ (E k q R i) = ((q ^ C.d i : kˣ) : k) • (K k q R (R.root i) * F k q R i))
    (hF : ∀ i, ρ (F k q R i) = ((q ^ C.d i : kˣ) : k) • (K k q R (-R.root i) * E k q R i))
    (hK : ∀ μ, ρ (K k q R μ) = K k q R μ) : ρ = antiInvolution k q R :=
  linearMap_ext_of_antihom h1 (antiInvolution_one q R) hmul (antiInvolution_mul q R)
    (fun i => (hE i).trans ((antiInvolution_generators q R).1 i).symm)
    (fun i => (hF i).trans ((antiInvolution_generators q R).2.1 i).symm)
    (fun μ => (hK μ).trans ((antiInvolution_generators q R).2.2 μ).symm)

/-! ### Values -/

/-- Value: `ρ (E_i F_i) = E_i F_i`. -/
theorem antiInvolution_E_mul_F (i : I) :
    antiInvolution k q R (E k q R i * F k q R i) = E k q R i * F k q R i := by
  obtain ⟨hE, hF, -⟩ := antiInvolution_generators q R
  rw [antiInvolution_mul, hE, hF, smul_mul_smul_comm, ← pow_two, ← mul_assoc]
  nth_rewrite 2 [← sq_smul_K_neg_root_mul_E_mul_K_root R i]
  rw [smul_mul_assoc, mul_assoc (K k q R (-R.root i) * E k q R i)]

/-- Value: `ρ (F_i E_i) = F_i E_i`. -/
theorem antiInvolution_F_mul_E (i : I) :
    antiInvolution k q R (F k q R i * E k q R i) = F k q R i * E k q R i := by
  obtain ⟨hE, hF, -⟩ := antiInvolution_generators q R
  rw [antiInvolution_mul, hE, hF, smul_mul_smul_comm, ← pow_two, ← mul_assoc]
  nth_rewrite 2 [← sq_smul_K_root_mul_F_mul_K_neg_root R i]
  rw [smul_mul_assoc, mul_assoc (K k q R (R.root i) * F k q R i)]

/-- Value: `ρ (K̃_i F_i) = q_i⁻¹ E_i`. -/
theorem antiInvolution_K_mul_F (i : I) :
    antiInvolution k q R (K k q R (R.root i) * F k q R i) =
      (((q ^ C.d i)⁻¹ : kˣ) : k) • E k q R i := by
  have h := antiInvolution_antiInvolution q R (E k q R i)
  rw [(antiInvolution_generators q R).1, map_smul] at h
  rw [← h, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- Value: `ρ (x ^ n) = ρ (x) ^ n`. -/
theorem antiInvolution_pow (x : Uq k q R) (n : ℕ) :
    antiInvolution k q R (x ^ n) = antiInvolution k q R x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, antiInvolution_one]
  | succ n ih => rw [pow_succ, antiInvolution_mul, ih, pow_succ']

/-- Value: `ρ (K_μ E_i) = q_i K̃_i F_i K_μ`. -/
theorem antiInvolution_K_mul_E (μ : Λ) (i : I) :
    antiInvolution k q R (K k q R μ * E k q R i) =
      ((q ^ C.d i : kˣ) : k) • (K k q R (R.root i) * F k q R i * K k q R μ) := by
  obtain ⟨hE, -, hK⟩ := antiInvolution_generators q R
  rw [antiInvolution_mul, hE, hK, smul_mul_assoc]

/-! ### The antipode -/

/-- Link: with the antipode `S` of the Hopf algebra `Uq.hopfAlgebra`,
`ρ (E_i) = -q_i S (F_i)`, `ρ (F_i) = -q_i⁻¹ S (E_i)` and `ρ (K_μ) = S (K_{-μ})`. -/
theorem antiInvolution_eq_antipode :
    (∀ i, antiInvolution k q R (E k q R i) =
        -((q ^ C.d i : kˣ) : k) • HopfAlgebra.antipode k (F k q R i)) ∧
      (∀ i, antiInvolution k q R (F k q R i) =
        -(((q ^ C.d i)⁻¹ : kˣ) : k) • HopfAlgebra.antipode k (E k q R i)) ∧
      ∀ μ, antiInvolution k q R (K k q R μ) = HopfAlgebra.antipode k (K k q R (-μ)) := by
  obtain ⟨hE, hF, hK⟩ := antiInvolution_generators q R
  refine ⟨fun i => ?_, fun i => ?_, fun μ => ?_⟩
  · rw [hE, hopfAntipode_F, neg_smul, smul_neg, neg_neg]
  · rw [hF, hopfAntipode_E, neg_smul, smul_neg, neg_neg, E_mul_K_neg_root, smul_smul]
    congr 1
    rw [Units.val_inv_eq_inv_val, pow_two, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _),
      one_mul]
  · rw [hK, hopfAntipode_K, neg_neg]

/-- Non-example: the antipode of `Uq.hopfAlgebra`, which also reverses products, is not `ρ`: it
sends `K_μ` to `K_{-μ}`, and `ρ (K_μ) = K_μ`. -/
theorem antiInvolution_K_ne_antipode (μ : Λ) (hμ : μ ≠ -μ) :
    antiInvolution k q R (K k q R μ) ≠ HopfAlgebra.antipode k (K k q R μ) := by
  rw [(antiInvolution_generators q R).2.2, hopfAntipode_K]
  exact fun h => hμ (K_injective k q R h)

/-! ### What `ρ` is not -/

/-- Non-example: `ρ` does not preserve products when `q_i ≠ q_i⁻¹`:
`ρ (E_i) ρ (F_i) = F_i E_i` is not `ρ (E_i F_i) = E_i F_i`. -/
theorem antiInvolution_mul_ne (i : I) (hq : ((q ^ C.d i : kˣ) : k) ≠ ((q ^ C.d i)⁻¹ : kˣ)) :
    antiInvolution k q R (E k q R i * F k q R i) ≠
      antiInvolution k q R (E k q R i) * antiInvolution k q R (F k q R i) := by
  rw [← antiInvolution_mul, antiInvolution_E_mul_F, antiInvolution_F_mul_E]
  intro h
  have h1 := E_mul_F_sub (k := k) (q := q) (R := R) i
  rw [h, sub_self] at h1
  have h2 := (smul_eq_zero.mp h1.symm).resolve_left (inv_ne_zero (sub_ne_zero.mpr hq))
  exact K_root_ne_K_neg_root i (sub_eq_zero.mp h2)

/-- Non-example: `ρ` is not the identity when `q_i ≠ q_i⁻¹` and `K̃_i ≠ K̃_{-i}`:
`ρ (E_i) ≠ E_i`. -/
theorem antiInvolution_E_ne (i : I) (hr : R.root i ≠ -R.root i)
    (hq : ((q ^ C.d i : kˣ) : k) ≠ ((q ^ C.d i)⁻¹ : kˣ)) :
    antiInvolution k q R (E k q R i) ≠ E k q R i := by
  rw [(antiInvolution_generators q R).1]
  have hKF := Submodule.smul_mem _ ((q ^ C.d i : kˣ) : k)
    (SetLike.mul_mem_graded (K_mem_gradedPart k q R (R.root i)) (F_mem_gradedPart k q R i))
  rw [zero_add] at hKF
  exact (ne_of_mem_gradedPart hr (E_ne_zero_of_root_ne R i hr hq) (E_mem_gradedPart k q R i)
    hKF).symm

end General

/-! ### The quantum group of `sl₂` over `ℚ(q)` -/

section RankOne

open Udot (indeterminate)

variable (C : CartanDatum (Fin 1))

/-- Example: over `ℚ(q)`, in `U_q(sl₂)`, the quantum group of a Cartan datum of rank one on its
root lattice, `ρ (E) = q_1 K F`, with `K = K_α`. -/
theorem sl2_antiInvolution_E :
    antiInvolution (RatFunc ℚ) indeterminate (RootDatum.rootLattice C)
        (E (RatFunc ℚ) indeterminate (RootDatum.rootLattice C) 0) =
      ((indeterminate ^ C.d 0 : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (K (RatFunc ℚ) indeterminate (RootDatum.rootLattice C) (Finsupp.single 0 1) *
          F (RatFunc ℚ) indeterminate (RootDatum.rootLattice C) 0) :=
  (antiInvolution_generators indeterminate (RootDatum.rootLattice C)).1 0

/-- Non-example: over `ℚ(q)`, in `U_q(sl₂)`, `ρ (E) ≠ E`. -/
theorem sl2_antiInvolution_E_ne :
    antiInvolution (RatFunc ℚ) indeterminate (RootDatum.rootLattice C)
        (E (RatFunc ℚ) indeterminate (RootDatum.rootLattice C) 0) ≠
      E (RatFunc ℚ) indeterminate (RootDatum.rootLattice C) 0 := by
  refine antiInvolution_E_ne indeterminate _ 0 ?_ (indeterminate_pow_ne_inv (C.d_pos 0).ne')
  intro h
  have h1 := DFunLike.congr_fun h 0
  change (Finsupp.single (0 : Fin 1) (1 : ℤ)) 0 = (-Finsupp.single (0 : Fin 1) (1 : ℤ)) 0 at h1
  rw [Finsupp.neg_apply, Finsupp.single_eq_same] at h1
  omega

/-- Non-example: over `ℚ(q)`, in `U_q(sl₂)`, `ρ (E F) ≠ ρ (E) ρ (F)`. -/
theorem sl2_antiInvolution_mul_ne :
    antiInvolution (RatFunc ℚ) indeterminate (RootDatum.rootLattice C)
        (E (RatFunc ℚ) indeterminate (RootDatum.rootLattice C) 0 *
          F (RatFunc ℚ) indeterminate (RootDatum.rootLattice C) 0) ≠
      antiInvolution (RatFunc ℚ) indeterminate (RootDatum.rootLattice C)
          (E (RatFunc ℚ) indeterminate (RootDatum.rootLattice C) 0) *
        antiInvolution (RatFunc ℚ) indeterminate (RootDatum.rootLattice C)
          (F (RatFunc ℚ) indeterminate (RootDatum.rootLattice C) 0) :=
  antiInvolution_mul_ne indeterminate _ 0 (indeterminate_pow_ne_inv (C.d_pos 0).ne')

end RankOne

end AntiInvolutionSanity

end Uq

end QuantumGroup
