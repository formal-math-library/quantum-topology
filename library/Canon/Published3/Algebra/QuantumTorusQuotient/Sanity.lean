/-
Tests of the quotients of quantum tori at roots of unity.
-/
import Canon.Lemmas.Skein.QuantumTorus
import Canon.Published3.Algebra.QuantumTorusQuotient
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests of the quotients of quantum tori at roots of unity

* The monomials of a quantum torus are such a family exactly when the powers of the parameter by
  which they commute are `N`-th roots of unity.
* A family that multiplies as the monomials of a quantum torus do is such a family exactly when the
  map from the quantum torus is surjective; if the family is also linearly independent, this map is
  bijective.
* The Pauli matrices are an example where the elements are not linearly independent.
* The elements are invertible, their `N`-th powers are central, and the scalars by which they
  commute depend on the lattice elements in a multiplicative way.
* For `N = 1` the algebra is commutative.
-/

namespace Published3.QuantumTorusQuotientSanity

open Skein

section General

variable {K Λ A B : Type*} [CommRing K] [AddCommGroup Λ] [Ring A] [Algebra K A] [Ring B]
  [Algebra K B] {N : ℕ} {e : Λ → A}

/-- The scalars by which the elements commute are multiplicative in the elements of the lattice. -/
theorem mul_comm_add (h : IsQuantumTorusQuotient K N e) {a b c : Λ} {ζ ξ : Kˣ}
    (ha : e a * e c = ζ • (e c * e a)) (hb : e b * e c = ξ • (e c * e b)) :
    e (a + b) * e c = (ζ * ξ) • (e c * e (a + b)) := by
  obtain ⟨u, hu⟩ := h.exists_mul_eq a b
  have hu' : e (a + b) = u⁻¹ • (e a * e b) := by rw [hu, inv_smul_smul]
  rw [hu', smul_mul_assoc, mul_assoc, hb, mul_smul_comm, ← mul_assoc, ha, smul_mul_assoc, mul_assoc,
    mul_smul_comm, smul_smul, smul_smul, smul_smul]
  congr 1
  rw [mul_assoc, mul_comm, mul_comm ξ]

/-- The elements are invertible. -/
theorem isUnit (h : IsQuantumTorusQuotient K N e) (a : Λ) : IsUnit (e a) := by
  obtain ⟨c, hc⟩ := h.exists_mul_eq 0 0
  rw [add_zero] at hc
  have h0 (x : A) : e 0 * x = c • x := by
    have hx : x ∈ Submodule.span K (Set.range e) := h.span_eq_top ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      obtain ⟨d, hd⟩ := h.exists_mul_eq 0 b
      rw [zero_add] at hd
      have h1 : e 0 * (e 0 * e b) = c • (e 0 * e b) := by rw [← mul_assoc, hc, smul_mul_assoc]
      rw [hd, mul_smul_comm, hd, smul_comm c] at h1
      rw [hd]
      exact smul_left_cancel d h1
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, hx, hy, smul_add]
    | smul r x _ hx => rw [mul_smul_comm, hx, smul_comm]
  have h1 : e 0 = c • 1 := by rw [← h0 1, mul_one]
  have hr (b : Λ) : ∃ d : Kˣ, e b * e (-b) = d • 1 := by
    obtain ⟨d, hd⟩ := h.exists_mul_eq b (-b)
    exact ⟨d * c, by rw [hd, add_neg_cancel, h1, smul_smul]⟩
  obtain ⟨d, hd⟩ := hr a
  obtain ⟨d', hd'⟩ := hr (-a)
  rw [neg_neg] at hd'
  exact isUnit_iff_exists_and_exists.2
    ⟨⟨d⁻¹ • e (-a), by rw [mul_smul_comm, hd, inv_smul_smul]⟩,
      ⟨d'⁻¹ • e (-a), by rw [smul_mul_assoc, hd', inv_smul_smul]⟩⟩

/-- The `N`-th power of an element is central. -/
theorem pow_mem_center (h : IsQuantumTorusQuotient K N e) (a : Λ) :
    e a ^ N ∈ Subalgebra.center K A := by
  refine Subalgebra.mem_center_iff.2 fun x => ?_
  have hx : x ∈ Submodule.span K (Set.range e) := h.span_eq_top ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    obtain ⟨ζ, hζ, hab⟩ := h.exists_mul_comm b a
    have hn (n : ℕ) : e b * e a ^ n = ζ ^ n • (e a ^ n * e b) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, hab, mul_smul_comm, smul_smul,
          ← mul_assoc, pow_succ]
    rw [hn, (mem_rootsOfUnity N ζ).1 hζ, one_smul]
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul, hx, hy, mul_add]
  | smul r x _ hx => rw [smul_mul_assoc, hx, mul_smul_comm]

/-- For `N = 1` the algebra is commutative. -/
theorem mul_comm_of_one (h : IsQuantumTorusQuotient K 1 e) (x y : A) : x * y = y * x := by
  have hx : x ∈ Submodule.span K (Set.range e) := h.span_eq_top ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have := Subalgebra.mem_center_iff.1 (pow_mem_center h a) y
    rw [pow_one] at this
    exact this.symm
  | zero => simp
  | add x z _ _ hx hz => rw [add_mul, hx, hz, mul_add]
  | smul r x _ hx => rw [smul_mul_assoc, hx, mul_smul_comm]

/-- The image of such a family in a quotient of the algebra is such a family. -/
theorem isQuantumTorusQuotient_map (h : IsQuantumTorusQuotient K N e) (f : A →ₐ[K] B)
    (hf : Function.Surjective f) : IsQuantumTorusQuotient K N (f ∘ e) where
  span_eq_top := by
    rw [Set.range_comp]
    change Submodule.span K (f.toLinearMap '' _) = ⊤
    rw [Submodule.span_image, h.span_eq_top, Submodule.map_top, LinearMap.range_eq_top]
    exact hf
  exists_mul_eq a b := by
    obtain ⟨c, hc⟩ := h.exists_mul_eq a b
    exact ⟨c, by simp only [Function.comp_apply, ← map_mul, hc, Units.smul_def, map_smul]⟩
  exists_mul_comm a b := by
    obtain ⟨ζ, hζ, hc⟩ := h.exists_mul_comm a b
    exact ⟨ζ, hζ, by simp only [Function.comp_apply, ← map_mul, hc, Units.smul_def, map_smul]⟩

/-- The lattice may be replaced by one that maps onto it. -/
theorem isQuantumTorusQuotient_comp {Λ' : Type*} [AddCommGroup Λ']
    (h : IsQuantumTorusQuotient K N e) (g : Λ' →+ Λ) (hg : Function.Surjective g) :
    IsQuantumTorusQuotient K N (e ∘ g) where
  span_eq_top := by rw [hg.range_comp, h.span_eq_top]
  exists_mul_eq a b := by simpa using h.exists_mul_eq (g a) (g b)
  exists_mul_comm a b := h.exists_mul_comm (g a) (g b)

end General

section QuantumTorus

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- The monomials of the quantum torus commute up to `N`-th roots of unity exactly when the powers
of the parameter by which they commute are such roots. -/
theorem isQuantumTorusQuotient_quantumTorus_iff [Nontrivial R] (N : ℕ) :
    IsQuantumTorusQuotient R N (QuantumTorus.e q ω) ↔ ∀ a b, (q ^ (ω a b - ω b a)) ^ N = 1 := by
  refine ⟨fun h a b => ?_, fun h => ⟨QuantumTorus.span_e, fun a b => ⟨_, QuantumTorus.e_mul_e a b⟩,
    fun a b => ⟨q ^ (ω a b - ω b a), h a b, QuantumTorus.e_mul_e_comm a b⟩⟩⟩
  obtain ⟨ζ, hζ, h'⟩ := h.exists_mul_comm a b
  have h1 := congrArg (fun x => QuantumTorus.coeff q ω x (a + b)) h'
  simp only [QuantumTorus.e_mul_e, Units.smul_def, map_smul, QuantumTorus.coeff_e, add_comm b a,
    Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, ← Units.val_mul] at h1
  rw [← (mem_rootsOfUnity N ζ).1 hζ, zpow_sub, Units.ext h1, mul_inv_cancel_right]

/-- A family that multiplies as the monomials of such a quantum torus do presents the algebra
exactly when the map from the quantum torus is surjective. -/
theorem isQuantumTorusQuotient_iff_surjective {A : Type*} [Ring A] [Algebra R A] {N : ℕ}
    (hN : ∀ a b, (q ^ (ω a b - ω b a)) ^ N = 1) (f : Λ → A)
    (hmul : ∀ a b, f a * f b = ((q ^ ω a b : Rˣ) : R) • f (a + b)) (hone : f 0 = 1) :
    IsQuantumTorusQuotient R N f ↔ Function.Surjective (QuantumTorus.lift f hmul hone) := by
  have hf : f = QuantumTorus.lift f hmul hone ∘ QuantumTorus.e q ω :=
    funext fun a => (QuantumTorus.lift_e f hmul hone a).symm
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := h.span_eq_top
    rw [hf, Set.range_comp] at h1
    change Submodule.span R ((QuantumTorus.lift f hmul hone).toLinearMap '' _) = ⊤ at h1
    rw [Submodule.span_image, QuantumTorus.span_e, Submodule.map_top, LinearMap.range_eq_top] at h1
    exact h1
  · rw [hf]
    exact isQuantumTorusQuotient_map ⟨QuantumTorus.span_e, fun a b => ⟨_, QuantumTorus.e_mul_e a b⟩,
      fun a b => ⟨_, hN a b, QuantumTorus.e_mul_e_comm a b⟩⟩ _ h

/-- If the elements are also linearly independent, the algebra is the quantum torus itself. -/
theorem bijective_lift_iff {A : Type*} [Ring A] [Algebra R A] {N : ℕ}
    (hN : ∀ a b, (q ^ (ω a b - ω b a)) ^ N = 1) (f : Λ → A)
    (hmul : ∀ a b, f a * f b = ((q ^ ω a b : Rˣ) : R) • f (a + b)) (hone : f 0 = 1) :
    Function.Bijective (QuantumTorus.lift f hmul hone) ↔
      IsQuantumTorusQuotient R N f ∧ LinearIndependent R f := by
  have h : Finsupp.linearCombination R f = (QuantumTorus.lift f hmul hone).toLinearMap ∘ₗ
      (QuantumTorus.basis q ω).repr.symm.toLinearMap := by
    ext a
    simp [QuantumTorus.basis_apply, QuantumTorus.lift_e f hmul hone]
  have h' : LinearIndependent R f ↔ Function.Injective (QuantumTorus.lift f hmul hone) := by
    rw [LinearIndependent, h]
    exact Function.Injective.of_comp_iff' _ (QuantumTorus.basis q ω).repr.symm.bijective
  rw [isQuantumTorusQuotient_iff_surjective hN f hmul hone, h', Function.Bijective, and_comm]

end QuantumTorus

section Pauli

/-- The products of the powers of two Pauli matrices. -/
private def pauli (a : ZMod 2 × ZMod 2) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![0, 1; 1, 0] ^ a.1.val * !![1, 0; 0, -1] ^ a.2.val

/-- The products of the powers of two Pauli matrices present the matrices of size two in this way
for `N = 2`, with the lattice of the pairs of integers: here the elements are not linearly
independent. -/
theorem isQuantumTorusQuotient_pauli :
    IsQuantumTorusQuotient ℚ 2 fun a : ℤ × ℤ => pauli (a.1, a.2) := by
  have h : IsQuantumTorusQuotient ℚ 2 pauli :=
    { span_eq_top := by
        refine eq_top_iff.2 fun x _ => ?_
        have h (a) : pauli a ∈ Submodule.span ℚ (Set.range pauli) := Submodule.subset_span ⟨a, rfl⟩
        have hx : x = ((x 0 0 + x 1 1) / 2) • pauli (0, 0) + ((x 0 0 - x 1 1) / 2) • pauli (0, 1) +
            (((x 0 1 + x 1 0) / 2) • pauli (1, 0) + ((x 1 0 - x 0 1) / 2) • pauli (1, 1)) := by
          have h0 : pauli (0, 0) = !![1, 0; 0, 1] := by decide +kernel
          have h1 : pauli (0, 1) = !![1, 0; 0, -1] := by decide +kernel
          have h2 : pauli (1, 0) = !![0, 1; 1, 0] := by decide +kernel
          have h3 : pauli (1, 1) = !![0, -1; 1, 0] := by decide +kernel
          rw [h0, h1, h2, h3]
          ext i j
          fin_cases i <;> fin_cases j <;> simp <;> ring
        rw [hx]
        exact add_mem (add_mem (Submodule.smul_mem _ _ (h _)) (Submodule.smul_mem _ _ (h _)))
          (add_mem (Submodule.smul_mem _ _ (h _)) (Submodule.smul_mem _ _ (h _)))
      exists_mul_eq := fun a b => ⟨(-1) ^ (a.2.val * b.1.val), by revert a b; decide +kernel⟩
      exists_mul_comm := fun a b => ⟨(-1) ^ (a.2.val * b.1.val + a.1.val * b.2.val),
        (mem_rootsOfUnity _ _).2 (by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]), by
        revert a b; decide +kernel⟩ }
  exact isQuantumTorusQuotient_comp h ((Int.castAddHom (ZMod 2)).prodMap (Int.castAddHom (ZMod 2)))
    (ZMod.intCast_surjective.prodMap ZMod.intCast_surjective)

end Pauli

end Published3.QuantumTorusQuotientSanity
