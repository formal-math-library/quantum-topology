import Canon.Lemmas.RepresentationRing.Classification
import Canon.Lemmas.RepresentationRing.Multiplicities
import Canon.Lemmas.RepresentationRing.Product
import Canon.RepresentationTheory.QuantumGroup.SlTwo.RepresentationRing.Multiplication
import Canon.RepresentationTheory.QuantumGroup.SlTwo.RepresentationRing.Sanity
import Canon.RepresentationTheory.QuantumGroup.SlTwo.RepresentationRing.TensorProduct.Sanity
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Tests for the multiplication of the representation ring of `U_h(sl₂)`

The multiplication exists and is unique.  A product `V_m V_n` can be read off from every
decomposition of `V_m ⊗ V_n`, and it is given by the Clebsch–Gordan rule.  Every finite-dimensional
representation has a class, and the class of a tensor product is the product of the classes.  The
representation ring is the polynomial ring in `V_1`, with the unit `V_0`, and the rank is
multiplicative.  We compute first products, and we show that neither the zero multiplication nor
`V_m V_n = V_{m+n}` is the one of the representation ring.
-/

noncomputable section

open PowerSeries TensorProduct QuantumSl2

namespace ComparisonTheorems.RepresentationRing

namespace IsRepresentationRingMul

universe u v w

/-- A sum over the multiplicities of a finite family of natural numbers is a sum over the family. -/
theorem sum_multiplicities {M ι : Type*} [AddCommMonoid M] (s : Finset ι) (d : ι → ℕ) (v : ℕ → M) :
    ((∑ i ∈ s, .single (d i) 1 : ℕ →₀ ℕ).sum fun k a => a • v k) = ∑ i ∈ s, v (d i) := by
  rw [← Finsupp.sum_finsetSum_index (h := fun k a => a • v k) (fun _ => zero_smul ℕ _)
    fun _ _ _ => add_smul _ _ _]
  exact Finset.sum_congr rfl fun i _ => (Finsupp.sum_single_index (h := fun k a => a • v k)
    (zero_smul ℕ _)).trans (one_smul ℕ _)

/-- The representation ring exists over every commutative ring, and its multiplication is unique. -/
theorem existsUnique (A : Type u) [CommRing A] :
    ∃! μ : (ℕ →₀ A) →ₗ[A] (ℕ →₀ A) →ₗ[A] (ℕ →₀ A), IsRepresentationRingMul μ := by
  choose c hc using fun m n => exists_equiv_directSum (tensor (irrep m) (irrep n))
  refine ⟨Finsupp.linearCombination A fun m => Finsupp.linearCombination A fun n =>
    (c m n).sum fun k a => a • .single k 1, fun m n c' h => ?_, fun ν hν => ?_⟩
  · rw [Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single, one_smul,
      multiplicities_unique (isIsomorphic_directSum_iff.1 h).some (hc m n).some]
  · refine Finsupp.basisSingleOne.ext fun m => Finsupp.basisSingleOne.ext fun n => ?_
    rw [Finsupp.coe_basisSingleOne, hν m n _ (isIsomorphic_directSum_iff.2 (hc m n)),
      Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single, one_smul]

/-- The tensor product of two finite products of representations `V_n`. -/
theorem exists_equiv_tensor {V : FinRep.{v}} {W : FinRep.{w}} {ι κ : Type} [Fintype ι] [Fintype κ]
    {a : ι → ℕ} {b : κ → ℕ} (Φ : V ≃ₗ[Uh] ((i : ι) → irrep (a i)))
    (Ψ : W ≃ₗ[Uh] ((j : κ) → irrep (b j))) :
    Nonempty (tensor V W ≃ₗ[Uh] ((i : ι) → (j : κ) → tensor (irrep (a i)) (irrep (b j)))) := by
  classical
  choose k hk using fun i j => TensorSanity.exists_map (V' := irrep (a i)) (W' := irrep (b j))
    (LinearMap.proj (φ := fun i => irrep (a i)) i ∘ₗ Φ.toLinearMap)
    (LinearMap.proj (φ := fun j => irrep (b j)) j ∘ₗ Ψ.toLinearMap)
  let F : tensor V W →ₗ[Uh] ((i : ι) → (j : κ) → tensor (irrep (a i)) (irrep (b j))) :=
    LinearMap.pi fun i => LinearMap.pi fun j => k i j
  let E : V ⊗[ℚ⟦X⟧] W ≃ₗ[ℚ⟦X⟧] ((i : ι) → (j : κ) → irrep (a i) ⊗[ℚ⟦X⟧] irrep (b j)) :=
    (TensorProduct.congr (Φ.restrictScalars ℚ⟦X⟧) (Ψ.restrictScalars ℚ⟦X⟧)).trans
      ((TensorProduct.piLeft ..).trans (LinearEquiv.piCongrRight fun i => TensorProduct.piRight ..))
  have key : F.restrictScalars ℚ⟦X⟧ = E.toLinearMap :=
    TensorProduct.ext' fun x y => funext fun i => funext fun j => hk i j x y
  exact ⟨.ofBijective F ((congrArg DFunLike.coe key : ⇑F = E) ▸ E.bijective)⟩

section Properties

variable {A : Type u} [CommRing A] {μ : (ℕ →₀ A) →ₗ[A] (ℕ →₀ A) →ₗ[A] (ℕ →₀ A)}

/-- If `V_m ⊗ V_n` is isomorphic to the direct sum of a finite family of representations `V_(d i)`,
then `V_m V_n` is the sum of the symbols `V_(d i)`. -/
theorem V_mul_V_of_equiv (h : IsRepresentationRingMul μ) {m n : ℕ} {ι : Type} [Fintype ι]
    {d : ι → ℕ} (Φ : tensor (irrep m) (irrep n) ≃ₗ[Uh] ((i : ι) → irrep (d i))) :
    μ (.single m 1) (.single n 1) = ∑ i, .single (d i) 1 :=
  (h m n _ (isIsomorphic_directSum_of_equiv Φ)).trans (sum_multiplicities _ d _)

/-- The Clebsch–Gordan rule. -/
theorem V_mul_V (h : IsRepresentationRingMul μ) (m n : ℕ) : μ (.single m 1) (.single n 1) =
    ∑ j ∈ Finset.range (min m n + 1), .single (Nat.dist m n + 2 * j) 1 :=
  (h m n _ (isIsomorphic_tensor_irrep m n)).trans (sum_multiplicities _ _ _)

/-- The ring `R_A` is the representation ring: every finite-dimensional representation `V` is a sum
of representations `V_k` and so has a class `[V] = ∑_k c_k V_k`, and `[V ⊗ W] = [V] [W]`. -/
theorem exists_class_tensor (h : IsRepresentationRingMul μ) (V : FinRep.{v}) (W : FinRep.{w}) :
    ∃ c d e : ℕ →₀ ℕ, IsIsomorphic V (directSum irrep c) ∧ IsIsomorphic W (directSum irrep d) ∧
      IsIsomorphic (tensor V W) (directSum irrep e) ∧
      (e.sum fun k a => a • (.single k 1 : ℕ →₀ A)) =
        μ (c.sum fun k a => a • .single k 1) (d.sum fun k a => a • .single k 1) := by
  obtain ⟨c, ⟨Φ⟩⟩ := exists_equiv_directSum V
  obtain ⟨d, ⟨Ψ⟩⟩ := exists_equiv_directSum W
  have Φ' := Φ.trans (directSumEquivPi Uh (fun k => irrep k) c)
  have Ψ' := Ψ.trans (directSumEquivPi Uh (fun k => irrep k) d)
  obtain ⟨Θ⟩ := exists_equiv_tensor Φ' Ψ'
  have Ξ (i : Σ k : c.support, Fin (c k)) (j : Σ k : d.support, Fin (d k)) :=
    (clebschGordan i.1 j.1).some.trans (DirectSum.linearEquivFunOnFintype Uh _ _)
  let e (s : Σ p : (Σ k : c.support, Fin (c k)) × (Σ k : d.support, Fin (d k)),
    Fin (min (p.1.1 : ℕ) p.2.1 + 1)) : ℕ := Nat.dist s.1.1.1 s.1.2.1 + 2 * s.2
  let Ω : tensor V W ≃ₗ[Uh] ((s : _) → irrep (e s)) :=
    (Θ.trans (LinearEquiv.piCongrRight fun i => LinearEquiv.piCongrRight fun j => Ξ i j)).trans
      { toFun x s := x s.1.1 s.1.2 s.2
        map_add' _ _ := rfl
        map_smul' _ _ := rfl
        invFun y i j t := y ⟨(i, j), t⟩
        left_inv _ := rfl
        right_inv _ := rfl }
  refine ⟨_, _, _, isIsomorphic_directSum_of_equiv Φ', isIsomorphic_directSum_of_equiv Ψ',
    isIsomorphic_directSum_of_equiv Ω, ?_⟩
  rw [sum_multiplicities, sum_multiplicities, sum_multiplicities, LinearMap.map_sum₂,
    Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => (h.V_mul_V_of_equiv (Ξ i j)).symm

/-- The class of the trivial representation is the unit. -/
theorem V_zero_mul (h : IsRepresentationRingMul μ) (x : ℕ →₀ A) : μ (.single 0 1) x = x := by
  have e : μ (.single 0 1) = LinearMap.id := Finsupp.basisSingleOne.ext fun n => by
    rw [Finsupp.coe_basisSingleOne, h.V_mul_V, Nat.zero_min, Finset.sum_range_one,
      Nat.dist_zero_left, mul_zero, add_zero, LinearMap.id_apply]
  exact LinearMap.congr_fun e x

/-- The multiplication is commutative. -/
theorem mul_comm (h : IsRepresentationRingMul μ) (x y : ℕ →₀ A) : μ x y = μ y x := by
  have e : μ = μ.flip := Finsupp.basisSingleOne.ext fun m => Finsupp.basisSingleOne.ext fun n => by
    rw [LinearMap.flip_apply, Finsupp.coe_basisSingleOne, h.V_mul_V, h.V_mul_V, min_comm,
      Nat.dist_comm]
  exact LinearMap.congr_fun (LinearMap.congr_fun e x) y

/-- Value: `V₁ V₁ = V₀ + V₂`. -/
theorem V_one_mul_V_one (h : IsRepresentationRingMul μ) :
    μ (.single 1 1) (.single 1 1) = .single 0 1 + .single 2 1 := by
  rw [h.V_mul_V]
  simp [Finset.sum_range_succ, Nat.dist]

/-- Value: `V₂ V₃ = V₁ + V₃ + V₅`. -/
theorem V_two_mul_V_three (h : IsRepresentationRingMul μ) :
    μ (.single 2 1) (.single 3 1) = .single 1 1 + .single 3 1 + .single 5 1 := by
  rw [h.V_mul_V]
  simp [Finset.sum_range_succ, Nat.dist]

/-- The representation ring is the polynomial ring in `V₁`. -/
theorem exists_equiv_polynomial (h : IsRepresentationRingMul μ) :
    ∃ e : (ℕ →₀ A) ≃ₗ[A] Polynomial A,
      (∀ x y, e (μ x y) = e x * e y) ∧ e (.single 0 1) = 1 ∧ e (.single 1 1) = .X := by
  obtain ⟨e, he, h1, hV⟩ :=
    exists_commRing_of_clebschGordan Finsupp.basisSingleOne (μ := μ) h.V_mul_V
  obtain ⟨f, hf, -⟩ := existsUnique_algEquiv hV (IsRepresentationRing.chebyshev A)
  refine ⟨e.trans f.toLinearEquiv, fun x y => ?_, ?_, ?_⟩
  · exact (congrArg f (he x y)).trans (map_mul f _ _)
  · exact (congrArg f h1).trans (map_one f)
  · exact (hf 1).trans (by rw [Nat.cast_one, Polynomial.Chebyshev.S_one])

/-- The multiplication is associative. -/
theorem mul_assoc (h : IsRepresentationRingMul μ) (x y z : ℕ →₀ A) :
    μ (μ x y) z = μ x (μ y z) := by
  obtain ⟨e, he, -⟩ := h.exists_equiv_polynomial
  exact e.injective (by rw [he, he, he, he, _root_.mul_assoc])

/-- The rank is multiplicative: the linear form that sends `V_n` to the rank of this representation
is a homomorphism. -/
theorem rank_mul (h : IsRepresentationRingMul μ) (x y : ℕ →₀ A) :
    Finsupp.linearCombination A (fun n => (Module.finrank ℚ⟦X⟧ (irrep n) : A)) (μ x y) =
      Finsupp.linearCombination A (fun n => (Module.finrank ℚ⟦X⟧ (irrep n) : A)) x *
        Finsupp.linearCombination A (fun n => (Module.finrank ℚ⟦X⟧ (irrep n) : A)) y := by
  obtain ⟨e, he, -, hV⟩ :=
    exists_commRing_of_clebschGordan Finsupp.basisSingleOne (μ := μ) h.V_mul_V
  obtain ⟨f, hf⟩ := hV.exists_rank
  have key : Finsupp.linearCombination A (fun n => (Module.finrank ℚ⟦X⟧ (irrep n) : A)) =
      f.toLinearMap ∘ₗ e.toLinearMap := Finsupp.basisSingleOne.ext fun n => by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply, hf,
      Finsupp.coe_basisSingleOne, Finsupp.linearCombination_single, one_smul,
      (irrep_mem_irreducibleClass n).2, Nat.cast_add_one]
  rw [key]
  exact (congrArg f (he x y)).trans (map_mul f _ _)

end Properties

/-- Non-example: the zero multiplication. -/
theorem not_zero : ¬ IsRepresentationRingMul (0 : (ℕ →₀ ℤ) →ₗ[ℤ] (ℕ →₀ ℤ) →ₗ[ℤ] (ℕ →₀ ℤ)) :=
  fun h => by
    have e := DFunLike.congr_fun (h.V_zero_mul (.single 0 1)) 0
    simp at e

/-- Non-example: the multiplication with `V_m V_n = V_{m+n}`. -/
theorem not_add {μ : (ℕ →₀ ℤ) →ₗ[ℤ] (ℕ →₀ ℤ) →ₗ[ℤ] (ℕ →₀ ℤ)}
    (hμ : ∀ m n, μ (.single m 1) (.single n 1) = .single (m + n) 1) :
    ¬ IsRepresentationRingMul μ := fun h => by
  have e := DFunLike.congr_fun ((hμ 1 1).symm.trans h.V_one_mul_V_one) 0
  simp at e

end IsRepresentationRingMul

end ComparisonTheorems.RepresentationRing

end
