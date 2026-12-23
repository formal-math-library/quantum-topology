/-
Tests for the cap product of a cochain with a chain.
-/
import Canon.AlgebraicTopology.CapProduct
import Canon.AlgebraicTopology.SingularHomology.Cochain.Sanity
import Canon.Lemmas.AlgebraicTopology.RelativeCapReversal
import Canon.Published2.CapProduct

/-!
# Tests for the cap product of a cochain with a chain

* The product is bilinear, and it is dual to the cup product: `ψ (α ∩ c) = (α ∪ ψ) c`.
* For a cochain and a chain of the same degree the coefficients of `α ∩ c` add up to `α c`, and
  the constant `0`-cochain `1` acts as the identity on `1`-chains.
* The Leibniz rule `∂ (α ∩ c) = (-1) ^ p (α ∩ ∂ c - δ α ∩ c)` for singular chains.
* **An example.**  A `1`-cochain sends the tetrahedron `[0, 1, 2, 3]` to its value on `[0, 1]` times
  the triangle `[1, 2, 3]`.
* The library's cap product of homology classes evaluates on the back face; for a cocycle and a
  cycle it is this one up to the sign `(-1) ^ (p q)` and a boundary.
* On normalized chains the product is the library's `TopCat.singularCapProduct`.
-/

namespace Published2.CapProduct.Sanity

open AlgebraicTopology CategoryTheory Simplicial Opposite
open scoped TensorProduct

universe u v

section General

variable {R : Type v} [CommRing R] {S : SSet.{u}} (p q : ℕ)

/-- The product with a single simplex. -/
theorem cap_single (α : S _⦋p⦌ → R) (s : S _⦋p + q⦌) (r : R) :
    cap p q α (Finsupp.single s r) = Finsupp.single (S.map (backFace q (p + q)).op s)
      (r * α (S.map (frontFace p (p + q)).op s)) := by
  rw [cap, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]

/-- The product is additive in the cochain. -/
theorem cap_add (α β : S _⦋p⦌ → R) : cap p q (α + β) = cap p q α + cap p q β := by
  refine Finsupp.lhom_ext fun s r => ?_
  rw [LinearMap.add_apply, cap_single, cap_single, cap_single, ← Finsupp.single_add, Pi.add_apply,
    mul_add]

/-- The product is homogeneous in the cochain. -/
theorem cap_smul (t : R) (α : S _⦋p⦌ → R) : cap p q (t • α) = t • cap p q α := by
  refine Finsupp.lhom_ext fun s r => ?_
  rw [LinearMap.smul_apply, cap_single, cap_single, Finsupp.smul_single, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- **The cap product is dual to the cup product**: the value of a cochain `ψ` on `α ∩ c` is the
value of `α ∪ ψ` on `c`. -/
theorem linearCombination_cap (α : S _⦋p⦌ → R) (ψ : S _⦋q⦌ → R) (c : S _⦋p + q⦌ →₀ R) :
    Finsupp.linearCombination R ψ (cap p q α c) =
      Finsupp.linearCombination R (cochainCup (LinearMap.mul R R) p q α ψ) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single s r =>
    rw [cap_single, Finsupp.linearCombination_single, Finsupp.linearCombination_single, smul_eq_mul,
      smul_eq_mul, mul_assoc]
    rfl

/-- For a cochain and a chain of the same degree the coefficients of the product add up to the
value of the cochain on the chain. -/
theorem sum_cap_zero (α : S _⦋p⦌ → R) (c : S _⦋p⦌ →₀ R) :
    Finsupp.linearCombination R (fun _ => (1 : R)) (cap p 0 α c) =
      Finsupp.linearCombination R α c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single s r =>
    have h : frontFace p (p + 0) = 𝟙 _ := by
      ext i
      exact min_eq_left (Nat.le_of_lt_succ i.isLt)
    rw [cap_single, Finsupp.linearCombination_single, Finsupp.linearCombination_single, h]
    simp

/-- The constant `0`-cochain `1` acts as the identity on chains of degree `1`. -/
theorem cap_one (c : S _⦋1⦌ →₀ R) : cap 0 1 (fun _ => (1 : R)) c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, hf, hg]
  | single s r =>
    have h : backFace 1 (0 + 1) = 𝟙 _ := by
      ext i
      fin_cases i <;> rfl
    rw [cap_single, h]
    simp

/-- **An example.**  A `1`-cochain sends a tetrahedron `[v₀, v₁, v₂, v₃]` to the triangle
`[v₁, v₂, v₃]` with the value of the cochain on the edge `[v₀, v₁]` as a coefficient. -/
theorem cap_tetrahedron (S : SSet.{0}) (α : S _⦋1⦌ → ℤ) (s : S _⦋3⦌) :
    cap 1 2 α (Finsupp.single s 1) = Finsupp.single (S.δ 0 s) (α (S.δ 2 (S.δ 3 s))) := by
  have h1 : backFace 2 (1 + 2) = SimplexCategory.δ (0 : Fin 4) := by
    ext i
    fin_cases i <;> rfl
  have h2 : frontFace 1 (1 + 2) = SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4) := by
    ext i
    fin_cases i <;> rfl
  rw [cap_single, h1, h2, one_mul, op_comp, Functor.map_comp]
  rfl

end General

section Singular

variable {X : Type u} [TopologicalSpace X]

/-- The value of a cochain `ψ` on the product `α ∩ c` of integral singular chains, with the degree
of `c` written as `n`. -/
theorem linearCombination_frontCapChain (p q n : ℕ) (α : singularCochain X ℤ p)
    (ψ : singularCochain X ℤ q) (c : singularChain X n) :
    Finsupp.linearCombination ℤ ψ (frontCapChain p q n α c) =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℤ ℤ) p q n α ψ) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single s r =>
    rw [frontCapChain, Finsupp.linearCombination_single, Finsupp.smul_single,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single, cochainCupAux_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_assoc]
    rfl

/-- **The Leibniz rule** for singular chains: `∂ (α ∩ c) = (-1) ^ p (α ∩ ∂ c - δ α ∩ c)`.  The last
product is the same one, for a chain whose degree is written `p + (q + 1)`. -/
theorem boundary_cap (p q : ℕ) (α : singularCochain X ℤ p) (c : singularChain X (p + (q + 1))) :
    singularChainBoundary X (q + 1) (cap p (q + 1) α c) =
      (-1 : ℤ) ^ p • (cap p q α (singularChainBoundary X (p + (q + 1)) c) -
        frontCapChain (p + 1) q (p + (q + 1)) (singularCoboundary ℤ X ℤ p α) c) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_linearCombination_eq_zero _ fun (ψ : singularCochain X ℤ q) => ?_
  have h1 := singularCoboundary_cochainCupAux (R := ℤ) (LinearMap.mul ℤ ℤ) p q α ψ
  have h2 := linearCombination_singularCoboundary_eq (R := ℤ) (p + q)
    (cochainCupAux (LinearMap.mul ℤ ℤ) p q (p + q) α ψ) c
  have h3 := linearCombination_singularCoboundary_eq (R := ℤ) q ψ
    (frontCapChain p (q + 1) (p + q + 1) α c)
  rw [h1, linearCombination_add_fun, linearCombination_zsmul_fun] at h2
  rw [linearCombination_frontCapChain] at h3
  have h4 := linearCombination_frontCapChain p q (p + q) α ψ (singularChainBoundary X (p + q + 1) c)
  have h5 := linearCombination_frontCapChain (p + 1) q (p + q + 1) (singularCoboundary ℤ X ℤ p α) ψ c
  rw [map_sub, map_zsmul, map_sub]
  change Finsupp.linearCombination ℤ ψ (singularChainBoundary X (q + 1)
      (frontCapChain p (q + 1) (p + q + 1) α c)) - (-1 : ℤ) ^ p • (Finsupp.linearCombination ℤ ψ
        (frontCapChain p q (p + q) α (singularChainBoundary X (p + q + 1) c)) -
      Finsupp.linearCombination ℤ ψ (frontCapChain (p + 1) q (p + q + 1)
        (singularCoboundary ℤ X ℤ p α) c)) = 0
  rw [← h3, h4, h5]
  have h6 : (-1 : ℤ) ^ p * (-1) ^ p = 1 := by rw [← mul_pow]; simp
  change _ = Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℤ ℤ) p q (p + q) α ψ)
    (singularChainBoundary X (p + q + 1) c) at h2
  rw [← h2, add_sub_cancel_left, smul_smul, h6, one_smul, sub_self]

/-- For a cocycle `α` and a cycle `c` the product `α ∩ c` is a cycle. -/
theorem boundary_cap_eq_zero (p q : ℕ) (α : singularCochain X ℤ p)
    (hα : singularCoboundary ℤ X ℤ p α = 0) (c : singularChain X (p + (q + 1)))
    (hc : singularChainBoundary X (p + (q + 1)) c = 0) :
    singularChainBoundary X (q + 1) (cap p (q + 1) α c) = 0 := by
  have h : frontCapChain (p + 1) q (p + (q + 1)) (0 : singularCochain X ℤ (p + 1)) c = 0 := by
    refine eq_zero_of_forall_linearCombination_eq_zero _ fun (ψ : singularCochain X ℤ q) => ?_
    rw [linearCombination_frontCapChain, map_zero, LinearMap.zero_apply]
    exact (Finsupp.linearCombination_apply _ _).trans (by simp)
  rw [boundary_cap, hα, hc, map_zero, h, sub_zero, smul_zero]

/-- **The two conventions.**  The library's cap product `AlgebraicTopology.IsCapProduct` of
homology classes is formed with `capChain`, which evaluates a cochain on the back face of a
simplex.  For a cocycle and a cycle it differs from the product by front faces by the sign
`(-1) ^ (p q)` and a boundary. -/
theorem exists_boundary_eq_capChain_sub_cap (p q : ℕ) (α : singularCochain X ℤ q)
    (hα : α ∈ singularCocyclesB ℤ X ℤ q) (c : singularChain X (q + (p + 1)))
    (hc : singularChainBoundary X (q + (p + 1)) c = 0) :
    ∃ w, singularChainBoundary X (p + 2) w =
      capChain (p + 1) q (q + (p + 1)) α c - (-1 : ℤ) ^ ((p + 1) * q) • cap q (p + 1) α c := by
  have hβ := reversal_mem_singularCocycles hα
  have h0 := boundary_cap_eq_zero q p α (mem_singularCocycles_iff.1 hα) c hc
  obtain ⟨w, hw⟩ := exists_boundary_eq_capChain_sub_frontCap p q (q + p) (by omega)
    (mem_singularCocycles_iff.1 hβ) hc (by rw [reversal_reversal_cochain]; exact h0)
  obtain ⟨a, ha⟩ := exists_singularChainBoundary_eq_capChain_sub_left (p + 1) q (q + p + 1)
    (by omega) (reversal_sub_mem_singularCoboundaries hα) c hc
  refine ⟨w - a, ?_⟩
  rw [reversal_reversal_cochain] at hw
  rw [map_sub, hw, ha, sub_sub_sub_cancel_left]
  rfl

end Singular

section Normalized

variable (R : Type u) [CommRing R] (X : TopCat.{u})

/-- **Normalized chains.**  The library's cap product `TopCat.singularCapProduct` of a normalized
cochain `f` with a non-degenerate simplex is the class, in the normalized chains, of the product of
the simplex with the cochain `f`. -/
theorem singularCapProduct_eq_cap (p q : ℕ)
    (f : (TopCat.normalizedSingularChains R X).X p →ₗ[R] R)
    (s : (TopCat.toSSet.obj X) _⦋p + q⦌)
    (hs : s ∈ (TopCat.toSSet.obj X).nonDegenerate (p + q)) :
    TopCat.singularCapProduct R X (ModuleCat.of R R) p q f (TopCat.normalizedSimplexChain R X s) =
      Finsupp.linearCombination R (fun t : (TopCat.toSSet.obj X) _⦋q⦌ =>
          TopCat.normalizedSimplexChain R X t)
        (cap p q (fun t => f (TopCat.normalizedSimplexChain R X t)) (Finsupp.single s 1)) ⊗ₜ[R]
          (1 : R) := by
  have h1 : backFace q (p + q) = SimplexCategory.subinterval (n := p + q) p q le_rfl := by
    ext i
    have : (i : ℕ) < q + 1 := i.isLt
    change p + q - (q - (i : ℕ)) = (i : ℕ) + p
    omega
  have h2 : frontFace p (p + q) = SimplexCategory.subinterval (n := p + q) 0 p (by omega) := by
    ext i
    have : (i : ℕ) < p + 1 := i.isLt
    change min (i : ℕ) (p + q) = (i : ℕ) + 0
    omega
  refine (TopCat.NormalizedSingularSanity.singularCapProduct_simplex R X (ModuleCat.of R R) p q f
    s hs).trans ?_
  rw [cap_single, h1, h2, one_mul, Finsupp.linearCombination_single, TensorProduct.smul_tmul,
    smul_eq_mul, mul_one]

end Normalized

end Published2.CapProduct.Sanity
