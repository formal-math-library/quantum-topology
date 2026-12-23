import Canon.RepresentationTheory.QuantumGroup.HabiroLe.CartanDatum.WeightCartan
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.CartanDatum.SlTwoYangBaxter

noncomputable section

open TensorProduct
open scoped Matrix

namespace QuantumGroup.CablingYangBaxter

open DrinfeldJimbo WeightCartan

section Exponent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `(w + A μ, b) = (w, b) + μ · b` for a symmetric `A` with `det A ≠ 0`: the shift rule of the
form on weights along any element `A μ` of the root lattice.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem cartanExponent_add_mulVec_left (A : Matrix ι ι ℤ) (hA : Aᵀ = A) (hdet : A.det ≠ 0)
    (w μ b : ι → ℤ) :
    cartanExponent A (w + A *ᵥ μ) b = cartanExponent A w b + μ ⬝ᵥ b := by
  have h2 : (A *ᵥ μ) ⬝ᵥ (A.adjugate *ᵥ b) = A.det * (μ ⬝ᵥ b) := by
    rw [← Matrix.vecMul_transpose, hA, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  rw [cartanExponent, cartanExponent, add_dotProduct, h2, Int.add_mul_ediv_left _ _ hdet]

/-- `(a, b + A μ) = (a, b) + a · μ` for `det A ≠ 0`: the shift rule in the second weight along
any element `A μ` of the root lattice.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem cartanExponent_add_mulVec_right (A : Matrix ι ι ℤ) (hdet : A.det ≠ 0)
    (a b μ : ι → ℤ) :
    cartanExponent A a (b + A *ᵥ μ) = cartanExponent A a b + a ⬝ᵥ μ := by
  have h2 : a ⬝ᵥ (A.adjugate *ᵥ (A *ᵥ μ)) = A.det * (a ⬝ᵥ μ) := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
  rw [cartanExponent, cartanExponent, Matrix.mulVec_add, dotProduct_add, h2,
    Int.add_mul_ediv_left _ _ hdet]

end Exponent

section Weights

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] {D : _root_.CartanDatum ι}
  {V : Type*} [AddCommGroup V] [Module (RatFunc k) V]
  {ρ : UqRoot k (Matrix.of D.pairing) →ₐ[RatFunc k] Module.End (RatFunc k) V}
  {S : Finset (ι → ℤ)} {π : (ι → ℤ) → Module.End (RatFunc k) V}

/-- The row `M_b = Σ_{a ∈ S} v^{-(a, b)} π_a` of the Cartan part: the operator on the first factor
by which `Dm` acts on `V ⊗ V_b`, so that `Dm = Σ_b M_b ⊗ π_b`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def weightRow (A : Matrix ι ι ℤ) (S : Finset (ι → ℤ)) (π : (ι → ℤ) → Module.End (RatFunc k) V)
    (b : ι → ℤ) : Module.End (RatFunc k) V :=
  ∑ a ∈ S, ((ratParam k ^ (-cartanExponent A a b) : (RatFunc k)ˣ) : RatFunc k) • π a

/-- `M_b π_w = v^{-(w, b)} π_w`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem weightRow_mul_proj (hπ : IsWeightDecomposition ρ S π) (A : Matrix ι ι ℤ) (b : ι → ℤ)
    {w : ι → ℤ} (hw : w ∈ S) :
    weightRow A S π b * π w =
      ((ratParam k ^ (-cartanExponent A w b) : (RatFunc k)ˣ) : RatFunc k) • π w := by
  rw [weightRow, Finset.sum_mul, Finset.sum_eq_single w]
  · rw [smul_mul_assoc, hπ.mul_self w hw]
  · intro a ha hne
    rw [smul_mul_assoc, hπ.mul_of_ne a w ha hw hne, smul_zero]
  · intro h
    exact absurd hw h

end Weights

section Cabling

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] {D : _root_.CartanDatum ι}
  {V : Type*} [AddCommGroup V] [Module (RatFunc k) V]

/-- The twisted leg `x ⊗ y ↦ ρ(x) ⊗ ρ(K_ν) ⊗ ρ(y)` on `V ⊗ (V ⊗ V)`, for the part `Θ_ν` of degree
`ν` (the factor `K_ν` on the middle leg).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def twistPair (ρ : UqRoot k (Matrix.of D.pairing) →ₐ[RatFunc k] Module.End (RatFunc k) V) (ν : ι → ℤ) :
    UqRoot k (Matrix.of D.pairing) ⊗[RatFunc k] UqRoot k (Matrix.of D.pairing) →ₗ[RatFunc k]
      Module.End (RatFunc k) (V ⊗[RatFunc k] (V ⊗[RatFunc k] V)) :=
  TensorProduct.lift (LinearMap.mk₂ (RatFunc k)
    (fun x y => TensorProduct.map (ρ x) (TensorProduct.map (ρ (K ν)) (ρ y)))
    (fun x x' y => by rw [map_add, TensorProduct.map_add_left])
    (fun c x y => by rw [map_smul, TensorProduct.map_smul_left])
    (fun x y y' => by rw [map_add, TensorProduct.map_add_right, TensorProduct.map_add_right])
    (fun c x y => by rw [map_smul, TensorProduct.map_smul_right, TensorProduct.map_smul_right]))

/-- `twistPair ρ ν (x ⊗ y) = ρ(x) ⊗ ρ(K_ν) ⊗ ρ(y)`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem twistPair_tmul (ρ : UqRoot k (Matrix.of D.pairing) →ₐ[RatFunc k] Module.End (RatFunc k) V)
    (ν : ι → ℤ) (x y : UqRoot k (Matrix.of D.pairing)) :
    twistPair ρ ν (x ⊗ₜ y) = TensorProduct.map (ρ x) (TensorProduct.map (ρ (K ν)) (ρ y)) := by
  rw [twistPair, TensorProduct.lift.tmul, LinearMap.mk₂_apply]

/-- The twisted quasi-R-matrix `Θ̃₁₃ = Σ_ν (ρ ⊗ ρ(K_ν) ⊗ ρ)(Θ_ν)` on `V ⊗ (V ⊗ V)`: `Θ_ν` on the
first and third factors, `K_ν` on the middle one; the second factor of Lusztig's cabling
`(1 ⊗ Δ)Θ = Θ₁₂ Θ̃₁₃`. The sum is `finsum`: `0` on an infinite support, a junk value; on a weight
representation the support is finite.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def twistedTheta (ρ : UqRoot k (Matrix.of D.pairing) →ₐ[RatFunc k] Module.End (RatFunc k) V)
    (Θ : (ι → ℤ) → UqRoot k (Matrix.of D.pairing) ⊗[RatFunc k] UqRoot k (Matrix.of D.pairing)) :
    Module.End (RatFunc k) (V ⊗[RatFunc k] (V ⊗[RatFunc k] V)) :=
  ∑ᶠ ν, twistPair ρ ν (Θ ν)

end Cabling

end QuantumGroup.CablingYangBaxter
