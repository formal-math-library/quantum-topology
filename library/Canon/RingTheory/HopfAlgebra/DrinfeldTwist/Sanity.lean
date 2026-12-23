import Canon.RingTheory.HopfAlgebra.DrinfeldTwist
import Canon.RingTheory.HopfAlgebra.Pointed.Basic
import Canon.Lemmas.Hopf.TwistAntipode
import Canon.Lemmas.Hopf.TwistKlein

/-!
# Tests for twisting a cocommutative Hopf algebra by a cocycle

For `HopfAlgebra.IsDrinfeldTwist φ Δ R` over a cocommutative Hopf algebra `A`:

* `Δ` is an algebra map (`comul_one`, `comul_mul`), coassociative (`coassoc`) and counital for
  the counit of `A` (`rTensor_counit_comul`, `lTensor_counit_comul`);
* with `S` the antipode of `A`, the element `u = ∑ φ₁ S(φ₂)` is invertible and `a ↦ u S(a) u⁻¹`
  is an antipode for `Δ` (`exists_antipode`);
* `R` conjugates `Δ` to its opposite (`comm_comul_mul_rMatrix`), the product of `R` and its
  flip is `1` in both orders (`rMatrix_mul_comm`, `comm_rMatrix_mul`), and `R` satisfies the
  two hexagon identities for `Δ` (`rTensor_comul_rMatrix`, `lTensor_comul_rMatrix`);
* `Δ` and `R` are determined by `φ` (`unique`);
* examples: the twist by `1` and by any invertible scalar changes nothing (`one`,
  `scalar`); the coboundary of a unit `u` conjugates the coproduct by `u ⊗ u` and has
  `R = 1` (`coboundary`); in the group algebra of `ℤˣ × ℤˣ` the unit
  `½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)` is a twist with `R ≠ 1` (`kleinTwist`,
  `rMatrix_kleinTwist_ne_one`), and the unit `1 ⊗ a` is not a twist (`not_oneTmulGenA`);
* the cocycle condition is the one of `Bialgebra.IsDrinfeldTwist`, which adds the
  normalisation by the counit (`of_bialgebra`, `toBialgebra`).
-/

namespace HopfAlgebra.IsDrinfeldTwist

open TensorProduct Hopf.TwistLegs

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [HopfAlgebra k A]
  [Coalgebra.IsCocomm k A] {φ : (A ⊗[k] A)ˣ} {Δ Δ' : A →ₗ[k] A ⊗[k] A} {R R' : A ⊗[k] A}

/-- The cocycle condition in terms of the leg maps. -/
theorem legs (h : IsDrinfeldTwist φ Δ R) :
    i12 k A φ * d1 k A φ = i23 k A φ * d2 k A φ :=
  (cocycle_iff _).1 h.cocycle

/-- The twisted coproduct as a composite of linear maps. -/
theorem comul_eq (h : IsDrinfeldTwist φ Δ R) : Δ = twistComul φ :=
  LinearMap.ext fun a => (h.comul_apply a).trans (twistComul_apply φ a).symm

/-- A unit satisfying the cocycle condition twists the coproduct. -/
theorem of_legs (hφ : i12 k A φ * d1 k A φ = i23 k A φ * d2 k A φ) :
    IsDrinfeldTwist φ (twistComul φ) (twistR φ) :=
  ⟨(cocycle_iff _).2 hφ, twistComul_apply φ, rfl⟩

/-- The twisted coproduct preserves the unit. -/
theorem comul_one (h : IsDrinfeldTwist φ Δ R) : Δ 1 = 1 := by
  rw [h.comul_eq, twistComul_one]

/-- The twisted coproduct is multiplicative. -/
theorem comul_mul (h : IsDrinfeldTwist φ Δ R) (a b : A) : Δ (a * b) = Δ a * Δ b := by
  rw [h.comul_eq, twistComul_mul]

/-- The twisted coproduct is coassociative. -/
theorem coassoc (h : IsDrinfeldTwist φ Δ R) (a : A) :
    TensorProduct.assoc k A A A (Δ.rTensor A (Δ a)) = Δ.lTensor A (Δ a) := by
  rw [h.comul_eq, twistComul_coassoc φ h.legs, LinearEquiv.apply_symm_apply]

/-- The counit of `A` is a left counit for the twisted coproduct. -/
theorem rTensor_counit_comul (h : IsDrinfeldTwist φ Δ R) (a : A) :
    Coalgebra.counit.rTensor A (Δ a) = 1 ⊗ₜ[k] a := by
  rw [h.comul_eq, rTensor_counit_twistComul h.legs]

/-- The counit of `A` is a right counit for the twisted coproduct. -/
theorem lTensor_counit_comul (h : IsDrinfeldTwist φ Δ R) (a : A) :
    Coalgebra.counit.lTensor A (Δ a) = a ⊗ₜ[k] 1 := by
  rw [h.comul_eq, lTensor_counit_twistComul h.legs]

/-- The twisted coproduct has an antipode: for `φ = ∑ φ₁ ⊗ φ₂` and `φ⁻¹ = ∑ φ̄₁ ⊗ φ̄₂`, the
element `u = ∑ φ₁ S(φ₂)` is invertible with inverse `∑ S(φ̄₁) φ̄₂`, and the map `a ↦ u S(a) u⁻¹`
satisfies the two laws of an antipode for `Δ` and the counit of `A`. -/
theorem exists_antipode (h : IsDrinfeldTwist φ Δ R) :
    ∃ u : Aˣ,
      (u : A) = LinearMap.mul' k A ((HopfAlgebra.antipode k).lTensor A (φ : A ⊗[k] A)) ∧
      ((u⁻¹ : Aˣ) : A) = LinearMap.mul' k A
        ((HopfAlgebra.antipode k).rTensor A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A)) ∧
      ∀ a : A,
        LinearMap.mul' k A ((LinearMap.mulLeft k (u : A) ∘ₗ
            LinearMap.mulRight k ((u⁻¹ : Aˣ) : A) ∘ₗ HopfAlgebra.antipode k).rTensor A (Δ a)) =
          algebraMap k A (Coalgebra.counit a) ∧
        LinearMap.mul' k A ((LinearMap.mulLeft k (u : A) ∘ₗ
            LinearMap.mulRight k ((u⁻¹ : Aˣ) : A) ∘ₗ HopfAlgebra.antipode k).lTensor A (Δ a)) =
          algebraMap k A (Coalgebra.counit a) := by
  have hφ := h.legs
  obtain rfl := h.comul_eq
  exact ⟨⟨twistU φ, twistV φ, twistU_mul_twistV hφ, twistV_mul_twistU hφ⟩, rfl, rfl,
    fun a => ⟨mul_twistAntipode_rTensor_twistComul hφ a,
      mul_twistAntipode_lTensor_twistComul hφ a⟩⟩

/-- The opposite of the twisted coproduct is its conjugate by `R`. -/
theorem comm_comul_mul_rMatrix (h : IsDrinfeldTwist φ Δ R) (a : A) :
    TensorProduct.comm k A A (Δ a) * R = R * Δ a := by
  rw [h.comul_eq, h.rMatrix_eq]
  exact τ_twistComul_mul φ a

/-- Triangularity: `R₁₂ R₂₁ = 1`. -/
theorem rMatrix_mul_comm (h : IsDrinfeldTwist φ Δ R) : R * TensorProduct.comm k A A R = 1 := by
  rw [h.rMatrix_eq]
  exact twistR_mul_τ φ

/-- Triangularity: `R₂₁ R₁₂ = 1`. -/
theorem comm_rMatrix_mul (h : IsDrinfeldTwist φ Δ R) : TensorProduct.comm k A A R * R = 1 := by
  rw [h.rMatrix_eq]
  exact τ_twistR_mul φ

/-- The first hexagon identity: `(Δ ⊗ id)(R) = R₁₃ R₂₃`. -/
theorem rTensor_comul_rMatrix (h : IsDrinfeldTwist φ Δ R) :
    Δ.rTensor A R =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
          (AlgHom.id k A) R *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A)
          (AlgHom.id k A) R := by
  rw [h.comul_eq, h.rMatrix_eq]
  exact rTensor_twistComul_twistR h.legs

/-- The second hexagon identity: `(id ⊗ Δ)(R) = R₁₃ R₁₂`, in the bracketing `(A ⊗ A) ⊗ A`. -/
theorem lTensor_comul_rMatrix (h : IsDrinfeldTwist φ Δ R) :
    (TensorProduct.assoc k A A A).symm (Δ.lTensor A R) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
          (AlgHom.id k A) R * R ⊗ₜ[k] (1 : A) := by
  rw [h.comul_eq, h.rMatrix_eq]
  exact lTensor_twistComul_twistR h.legs

/-- The twisted coproduct and the element `R` are determined by `φ`. -/
theorem unique (h : IsDrinfeldTwist φ Δ R) (h' : IsDrinfeldTwist φ Δ' R') :
    Δ = Δ' ∧ R = R' :=
  ⟨h.comul_eq.trans h'.comul_eq.symm, h.rMatrix_eq.trans h'.rMatrix_eq.symm⟩

/-- Twisting by `1` changes nothing: the coproduct stays `Δ₀` and `R = 1`. -/
theorem one : IsDrinfeldTwist (1 : (A ⊗[k] A)ˣ) (Coalgebra.comul (R := k) (A := A)) 1 := by
  have h := of_legs (φ := (1 : (A ⊗[k] A)ˣ)) (by simp)
  rwa [twistComul_eq_comul _ fun a => by simp, twistR_eq_one _ (by simp)] at h

/-- Twisting by an invertible scalar changes nothing. -/
theorem scalar (c : kˣ) :
    IsDrinfeldTwist (Units.map (algebraMap k (A ⊗[k] A) : k →* A ⊗[k] A) c)
      (Coalgebra.comul (R := k) (A := A)) 1 := by
  have h := of_legs (φ := Units.map (algebraMap k (A ⊗[k] A) : k →* A ⊗[k] A) c)
    (algebraMap_cocycle (c : k))
  have e₁ : twistComul (Units.map (algebraMap k (A ⊗[k] A) : k →* A ⊗[k] A) c) =
      Coalgebra.comul :=
    twistComul_eq_comul _ fun a => Algebra.commutes (c : k) (Coalgebra.comul a)
  have e₂ : twistR (Units.map (algebraMap k (A ⊗[k] A) : k →* A ⊗[k] A) c) = 1 :=
    twistR_eq_one _ ((τ k A).commutes (c : k))
  rwa [e₁, e₂] at h

/-- Twisting by the coboundary `(u ⊗ u) Δ₀(u)⁻¹` of a unit `u` gives the coproduct
`a ↦ (u ⊗ u) Δ₀(u⁻¹ a u) (u ⊗ u)⁻¹`, and `R = 1`. -/
theorem coboundary (u : Aˣ) :
    IsDrinfeldTwist (Hopf.TwistLegs.coboundary k u) (coboundaryComul u) 1 := by
  have h := of_legs (coboundary_cocycle (k := k) u)
  rwa [twistComul_coboundary, twistR_coboundary] at h

/-- In the group algebra of `ℤˣ × ℤˣ` with generators `a = (-1, 1)` and `b = (1, -1)`, the
unit `φ = ½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)` is a twist: the coproduct is unchanged, the
algebra being commutative, and `R = ½ (1 ⊗ 1 + 1 ⊗ a + b ⊗ 1 - b ⊗ a) φ`. -/
theorem kleinTwist (k : Type*) [CommRing k] [Invertible (2 : k)] :
    IsDrinfeldTwist (Hopf.TwistLegs.kleinTwist k) Coalgebra.comul
      (Hopf.Bicharacter.rMatrix k (Hopf.KleinFour.genB k) (Hopf.KleinFour.genA k) *
        Hopf.Bicharacter.rMatrix k (Hopf.KleinFour.genA k) (Hopf.KleinFour.genB k)) := by
  have h := of_legs (kleinTwist_cocycle k)
  rwa [twistComul_eq_comul _ fun a => Commute.all _ _, twistR_kleinTwist] at h

/-- The element `R` of the twist `kleinTwist` is not `1`. -/
theorem rMatrix_kleinTwist_ne_one (k : Type*) [CommRing k] [Invertible (2 : k)] [Nontrivial k]
    {Δ : MonoidAlgebra k (ℤˣ × ℤˣ) →ₗ[k] MonoidAlgebra k (ℤˣ × ℤˣ) ⊗[k] MonoidAlgebra k (ℤˣ × ℤˣ)}
    {R : MonoidAlgebra k (ℤˣ × ℤˣ) ⊗[k] MonoidAlgebra k (ℤˣ × ℤˣ)}
    (h : IsDrinfeldTwist (Hopf.TwistLegs.kleinTwist k) Δ R) : R ≠ 1 := by
  rw [(h.unique (kleinTwist k)).2]
  exact rMatrix_mul_rMatrix_ne_one k

/-- In the group algebra of `ℤˣ × ℤˣ`, the unit `1 ⊗ a` is not a twist: it fails the cocycle
condition. -/
theorem not_oneTmulGenA (k : Type*) [CommRing k] [Nontrivial k]
    (Δ : MonoidAlgebra k (ℤˣ × ℤˣ) →ₗ[k] MonoidAlgebra k (ℤˣ × ℤˣ) ⊗[k] MonoidAlgebra k (ℤˣ × ℤˣ))
    (R : MonoidAlgebra k (ℤˣ × ℤˣ) ⊗[k] MonoidAlgebra k (ℤˣ × ℤˣ)) :
    ¬ IsDrinfeldTwist (oneTmulGenA k) Δ R :=
  fun h => oneTmulGenA_not_cocycle k h.legs

/-- A normalised cocycle in the sense of `Bialgebra.IsDrinfeldTwist` twists the coproduct, and
the twisted coproduct is `Bialgebra.drinfeldTwistComul`. -/
theorem of_bialgebra (h : Bialgebra.IsDrinfeldTwist φ) :
    IsDrinfeldTwist φ (Bialgebra.drinfeldTwistComul φ).toLinearMap
      (TensorProduct.comm k A A (φ : A ⊗[k] A) * ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A)) :=
  ⟨((Algebra.TensorProduct.assoc k k k A A A).eq_symm_apply.2 h.cocycle.symm), fun _ => rfl, rfl⟩

/-- A twist whose unit is normalised by the counit on the first leg is a normalised cocycle in
the sense of `Bialgebra.IsDrinfeldTwist`: the normalisation on the second leg follows. -/
theorem toBialgebra (h : IsDrinfeldTwist φ Δ R)
    (hε : Algebra.TensorProduct.lid k A (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k A)
      (AlgHom.id k A) (φ : A ⊗[k] A)) = 1) :
    Bialgebra.IsDrinfeldTwist φ where
  cocycle := ((Algebra.TensorProduct.assoc k k k A A A).eq_symm_apply.1 h.cocycle).symm
  counit_left := hε
  counit_right := by
    have h2 := e2_eq_algebraMap h.legs
    have h1 : e1 k A (φ : A ⊗[k] A) = 1 := hε
    rw [h1, Bialgebra.counit_one, map_one] at h2
    exact h2

end HopfAlgebra.IsDrinfeldTwist
