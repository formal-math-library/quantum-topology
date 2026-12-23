/-
Tests for the antiinvolution of the polarization at a value of the parameter.
-/
import Canon.Lemmas.Links3.QuantumGroup.SpecialisedPolarAdjoint
import Canon.Published3.QuantumGroup.SpecialisedPolarAdjoint

/-!
# Tests for the antiinvolution of the polarization at a value of the parameter

* On the integral form the map reverses products, it is an involution, and it has the stated values
  on the divided powers and on the torus.
* The map of the specialisation is compatible with it and has the same properties; its values on the
  generators determine it.
-/

namespace Published3.SpecialisedPolarAdjointSanity

open _root_.QuantumGroup QuantumGroup PolarAdjoint

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- On the integral form `φ` fixes `1`, reverses products and is an involution. -/
theorem lusztigPolarAdjoint_antiinvolution : lusztigPolarAdjoint R 1 = 1 ∧
    (∀ x y, lusztigPolarAdjoint R (x * y) = lusztigPolarAdjoint R y * lusztigPolarAdjoint R x) ∧
    ∀ x, lusztigPolarAdjoint R (lusztigPolarAdjoint R x) = x :=
  ⟨lusztigPolarAdjoint_one, lusztigPolarAdjoint_mul, lusztigPolarAdjoint_lusztigPolarAdjoint⟩

/-- `φ (F_i^(n)) = q_i^(n²) E_i^(n) K̃_i^n`, `φ (E_i^(n)) = q_i^(n²) F_i^(n) K̃_{-i}^n` and
`φ (K_μ) = K_μ` in the quantum group over `ℚ(q)`. -/
theorem lusztigPolarAdjoint_generators (i : I) (n : ℕ) (μ : Λ) :
    (lusztigPolarAdjoint R ⟨_, Uq.dividedPower_F_mem_lusztigForm i n⟩ :
        Uq (RatFunc ℚ) (genericParameter ℚ) R) = ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (n ^ 2) •
      (dividedPowerB (genericParameter ℚ ^ C.d i) (Uq.E _ _ R i) n * Uq.K _ _ R (R.root i) ^ n) ∧
    (lusztigPolarAdjoint R ⟨_, Uq.dividedPower_E_mem_lusztigForm i n⟩ :
        Uq (RatFunc ℚ) (genericParameter ℚ) R) = ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (n ^ 2) •
      (dividedPowerB (genericParameter ℚ ^ C.d i) (Uq.F _ _ R i) n * Uq.K _ _ R (-R.root i) ^ n) ∧
    lusztigPolarAdjoint R ⟨_, Uq.K_mem_lusztigForm μ⟩ = ⟨_, Uq.K_mem_lusztigForm μ⟩ :=
  ⟨polarAdjoint_dividedPower_F i n, polarAdjoint_dividedPower_E i n, Subtype.ext (polarAdjoint_K μ)⟩

variable {B : Type*} [CommRing B] {ζ : Bˣ}

/-- At the value `ζ` the map `φ` takes the image of an element of the integral form to the image of
its value. -/
theorem specialisedPolarAdjoint_ofLusztigForm (u : Uq.lusztigForm ℤ ℚ R) :
    specialisedPolarAdjoint R B ζ (RestrictedUq.ofLusztigForm R B ζ u) =
      RestrictedUq.ofLusztigForm R B ζ (lusztigPolarAdjoint R u) :=
  specialisedPolarAdjoint_of u

/-- At the value `ζ` the map `φ` fixes `1`, reverses products and is an involution. -/
theorem specialisedPolarAdjoint_antiinvolution : specialisedPolarAdjoint R B ζ 1 = 1 ∧
    (∀ x y, specialisedPolarAdjoint R B ζ (x * y) =
      specialisedPolarAdjoint R B ζ y * specialisedPolarAdjoint R B ζ x) ∧
    ∀ x, specialisedPolarAdjoint R B ζ (specialisedPolarAdjoint R B ζ x) = x :=
  ⟨specialisedPolarAdjoint_one, specialisedPolarAdjoint_mul,
    specialisedPolarAdjoint_specialisedPolarAdjoint⟩

/-- `φ (F_i^(n)) = ζ_i^(n²) E_i^(n) K̃_i^n`, `φ (E_i^(n)) = ζ_i^(n²) F_i^(n) K̃_{-i}^n` and
`φ (K_μ) = K_μ` at the value `ζ`. -/
theorem specialisedPolarAdjoint_generators (i : I) (n : ℕ) (μ : Λ) :
    specialisedPolarAdjoint R B ζ (RestrictedUq.F R B ζ i n) =
        ((ζ ^ C.d i : Bˣ) : B) ^ (n ^ 2) •
          (RestrictedUq.E R B ζ i n * RestrictedUq.K R B ζ (R.root i) ^ n) ∧
      specialisedPolarAdjoint R B ζ (RestrictedUq.E R B ζ i n) =
        ((ζ ^ C.d i : Bˣ) : B) ^ (n ^ 2) •
          (RestrictedUq.F R B ζ i n * RestrictedUq.K R B ζ (-R.root i) ^ n) ∧
      specialisedPolarAdjoint R B ζ (RestrictedUq.K R B ζ μ) = RestrictedUq.K R B ζ μ :=
  ⟨specialisedPolarAdjoint_F i n, specialisedPolarAdjoint_E i n, specialisedPolarAdjoint_K μ⟩

/-- The map `φ` at the value `ζ` is the only linear map that fixes `1`, reverses products and has
these values. -/
theorem eq_specialisedPolarAdjoint {f : RestrictedUq R B ζ →ₗ[B] RestrictedUq R B ζ} (h1 : f 1 = 1)
    (hmul : ∀ x y, f (x * y) = f y * f x)
    (hF : ∀ i n, f (RestrictedUq.F R B ζ i n) = ((ζ ^ C.d i : Bˣ) : B) ^ (n ^ 2) •
      (RestrictedUq.E R B ζ i n * RestrictedUq.K R B ζ (R.root i) ^ n))
    (hE : ∀ i n, f (RestrictedUq.E R B ζ i n) = ((ζ ^ C.d i : Bˣ) : B) ^ (n ^ 2) •
      (RestrictedUq.F R B ζ i n * RestrictedUq.K R B ζ (-R.root i) ^ n))
    (hK : ∀ μ, f (RestrictedUq.K R B ζ μ) = RestrictedUq.K R B ζ μ) :
    f = specialisedPolarAdjoint R B ζ := by
  refine LinearMap.ext fun x => ?_
  have hx : x ∈ Algebra.adjoin B
      (Set.range (fun p : I × ℕ => RestrictedUq.E R B ζ p.1 p.2) ∪
        Set.range (fun p : I × ℕ => RestrictedUq.F R B ζ p.1 p.2) ∪
        Set.range (RestrictedUq.K R B ζ)) := by
    rw [RestrictedUq.adjoin_generators]
    exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨μ, rfl⟩
    · exact (hE i n).trans (specialisedPolarAdjoint_E i n).symm
    · exact (hF i n).trans (specialisedPolarAdjoint_F i n).symm
    · exact (hK μ).trans (specialisedPolarAdjoint_K μ).symm
  | algebraMap b =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h1, specialisedPolarAdjoint_one]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [hmul, specialisedPolarAdjoint_mul, hx, hy]

end Published3.SpecialisedPolarAdjointSanity
