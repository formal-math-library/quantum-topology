import Canon.Lemmas.Links.QuantumGroup.LusztigGenerators
import Canon.Lemmas.Links.QuantumGroup.PlusMinusRelations
import Canon.Lemmas.QuantumGroup.GeneratorSeparation
import Canon.Lemmas.QuantumGroup.LusztigParameter
import Canon.Lemmas.QuantumGroup.Sl2WeylParts
import Canon.Lemmas.QuantumGroup.UqBar
import Canon.Lemmas.RootSystem.RankOne
import Canon.Lemmas.StandardForms.CanonicalBasis.CrystalPresentation.NegPart
import Canon.Published.QuantumGroup.PlusMinus
import Canon.QuantumGroup.CartanSlTwo
import Canon.QuantumGroup.LusztigIntegralForm
import Canon.QuantumGroup.LusztigPBW
import Canon.QuantumGroup.Triangular

/-!
# Tests for the maps `x ↦ x⁺` and `x ↦ x⁻`

The maps have the values `E_i` and `F_i` at `θ_i` and are the only algebra maps with these values.
They are injective, and their images are the positive part and the negative part of the quantum
group, which meet in the scalars only.  At the parameter `q⁻¹` and for the root lattice the first
is the map `QuantumGroup.LusztigAlgebraB.toUqPos`.

For `x` of degree `ν` they satisfy `K_μ x⁺ = v^⟨μ, ν⟩ x⁺ K_μ` and `K_μ x⁻ = v^(-⟨μ, ν⟩) x⁻ K_μ`.  At
Lusztig's parameter the commutators of `x⁺` with `F_i` and of `x⁻` with `E_i` are given by the skew
derivations of `f`.  Divided powers go to divided powers, and the integral form of `f` to that of the
negative part.
-/

namespace Published.QuantumGroup.PlusMinusSanity

open _root_.QuantumGroup

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {v : (RatFunc ℚ)ˣ}
  (hv : v = genericParameter ℚ ∨ v = (genericParameter ℚ)⁻¹) (R : LatticeDatum C Λ)

/-- The first map sends `θ_i` to `E_i`. -/
theorem plusHom_theta (i : I) :
    plusHom hv R (LusztigAlgebraB.theta C i) = Uq.E (RatFunc ℚ) v R i :=
  FreeAlgebra.lift_ι_apply _ _

/-- The second map sends `θ_i` to `F_i`. -/
theorem minusHom_theta (i : I) :
    minusHom hv R (LusztigAlgebraB.theta C i) = Uq.F (RatFunc ℚ) v R i :=
  FreeAlgebra.lift_ι_apply _ _

/-- The first map is the only algebra map with `θ_i ↦ E_i`. -/
theorem eq_plusHom {φ : LusztigAlgebraB C →ₐ[RatFunc ℚ] Uq (RatFunc ℚ) v R}
    (h : ∀ i, φ (LusztigAlgebraB.theta C i) = Uq.E (RatFunc ℚ) v R i) : φ = plusHom hv R :=
  lusztigAlgebra_algHom_ext fun i => (h i).trans (plusHom_theta hv R i).symm

/-- The second map is the only algebra map with `θ_i ↦ F_i`. -/
theorem eq_minusHom {φ : LusztigAlgebraB C →ₐ[RatFunc ℚ] Uq (RatFunc ℚ) v R}
    (h : ∀ i, φ (LusztigAlgebraB.theta C i) = Uq.F (RatFunc ℚ) v R i) : φ = minusHom hv R :=
  lusztigAlgebra_algHom_ext fun i => (h i).trans (minusHom_theta hv R i).symm

/-- The map `x ↦ x⁺` is injective. -/
theorem plusHom_injective : Function.Injective (plusHom hv R) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := LusztigAlgebraB.mk_surjective C x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((lift_E_eq_zero_iff hv R a).mp hx)

/-- The map `x ↦ x⁻` is injective. -/
theorem minusHom_injective : Function.Injective (minusHom hv R) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := LusztigAlgebraB.mk_surjective C x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((lift_F_eq_zero_iff hv R a).mp hx)

/-- The image of `x ↦ x⁺` is the positive part of the quantum group. -/
theorem range_plusHom : (plusHom hv R).range = Uq.posPart (RatFunc ℚ) v R := by
  rw [← Algebra.map_top, ← adjoin_range_theta, AlgHom.map_adjoin, ← Set.range_comp]
  exact congrArg _ (congrArg Set.range (funext (plusHom_theta hv R)))

/-- The image of `x ↦ x⁻` is the negative part of the quantum group. -/
theorem range_minusHom : (minusHom hv R).range = Uq.negPart (RatFunc ℚ) v R := by
  rw [← Algebra.map_top, ← adjoin_range_theta, AlgHom.map_adjoin, ← Set.range_comp]
  exact congrArg _ (congrArg Set.range (funext (minusHom_theta hv R)))

/-- The images of the two maps meet in the scalars only, so `x⁺ = y⁻` happens for scalars only. -/
theorem range_inf_range : (minusHom hv R).range ⊓ (plusHom hv R).range = ⊥ := by
  rw [range_plusHom, range_minusHom]
  exact (Uq.adjoin_inf_adjoin_eq_bot (RatFunc ℚ) v R).2.1

/-- At the parameter `q⁻¹` and for the root lattice, `x ↦ x⁺` is the map `toUqPos`. -/
theorem plusHom_eq_toUqPos (C : CartanDatum I) :
    plusHom (Or.inr rfl) (RootDatum.rootLattice C) = LusztigAlgebraB.toUqPos C :=
  rfl

/-- The elements `x⁺` with `x` of degree `ν` are weight vectors for the adjoint action of the
torus: `K_μ x⁺ = v^⟨μ, ν⟩ x⁺ K_μ` with `⟨μ, ν⟩ = ∑ ν_i ⟨μ, α_i⟩`. -/
theorem K_mul_plusHom_apply (μ : Λ) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.weightSpace C ν) :
    Uq.K (RatFunc ℚ) v R μ * plusHom hv R x =
      ((v ^ (ν.sum fun i n => (n : ℤ) * R.pairing i μ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (plusHom hv R x * Uq.K (RatFunc ℚ) v R μ) :=
  K_mul_plusHom hv R μ hx

/-- The elements `x⁻` with `x` of degree `ν` have the opposite weight:
`K_μ x⁻ = v^(-⟨μ, ν⟩) x⁻ K_μ`. -/
theorem K_mul_minusHom_apply (μ : Λ) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.weightSpace C ν) :
    Uq.K (RatFunc ℚ) v R μ * minusHom hv R x =
      ((v ^ (-ν.sum fun i n => (n : ℤ) * R.pairing i μ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (minusHom hv R x * Uq.K (RatFunc ℚ) v R μ) :=
  K_mul_minusHom hv R μ hx

/-- Lusztig's commutation formula for `x⁺`, at his parameter `v = q⁻¹`:
`x⁺ F_i - F_i x⁺ = (r_i(x)⁺ K_i - K_i⁻¹ (_i r(x))⁺) / (v_i - v_i⁻¹)`. -/
theorem plusHom_commutator (i : I) (x : LusztigAlgebraB C) :
    plusHom (Or.inr rfl) R x * Uq.F (RatFunc ℚ) (genericParameter ℚ)⁻¹ R i -
        Uq.F (RatFunc ℚ) (genericParameter ℚ)⁻¹ R i * plusHom (Or.inr rfl) R x =
      (((((genericParameter ℚ)⁻¹ ^ C.d i : (RatFunc ℚ)ˣ)) : RatFunc ℚ) -
          (((genericParameter ℚ)⁻¹ ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ))⁻¹ •
        (plusHom (Or.inr rfl) R (LusztigAlgebraB.derRight C i x) *
            Uq.K (RatFunc ℚ) (genericParameter ℚ)⁻¹ R (R.root i) -
          Uq.K (RatFunc ℚ) (genericParameter ℚ)⁻¹ R (-R.root i) *
            plusHom (Or.inr rfl) R (LusztigAlgebraB.der C i x)) :=
  plusHom_mul_F_sub R i x

/-- Lusztig's commutation formula for `x⁻`, at his parameter `v = q⁻¹`:
`x⁻ E_i - E_i x⁻ = (r_i(x)⁻ K_i⁻¹ - K_i (_i r(x))⁻) / (v_i - v_i⁻¹)`. -/
theorem minusHom_commutator (i : I) (x : LusztigAlgebraB C) :
    minusHom (Or.inr rfl) R x * Uq.E (RatFunc ℚ) (genericParameter ℚ)⁻¹ R i -
        Uq.E (RatFunc ℚ) (genericParameter ℚ)⁻¹ R i * minusHom (Or.inr rfl) R x =
      (((((genericParameter ℚ)⁻¹ ^ C.d i : (RatFunc ℚ)ˣ)) : RatFunc ℚ) -
          (((genericParameter ℚ)⁻¹ ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ))⁻¹ •
        (minusHom (Or.inr rfl) R (LusztigAlgebraB.derRight C i x) *
            Uq.K (RatFunc ℚ) (genericParameter ℚ)⁻¹ R (-R.root i) -
          Uq.K (RatFunc ℚ) (genericParameter ℚ)⁻¹ R (R.root i) *
            minusHom (Or.inr rfl) R (LusztigAlgebraB.der C i x)) :=
  minusHom_mul_E_sub R i x

/-- The two maps send the divided powers `θ_i^(n)` to the divided powers of `E_i` and of `F_i`. -/
theorem plusHom_dividedPower (u : (RatFunc ℚ)ˣ) (i : I) (n : ℕ) :
    plusHom hv R (dividedPowerB u (LusztigAlgebraB.theta C i) n) =
        dividedPowerB u (Uq.E (RatFunc ℚ) v R i) n ∧
      minusHom hv R (dividedPowerB u (LusztigAlgebraB.theta C i) n) =
        dividedPowerB u (Uq.F (RatFunc ℚ) v R i) n := by
  simp [dividedPowerB]

/-- The two maps differ on every generator: `E_i ≠ F_i`. -/
theorem plusHom_theta_ne_minusHom_theta (i : I) :
    plusHom hv R (LusztigAlgebraB.theta C i) ≠ minusHom hv R (LusztigAlgebraB.theta C i) := by
  rw [plusHom_theta, minusHom_theta]
  refine Uq.E_ne_F_of_root_ne R i (fun h => ?_) ?_
  · have h1 := congrArg (R.pairing i) h
    rw [map_neg, R.pairing_root, C.cartan_diag] at h1
    have h2 := C.d_pos i
    omega
  · have h2 := Uq.indeterminate_pow_ne_inv (C.d_pos i).ne'
    rcases hv with rfl | rfl
    · exact h2
    · rw [inv_pow, inv_inv]
      exact h2.symm

/-- At the parameter `q`, `x ↦ x⁻` is the isomorphism of `f` onto the negative part by which the
library transports the canonical basis. -/
theorem minusHom_eq_toNeg :
    minusHom (Or.inl rfl) R = StandardForms.CanonicalBasis.CrystalPresentation.toNeg R :=
  rfl

/-- The map `x ↦ x⁻` sends Lusztig's integral form of `f` onto the integral form of `U⁻`. -/
theorem map_minusHom_integralForm :
    (LusztigAlgebraB.integralForm C).map
        ((minusHom (Or.inl rfl) R).restrictScalars (laurentSubalgebra ℤ ℚ)) =
      Uq.lusztigFormNeg ℤ ℚ R := by
  rw [LusztigAlgebraB.integralForm, LusztigAlgebraB.dividedPowerSubalgebra, AlgHom.map_adjoin,
    Uq.lusztigFormNeg, Uq.lusztigFormNegOver]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨i, n, rfl⟩, rfl⟩
    exact ⟨i, n, (plusHom_dividedPower (Or.inl rfl) R _ i n).2⟩
  · rintro ⟨i, n, rfl⟩
    exact ⟨_, ⟨i, n, rfl⟩, (plusHom_dividedPower (Or.inl rfl) R _ i n).2⟩

/-- For quantum `𝔰𝔩₂` the elements `θ⁺ = E` and `F` are different. -/
theorem plusHom_theta_slTwo_ne :
    plusHom (Or.inr rfl) (RootDatum.rootLattice CartanDatum.slTwo) (LusztigAlgebraB.theta _ 0) ≠
      Uq.F (RatFunc ℚ) (genericParameter ℚ)⁻¹ (RootDatum.rootLattice CartanDatum.slTwo) 0 := by
  rw [plusHom_theta]
  exact Uq.E_ne_F_of_isFiniteType (CartanDatum.isFiniteType_fin_one _)
    LusztigAlgebraB.inv_mk0_X_pow_ne_one 0 0

/-- For quantum `𝔰𝔩₂` the elements `θ⁻ = F` and `E` are different. -/
theorem minusHom_theta_slTwo_ne :
    minusHom (Or.inr rfl) (RootDatum.rootLattice CartanDatum.slTwo) (LusztigAlgebraB.theta _ 0) ≠
      Uq.E (RatFunc ℚ) (genericParameter ℚ)⁻¹ (RootDatum.rootLattice CartanDatum.slTwo) 0 := by
  rw [minusHom_theta]
  exact (Uq.E_ne_F_of_isFiniteType (CartanDatum.isFiniteType_fin_one _)
    LusztigAlgebraB.inv_mk0_X_pow_ne_one 0 0).symm

end Published.QuantumGroup.PlusMinusSanity
