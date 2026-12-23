import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.RootsOfUnity.Complex
import Canon.QuantumGroup.IntegralFormHopf
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.Sl2WeylRep
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Canon.Lemmas.QuantumGroup.RestrictedWeyl
import Canon.Lemmas.QuantumGroup.IntegralHopfValues

/-!
# Tests for the Hopf algebra structure on Lusztig's integral form

The structure maps of the integral form are the restrictions of those of the quantum group: the
inclusion commutes with the antipode, with the counit and, after embedding the tensor square of
the integral form into that of the quantum group, with the coproduct.  The values on the
generators are those of the sources: `K_μ` is group-like, `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`,
`Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`, `S E_i = -E_i K_i⁻¹`, `S F_i = -K_i F_i`, and the counit kills
the divided powers of positive degree.  The coproduct and the antipode of the divided powers
are computed, and the restriction determines the coproduct, the tensor square of the integral
form being embedded in that of the quantum group.  In the example of quantum `𝔰𝔩₂` over
`F[X, X⁻¹]`, `F` a field, the square of the antipode multiplies `E` by `X²` and is not the
identity.

The restricted quantum group at `ζ` carries the same structure, extended linearly from the integral
form: on `b ⊗ x` the coproduct, the counit and the antipode are read off from those of `x` in the
quantum group, the counit being evaluated at `X = ζ`.  The values on `K_μ`, on `E_i = E_i^(1)`, on
`F_i = F_i^(1)`, on the divided powers and on the binomial elements are those of the sources, and
the values on the divided powers and on the `K_μ` determine the three structure maps: an algebra map
with these values is the coproduct, the counit, the antipode (into the opposite algebra).  For
quantum `𝔰𝔩₂` at the fourth root of unity `i` the square of the antipode sends `E` to `-E` and is
not the identity, and the antipode of `E` is `-E K⁻¹`, not `-K⁻¹ E`.

The rational coefficients are harmless.  For a Cartan datum of finite type the integral form over
`ℤ[X, X⁻¹]` is a free module, so it is a Hopf algebra over `ℤ[X, X⁻¹]` and its base changes make
the restricted quantum group a Hopf algebra over every commutative ring
(`RestrictedUq.hopfAlgebraOfIsFiniteType`).  Over an algebra over the rational numbers that
structure is equal to the structure tested here.  Over every commutative ring it has the sources'
values on `K_μ`, `E_i` and `F_i`; over the field with `ℓ` elements, `ℓ` a prime, at `ζ = 1`, which
is the sources' reduction to positive characteristic, its coproduct, its counit and its antipode
are computed on `K_μ` and on all the divided powers, and over the field with two elements the
antipode of `E_i` is `E_i K_i⁻¹`, with no sign.
-/

namespace QuantumGroup.IntegralFormHopfSanity

open scoped TensorProduct

open Uq

section General

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
variable (F : Type*) [Field F]

/-- The antipode of the integral form over `F[X, X⁻¹]` is the restriction of the antipode of the
quantum group over `F(X)`. -/
theorem coe_antipode (x : lusztigForm F F R) :
    letI := lusztigFormHopfAlgebra R F
    ((HopfAlgebra.antipode (laurentSubalgebra F F) x :
        lusztigForm F F R) : Uq (RatFunc F) (genericParameter F) R) =
      HopfAlgebra.antipode (RatFunc F) (x : Uq (RatFunc F) (genericParameter F) R) :=
  rfl

/-- The counit of the integral form over `F[X, X⁻¹]` is the restriction of the counit of the
quantum group over `F(X)`. -/
theorem algebraMap_counit (x : lusztigForm F F R) :
    letI := lusztigFormHopfAlgebra R F
    algebraMap (laurentSubalgebra F F) (RatFunc F)
        (Coalgebra.counit (R := laurentSubalgebra F F) x) =
      Coalgebra.counit (R := RatFunc F) (x : Uq (RatFunc F) (genericParameter F) R) :=
  algebraMap_counit_lusztigForm F R x

/-- The coproduct of the integral form over `F[X, X⁻¹]` is the restriction of the coproduct of
the quantum group over `F(X)`: the canonical map from the tensor square of the integral form
over `F[X, X⁻¹]` to the tensor square of the quantum group over `F(X)` carries one to the
other. -/
theorem tensorVal_comul (x : lusztigForm F F R) :
    letI := lusztigFormHopfAlgebra R F
    haveI := isScalarTower (laurentSubalgebra F F) (genericParameter F) R
    (lusztigForm F F R).tensorVal
        (K := RatFunc F) (Coalgebra.comul (R := laurentSubalgebra F F) x) =
      Coalgebra.comul (R := RatFunc F) (x : Uq (RatFunc F) (genericParameter F) R) :=
  tensorVal_comul_lusztigForm F R x

/-- The restriction determines the coproduct: an element of the tensor square of the integral
form whose image in the tensor square of the quantum group is the coproduct of `x` there is the
coproduct of `x` in the integral form. -/
theorem comul_eq_of_tensorVal_eq (x : lusztigForm F F R)
    (t : lusztigForm F F R ⊗[laurentSubalgebra F F] lusztigForm F F R)
    (h : haveI := isScalarTower (laurentSubalgebra F F) (genericParameter F) R
      (lusztigForm F F R).tensorVal (K := RatFunc F) t =
        Coalgebra.comul (R := RatFunc F) (x : Uq (RatFunc F) (genericParameter F) R)) :
    letI := lusztigFormHopfAlgebra R F
    Coalgebra.comul (R := laurentSubalgebra F F) x = t := by
  have := isScalarTower (laurentSubalgebra F F) (genericParameter F) R
  have := Subalgebra.flat_of_isDedekindDomain (RatFunc F) (lusztigForm F F R)
  apply (lusztigForm F F R).tensorVal_injective (K := RatFunc F)
  rw [tensorVal_comul R F, h]

/-- `K_μ` is group-like in the integral form: `Δ K_μ = K_μ ⊗ K_μ`. -/
theorem comul_K (μ : Λ) :
    letI := lusztigFormHopfAlgebra R F
    Coalgebra.comul (R := laurentSubalgebra F F)
        (⟨K (RatFunc F) (genericParameter F) R μ, K_mem_lusztigForm μ⟩ :
          lusztigForm F F R) =
      (⟨K (RatFunc F) (genericParameter F) R μ, K_mem_lusztigForm μ⟩ :
          lusztigForm F F R) ⊗ₜ[laurentSubalgebra F F]
        (⟨K (RatFunc F) (genericParameter F) R μ, K_mem_lusztigForm μ⟩ :
          lusztigForm F F R) := by
  have h := comul_lusztigForm_eq_sum F R {()}
    (fun _ => ⟨K (RatFunc F) (genericParameter F) R μ, K_mem_lusztigForm μ⟩)
    (fun _ => ⟨K (RatFunc F) (genericParameter F) R μ, K_mem_lusztigForm μ⟩)
    ⟨K (RatFunc F) (genericParameter F) R μ, K_mem_lusztigForm μ⟩
    (by rw [Finset.sum_singleton]; exact Uq.comul_K μ)
  rw [Finset.sum_singleton] at h
  exact h

/-- `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i` in the integral form. -/
theorem comul_E (i : I) :
    letI := lusztigFormHopfAlgebra R F
    Coalgebra.comul (R := laurentSubalgebra F F)
        (⟨E (RatFunc F) (genericParameter F) R i, E_mem_lusztigForm i⟩ :
          lusztigForm F F R) =
      (⟨E (RatFunc F) (genericParameter F) R i, E_mem_lusztigForm i⟩ :
          lusztigForm F F R) ⊗ₜ[laurentSubalgebra F F]
        (⟨K (RatFunc F) (genericParameter F) R (R.root i), K_mem_lusztigForm _⟩ :
          lusztigForm F F R) +
      (1 : lusztigForm F F R) ⊗ₜ[laurentSubalgebra F F]
        (⟨E (RatFunc F) (genericParameter F) R i, E_mem_lusztigForm i⟩ :
          lusztigForm F F R) := by
  have h := comul_lusztigForm_eq_sum F R Finset.univ
    ![⟨E (RatFunc F) (genericParameter F) R i, E_mem_lusztigForm i⟩, 1]
    ![⟨K (RatFunc F) (genericParameter F) R (R.root i), K_mem_lusztigForm _⟩,
      ⟨E (RatFunc F) (genericParameter F) R i, E_mem_lusztigForm i⟩]
    ⟨E (RatFunc F) (genericParameter F) R i, E_mem_lusztigForm i⟩ (by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact Uq.comul_E i)
  rw [Fin.sum_univ_two] at h
  exact h

/-- `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i` in the integral form. -/
theorem comul_F (i : I) :
    letI := lusztigFormHopfAlgebra R F
    Coalgebra.comul (R := laurentSubalgebra F F)
        (⟨Uq.F (RatFunc F) (genericParameter F) R i, F_mem_lusztigForm i⟩ :
          lusztigForm F F R) =
      (⟨Uq.F (RatFunc F) (genericParameter F) R i, F_mem_lusztigForm i⟩ :
          lusztigForm F F R) ⊗ₜ[laurentSubalgebra F F]
        (1 : lusztigForm F F R) +
      (⟨K (RatFunc F) (genericParameter F) R (-R.root i), K_mem_lusztigForm _⟩ :
          lusztigForm F F R) ⊗ₜ[laurentSubalgebra F F]
        (⟨Uq.F (RatFunc F) (genericParameter F) R i, F_mem_lusztigForm i⟩ :
          lusztigForm F F R) := by
  have h := comul_lusztigForm_eq_sum F R Finset.univ
    ![⟨Uq.F (RatFunc F) (genericParameter F) R i, F_mem_lusztigForm i⟩,
      ⟨K (RatFunc F) (genericParameter F) R (-R.root i), K_mem_lusztigForm _⟩]
    ![1, ⟨Uq.F (RatFunc F) (genericParameter F) R i, F_mem_lusztigForm i⟩]
    ⟨Uq.F (RatFunc F) (genericParameter F) R i, F_mem_lusztigForm i⟩ (by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact Uq.comul_F i)
  rw [Fin.sum_univ_two] at h
  exact h

/-- The coproduct of a divided power, read in the tensor square of the quantum group:
`Δ E_i^(n) = ∑ s, q_i ^ (-s (n - s)) E_i^(s) ⊗ K_i^s E_i^(n - s)`. -/
theorem tensorVal_comul_dividedPower_E (i : I) (n : ℕ) :
    letI := lusztigFormHopfAlgebra R F
    haveI := isScalarTower (laurentSubalgebra F F) (genericParameter F) R
    (lusztigForm F F R).tensorVal
        (K := RatFunc F) (Coalgebra.comul (R := laurentSubalgebra F F)
        (⟨dividedPowerB (genericParameter F ^ C.d i) (E (RatFunc F) (genericParameter F) R i) n,
          dividedPower_E_mem_lusztigForm i n⟩ :
          lusztigForm F F R)) =
      ∑ s ∈ Finset.range (n + 1),
        ((((genericParameter F ^ C.d i)⁻¹ : (RatFunc F)ˣ) : RatFunc F) ^ (s * (n - s))) •
          (dividedPowerB (genericParameter F ^ C.d i) (E (RatFunc F) (genericParameter F) R i) s
            ⊗ₜ[RatFunc F]
            (K (RatFunc F) (genericParameter F) R (R.root i) ^ s *
              dividedPowerB (genericParameter F ^ C.d i)
                (E (RatFunc F) (genericParameter F) R i) (n - s))) := by
  have hn : qFactorial (genericParameter F ^ C.d i) n ≠ 0 :=
    qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter F) ratFuncX_zpow_eq_one
      (C.d_pos i).ne') n
  rw [tensorVal_comul R F, ← dividedPower_comulE i n hn]
  change Uq.comul (RatFunc F) (genericParameter F) R _ = _
  rw [map_dividedPower, Uq.comul_E]
  rfl

/-- The counit of the integral form sends `K_μ` to `1`. -/
theorem counit_K (μ : Λ) :
    letI := lusztigFormHopfAlgebra R F
    Coalgebra.counit (R := laurentSubalgebra F F)
      (⟨K (RatFunc F) (genericParameter F) R μ, K_mem_lusztigForm μ⟩ :
        lusztigForm F F R) = 1 := by
  apply IsFractionRing.injective (laurentSubalgebra F F) (RatFunc F)
  rw [algebraMap_counit R F, map_one]
  exact Uq.counit_K μ

/-- The counit of the integral form kills the divided powers `E_i^(n)`, `n > 0`. -/
theorem counit_dividedPower_E (i : I) (n : ℕ) :
    letI := lusztigFormHopfAlgebra R F
    Coalgebra.counit (R := laurentSubalgebra F F)
      (⟨dividedPowerB (genericParameter F ^ C.d i) (E (RatFunc F) (genericParameter F) R i)
          (n + 1), dividedPower_E_mem_lusztigForm i (n + 1)⟩ :
        lusztigForm F F R) = 0 := by
  apply IsFractionRing.injective (laurentSubalgebra F F) (RatFunc F)
  rw [algebraMap_counit R F, map_zero]
  change Uq.counit (RatFunc F) (genericParameter F) R _ = 0
  rw [map_dividedPower, Uq.counit_E, dividedPower_eq_inv_smul, pow_succ, mul_zero, smul_zero]

/-- The counit of the integral form kills the divided powers `F_i^(n)`, `n > 0`. -/
theorem counit_dividedPower_F (i : I) (n : ℕ) :
    letI := lusztigFormHopfAlgebra R F
    Coalgebra.counit (R := laurentSubalgebra F F)
      (⟨dividedPowerB (genericParameter F ^ C.d i) (Uq.F (RatFunc F) (genericParameter F) R i)
          (n + 1), dividedPower_F_mem_lusztigForm i (n + 1)⟩ :
        lusztigForm F F R) = 0 := by
  apply IsFractionRing.injective (laurentSubalgebra F F) (RatFunc F)
  rw [algebraMap_counit R F, map_zero]
  change Uq.counit (RatFunc F) (genericParameter F) R _ = 0
  rw [map_dividedPower, Uq.counit_F, dividedPower_eq_inv_smul, pow_succ, mul_zero, smul_zero]

/-- `S E_i = -E_i K_i⁻¹` in the integral form. -/
theorem antipode_E (i : I) :
    letI := lusztigFormHopfAlgebra R F
    ((HopfAlgebra.antipode (laurentSubalgebra F F)
        (⟨E (RatFunc F) (genericParameter F) R i, E_mem_lusztigForm i⟩ :
          lusztigForm F F R) :
        lusztigForm F F R) : Uq (RatFunc F) (genericParameter F) R) =
      -(E (RatFunc F) (genericParameter F) R i * K (RatFunc F) (genericParameter F) R
        (-R.root i)) := by
  change (Uq.antipode (RatFunc F) (genericParameter F) R
    (E (RatFunc F) (genericParameter F) R i)).unop = _
  rw [Uq.antipode_E, MulOpposite.unop_op]

/-- `S F_i = -K_i F_i` in the integral form. -/
theorem antipode_F (i : I) :
    letI := lusztigFormHopfAlgebra R F
    ((HopfAlgebra.antipode (laurentSubalgebra F F)
        (⟨Uq.F (RatFunc F) (genericParameter F) R i, F_mem_lusztigForm i⟩ :
          lusztigForm F F R) :
        lusztigForm F F R) : Uq (RatFunc F) (genericParameter F) R) =
      -(K (RatFunc F) (genericParameter F) R (R.root i) *
        Uq.F (RatFunc F) (genericParameter F) R i) := by
  change (Uq.antipode (RatFunc F) (genericParameter F) R
    (Uq.F (RatFunc F) (genericParameter F) R i)).unop = _
  rw [Uq.antipode_F, MulOpposite.unop_op]

/-- `S K_μ = K_(-μ)` in the integral form. -/
theorem antipode_K (μ : Λ) :
    letI := lusztigFormHopfAlgebra R F
    ((HopfAlgebra.antipode (laurentSubalgebra F F)
        (⟨K (RatFunc F) (genericParameter F) R μ, K_mem_lusztigForm μ⟩ :
          lusztigForm F F R) :
        lusztigForm F F R) : Uq (RatFunc F) (genericParameter F) R) =
      K (RatFunc F) (genericParameter F) R (-μ) := by
  change (Uq.antipode (RatFunc F) (genericParameter F) R
    (K (RatFunc F) (genericParameter F) R μ)).unop = _
  rw [Uq.antipode_K, MulOpposite.unop_op]

/-- The square of the antipode multiplies `E_i` by `q_i²`: `S (S E_i) = K_i E_i K_i⁻¹`. -/
theorem antipode_antipode_E (i : I) :
    letI := lusztigFormHopfAlgebra R F
    ((HopfAlgebra.antipode (laurentSubalgebra F F)
        (HopfAlgebra.antipode (laurentSubalgebra F F)
          (⟨E (RatFunc F) (genericParameter F) R i, E_mem_lusztigForm i⟩ :
            lusztigForm F F R)) :
        lusztigForm F F R) : Uq (RatFunc F) (genericParameter F) R) =
      ((genericParameter F ^ (2 * (C.d i : ℤ)) : (RatFunc F)ˣ) : RatFunc F) •
        E (RatFunc F) (genericParameter F) R i := by
  change (Uq.antipode (RatFunc F) (genericParameter F) R
    (Uq.antipode (RatFunc F) (genericParameter F) R
      (E (RatFunc F) (genericParameter F) R i)).unop).unop = _
  rw [Uq.antipode_E, MulOpposite.unop_op, map_neg, map_mul, Uq.antipode_E, Uq.antipode_K,
    neg_neg, MulOpposite.unop_neg, MulOpposite.unop_mul, MulOpposite.unop_op,
    MulOpposite.unop_op, mul_neg, neg_neg, ← mul_assoc, K_mul_E, pairing_root_self,
    smul_mul_assoc, mul_assoc, K_mul_K_neg, mul_one]

end General

/-! ### Quantum `𝔰𝔩₂` over `F[X, X⁻¹]`, for a field `F` -/

section Sl2

variable (F : Type*) [Field F]

/-- In quantum `𝔰𝔩₂` over `F(X)`, with `q = X`, the generator `E` is not zero: it acts by a
nonzero matrix on the Weyl module of dimension two. -/
theorem E_ne_zero_sl2 :
    Uq.E (RatFunc F) (genericParameter F) (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 ≠ 0 := by
  have hv : ∀ n : ℤ, (genericParameter F ^ (CartanDatum.typeA 1).d default) ^ n = 1 → n = 0 :=
    pow_zpow_eq_one (genericParameter F) ratFuncX_zpow_eq_one
      ((CartanDatum.typeA 1).d_pos default).ne'
  intro h0
  have h1 := congrArg (Sl2Weyl.rootLatticeRep (genericParameter F) 1
    (val_sub_val_inv_ne_zero _ hv)) h0
  rw [Sl2Weyl.rootLatticeRep_E, map_zero] at h1
  have h2 := congrFun (congrFun h1 0) 1
  rw [Sl2Weyl.E_apply] at h2
  simp at h2

/-- In the integral form of quantum `𝔰𝔩₂` over `F[X, X⁻¹]`, the antipode sends `E` to
`-E K⁻¹`. -/
theorem antipode_E_sl2 :
    letI := lusztigFormHopfAlgebra (RootDatum.rootLattice (CartanDatum.typeA 1)) F
    ((HopfAlgebra.antipode (laurentSubalgebra F F)
        (⟨Uq.E (RatFunc F) (genericParameter F) (RootDatum.rootLattice (CartanDatum.typeA 1)) 0,
          E_mem_lusztigForm 0⟩ : lusztigForm F F (RootDatum.rootLattice (CartanDatum.typeA 1))) :
        lusztigForm F F
          (RootDatum.rootLattice (CartanDatum.typeA 1))) :
      Uq (RatFunc F) (genericParameter F) (RootDatum.rootLattice (CartanDatum.typeA 1))) =
      -(Uq.E (RatFunc F) (genericParameter F) (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 *
        Uq.K (RatFunc F) (genericParameter F) (RootDatum.rootLattice (CartanDatum.typeA 1))
          (-(RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) :=
  antipode_E _ F 0

/-- In the integral form of quantum `𝔰𝔩₂` over `F[X, X⁻¹]` the antipode is not an involution:
its square multiplies `E` by `X²`, and `E ≠ 0`. -/
theorem antipode_antipode_ne_sl2 :
    letI := lusztigFormHopfAlgebra (RootDatum.rootLattice (CartanDatum.typeA 1)) F
    ∃ x : lusztigForm F F
        (RootDatum.rootLattice (CartanDatum.typeA 1)),
      HopfAlgebra.antipode (laurentSubalgebra F F)
        (HopfAlgebra.antipode (laurentSubalgebra F F) x) ≠ x := by
  refine ⟨⟨_, E_mem_lusztigForm 0⟩, fun h => ?_⟩
  have h1 := congrArg Subtype.val h
  have h2 := antipode_antipode_E (RootDatum.rootLattice (CartanDatum.typeA 1)) F 0
  rw [h2] at h1
  have h3 : (((genericParameter F ^ (2 * ((CartanDatum.typeA 1).d 0 : ℤ)) : (RatFunc F)ˣ) :
      RatFunc F) - 1) • Uq.E (RatFunc F) (genericParameter F)
        (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact h1
  rcases smul_eq_zero.mp h3 with h4 | h4
  · have h5 : genericParameter F ^ (2 * ((CartanDatum.typeA 1).d 0 : ℤ)) = 1 :=
      Units.ext (sub_eq_zero.mp h4)
    have h6 := ratFuncX_zpow_eq_one _ h5
    have h7 := (CartanDatum.typeA 1).d_pos 0
    omega
  · exact E_ne_zero_sl2 F h4

end Sl2

/-! ### The restricted quantum group at a value of the parameter -/

section Restricted

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (B : Type*) [CommRing B] [Algebra ℚ B] (ζ : Bˣ)

/-- The antipode of the restricted quantum group is the antipode of `U_q(𝔤)` extended linearly:
`S (b ⊗ x) = b ⊗ y` when `y`, in the integral form, is the antipode of `x` in `U_q(𝔤)`. -/
theorem restricted_antipode_tmul (b : B)
    (x y : lusztigForm ℤ ℚ R)
    (h : HopfAlgebra.antipode (RatFunc ℚ) (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) = y) :
    letI := specializationAlgebra B ζ
    letI := RestrictedUq.hopfAlgebra R B ζ
    HopfAlgebra.antipode B (A := RestrictedUq R B ζ)
        (b ⊗ₜ[laurentSubalgebra ℤ ℚ] x) =
      b ⊗ₜ[laurentSubalgebra ℤ ℚ] y :=
  RestrictedUq.antipode_tmul R B ζ b x y h

/-- The counit of the restricted quantum group is the counit of `U_q(𝔤)` evaluated at `X = ζ`:
`ε (b ⊗ x) = a(ζ) b` when the Laurent polynomial `a` with integer coefficients is the counit of
`x` in `U_q(𝔤)`. -/
theorem restricted_counit_tmul (b : B)
    (x : lusztigForm ℤ ℚ R)
    (a : laurentSubalgebra ℤ ℚ)
    (h : Coalgebra.counit (R := RatFunc ℚ) (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) = a) :
    letI := specializationAlgebra B ζ
    letI := RestrictedUq.hopfAlgebra R B ζ
    Coalgebra.counit (R := B) (A := RestrictedUq R B ζ)
        (b ⊗ₜ[laurentSubalgebra ℤ ℚ] x) =
      algebraMap (laurentSubalgebra ℤ ℚ) B a * b :=
  RestrictedUq.counit_tmul R B ζ b x a h

/-- The coproduct of the restricted quantum group is the coproduct of `U_q(𝔤)` extended
linearly: if `Δ x = ∑ i, u i ⊗ v i` in `U_q(𝔤) ⊗ U_q(𝔤)` with `u i`, `v i` in the integral form,
then `Δ (b ⊗ x) = ∑ i, (b ⊗ u i) ⊗ (1 ⊗ v i)`. -/
theorem restricted_comul_tmul {ι : Type*} (s : Finset ι)
    (u v : ι → lusztigForm ℤ ℚ R)
    (b : B) (x : lusztigForm ℤ ℚ R)
    (h : Coalgebra.comul (R := RatFunc ℚ) (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) =
      ∑ i ∈ s, (u i : Uq (RatFunc ℚ) (genericParameter ℚ) R) ⊗ₜ[RatFunc ℚ]
        (v i : Uq (RatFunc ℚ) (genericParameter ℚ) R)) :
    letI := specializationAlgebra B ζ
    letI := RestrictedUq.hopfAlgebra R B ζ
    Coalgebra.comul (R := B) (A := RestrictedUq R B ζ)
        (b ⊗ₜ[laurentSubalgebra ℤ ℚ] x) =
      ∑ i ∈ s, (b ⊗ₜ[laurentSubalgebra ℤ ℚ] u i : RestrictedUq R B ζ) ⊗ₜ[B]
        ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] v i : RestrictedUq R B ζ) :=
  RestrictedUq.comul_tmul R B ζ s u v b x h

/-- `K_μ` is group-like in the restricted quantum group: `Δ K_μ = K_μ ⊗ K_μ`. -/
theorem restricted_comul_K (μ : Λ) :
    letI := RestrictedUq.hopfAlgebra R B ζ
    Coalgebra.comul (R := B) (RestrictedUq.K R B ζ μ) =
      RestrictedUq.K R B ζ μ ⊗ₜ[B] RestrictedUq.K R B ζ μ :=
  RestrictedUq.comul_K R B ζ μ

/-- The counit of the restricted quantum group sends `K_μ` to `1`. -/
theorem restricted_counit_K (μ : Λ) :
    letI := RestrictedUq.hopfAlgebra R B ζ
    Coalgebra.counit (R := B) (RestrictedUq.K R B ζ μ) = 1 :=
  RestrictedUq.counit_K R B ζ μ

/-- The antipode of the restricted quantum group sends `K_μ` to `K_(-μ)`. -/
theorem restricted_antipode_K (μ : Λ) :
    letI := RestrictedUq.hopfAlgebra R B ζ
    HopfAlgebra.antipode B (RestrictedUq.K R B ζ μ) = RestrictedUq.K R B ζ (-μ) :=
  RestrictedUq.antipode_K R B ζ μ

/-- `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i` in the restricted quantum group. -/
theorem restricted_comul_E (i : I) :
    letI := RestrictedUq.hopfAlgebra R B ζ
    Coalgebra.comul (R := B) (RestrictedUq.E R B ζ i 1) =
      RestrictedUq.E R B ζ i 1 ⊗ₜ[B] RestrictedUq.K R B ζ (R.root i) +
        1 ⊗ₜ[B] RestrictedUq.E R B ζ i 1 :=
  RestrictedUq.comul_E_one R B ζ i

/-- `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i` in the restricted quantum group. -/
theorem restricted_comul_F (i : I) :
    letI := RestrictedUq.hopfAlgebra R B ζ
    Coalgebra.comul (R := B) (RestrictedUq.F R B ζ i 1) =
      RestrictedUq.F R B ζ i 1 ⊗ₜ[B] 1 +
        RestrictedUq.K R B ζ (-R.root i) ⊗ₜ[B] RestrictedUq.F R B ζ i 1 :=
  RestrictedUq.comul_F_one R B ζ i

/-- The coproduct of a divided power in the restricted quantum group:
`Δ E_i^(n) = ∑ s, ζ_i ^ (-s (n - s)) E_i^(s) ⊗ K_i^s E_i^(n - s)`, with `ζ_i = ζ ^ d_i`. -/
theorem restricted_comul_dividedPower_E (i : I) (n : ℕ) :
    letI := RestrictedUq.hopfAlgebra R B ζ
    Coalgebra.comul (R := B) (RestrictedUq.E R B ζ i n) =
      ∑ s ∈ Finset.range (n + 1), ((((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (s * (n - s))) •
        (RestrictedUq.E R B ζ i s ⊗ₜ[B]
          (RestrictedUq.K R B ζ (R.root i) ^ s * RestrictedUq.E R B ζ i (n - s))) :=
  RestrictedUq.comul_E R B ζ i n

/-- The coproduct of a divided power in the restricted quantum group:
`Δ F_i^(n) = ∑ s, ζ_i ^ (s (n - s)) F_i^(s) K_i^(-(n - s)) ⊗ F_i^(n - s)`, with
`ζ_i = ζ ^ d_i`. -/
theorem restricted_comul_dividedPower_F (i : I) (n : ℕ) :
    letI := RestrictedUq.hopfAlgebra R B ζ
    Coalgebra.comul (R := B) (RestrictedUq.F R B ζ i n) =
      ∑ s ∈ Finset.range (n + 1), (((ζ ^ C.d i : Bˣ) : B) ^ (s * (n - s))) •
        ((RestrictedUq.F R B ζ i s * RestrictedUq.K R B ζ (-R.root i) ^ (n - s)) ⊗ₜ[B]
          RestrictedUq.F R B ζ i (n - s)) :=
  RestrictedUq.comul_F R B ζ i n

/-- The antipode of a divided power in the restricted quantum group:
`S E_i^(n) = (-1)^n ζ_i ^ (-n (n - 1)) E_i^(n) K_i^(-n)`, with `ζ_i = ζ ^ d_i`. -/
theorem restricted_antipode_dividedPower_E (i : I) (n : ℕ) :
    letI := RestrictedUq.hopfAlgebra R B ζ
    HopfAlgebra.antipode B (RestrictedUq.E R B ζ i n) =
      ((-1 : B) ^ n * (((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (n * (n - 1))) •
        (RestrictedUq.E R B ζ i n * RestrictedUq.K R B ζ (-R.root i) ^ n) :=
  RestrictedUq.antipode_E R B ζ i n

/-- The antipode of a divided power in the restricted quantum group:
`S F_i^(n) = (-1)^n ζ_i ^ (n (n - 1)) K_i^n F_i^(n)`, with `ζ_i = ζ ^ d_i`. -/
theorem restricted_antipode_dividedPower_F (i : I) (n : ℕ) :
    letI := RestrictedUq.hopfAlgebra R B ζ
    HopfAlgebra.antipode B (RestrictedUq.F R B ζ i n) =
      ((-1 : B) ^ n * ((ζ ^ C.d i : Bˣ) : B) ^ (n * (n - 1))) •
        (RestrictedUq.K R B ζ (R.root i) ^ n * RestrictedUq.F R B ζ i n) :=
  RestrictedUq.antipode_F R B ζ i n

/-- The counit of the restricted quantum group kills the divided powers `E_i^(n)`, `n > 0`. -/
theorem restricted_counit_E (i : I) (n : ℕ) :
    letI := RestrictedUq.hopfAlgebra R B ζ
    Coalgebra.counit (R := B) (RestrictedUq.E R B ζ i n) = if n = 0 then 1 else 0 :=
  RestrictedUq.counit_E R B ζ i n

/-- The counit of the restricted quantum group kills the divided powers `F_i^(n)`, `n > 0`. -/
theorem restricted_counit_F (i : I) (n : ℕ) :
    letI := RestrictedUq.hopfAlgebra R B ζ
    Coalgebra.counit (R := B) (RestrictedUq.F R B ζ i n) = if n = 0 then 1 else 0 :=
  RestrictedUq.counit_F R B ζ i n

/-- The counit of the restricted quantum group sends the binomial element `[K_i; 0 choose t]`
to `0` for `t > 0`: the trivial module has weight zero. -/
theorem restricted_counit_kBinomial (i : I) (t : ℕ) :
    letI := RestrictedUq.hopfAlgebra R B ζ
    Coalgebra.counit (R := B) (RestrictedUq.kBinomial R B ζ i 0 t) = if t = 0 then 1 else 0 :=
  RestrictedUq.counit_kBinomial_zero R B ζ i t

/-- `S E_i = -E_i K_i⁻¹` in the restricted quantum group. -/
theorem restricted_antipode_E (i : I) :
    letI := RestrictedUq.hopfAlgebra R B ζ
    HopfAlgebra.antipode B (RestrictedUq.E R B ζ i 1) =
      -(RestrictedUq.E R B ζ i 1 * RestrictedUq.K R B ζ (-R.root i)) :=
  RestrictedUq.antipode_E_one R B ζ i

/-- `S F_i = -K_i F_i` in the restricted quantum group. -/
theorem restricted_antipode_F (i : I) :
    letI := RestrictedUq.hopfAlgebra R B ζ
    HopfAlgebra.antipode B (RestrictedUq.F R B ζ i 1) =
      -(RestrictedUq.K R B ζ (R.root i) * RestrictedUq.F R B ζ i 1) :=
  RestrictedUq.antipode_F_one R B ζ i

/-- The square of the antipode of the restricted quantum group conjugates `E_i` by `K_i`:
`S (S E_i) = K_i E_i K_i⁻¹`. -/
theorem restricted_antipode_antipode_E (i : I) :
    letI := RestrictedUq.hopfAlgebra R B ζ
    HopfAlgebra.antipode B (HopfAlgebra.antipode B (RestrictedUq.E R B ζ i 1)) =
      RestrictedUq.K R B ζ (R.root i) * RestrictedUq.E R B ζ i 1 *
        RestrictedUq.K R B ζ (-R.root i) := by
  rw [RestrictedUq.antipode_E_one, map_neg, HopfAlgebra.antipode_mul_antidistrib,
    RestrictedUq.antipode_E_one, RestrictedUq.antipode_K, neg_neg, mul_neg, neg_neg, mul_assoc]

/-- The coproduct of the restricted quantum group is determined by its values on the generators:
an algebra map into the tensor square that takes the sources' values on the divided powers
`E_i^(n)`, `F_i^(n)` and on the elements `K_μ` is the coproduct. -/
theorem restricted_comulAlgHom_unique
    (Δ' : RestrictedUq R B ζ →ₐ[B] RestrictedUq R B ζ ⊗[B] RestrictedUq R B ζ)
    (hE : ∀ i n, Δ' (RestrictedUq.E R B ζ i n) =
      ∑ s ∈ Finset.range (n + 1), ((((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (s * (n - s))) •
        (RestrictedUq.E R B ζ i s ⊗ₜ[B]
          (RestrictedUq.K R B ζ (R.root i) ^ s * RestrictedUq.E R B ζ i (n - s))))
    (hF : ∀ i n, Δ' (RestrictedUq.F R B ζ i n) =
      ∑ s ∈ Finset.range (n + 1), (((ζ ^ C.d i : Bˣ) : B) ^ (s * (n - s))) •
        ((RestrictedUq.F R B ζ i s * RestrictedUq.K R B ζ (-R.root i) ^ (n - s)) ⊗ₜ[B]
          RestrictedUq.F R B ζ i (n - s)))
    (hK : ∀ μ, Δ' (RestrictedUq.K R B ζ μ) =
      RestrictedUq.K R B ζ μ ⊗ₜ[B] RestrictedUq.K R B ζ μ) :
    letI := RestrictedUq.hopfAlgebra R B ζ
    Δ' = Bialgebra.comulAlgHom B (RestrictedUq R B ζ) := by
  refine RestrictedUq.algHom_ext R B ζ (fun i n => ?_) (fun i n => ?_) (fun μ => ?_)
  · rw [hE, Bialgebra.comulAlgHom_apply, RestrictedUq.comul_E]
  · rw [hF, Bialgebra.comulAlgHom_apply, RestrictedUq.comul_F]
  · rw [hK, Bialgebra.comulAlgHom_apply, RestrictedUq.comul_K]

/-- The counit of the restricted quantum group is determined by its values on the generators:
an algebra map to the coefficients that kills the divided powers `E_i^(n)`, `F_i^(n)` of positive
degree and sends the elements `K_μ` to `1` is the counit. -/
theorem restricted_counitAlgHom_unique (ε' : RestrictedUq R B ζ →ₐ[B] B)
    (hE : ∀ i n, ε' (RestrictedUq.E R B ζ i n) = if n = 0 then 1 else 0)
    (hF : ∀ i n, ε' (RestrictedUq.F R B ζ i n) = if n = 0 then 1 else 0)
    (hK : ∀ μ, ε' (RestrictedUq.K R B ζ μ) = 1) :
    letI := RestrictedUq.hopfAlgebra R B ζ
    ε' = Bialgebra.counitAlgHom B (RestrictedUq R B ζ) := by
  refine RestrictedUq.algHom_ext R B ζ (fun i n => ?_) (fun i n => ?_) (fun μ => ?_)
  · rw [hE, Bialgebra.counitAlgHom_apply, RestrictedUq.counit_E]
  · rw [hF, Bialgebra.counitAlgHom_apply, RestrictedUq.counit_F]
  · rw [hK, Bialgebra.counitAlgHom_apply, RestrictedUq.counit_K]

/-- The antipode of the restricted quantum group is determined by its values on the generators:
an algebra map to the opposite algebra that takes the sources' values on the divided powers
`E_i^(n)`, `F_i^(n)` and on the elements `K_μ` is the antipode. -/
theorem restricted_antipodeAlgHomOp_unique
    (S' : RestrictedUq R B ζ →ₐ[B] (RestrictedUq R B ζ)ᵐᵒᵖ)
    (hE : ∀ i n, S' (RestrictedUq.E R B ζ i n) =
      MulOpposite.op (((-1 : B) ^ n * (((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (n * (n - 1))) •
        (RestrictedUq.E R B ζ i n * RestrictedUq.K R B ζ (-R.root i) ^ n)))
    (hF : ∀ i n, S' (RestrictedUq.F R B ζ i n) =
      MulOpposite.op (((-1 : B) ^ n * ((ζ ^ C.d i : Bˣ) : B) ^ (n * (n - 1))) •
        (RestrictedUq.K R B ζ (R.root i) ^ n * RestrictedUq.F R B ζ i n)))
    (hK : ∀ μ, S' (RestrictedUq.K R B ζ μ) = MulOpposite.op (RestrictedUq.K R B ζ (-μ))) :
    letI := RestrictedUq.hopfAlgebra R B ζ
    S' = HopfAlgebra.antipodeAlgHomOp B (RestrictedUq R B ζ) := by
  refine RestrictedUq.algHom_ext R B ζ (fun i n => ?_) (fun i n => ?_) (fun μ => ?_)
  · rw [hE, HopfAlgebra.antipodeAlgHomOp_apply, RestrictedUq.antipode_E]
  · rw [hF, HopfAlgebra.antipodeAlgHomOp_apply, RestrictedUq.antipode_F]
  · rw [hK, HopfAlgebra.antipodeAlgHomOp_apply, RestrictedUq.antipode_K]

end Restricted

/-! ### Restricted quantum `𝔰𝔩₂` at the fourth root of unity `i` -/

section ZetaFour

/-- At the fourth root of unity `i`, the antipode of restricted quantum `𝔰𝔩₂` over the complex
numbers sends `E` to `-E K⁻¹`. -/
theorem restricted_antipode_E_zetaFour :
    letI := RestrictedUq.hopfAlgebra (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
      (Units.mk0 Complex.I Complex.I_ne_zero)
    HopfAlgebra.antipode ℂ (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
        (Units.mk0 Complex.I Complex.I_ne_zero) 0 1) =
      -(RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
          (Units.mk0 Complex.I Complex.I_ne_zero) 0 1 *
        RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
          (Units.mk0 Complex.I Complex.I_ne_zero)
          (-(RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) :=
  RestrictedUq.antipode_E_one _ ℂ _ 0

/-- At the fourth root of unity `i`, the antipode of restricted quantum `𝔰𝔩₂` over the complex
numbers sends `F` to `-K F`. -/
theorem restricted_antipode_F_zetaFour :
    letI := RestrictedUq.hopfAlgebra (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
      (Units.mk0 Complex.I Complex.I_ne_zero)
    HopfAlgebra.antipode ℂ (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
        (Units.mk0 Complex.I Complex.I_ne_zero) 0 1) =
      -(RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
          (Units.mk0 Complex.I Complex.I_ne_zero)
          ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0) *
        RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
          (Units.mk0 Complex.I Complex.I_ne_zero) 0 1) :=
  RestrictedUq.antipode_F_one _ ℂ _ 0

/-- In restricted quantum `𝔰𝔩₂` at the fourth root of unity `i`, `K⁻¹ E = -E K⁻¹`. -/
theorem K_neg_mul_E_zetaFour :
    RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
        (Units.mk0 Complex.I Complex.I_ne_zero)
        (-(RootDatum.rootLattice (CartanDatum.typeA 1)).root 0) *
      RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
        (Units.mk0 Complex.I Complex.I_ne_zero) 0 1 =
      -(RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
          (Units.mk0 Complex.I Complex.I_ne_zero) 0 1 *
        RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
          (Units.mk0 Complex.I Complex.I_ne_zero)
          (-(RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) := by
  have h2 : (RootDatum.rootLattice (CartanDatum.typeA 1)).pairing 0
      ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0) = 2 := by
    have h := (RootDatum.rootLattice (CartanDatum.typeA 1)).pairing_root 0 0
    have hd : ((CartanDatum.typeA 1).d 0 : ℤ) = 1 := rfl
    rw [hd, one_mul] at h
    rw [h]
    exact (CartanDatum.typeA 1).cartan_diag 0
  rw [RestrictedUq.K_mul_E, pow_one, map_neg, h2]
  have h3 : (((Units.mk0 Complex.I Complex.I_ne_zero) ^ (-2 : ℤ) : ℂˣ) : ℂ) = -1 := by
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, zpow_neg, zpow_ofNat, Complex.I_sq]
    norm_num
  rw [h3]
  refine eq_neg_of_add_eq_zero_left ?_
  nth_rewrite 2 [← one_smul ℂ
    (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
        (Units.mk0 Complex.I Complex.I_ne_zero) 0 1 *
      RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
        (Units.mk0 Complex.I Complex.I_ne_zero)
        (-(RootDatum.rootLattice (CartanDatum.typeA 1)).root 0))]
  rw [← add_smul, neg_add_cancel, zero_smul]

/-- In restricted quantum `𝔰𝔩₂` at the fourth root of unity `i` the antipode of `E` is
`-E K⁻¹`, which differs from `-K⁻¹ E = E K⁻¹`. -/
theorem restricted_antipode_E_ne_zetaFour :
    letI := RestrictedUq.hopfAlgebra (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
      (Units.mk0 Complex.I Complex.I_ne_zero)
    HopfAlgebra.antipode ℂ (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
        (Units.mk0 Complex.I Complex.I_ne_zero) 0 1) ≠
      -(RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
          (Units.mk0 Complex.I Complex.I_ne_zero)
          (-(RootDatum.rootLattice (CartanDatum.typeA 1)).root 0) *
        RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
          (Units.mk0 Complex.I Complex.I_ne_zero) 0 1) := by
  rw [RestrictedUq.antipode_E_one, K_neg_mul_E_zetaFour, neg_neg]
  intro h
  have h1 : (2 : ℂ) • (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
        (Units.mk0 Complex.I Complex.I_ne_zero) 0 1 *
      RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
        (Units.mk0 Complex.I Complex.I_ne_zero)
        (-(RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel _
  have h2 := congrArg (fun x => ((2 : ℂ)⁻¹ • x) *
    RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
      (Units.mk0 Complex.I Complex.I_ne_zero)
      ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) h1
  simp only [smul_smul, smul_zero, zero_mul] at h2
  rw [inv_mul_cancel₀ two_ne_zero, one_smul, mul_assoc, RestrictedUq.K_mul_K,
    neg_add_cancel, RestrictedUq.K_zero, mul_one] at h2
  exact RestrictedUq.E_ne_zero ℂ (Units.mk0 Complex.I Complex.I_ne_zero) 1 h2

/-- In restricted quantum `𝔰𝔩₂` at the fourth root of unity `i` the square of the antipode sends
`E` to `-E`. -/
theorem restricted_antipode_antipode_E_zetaFour :
    letI := RestrictedUq.hopfAlgebra (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
      (Units.mk0 Complex.I Complex.I_ne_zero)
    HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ
        (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
          (Units.mk0 Complex.I Complex.I_ne_zero) 0 1)) =
      -RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
        (Units.mk0 Complex.I Complex.I_ne_zero) 0 1 := by
  have h := restricted_antipode_antipode_E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
    (Units.mk0 Complex.I Complex.I_ne_zero) 0
  have h1 := congrArg (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
    (Units.mk0 Complex.I Complex.I_ne_zero)
    ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0) * ·) K_neg_mul_E_zetaFour
  simp only [← mul_assoc, mul_neg] at h1
  rw [RestrictedUq.K_mul_K, add_neg_cancel, RestrictedUq.K_zero, one_mul] at h1
  rw [h]
  exact (neg_eq_iff_eq_neg.mpr h1).symm

/-- The antipode of restricted quantum `𝔰𝔩₂` at the fourth root of unity `i` is not an
involution. -/
theorem restricted_antipode_antipode_ne_zetaFour :
    letI := RestrictedUq.hopfAlgebra (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
      (Units.mk0 Complex.I Complex.I_ne_zero)
    ∃ x : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
        (Units.mk0 Complex.I Complex.I_ne_zero),
      HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ x) ≠ x := by
  refine ⟨RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
    (Units.mk0 Complex.I Complex.I_ne_zero) 0 1, fun h => ?_⟩
  rw [restricted_antipode_antipode_E_zetaFour] at h
  have h1 : (2 : ℂ) • RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
      (Units.mk0 Complex.I Complex.I_ne_zero) 0 1 = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel _
  have h2 := congrArg (fun x => (2 : ℂ)⁻¹ • x) h1
  simp only [smul_smul, smul_zero] at h2
  rw [inv_mul_cancel₀ two_ne_zero, one_smul] at h2
  exact RestrictedUq.E_ne_zero ℂ (Units.mk0 Complex.I Complex.I_ne_zero) 1 h2

end ZetaFour

/-! ### The restricted quantum group at a root of unity of any order -/

section RootOfUnity

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The restricted quantum group at a root of unity of every order: for `ℓ ≥ 1` the complex
numbers contain a unit `q` of multiplicative order `ℓ`, the number `exp (2 π i / ℓ)`, and the
restricted quantum group at `q` over the complex numbers, an algebra over the rational numbers,
is a Hopf algebra in which `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i` and `S E_i = -E_i K_i⁻¹`. -/
theorem restricted_comul_antipode_E_rootOfUnity (ℓ : ℕ) (hℓ : ℓ ≠ 0) (i : I) :
    ∃ q : ℂˣ, orderOf q = ℓ ∧
      letI := RestrictedUq.hopfAlgebra R ℂ q
      Coalgebra.comul (R := ℂ) (RestrictedUq.E R ℂ q i 1) =
          RestrictedUq.E R ℂ q i 1 ⊗ₜ[ℂ] RestrictedUq.K R ℂ q (R.root i) +
            1 ⊗ₜ[ℂ] RestrictedUq.E R ℂ q i 1 ∧
        HopfAlgebra.antipode ℂ (RestrictedUq.E R ℂ q i 1) =
          -(RestrictedUq.E R ℂ q i 1 * RestrictedUq.K R ℂ q (-R.root i)) := by
  have hζ := Complex.isPrimitiveRoot_exp ℓ hℓ
  refine ⟨(hζ.isUnit hℓ).unit, ?_, restricted_comul_E R _ _ i, restricted_antipode_E R _ _ i⟩
  exact (hζ.isUnit_unit hℓ).eq_orderOf.symm

end RootOfUnity

/-! ### Finite type: the integral form over the integral Laurent polynomials -/

section FiniteType

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
  (R : LatticeDatum C Λ)

/-- For a Cartan datum of finite type the integral form over `ℤ[X, X⁻¹]` is a Hopf algebra over
`ℤ[X, X⁻¹]`, and its base change along `X ↦ ζ` is a Hopf algebra structure on the restricted
quantum group over every commutative ring.  Over an algebra over the rational numbers its
coproduct, its counit and its antipode are those of `RestrictedUq.hopfAlgebra`: taking the
integral form with rational coefficients changes nothing. -/
theorem restricted_eq_ofIsFiniteType (B : Type*) [CommRing B] [Algebra ℚ B] (ζ : Bˣ)
    (hC : C.IsFiniteType) (z : RestrictedUq R B ζ) :
    (letI := RestrictedUq.hopfAlgebraOfIsFiniteType R B ζ hC; Coalgebra.comul (R := B) z) =
        (letI := RestrictedUq.hopfAlgebra R B ζ; Coalgebra.comul (R := B) z) ∧
      (letI := RestrictedUq.hopfAlgebraOfIsFiniteType R B ζ hC; Coalgebra.counit (R := B) z) =
        (letI := RestrictedUq.hopfAlgebra R B ζ; Coalgebra.counit (R := B) z) ∧
      (letI := RestrictedUq.hopfAlgebraOfIsFiniteType R B ζ hC; HopfAlgebra.antipode B z) =
        (letI := RestrictedUq.hopfAlgebra R B ζ; HopfAlgebra.antipode B z) :=
  ⟨RestrictedUq.comul_ofIsFiniteType_eq R hC B ζ z,
    RestrictedUq.counit_ofIsFiniteType_eq R hC B ζ z,
    RestrictedUq.antipode_ofIsFiniteType_eq R hC B ζ z⟩

/-- The same agreement as an equality of Hopf algebra structures: over an algebra over the
rational numbers the structure from the integral form over `ℤ[X, X⁻¹]` is equal to
`RestrictedUq.hopfAlgebra`. -/
theorem restricted_hopfAlgebra_eq_ofIsFiniteType (hC : C.IsFiniteType) (B : Type*) [CommRing B]
    [Algebra ℚ B] (ζ : Bˣ) :
    RestrictedUq.hopfAlgebraOfIsFiniteType R B ζ hC = RestrictedUq.hopfAlgebra R B ζ :=
  RestrictedUq.hopfAlgebraOfIsFiniteType_eq R hC B ζ

/-- Over every commutative ring `B`, of any characteristic, and at every unit `ζ`, the structure
that is `RestrictedUq.hopfAlgebra` over the algebras over the rational numbers is a Hopf algebra
structure with the sources' coproduct on the generators: `K_μ` is group-like,
`Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i` and `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`. -/
theorem restricted_comul_ofIsFiniteType (hC : C.IsFiniteType) (B : Type*) [CommRing B]
    (ζ : Bˣ) :
    (∀ (B' : Type*) [CommRing B'] [Algebra ℚ B'] (ζ' : B'ˣ),
      RestrictedUq.hopfAlgebraOfIsFiniteType R B' ζ' hC = RestrictedUq.hopfAlgebra R B' ζ') ∧
    ∃ H : HopfAlgebra B (RestrictedUq R B ζ),
      H = RestrictedUq.hopfAlgebraOfIsFiniteType R B ζ hC ∧
      (letI := H.toAlgebra; letI := H
       (∀ μ : Λ, Coalgebra.comul (R := B) (RestrictedUq.K R B ζ μ) =
          RestrictedUq.K R B ζ μ ⊗ₜ[B] RestrictedUq.K R B ζ μ) ∧
        (∀ i : I, Coalgebra.comul (R := B) (RestrictedUq.E R B ζ i 1) =
          RestrictedUq.E R B ζ i 1 ⊗ₜ[B] RestrictedUq.K R B ζ (R.root i) +
            (1 : RestrictedUq R B ζ) ⊗ₜ[B] RestrictedUq.E R B ζ i 1) ∧
        ∀ i : I, Coalgebra.comul (R := B) (RestrictedUq.F R B ζ i 1) =
          RestrictedUq.F R B ζ i 1 ⊗ₜ[B] (1 : RestrictedUq R B ζ) +
            RestrictedUq.K R B ζ (-R.root i) ⊗ₜ[B] RestrictedUq.F R B ζ i 1) :=
  ⟨fun B' _ _ ζ' => RestrictedUq.hopfAlgebraOfIsFiniteType_eq R hC B' ζ', _, rfl,
    RestrictedUq.comul_K_ofIsFiniteType R hC B ζ, RestrictedUq.comul_E_one_ofIsFiniteType R hC B ζ,
    RestrictedUq.comul_F_one_ofIsFiniteType R hC B ζ⟩

/-- Over every commutative ring `B` and at every unit `ζ`, the antipode of that structure has
the sources' values on the generators: `S K_μ = K_(-μ)`, `S E_i = -E_i K_i⁻¹` and
`S F_i = -K_i F_i`. -/
theorem restricted_antipode_ofIsFiniteType (hC : C.IsFiniteType) (B : Type*) [CommRing B]
    (ζ : Bˣ) :
    (∀ (B' : Type*) [CommRing B'] [Algebra ℚ B'] (ζ' : B'ˣ),
      RestrictedUq.hopfAlgebraOfIsFiniteType R B' ζ' hC = RestrictedUq.hopfAlgebra R B' ζ') ∧
    ∃ H : HopfAlgebra B (RestrictedUq R B ζ),
      H = RestrictedUq.hopfAlgebraOfIsFiniteType R B ζ hC ∧
      (letI := H.toAlgebra; letI := H
       (∀ μ : Λ, HopfAlgebra.antipode B (RestrictedUq.K R B ζ μ) = RestrictedUq.K R B ζ (-μ)) ∧
        (∀ i : I, HopfAlgebra.antipode B (RestrictedUq.E R B ζ i 1) =
          -(RestrictedUq.E R B ζ i 1 * RestrictedUq.K R B ζ (-R.root i))) ∧
        ∀ i : I, HopfAlgebra.antipode B (RestrictedUq.F R B ζ i 1) =
          -(RestrictedUq.K R B ζ (R.root i) * RestrictedUq.F R B ζ i 1)) :=
  ⟨fun B' _ _ ζ' => RestrictedUq.hopfAlgebraOfIsFiniteType_eq R hC B' ζ', _, rfl,
    RestrictedUq.antipode_K_ofIsFiniteType R hC B ζ,
    RestrictedUq.antipode_E_one_ofIsFiniteType R hC B ζ,
    RestrictedUq.antipode_F_one_ofIsFiniteType R hC B ζ⟩

/-- The reduction to positive characteristic of the sources: over the field with `ℓ` elements,
`ℓ` a prime, at `ζ = 1`, the structure that is `RestrictedUq.hopfAlgebra` over the algebras over
the rational numbers is a Hopf algebra structure on the restricted quantum group, with the
coproducts `Δ K_μ = K_μ ⊗ K_μ`, `Δ E_i^(n) = ∑ s, E_i^(s) ⊗ K_i^s E_i^(n - s)` and
`Δ F_i^(n) = ∑ s, F_i^(s) K_i^(-(n - s)) ⊗ F_i^(n - s)`. -/
theorem restricted_comul_zmod (hC : C.IsFiniteType) (ℓ : ℕ) [Fact ℓ.Prime] :
    (∀ (B : Type*) [CommRing B] [Algebra ℚ B] (ζ : Bˣ),
      RestrictedUq.hopfAlgebraOfIsFiniteType R B ζ hC = RestrictedUq.hopfAlgebra R B ζ) ∧
    ∃ H : HopfAlgebra (ZMod ℓ) (RestrictedUq R (ZMod ℓ) 1),
      H = RestrictedUq.hopfAlgebraOfIsFiniteType R (ZMod ℓ) 1 hC ∧
      (letI := H.toAlgebra; letI := H
       (∀ μ : Λ, Coalgebra.comul (R := ZMod ℓ) (RestrictedUq.K R (ZMod ℓ) 1 μ) =
          RestrictedUq.K R (ZMod ℓ) 1 μ ⊗ₜ[ZMod ℓ] RestrictedUq.K R (ZMod ℓ) 1 μ) ∧
        (∀ (i : I) (n : ℕ), Coalgebra.comul (R := ZMod ℓ) (RestrictedUq.E R (ZMod ℓ) 1 i n) =
          ∑ s ∈ Finset.range (n + 1), RestrictedUq.E R (ZMod ℓ) 1 i s ⊗ₜ[ZMod ℓ]
            (RestrictedUq.K R (ZMod ℓ) 1 (R.root i) ^ s * RestrictedUq.E R (ZMod ℓ) 1 i (n - s))) ∧
        ∀ (i : I) (n : ℕ), Coalgebra.comul (R := ZMod ℓ) (RestrictedUq.F R (ZMod ℓ) 1 i n) =
          ∑ s ∈ Finset.range (n + 1),
            (RestrictedUq.F R (ZMod ℓ) 1 i s * RestrictedUq.K R (ZMod ℓ) 1 (-R.root i) ^ (n - s))
              ⊗ₜ[ZMod ℓ] RestrictedUq.F R (ZMod ℓ) 1 i (n - s)) := by
  refine ⟨fun B _ _ ζ => RestrictedUq.hopfAlgebraOfIsFiniteType_eq R hC B ζ, _, rfl,
    RestrictedUq.comul_K_ofIsFiniteType R hC (ZMod ℓ) 1, fun i n => ?_, fun i n => ?_⟩
  · refine (RestrictedUq.comul_E_ofIsFiniteType R hC (ZMod ℓ) 1 i n).trans ?_
    simp only [one_pow, inv_one, Units.val_one, one_smul]
  · refine (RestrictedUq.comul_F_ofIsFiniteType R hC (ZMod ℓ) 1 i n).trans ?_
    simp only [one_pow, Units.val_one, one_smul]

/-- Over the field with `ℓ` elements at `ζ = 1`, the counit of that structure sends `K_μ` to `1`
and kills the divided powers `E_i^(n)` and `F_i^(n)` of positive degree. -/
theorem restricted_counit_zmod (hC : C.IsFiniteType) (ℓ : ℕ) [Fact ℓ.Prime] :
    (∀ (B : Type*) [CommRing B] [Algebra ℚ B] (ζ : Bˣ),
      RestrictedUq.hopfAlgebraOfIsFiniteType R B ζ hC = RestrictedUq.hopfAlgebra R B ζ) ∧
    ∃ H : HopfAlgebra (ZMod ℓ) (RestrictedUq R (ZMod ℓ) 1),
      H = RestrictedUq.hopfAlgebraOfIsFiniteType R (ZMod ℓ) 1 hC ∧
      (letI := H.toAlgebra; letI := H
       (∀ μ : Λ, Coalgebra.counit (R := ZMod ℓ) (RestrictedUq.K R (ZMod ℓ) 1 μ) = 1) ∧
        (∀ (i : I) (n : ℕ), Coalgebra.counit (R := ZMod ℓ) (RestrictedUq.E R (ZMod ℓ) 1 i n) =
          if n = 0 then 1 else 0) ∧
        ∀ (i : I) (n : ℕ), Coalgebra.counit (R := ZMod ℓ) (RestrictedUq.F R (ZMod ℓ) 1 i n) =
          if n = 0 then 1 else 0) :=
  ⟨fun B _ _ ζ => RestrictedUq.hopfAlgebraOfIsFiniteType_eq R hC B ζ, _, rfl,
    RestrictedUq.counit_K_ofIsFiniteType R hC (ZMod ℓ) 1,
    RestrictedUq.counit_E_ofIsFiniteType R hC (ZMod ℓ) 1,
    RestrictedUq.counit_F_ofIsFiniteType R hC (ZMod ℓ) 1⟩

/-- Over the field with `ℓ` elements at `ζ = 1`, the antipode of that structure has the values
`S K_μ = K_(-μ)`, `S E_i^(n) = (-1)^n E_i^(n) K_i^(-n)` and `S F_i^(n) = (-1)^n K_i^n F_i^(n)`. -/
theorem restricted_antipode_zmod (hC : C.IsFiniteType) (ℓ : ℕ) [Fact ℓ.Prime] :
    (∀ (B : Type*) [CommRing B] [Algebra ℚ B] (ζ : Bˣ),
      RestrictedUq.hopfAlgebraOfIsFiniteType R B ζ hC = RestrictedUq.hopfAlgebra R B ζ) ∧
    ∃ H : HopfAlgebra (ZMod ℓ) (RestrictedUq R (ZMod ℓ) 1),
      H = RestrictedUq.hopfAlgebraOfIsFiniteType R (ZMod ℓ) 1 hC ∧
      (letI := H.toAlgebra; letI := H
       (∀ μ : Λ, HopfAlgebra.antipode (ZMod ℓ) (RestrictedUq.K R (ZMod ℓ) 1 μ) =
          RestrictedUq.K R (ZMod ℓ) 1 (-μ)) ∧
        (∀ (i : I) (n : ℕ), HopfAlgebra.antipode (ZMod ℓ) (RestrictedUq.E R (ZMod ℓ) 1 i n) =
          (-1 : ZMod ℓ) ^ n • (RestrictedUq.E R (ZMod ℓ) 1 i n *
            RestrictedUq.K R (ZMod ℓ) 1 (-R.root i) ^ n)) ∧
        ∀ (i : I) (n : ℕ), HopfAlgebra.antipode (ZMod ℓ) (RestrictedUq.F R (ZMod ℓ) 1 i n) =
          (-1 : ZMod ℓ) ^ n • (RestrictedUq.K R (ZMod ℓ) 1 (R.root i) ^ n *
            RestrictedUq.F R (ZMod ℓ) 1 i n)) := by
  refine ⟨fun B _ _ ζ => RestrictedUq.hopfAlgebraOfIsFiniteType_eq R hC B ζ, _, rfl,
    RestrictedUq.antipode_K_ofIsFiniteType R hC (ZMod ℓ) 1, fun i n => ?_, fun i n => ?_⟩
  · refine (RestrictedUq.antipode_E_ofIsFiniteType R hC (ZMod ℓ) 1 i n).trans ?_
    simp only [one_pow, inv_one, Units.val_one, mul_one]
  · refine (RestrictedUq.antipode_F_ofIsFiniteType R hC (ZMod ℓ) 1 i n).trans ?_
    simp only [one_pow, Units.val_one, mul_one]

/-- A value in characteristic two, where no algebra over the rational numbers can be used: over
the field with two elements at `ζ = 1` the antipode of that structure sends `E_i` to
`E_i K_i⁻¹`, the sign of `S E_i = -E_i K_i⁻¹` being `1`. -/
theorem restricted_antipode_E_zmod_two (hC : C.IsFiniteType) (i : I) :
    (∀ (B : Type*) [CommRing B] [Algebra ℚ B] (ζ : Bˣ),
      RestrictedUq.hopfAlgebraOfIsFiniteType R B ζ hC = RestrictedUq.hopfAlgebra R B ζ) ∧
    ∃ H : HopfAlgebra (ZMod 2) (RestrictedUq R (ZMod 2) 1),
      H = RestrictedUq.hopfAlgebraOfIsFiniteType R (ZMod 2) 1 hC ∧
      (letI := H.toAlgebra; letI := H
       HopfAlgebra.antipode (ZMod 2) (RestrictedUq.E R (ZMod 2) 1 i 1) =
        RestrictedUq.E R (ZMod 2) 1 i 1 * RestrictedUq.K R (ZMod 2) 1 (-R.root i)) := by
  refine ⟨fun B _ _ ζ => RestrictedUq.hopfAlgebraOfIsFiniteType_eq R hC B ζ, _, rfl, ?_⟩
  refine (RestrictedUq.antipode_E_one_ofIsFiniteType R hC (ZMod 2) 1 i).trans ?_
  rw [neg_eq_iff_add_eq_zero, ← two_smul (ZMod 2)]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_smul]

end FiniteType

end QuantumGroup.IntegralFormHopfSanity
