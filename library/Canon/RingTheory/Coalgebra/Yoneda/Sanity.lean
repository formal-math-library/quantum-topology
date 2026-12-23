import Canon.RingTheory.Coalgebra.Yoneda
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Basic

open CategoryTheory Coalgebra WithConv IsLocalRing Polynomial Opposite

universe u

section CoAlg

variable (R : Type u) [CommRing R]

/-- `R` itself, with `Δ 1 = 1 ⊗ 1` and `ε = id`, is an
object of `CoAlg_R`. -/
theorem CocommCoalgCat.exists_obj_eq_self :
    ∃ C : CocommCoalgCat.{u, u} R, C.obj = CoalgCat.of R R :=
  ⟨⟨CoalgCat.of R R, inferInstanceAs (IsCocomm R R)⟩, rfl⟩

/-- The linear dual of every object of `CoAlg_R` is a commutative algebra under convolution
(the objects are cocommutative). -/
theorem CocommCoalgCat.convMul_comm (C : CocommCoalgCat.{u, u} R)
    (φ ψ : WithConv (C.obj →ₗ[R] R)) : φ * ψ = ψ * φ := by
  have := C.property
  exact mul_comm φ ψ

end CoAlg

section Duality

variable (K : Type u) [Field K]

/-- The trivial coalgebra `K` is a finite-dimensional cocommutative coalgebra. -/
theorem FDCocommCoalgCat.exists_obj_eq_self :
    ∃ C : FDCocommCoalgCat K, C.obj = CoalgCat.of K K :=
  ⟨⟨CoalgCat.of K K, inferInstanceAs (IsCocomm K K), inferInstanceAs (Module.Finite K K)⟩, rfl⟩

/-- The polynomial coalgebra `K[X]` (cocommutative, infinite-dimensional) is not an object of
`CoAlg^fd_K`: no object is linearly isomorphic to it. -/
theorem FDCocommCoalgCat.isEmpty_linearEquiv_polynomial (C : FDCocommCoalgCat K) :
    IsEmpty (C.obj ≃ₗ[K] K[X]) := by
  have : Module.Finite K C.obj := C.property.2
  exact ⟨fun e => Polynomial.not_finite (Module.Finite.equiv e)⟩

/-- The algebra `K[x]/(xⁿ)` is an object of `CAlg^fd_K`. -/
theorem FDCommAlgCat.exists_obj_eq_truncated (n : ℕ) :
    ∃ A : FDCommAlgCat K, A.obj = CommAlgCat.of K (AdjoinRoot (X ^ n : K[X])) :=
  ⟨⟨_, (AdjoinRoot.powerBasis' (monic_X_pow n)).finite⟩, rfl⟩

/-- The polynomial algebra `K[X]` is not an object of `CAlg^fd_K`. -/
theorem FDCommAlgCat.isEmpty_algEquiv_polynomial (A : FDCommAlgCat K) :
    IsEmpty (A.obj ≃ₐ[K] K[X]) := by
  have : Module.Finite K A.obj := A.property
  exact ⟨fun e => Polynomial.not_finite (Module.Finite.equiv e.toLinearEquiv)⟩

/-- The dual algebra `C^∨` of a finite-dimensional coalgebra is finite-dimensional: duality
lands in `CAlg^fd_K`. -/
theorem FDCocommCoalgCat.finite_dual_obj (C : FDCocommCoalgCat K) :
    Module.Finite K ((FDCocommCoalgCat.dual K).obj (op C)) := by
  have : Module.Finite K C.obj := C.property.2
  exact Module.Finite.equiv (WithConv.linearEquiv K (C.obj →ₗ[K] K)).symm

/-- The dual algebra `C^∨` has the same dimension as `C`. -/
theorem FDCocommCoalgCat.finrank_dual_obj (C : FDCocommCoalgCat K) :
    Module.finrank K ((FDCocommCoalgCat.dual K).obj (op C)) =
      Module.finrank K C.obj :=
  (WithConv.linearEquiv K (C.obj →ₗ[K] K)).finrank_eq.trans Subspace.dual_finrank_eq

/-- The unit of the dual algebra `C^∨` is the counit `ε : C → K`. -/
theorem FDCocommCoalgCat.dual_one (C : FDCocommCoalgCat K) :
    ((1 : (FDCocommCoalgCat.dual K).obj (op C)) : WithConv (C.obj →ₗ[K] K)) =
      toConv (counit (R := K) (A := C.obj)) := by
  change (1 : WithConv (C.obj →ₗ[K] K)) = _
  refine WithConv.ext (LinearMap.ext fun c => ?_)
  simp [LinearMap.convOne_def]

/-- On a group-like element `g` (`Δ g = g ⊗ g`) the product of `C^∨` is pointwise:
`(φ ψ)(g) = φ(g) ψ(g)`. -/
theorem FDCocommCoalgCat.dual_mul_apply_of_comul_eq (C : FDCocommCoalgCat K)
    (φ ψ : (FDCocommCoalgCat.dual K).obj (op C)) (g : C.obj)
    (hg : comul (R := K) g = g ⊗ₜ[K] g) :
    ((φ * ψ : (FDCocommCoalgCat.dual K).obj (op C)) :
        WithConv (C.obj →ₗ[K] K)).ofConv g =
      (φ : WithConv (C.obj →ₗ[K] K)).ofConv g *
        (ψ : WithConv (C.obj →ₗ[K] K)).ofConv g := by
  change LinearMap.mul' K K (TensorProduct.map (φ : WithConv (C.obj →ₗ[K] K)).ofConv
    (ψ : WithConv (C.obj →ₗ[K] K)).ofConv (comul g)) = _
  rw [hg, TensorProduct.map_tmul, LinearMap.mul'_apply]

end Duality

namespace IsLocalRing

/-- Example, formal-scheme side: the quotient map
`R → R/m^k` is a point of `Spf(R)` over `R/m^k`. -/
theorem formalSpectrum.exists_quotient_mk (R : Type u) [CommRing R] [IsLocalRing R] (k : ℕ) :
    ∃ x : (formalSpectrum R).obj (CommRingCat.of (R ⧸ maximalIdeal R ^ k)),
      x.1 = Ideal.Quotient.mk _ :=
  ⟨⟨Ideal.Quotient.mk _, k, (Ideal.mk_ker).ge⟩, rfl⟩

/-- Over a field `F` (where `m = 0`) every ring map `F → A` is a point of `Spf(F)`. -/
theorem formalSpectrum.exists_of_field (F : Type u) [Field F] (A : CommRingCat.{u})
    (f : F →+* A) : ∃ x : (formalSpectrum F).obj A, x.1 = f :=
  ⟨⟨f, 1, by simp [maximalIdeal_eq_bot]⟩, rfl⟩

/-- The identity of `ℤ_p` is not a point of `Spf(ℤ_p)` over `ℤ_p`: it kills no power of `(p)`,
so the formal spectrum is not `Spec`. -/
theorem formalSpectrum.not_exists_id_padicInt (p : ℕ) [hp : Fact p.Prime] :
    ¬ ∃ x : (formalSpectrum ℤ_[p]).obj (CommRingCat.of ℤ_[p]), x.1 = RingHom.id ℤ_[p] := by
  rintro ⟨⟨f, n, hn⟩, rfl⟩
  have hmem : (p : ℤ_[p]) ^ n ∈ maximalIdeal ℤ_[p] ^ n :=
    Ideal.pow_mem_pow (by rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _) n
  have h0 := hn hmem
  simp only [RingHom.mem_ker, RingHom.id_apply, pow_eq_zero_iff', Nat.cast_eq_zero] at h0
  exact hp.out.ne_zero h0.1

/-- For `ht-con-formal-spectrum-2`, Artin side: the quotient map `R → R/m^k` sends
`m` into the maximal ideal of `R/m^k` and induces a bijection of residue fields. -/
theorem quotient_mk_mem_formalSpectrumPoints (R : Type u) [CommRing R] [IsLocalRing R] (k : ℕ)
    [IsLocalRing (R ⧸ maximalIdeal R ^ k)] :
    Ideal.Quotient.mk _ ∈ formalSpectrumPoints R (R ⧸ maximalIdeal R ^ k) := by
  have hc : (maximalIdeal (R ⧸ maximalIdeal R ^ k)).comap (Ideal.Quotient.mk _) =
      maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal
      (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
  exact ⟨hc.ge, Ideal.quotientMap_injective' hc.le,
    Ideal.quotientMap_surjective Ideal.Quotient.mk_surjective⟩

/-- `ℚ → ℝ` is local but does not induce a bijection `ℚ/0 → ℝ/0` of residue fields, so it is
not a point of `Spf(ℚ)` over `ℝ`. -/
theorem algebraMap_rat_real_not_mem_formalSpectrumPoints :
    algebraMap ℚ ℝ ∉ formalSpectrumPoints ℚ ℝ := by
  rintro ⟨h, -, hs⟩
  obtain ⟨q, hq⟩ := hs (Ideal.Quotient.mk _ (√2))
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, maximalIdeal_eq_bot, Ideal.mem_bot,
    sub_eq_zero] at hq
  exact irrational_sqrt_two ⟨q, by simpa using hq⟩

/-- The inclusion `ℤ_p → ℚ_p` sends `p ∈ m` to a unit, so it is not a point of `Spf(ℤ_p)` over
`ℚ_p`. -/
theorem padicInt_coe_not_mem_formalSpectrumPoints (p : ℕ) [hp : Fact p.Prime] :
    (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) ∉ formalSpectrumPoints ℤ_[p] ℚ_[p] := by
  rintro ⟨h, -⟩
  have hp' := h (show (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] by
    rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _)
  simp [maximalIdeal_eq_bot, hp.out.ne_zero] at hp'

end IsLocalRing
