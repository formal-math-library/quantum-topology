/-
Tests for twist equivalences.
-/
import Canon.Lemmas.Links2.DrinfeldCategory.EnvelopingSeries
import Canon.Lemmas.Links2.DrinfeldCategory.TwistEquivalence
import Canon.Lemmas.Quantization.TwistAxioms
import Canon.Published2.DrinfeldCategory.TwistEquivalence

/-!
# Tests for twist equivalences

The series `R₂₁ R` up to first order, the R-matrix and the opposite coproduct, the associator that
belongs to a twist, the trivial twist equivalence, Drinfeld's theorem for `U_ℏ(g)`, and an R-matrix
without a twist equivalence.
-/

namespace Published2.DrinfeldCategory.TwistEquivalenceSanity

open Hadic Hadic.FormalSeries PowerSeries QuantumGroup TensorProduct UniversalEnvelopingAlgebra

universe u v w

section General

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {R : completedTensor k A A}
  {g : Type w} [LieRing g] [LieAlgebra k g] {t : g ⊗[k] g}
  {Φ Φ' : (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)⟦X⟧}
  {ψ : A ≃ₐ[k⟦X⟧] FormalSeries (UniversalEnvelopingAlgebra k g)}
  {F : ((⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)⟦X⟧)ˣ}

/-- Value. The series of `R₂₁ R` is `F exp(ℏ t) F⁻¹`, which is `1 + ℏ t` up to terms of higher order. -/
theorem coeff_rMatrix_comm_mul (h : IsTwistEquivalence Δ ε R t Φ ψ F)
    (ht : TensorProduct.comm k g g t = t) {n : ℕ} (hn : n < 2) :
    coeff n (toPowerSeries (tensorSquare k (UniversalEnvelopingAlgebra k g)
        (completedTensorMap k ψ.toAlgHom ψ.toAlgHom (completedTensorComm k A A R * R)))) =
      coeff n (1 + X * PowerSeries.C (legPair k g 2 0 1 t)) := by
  rw [h.comm_mul_rMatrix ht]
  obtain ⟨h0, h1⟩ := coeff_unit_mul_mul_inv (F := F) (e := expHalf k g t)
    ((coeff_zero_eq_constantCoeff_apply _).symm.trans h.coeff_zero)
    ((coeff_zero_eq_constantCoeff_apply _).symm.trans (coeff_zero_expHalf k g t))
  interval_cases n
  · rw [coeff_zero_eq_constantCoeff_apply, h0]
    simp
  · rw [h1, coeff_one_expHalf, ← add_smul, ← map_add]
    norm_num [coeff_one]

/-- Property. For a symmetric invariant tensor `t` the R-matrix exchanges the coproduct and the opposite
coproduct. -/
theorem rMatrix_mul_comul (h : IsTwistEquivalence Δ ε R t Φ ψ F)
    (ht : LieAlgebra.IsSymmInvariantTensor k t) (x : A) :
    R * Δ x = completedTensorComm k A A (Δ x) * R :=
  h.rMatrix_mul_comul ht x

/-- Value. The constant term of the associator is `1`. -/
theorem coeff_zero_associator (h : IsTwistEquivalence Δ ε R t Φ ψ F) : coeff 0 Φ = 1 := by
  rw [← twistAssociator_eq_of_twistedAssociator_inv F h.associator]
  exact coeff_zero_twistAssociator F h.coeff_zero

/-- Property. The associator is determined by the twist. -/
theorem associator_eq (h : IsTwistEquivalence Δ ε R t Φ ψ F)
    (h' : IsTwistEquivalence Δ ε R t Φ' ψ F) : Φ = Φ' :=
  (twistAssociator_eq_of_twistedAssociator_inv F h.associator).symm.trans
    (twistAssociator_eq_of_twistedAssociator_inv F h'.associator)

/-- Non-example. For a semisimple Lie algebra and a symmetric tensor `t ≠ 0` the R-matrix is not `1`. -/
theorem not_isTwistEquivalence_one {K : Type u} [Field K] [Algebra ℚ K] {A : Type v} [Ring A]
    [Algebra K⟦X⟧ A] {Δ : A →ₐ[K⟦X⟧] completedTensor K A A} {ε : A →ₐ[K⟦X⟧] K⟦X⟧} {𝔤 : Type u}
    [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] [LieAlgebra.IsKilling K 𝔤] {t : 𝔤 ⊗[K] 𝔤}
    (ht : TensorProduct.comm K 𝔤 𝔤 t = t) (ht0 : t ≠ 0)
    {Φ : (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K 𝔤)⟦X⟧}
    {ψ : A ≃ₐ[K⟦X⟧] FormalSeries (UniversalEnvelopingAlgebra K 𝔤)}
    {F : ((⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K 𝔤)⟦X⟧)ˣ} :
    ¬ IsTwistEquivalence Δ ε 1 t Φ ψ F := fun h => by
  have : CharZero K := algebraRat.charZero K
  refine ht0 (legPair_injective K 𝔤 (ι_injective_of_isKilling K 𝔤) ?_)
  have h1 := coeff_rMatrix_comm_mul h ht one_lt_two
  simp only [map_one, mul_one] at h1
  simpa [coeff_one] using h1.symm

end General

/-- Example. With `t = 0` and the associator `1` the algebra `U(g)[[ℏ]]` is twist equivalent to itself, by
the identity and the trivial twist. -/
theorem isTwistEquivalence_refl (k : Type u) [CommRing k] [Algebra ℚ k] (g : Type u) [LieRing g]
    [LieAlgebra k g] : IsTwistEquivalence (EnvelopingSeries.comul k g) (EnvelopingSeries.counit k g) 1
      (0 : g ⊗[k] g) 1 AlgEquiv.refl 1 := by
  refine ⟨by simp, fun i => by simp, fun x => map_counit_toPowerSeries k g x, fun x => ?_, ?_, ?_⟩
  · rw [completedTensorMap_refl, inv_one, Units.val_one, one_mul, mul_one]
    exact toPowerSeries_tensorSquare_comul k g x
  · rw [completedTensorMap_refl, map_one, map_one, expHalf_zero]
    simp
  · simp [twistedAssociator]

/-- Example. Drinfeld's theorem: the quantised enveloping algebra `U_ℏ(g)` of a semisimple Lie algebra over
a field of characteristic zero has a twist equivalence with `U(g)[[ℏ]]`, the R-matrix `exp(ℏ t / 2)` of the
Casimir tensor `t` and an associator. -/
theorem exists_isTwistEquivalence {K : Type u} [Field K] [Algebra ℚ K] {𝔤 : Type u} [LieRing 𝔤]
    [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] {𝔥 : LieSubalgebra K 𝔤} {I : Type} [Fintype I]
    [DecidableEq I] (b : LieAlgebra.Basis I 𝔥) (C : CartanDatum I) (hb : ∀ i j, b.A i j = C.cartan j i)
    (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w) {c : K} (hc0 : c ≠ 0)
    (hc : ∀ i, killingForm K 𝔤 (b.h i) (b.h i) * (c * C.d i) = 1) :
    ∃ Φ ψ F, IsTwistEquivalence (UhB.comul K C (PowerSeries.C c)) (UhB.counit K C (PowerSeries.C c))
      (UhB.rMatrixOp K C (PowerSeries.C c) hC w) (LieAlgebra.casimirTensor (killingForm K 𝔤)) Φ ψ F := by
  have : CharZero K := algebraRat.charZero K
  have : LieAlgebra.IsKilling K 𝔤 := b.isKilling C hb hC
  obtain ⟨F, ψ, h, -⟩ := UhB.exists_isTwistPackageOp_of_rat C hC b hb (killingForm K 𝔤)
    (LieAlgebra.bijective_of_nondegenerate (LieAlgebra.IsKilling.killingForm_nondegenerate K 𝔤))
    (LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm K 𝔤 𝔤))
    (LieModule.traceForm_lieInvariant K 𝔤 𝔤) c hc (isUnit_iff_ne_zero.mpr hc0) w hw
    (UhB.isUniversalRMatrix_quasi_mul_cartan_rat C hC hw)
  exact ⟨twistAssociator K 𝔤 F, ψ, F, h.coeff_zero, h.counit_twist, h.counit, h.comul, h.rMatrix,
    twistedAssociator_inv_twistAssociator F⟩

end Published2.DrinfeldCategory.TwistEquivalenceSanity
