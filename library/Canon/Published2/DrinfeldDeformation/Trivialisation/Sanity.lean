/-
Tests for trivialisations of the quantum group as an algebra.
-/
import Canon.Lemmas.Hadic.InvSqrt
import Canon.Lemmas.Lie.EnvelopingInjective
import Canon.Lemmas.Links2.QuantumGroup.SlTwoTrivial
import Canon.Published2.DrinfeldDeformation.Trivialisation
import Canon.QuantumInvariant.KillingLinkValue

/-!
# Tests for `IsTrivialisation` and `FixesCartan`

* `exists_isTrivialisation`: the quantum group of every semisimple Lie algebra with Chevalley
  generators has a trivialisation.
* `constantCoeff_eq`: two trivialisations agree modulo `h`, at every element of the quantum group.
* `exists_fixesCartan`: the quantum group of `sl₂` has a trivialisation that fixes the Cartan
  generator.
* `exists_not_fixesCartan`: it also has one that does not.
* `not_isTrivialisation_swap`: a trivialisation for `e`, `f`, `h` is none for `f`, `e`, `h`.
* `FixesCartan.weight`: an isomorphism that fixes the Cartan generators carries `E i` and `F i` to
  series of the same weights.
* `isTrivialisation_iff_isLift`: over the complex numbers these are the isomorphisms with which the
  library defines the invariants of links of a simple Lie algebra.
-/

namespace Published2.DrinfeldDeformation.TrivialisationSanity

open PowerSeries QuantumGroup Hadic FormalSeries LieAlgebra

variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]

/-- Every semisimple Lie algebra with Chevalley generators has a trivialisation. -/
theorem exists_isTrivialisation {I : Type*} [DecidableEq I] [Fintype I] {C : CartanDatum I}
    {t : K⟦X⟧} {g : Type*} [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
    {𝔥 : LieSubalgebra K g} (b : LieAlgebra.Basis I 𝔥) (hC : C.IsFiniteType)
    (ht : constantCoeff t ≠ 0) (w : List I) (hw : C.IsLongestWord w)
    (hb : ∀ i j, b.A i j = C.cartan j i) :
    ∃ ψ : UhB K C t ≃ₐ[K⟦X⟧] FormalSeries (UniversalEnvelopingAlgebra K g),
      IsTrivialisation ψ b.e b.f b.h := by
  obtain ⟨ψ, hE, hF, hH⟩ := UhB.exists_algEquiv_formalSeries K C t b hC ht w hw hb
  exact ⟨ψ, fun i => ⟨hE i, hF i, hH i⟩⟩

/-- Two trivialisations agree modulo `h`. -/
theorem constantCoeff_eq {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {C : CartanDatum I}
    {t : k⟦X⟧} {g : Type*} [LieRing g] [LieAlgebra k g] {e f x : I → g}
    {ψ ψ' : UhB k C t ≃ₐ[k⟦X⟧] FormalSeries (UniversalEnvelopingAlgebra k g)}
    (h : IsTrivialisation ψ e f x) (h' : IsTrivialisation ψ' e f x) (u : UhB k C t) :
    constantCoeff (toPowerSeries (ψ u)) = constantCoeff (toPowerSeries (ψ' u)) :=
  SlTwoTrivial.constantCoeff_eq_of_generators (φ := ψ.toAlgHom) (φ' := ψ'.toAlgHom)
    (fun i => (h i).1.trans (h' i).1.symm) (fun i => (h i).2.1.trans (h' i).2.1.symm)
    (fun i => (h i).2.2.trans (h' i).2.2.symm) u

/-- The quantum group of `sl₂` has a trivialisation that fixes the Cartan generator. -/
theorem exists_fixesCartan (t : K⟦X⟧) (ht : constantCoeff t ≠ 0) :
    ∃ ψ : UhB K (CartanDatum.typeA 1) t ≃ₐ[K⟦X⟧]
        FormalSeries (UniversalEnvelopingAlgebra K (SpecialLinear.sl (Fin 2) K)),
      IsTrivialisation ψ (Sl2Chevalley.basisFin K).e (Sl2Chevalley.basisFin K).f
        (Sl2Chevalley.basisFin K).h ∧ FixesCartan ψ (Sl2Chevalley.basisFin K).h := by
  obtain ⟨ψ, hE, hF, hH⟩ := SlTwoTrivial.exists_algEquiv t ht
  exact ⟨ψ, fun i => ⟨hE i, by rw [hF, constantCoeff_C], by rw [hH, constantCoeff_C]⟩, hH⟩

attribute [local instance 100] LieRing.ofAssociativeRing

omit [Algebra ℚ K] in
/-- The generator `e` of `sl₂` is not zero in the enveloping algebra. -/
theorem ι_e_ne_zero : UniversalEnvelopingAlgebra.ι K ((Sl2Chevalley.basisFin K).e 0) ≠ 0 := by
  rw [← map_zero (UniversalEnvelopingAlgebra.ι K)]
  exact (UniversalEnvelopingAlgebra.ι_injective_of_lieSubalgebra
    (SpecialLinear.sl (Fin 2) K)).ne ((Sl2Chevalley.basisFin K).sl2 0).e_ne_zero

/-- The quantum group of `sl₂` has a trivialisation that moves the Cartan generator: one that fixes
it, followed by the conjugation with `1 + h e`. -/
theorem exists_not_fixesCartan (t : K⟦X⟧) (ht : constantCoeff t ≠ 0) :
    ∃ ψ : UhB K (CartanDatum.typeA 1) t ≃ₐ[K⟦X⟧]
        FormalSeries (UniversalEnvelopingAlgebra K (SpecialLinear.sl (Fin 2) K)),
      IsTrivialisation ψ (Sl2Chevalley.basisFin K).e (Sl2Chevalley.basisFin K).f
        (Sl2Chevalley.basisFin K).h ∧ ¬ FixesCartan ψ (Sl2Chevalley.basisFin K).h := by
  obtain ⟨ψ, hψ, hH⟩ := exists_fixesCartan t ht
  set e := UniversalEnvelopingAlgebra.ι K ((Sl2Chevalley.basisFin K).e 0) with he
  obtain ⟨u, hu⟩ := isUnit_one_add_X_smul (k := K) (const e)
  let γ := MulSemiringAction.toAlgEquiv K⟦X⟧
    (FormalSeries (UniversalEnvelopingAlgebra K (SpecialLinear.sl (Fin 2) K)))
    (ConjAct.toConjAct u)
  have hγ : ∀ a, γ a = ↑u * a * ↑u⁻¹ := fun a => rfl
  have hu1 : constantCoeff (toPowerSeries u.val) = 1 := by
    rw [hu, map_add, map_one, map_add, map_one, toPowerSeries_smul, PowerSeries.map_X, map_mul,
      constantCoeff_X, zero_mul, add_zero]
  have hγ1 : ∀ a, constantCoeff (toPowerSeries (γ a)) = constantCoeff (toPowerSeries a) := by
    intro a
    have h := congrArg (fun v => constantCoeff (toPowerSeries v)) u.mul_inv
    simp only [map_mul, map_one, hu1, one_mul] at h
    rw [hγ, map_mul, map_mul, map_mul, map_mul, hu1, h, one_mul, mul_one]
  refine ⟨ψ.trans γ, fun i => ⟨(hγ1 _).trans (hψ i).1, (hγ1 _).trans (hψ i).2.1,
    (hγ1 _).trans (hψ i).2.2⟩, fun h => ?_⟩
  have h1 : γ (ψ (UhB.H K _ t 0)) = ψ (UhB.H K _ t 0) :=
    toPowerSeries.injective ((h 0).trans (hH 0).symm)
  have h2 := congrArg toPowerSeries ((Units.mul_inv_eq_iff_eq_mul u).mp ((hγ _).symm.trans h1))
  rw [map_mul, map_mul, hH 0, hu, map_add, map_one, toPowerSeries_smul, PowerSeries.map_X,
    toPowerSeries_const] at h2
  have hxe := congrArg (UniversalEnvelopingAlgebra.ι K)
    ((Sl2Chevalley.basisFin K).sl2 0).lie_h_e_nsmul
  rw [LieHom.map_lie, map_nsmul, LieRing.of_associative_ring_bracket, ← he] at hxe
  generalize UniversalEnvelopingAlgebra.ι K ((Sl2Chevalley.basisFin K).h 0) = x at h2 hxe
  rw [add_mul, mul_add, one_mul, mul_one, add_right_inj, mul_assoc, ← mul_assoc (C x),
    (commute_X (C x)).eq, mul_assoc, ← map_mul, ← map_mul] at h2
  have h3 := C_injective (X_mul_cancel h2)
  rw [← h3, sub_self, eq_comm, two_nsmul, ← two_smul K] at hxe
  exact ι_e_ne_zero ((smul_eq_zero.mp hxe).resolve_left two_ne_zero)

/-- A trivialisation for the generators `e`, `f` of `sl₂` is none for `f`, `e`. -/
theorem not_isTrivialisation_swap {t : K⟦X⟧}
    {ψ : UhB K (CartanDatum.typeA 1) t ≃ₐ[K⟦X⟧]
      FormalSeries (UniversalEnvelopingAlgebra K (SpecialLinear.sl (Fin 2) K))}
    (h : IsTrivialisation ψ (Sl2Chevalley.basisFin K).e (Sl2Chevalley.basisFin K).f
      (Sl2Chevalley.basisFin K).h) :
    ¬ IsTrivialisation ψ (Sl2Chevalley.basisFin K).f (Sl2Chevalley.basisFin K).e
      (Sl2Chevalley.basisFin K).h := by
  intro h'
  have h1 := UniversalEnvelopingAlgebra.ι_injective_of_lieSubalgebra
    (SpecialLinear.sl (Fin 2) K) ((h 0).1.symm.trans (h' 0).1)
  have h2 := ((Sl2Chevalley.basisFin K).sl2 0).lie_e_f
  rw [h1, lie_self] at h2
  exact ((Sl2Chevalley.basisFin K).sl2 0).h_ne_zero h2.symm

/-- An isomorphism that fixes the Cartan generators carries the generators `E j` and `F j` to series
of weight `α j` and `-α j`. -/
theorem FixesCartan.weight {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {C : CartanDatum I}
    {t : k⟦X⟧} {g : Type*} [LieRing g] [LieAlgebra k g] {x : I → g}
    {ψ : UhB k C t ≃ₐ[k⟦X⟧] FormalSeries (UniversalEnvelopingAlgebra k g)} (h : FixesCartan ψ x)
    (i j : I) :
    const (UniversalEnvelopingAlgebra.ι k (x i)) * ψ (UhB.E k C t j) -
        ψ (UhB.E k C t j) * const (UniversalEnvelopingAlgebra.ι k (x i)) =
        C.cartan i j • ψ (UhB.E k C t j) ∧
      const (UniversalEnvelopingAlgebra.ι k (x i)) * ψ (UhB.F k C t j) -
        ψ (UhB.F k C t j) * const (UniversalEnvelopingAlgebra.ι k (x i)) =
        -(C.cartan i j • ψ (UhB.F k C t j)) := by
  have hx : const (UniversalEnvelopingAlgebra.ι k (x i)) = ψ (UhB.H k C t i) :=
    toPowerSeries.injective (h i).symm
  rw [hx, ← map_mul, ← map_mul, ← map_sub, UhB.H_mul_E_sub, map_zsmul, ← map_mul, ← map_mul,
    ← map_sub, UhB.H_mul_F_sub, map_neg, map_zsmul]
  exact ⟨rfl, rfl⟩

/-- Over the complex numbers these are the isomorphisms with which the library defines the
invariants of links of a simple Lie algebra. -/
theorem isTrivialisation_iff_isLift {g : Type} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] {I : Type} [Fintype I] [DecidableEq I] {𝔥 : LieSubalgebra ℂ g}
    {C : CartanDatum I} {t : ℂ⟦X⟧} (b : LieAlgebra.Basis I 𝔥)
    (ψ : UhB ℂ C t ≃ₐ[ℂ⟦X⟧] FormalSeries (UniversalEnvelopingAlgebra ℂ g)) :
    IsTrivialisation ψ b.e b.f b.h ↔ QuantumInvariant.IsKillingLinkValue.IsLift b ψ :=
  ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2⟩,
    fun h i => ⟨h.1 i, h.2.1 i, h.2.2 i⟩⟩

end Published2.DrinfeldDeformation.TrivialisationSanity
