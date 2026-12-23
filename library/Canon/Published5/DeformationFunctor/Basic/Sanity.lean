/-
Tests for the deformation functor.
-/
import Canon.DrinfeldCategory.Basic.Sanity
import Canon.Lemmas.Hadic.ModuleRestrict
import Canon.Lemmas.Lie.Sl2Chevalley
import Canon.Lemmas.PowerSeries.Sqrt
import Canon.Lemmas.QuantumGroup.HadicPBW.ClassicalIso
import Canon.Lemmas.RootSystem.WordPositivity
import Canon.Published5.DeformationFunctor.Basic
import Mathlib.Algebra.Ring.Action.ConjAct

/-!
# Tests for the deformation functor

## Examples

* `exists_deformation_quantumGroup`: the deformation of a representation of a semisimple Lie algebra
  `g` to a representation of the quantum group `U_ℏ(g)`.  Modulo `ℏ` the generators of `U_ℏ(g)` act
  on it as those of `g` do on the representation.
* `exists_deformation_sl_two`: a deformation of the standard representation of `sl₂` on which the
  lowering element `f` acts as `f + ℏ h - ℏ² e`.

## Values and properties

* `deformation_obj_ρ_of_apply_eq`: an element of `A` that `ψ` carries to `x ∈ g` acts on the
  deformation of a representation as `x` does on the representation.
* `coeff_zero_deformation_obj_ρ`: modulo `ℏ` an element of `A` acts on the deformation of `V` as its
  image in `U(g)` does on `V`.
* `coeff_zero_deformation_ofLieModule`: an element of `A` that `ψ` carries to `x ∈ g` modulo `ℏ`
  acts modulo `ℏ` on the deformation of a representation of `g` as `x` does.
* `isEquivalence_deformation`: the functor is an equivalence of categories.
-/

namespace Published5

universe u v

open CategoryTheory PowerSeries TopologicallyFreeLieModule UniversalEnvelopingAlgebra

attribute [local instance] LieRing.ofAssociativeRing

section Values

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]
  {A : Type v} [Ring A] [Algebra k⟦X⟧ A]
  {ψ : A ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)}

/-- Value. An element of `A` that `ψ` carries to an element `x` of the Lie algebra acts on the
deformation of a representation as `x` does on the representation. -/
theorem deformation_obj_ρ_of_apply_eq (X : TopologicallyFreeLieModule k g) {a : A} {x : g}
    (h : ψ a = Hadic.FormalSeries.toPowerSeries.symm (PowerSeries.C (ι k x))) :
    Hadic.FormalSeries.toPowerSeries (((deformation ψ).obj X).ρ a) = X.ρ x := by
  refine Eq.trans ?_ (toPowerSeries_seriesAction_C_ι X x)
  exact (toPowerSeries_seriesAction X (ψ a)).symm.trans (by rw [h])

/-- Property. Modulo `ℏ` an element of `A` acts on the deformation of a representation as the
constant term of its image in `U(g)[[ℏ]]` does on the representation. -/
theorem coeff_zero_deformation_obj_ρ (X : TopologicallyFreeLieModule k g) (a : A) :
    PowerSeries.coeff 0 (Hadic.FormalSeries.toPowerSeries (((deformation ψ).obj X).ρ a)) =
      PowerSeries.coeff 0 (X.act
        (PowerSeries.coeff 0 (Hadic.FormalSeries.toPowerSeries (ψ a)))) := by
  change PowerSeries.coeff 0 (PowerSeries.extend X.act.toRingHom _) = _
  rw [PowerSeries.coeff_extend, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  rfl

/-- Property. An element of `A` that `ψ` carries modulo `ℏ` to an element `x` of the Lie algebra
acts modulo `ℏ` on the deformation of a representation `M` as `x` does on `M`. -/
theorem coeff_zero_deformation_ofLieModule {M : Type u} [AddCommGroup M] [Module k M]
    [Module.Free k M] [LieRingModule g M] [LieModule k g M] {a : A} {x : g}
    (h : PowerSeries.coeff 0 (Hadic.FormalSeries.toPowerSeries (ψ a)) = ι k x) :
    PowerSeries.coeff 0 (Hadic.FormalSeries.toPowerSeries
      (((deformation ψ).obj (ofLieModule k g M)).ρ a)) = LieModule.toEnd k g M x := by
  rw [coeff_zero_deformation_obj_ρ, h, act_ι, ofLieModule_ρ]
  exact PowerSeries.coeff_zero_C _

/-- Property. The deformation functor is an equivalence from the topologically free representations
of the Lie algebra to those of `A`. -/
theorem isEquivalence_deformation : (deformation ψ).IsEquivalence := by
  have h := Hadic.TopologicallyFreeModule.isEquivalence_restrict ψ
  refine Functor.isEquivalence_of_iso (F := toModule k g ⋙
    Hadic.TopologicallyFreeModule.restrict ψ.toAlgHom) ?_
  refine NatIso.ofComponents (fun X => Hadic.TopologicallyFreeModule.isoMkOfEq _ _ fun a => ?_) ?_
  · exact toPowerSeries_seriesAction X (ψ a)
  · intro X Y f
    exact Subtype.ext ((FormalHom.const_id_comp f.1).trans (FormalHom.comp_const_id f.1).symm)

end Values

section QuantumGroup

open QuantumGroup

/-- Example. Let `g` be a split semisimple Lie algebra with Chevalley generators `eᵢ` and `fᵢ`.  The
quantum group `U_ℏ(g)` with `q = exp(ℏ/2)` has an isomorphism `ψ` onto `U(g)[[ℏ]]` that deforms
every representation `M` of `g` to a representation of `U_ℏ(g)` on which the generators `Eᵢ` and
`Fᵢ` act modulo `ℏ` as `eᵢ` and `fᵢ` do on `M`. -/
theorem exists_deformation_quantumGroup {K : Type u} [Field K] [CharZero K] {g : Type u}
    [LieRing g] [LieAlgebra K g] [FiniteDimensional K g] {𝔥 : LieSubalgebra K g} {I : Type}
    [Fintype I] [DecidableEq I] (b : LieAlgebra.Basis I 𝔥) (C : CartanDatum I)
    (hC : C.IsFiniteType) (hb : ∀ i j, b.A i j = C.cartan j i) :
    ∃ ψ : UhB K C (PowerSeries.C (1 / 2)) ≃ₐ[K⟦X⟧]
        Hadic.FormalSeries (UniversalEnvelopingAlgebra K g),
      ∀ (M : Type u) [AddCommGroup M] [Module K M] [LieRingModule g M] [LieModule K g M] (i : I),
        PowerSeries.coeff 0 (Hadic.FormalSeries.toPowerSeries
          (((deformation ψ).obj (ofLieModule K g M)).ρ (UhB.E K C _ i))) =
            LieModule.toEnd K g M (b.e i) ∧
        PowerSeries.coeff 0 (Hadic.FormalSeries.toPowerSeries
          (((deformation ψ).obj (ofLieModule K g M)).ρ (UhB.F K C _ i))) =
            LieModule.toEnd K g M (b.f i) := by
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  obtain ⟨ψ, hE, hF, -⟩ := UhB.exists_algEquiv_formalSeries K C (PowerSeries.C (1 / 2)) b hC
    (by simp) w hw hb
  refine ⟨ψ, fun M _ _ _ _ i => ⟨?_, ?_⟩⟩ <;> apply coeff_zero_deformation_ofLieModule <;>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exacts [hE i, hF i]

end QuantumGroup

section SlTwo

open LieAlgebra.SpecialLinear LieAlgebra.Sl2Chevalley

/-- When `e² = 0`, `[e, f] = h` and `h e = e`, the conjugate of `f` by `1 + ℏ e` is
`f + ℏ h - ℏ² e`. -/
theorem add_sub_mul_one_add_X_mul_C {R : Type*} [Ring R] {e f h : R} (he : e * e = 0)
    (hef : e * f = f * e + h) (hhe : h * e = e) :
    (PowerSeries.C f + PowerSeries.X * PowerSeries.C h - PowerSeries.X ^ 2 * PowerSeries.C e) *
        (1 + PowerSeries.X * PowerSeries.C e) =
      (1 + PowerSeries.X * PowerSeries.C e) * PowerSeries.C f := by
  have hX : ∀ a b : R, PowerSeries.C a * (PowerSeries.X * PowerSeries.C b) =
      PowerSeries.X * PowerSeries.C (a * b) := fun a b => by
    rw [← mul_assoc, ← PowerSeries.X_mul, mul_assoc, map_mul]
  simp only [add_mul, sub_mul, mul_add, mul_one, one_mul, mul_assoc, hX, he, hhe, ← map_mul, hef,
    map_add, pow_two, map_zero, mul_zero]
  abel

/-- Example. An automorphism of `U(sl₂)[[ℏ]]` that is the identity modulo `ℏ` deforms the standard
representation of `sl₂` on `ℚ²` to a representation on which the element `f` of `U(sl₂)[[ℏ]]` acts
as `f + ℏ h - ℏ² e`. -/
theorem exists_deformation_sl_two :
    ∃ ψ : Hadic.FormalSeries (UniversalEnvelopingAlgebra ℚ (sl (Fin 2) ℚ)) ≃ₐ[ℚ⟦X⟧]
        Hadic.FormalSeries (UniversalEnvelopingAlgebra ℚ (sl (Fin 2) ℚ)),
      (∀ a, PowerSeries.coeff 0 (Hadic.FormalSeries.toPowerSeries (ψ a)) =
        PowerSeries.coeff 0 (Hadic.FormalSeries.toPowerSeries a)) ∧
      Hadic.FormalSeries.toPowerSeries
        (((deformation ψ).obj (ofLieModule ℚ (sl (Fin 2) ℚ) (Fin 2 → ℚ))).ρ
          (Hadic.FormalSeries.toPowerSeries.symm (PowerSeries.C (ι ℚ (f ℚ))))) =
        PowerSeries.C (LieModule.toEnd ℚ (sl (Fin 2) ℚ) (Fin 2 → ℚ) (f ℚ)) +
          PowerSeries.X * PowerSeries.C (LieModule.toEnd ℚ (sl (Fin 2) ℚ) (Fin 2 → ℚ) (h ℚ)) -
          PowerSeries.X ^ 2 *
            PowerSeries.C (LieModule.toEnd ℚ (sl (Fin 2) ℚ) (Fin 2 → ℚ) (e ℚ)) := by
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_of_constantCoeff_eq_one (x := 1 + PowerSeries.X *
    PowerSeries.C (ι ℚ (e ℚ))) (by simp)
  refine ⟨MulSemiringAction.toAlgEquiv ℚ⟦X⟧ _ (ConjAct.toConjAct
    (Units.mapEquiv Hadic.FormalSeries.toPowerSeries.symm.toMulEquiv u)), fun a => ?_, ?_⟩
  · change PowerSeries.coeff 0 (u.1 * Hadic.FormalSeries.toPowerSeries a * u⁻¹.1) = _
    have h₁ : PowerSeries.constantCoeff u.1 = 1 := by
      rw [hu, map_add, map_one, map_mul, PowerSeries.constantCoeff_X, zero_mul, add_zero]
    have h₂ := congrArg PowerSeries.constantCoeff u.mul_inv
    rw [map_mul, h₁, one_mul, map_one] at h₂
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_mul, h₁, one_mul]
    exact (congrArg _ h₂).trans (mul_one _)
  · let θ : PowerSeries (UniversalEnvelopingAlgebra ℚ (sl (Fin 2) ℚ)) →+*
        PowerSeries (Module.End ℚ (Fin 2 → ℚ)) :=
      PowerSeries.extend (ofLieModule ℚ (sl (Fin 2) ℚ) (Fin 2 → ℚ)).act.toRingHom
    have hθ : ∀ x : sl (Fin 2) ℚ, θ (PowerSeries.C (ι ℚ x)) =
        PowerSeries.C (LieModule.toEnd ℚ (sl (Fin 2) ℚ) (Fin 2 → ℚ) x) := fun x =>
      (PowerSeries.extend_C _ _).trans ((act_ι _ x).trans (ofLieModule_ρ ℚ _ _ x))
    have hX : θ PowerSeries.X = PowerSeries.X := PowerSeries.extend_X _
    have hu' : θ u.1 = 1 + PowerSeries.X *
        PowerSeries.C (LieModule.toEnd ℚ (sl (Fin 2) ℚ) (Fin 2 → ℚ) (e ℚ)) := by
      rw [hu, map_add, map_one, map_mul, hθ, hX]
    refine (Units.map θ.toMonoidHom u).isUnit.mul_right_cancel ?_
    change θ (u.1 * PowerSeries.C (ι ℚ (f ℚ)) * u⁻¹.1) * θ u.1 = _ * θ u.1
    rw [← map_mul, mul_assoc, u.inv_mul, mul_one, map_mul, hθ, hu']
    refine (add_sub_mul_one_add_X_mul_C ?_ ?_ ?_).symm
    · refine LinearMap.ext fun w => ?_
      rw [Module.End.mul_apply, LieModule.toEnd_apply_apply, LieModule.toEnd_apply_apply,
        e_lie_apply, e_lie_apply]
      simp
    · rw [← lie_e_f ℚ, LieHom.map_lie, LieRing.of_associative_ring_bracket, add_sub_cancel]
    · refine LinearMap.ext fun w => ?_
      rw [Module.End.mul_apply, LieModule.toEnd_apply_apply, LieModule.toEnd_apply_apply,
        e_lie_apply, h_lie_apply]
      simp

end SlTwo

end Published5
