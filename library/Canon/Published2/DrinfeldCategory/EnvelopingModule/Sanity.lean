/-
Tests for the topologically free modules of a Lie algebra as modules over the series over `U(g)`.
-/
import Canon.Lemmas.Lie.EnvelopingFormalSeries
import Canon.Published2.DrinfeldCategory.EnvelopingModule

/-!
# Tests for the modules over `U(g)[[ℏ]]`

An element of the Lie algebra acts as before, and the functor from the modules of the Lie algebra to
the modules over `U(g)[[ℏ]]` is an equivalence.
-/

namespace Published2.DrinfeldCategory.EnvelopingModuleSanity

universe u

open CategoryTheory PowerSeries TopologicallyFreeLieModule

attribute [local instance] LieRing.ofAssociativeRing

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- An element of the Lie algebra acts as before. -/
theorem toPowerSeries_ρ_const (X : TopologicallyFreeLieModule k g) (x : g) :
    Hadic.FormalSeries.toPowerSeries ((envelopingModule.obj X).ρ
      (Hadic.FormalSeries.const (UniversalEnvelopingAlgebra.ι k x))) = X.ρ x :=
  (PowerSeries.extend_C X.act.toRingHom _).trans (act_ι X x)

/-- The module of the Lie algebra that belongs to a module over the series. -/
noncomputable def restrict (M : Hadic.TopologicallyFreeModule k
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) : TopologicallyFreeLieModule k g :=
  ofFormalAction M.V
    { toFun x := Hadic.FormalSeries.toPowerSeries
        (M.ρ (Hadic.FormalSeries.const (UniversalEnvelopingAlgebra.ι k x)))
      map_add' x y := by rw [map_add, map_add, map_add, map_add]
      map_smul' c x := by
        rw [map_smul, Hadic.FormalSeries.const_smul, map_smul, RingHom.id_apply,
          Hadic.FormalSeries.toPowerSeries_smul, PowerSeries.map_C, ← PowerSeries.algebraMap_apply,
          ← Algebra.smul_def]
      map_lie' {x y} := by
        rw [UniversalEnvelopingAlgebra.const_ι_lie, map_sub, map_mul, map_mul, map_sub, map_mul,
          map_mul, LieRing.of_associative_ring_bracket] }

/-- The functor to the modules over the series is an equivalence. -/
theorem isEquivalence_envelopingModule : (envelopingModule (k := k) (g := g)).IsEquivalence where
  faithful := ⟨fun h => Subtype.ext (congrArg (fun f => f.1) h)⟩
  full := ⟨fun {X Y} f => ⟨⟨f.1, fun x => by
    have h := f.2 (Hadic.FormalSeries.const (UniversalEnvelopingAlgebra.ι k x))
    unfold Hadic.Intertwines at h
    rw [toPowerSeries_ρ_const, toPowerSeries_ρ_const] at h
    exact h⟩, rfl⟩⟩
  essSurj := ⟨fun M => ⟨restrict M, ⟨Hadic.TopologicallyFreeModule.isoOfLinearEquiv
    (LinearEquiv.refl k M.V) fun x => by
      have h : (envelopingModule.obj (restrict M)).ρ = M.ρ :=
        UniversalEnvelopingAlgebra.formalSeries_algHom_ext fun x => by
          apply Hadic.FormalSeries.toPowerSeries.injective
          rw [toPowerSeries_ρ_const]
          exact ρ_ofFormalAction_apply _ _ x
      rw [h]
      exact Hadic.intertwines_id _⟩⟩⟩

end Published2.DrinfeldCategory.EnvelopingModuleSanity
