/-
Tests for the regular module of a Lie algebra.
-/
import Canon.DrinfeldCategory.Tensor
import Canon.Published2.DrinfeldCategory.Regular

/-!
# Tests for the regular module of a Lie algebra

* elements of the Lie algebra act by left multiplication on every coefficient;
* the module represents the forgetful functor: a morphism from it to a module is determined by its
  value at `1`, which is an arbitrary series.
-/

namespace Published2.DrinfeldCategory.RegularSanity

universe u

open CategoryTheory TopologicallyFreeLieModule

attribute [local instance] LieRing.ofAssociativeRing

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- A constant power series of endomorphisms as a series of linear maps. -/
theorem ofSeries_C {V : Type u} [AddCommGroup V] [Module k V] (f : Module.End k V) :
    FormalHom.ofSeries (PowerSeries.C f) = FormalHom.const f := by
  funext n
  exact PowerSeries.coeff_C _ _

variable [Module.Free k (UniversalEnvelopingAlgebra k g)]

/-- Value. An element of the Lie algebra acts by left multiplication on every coefficient. -/
theorem coeff_toEnd (x : g) (v : FormalHom.Series (UniversalEnvelopingAlgebra k g)) (n : ℕ) :
    ((regular k g).toEnd x v).coeff n = UniversalEnvelopingAlgebra.ι k x * v.coeff n := by
  change FormalHom.applySeries (FormalHom.ofSeries (PowerSeries.C
    (Algebra.lmul k _ (UniversalEnvelopingAlgebra.ι k x)))) v.coeff n = _
  rw [ofSeries_C, FormalHom.applySeries_const]
  rfl

/-- The action of the enveloping algebra. -/
theorem act_regular (a : UniversalEnvelopingAlgebra k g) :
    (regular k g).act a = PowerSeries.C (Algebra.lmul k _ a) := by
  let c : Module.End k (UniversalEnvelopingAlgebra k g) →ₐ[k]
      PowerSeries (Module.End k (UniversalEnvelopingAlgebra k g)) :=
    { (PowerSeries.C : Module.End k (UniversalEnvelopingAlgebra k g) →+* _) with
      commutes' r := PowerSeries.algebraMap_apply.symm }
  have h : (regular k g).act = c.comp (Algebra.lmul k _) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    ext1 x
    exact (act_ι _ x).trans (ρ_ofFormalAction_apply _ _ x)
  exact AlgHom.congr_fun h a

/-- Property. The regular module represents the forgetful functor: the morphisms from it to a module
`X` correspond to the formal series with coefficients in the space of `X`, by their value at `1`. -/
theorem existsUnique_hom (X : TopologicallyFreeLieModule k g) (v : ℕ → X.V) :
    ∃! f : regular k g ⟶ X, ∀ n, f.1 n (1 : UniversalEnvelopingAlgebra k g) = v n := by
  have hact : ∀ a : UniversalEnvelopingAlgebra k g, FormalHom.ofSeries ((regular k g).act a) =
      FormalHom.const (Algebra.lmul k _ a) := fun a => by
    rw [act_regular]
    exact ofSeries_C _
  let F : ℕ → (UniversalEnvelopingAlgebra k g →ₗ[k] X.V) := fun n =>
    { toFun a := FormalHom.applySeries (FormalHom.ofSeries (X.act a)) v n
      map_add' a b := by
        rw [map_add, FormalHom.ofSeries_add, FormalHom.add_applySeries, Pi.add_apply]
      map_smul' c a := by
        rw [map_smul, FormalHom.ofSeries_smul, FormalHom.smul_applySeries, Pi.smul_apply,
          RingHom.id_apply] }
  have hF : ∀ x : g, (fun n => F n ∘ₗ Algebra.lmul k _ (UniversalEnvelopingAlgebra.ι k x)) =
      FormalHom.comp (FormalHom.ofSeries (X.ρ x)) F := fun x => by
    funext n
    ext a
    change FormalHom.applySeries (FormalHom.ofSeries
      (X.act (UniversalEnvelopingAlgebra.ι k x * a))) v n = _
    rw [map_mul, act_ι, FormalHom.ofSeries_mul, FormalHom.applySeries_comp, FormalHom.comp_apply,
      FormalHom.applySeries_apply, LinearMap.sum_apply]
    rfl
  refine ⟨⟨F, fun x => ?_⟩, fun n => ?_, fun f hf => Subtype.ext (funext fun n => ?_)⟩
  · rw [← act_ι]
    exact (congrArg (FormalHom.comp F) (hact _)).trans ((FormalHom.comp_const F _).trans (hF x))
  · change FormalHom.applySeries (FormalHom.ofSeries (X.act 1)) v n = v n
    rw [map_one, FormalHom.ofSeries_one, FormalHom.applySeries_const_id]
  · refine LinearMap.ext fun (a : UniversalEnvelopingAlgebra k g) => ?_
    have h := (FormalHom.comp_const f.1 _).symm.trans
      ((congrArg (FormalHom.comp f.1) (hact a)).symm.trans
        (FormalHom.comp_ofSeries_lift (regular k g).ρ X.ρ f.1 f.2 a))
    have h1 : f.1 n (a * 1 : UniversalEnvelopingAlgebra k g) =
        FormalHom.comp (FormalHom.ofSeries (X.act a)) f.1 n (1 : UniversalEnvelopingAlgebra k g) :=
      LinearMap.congr_fun (congrFun h n) (1 : UniversalEnvelopingAlgebra k g)
    rw [mul_one] at h1
    refine h1.trans ((LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun p _ => ?_))
    exact congrArg (FormalHom.ofSeries (X.act a) p.1) (hf p.2)

end Published2.DrinfeldCategory.RegularSanity
