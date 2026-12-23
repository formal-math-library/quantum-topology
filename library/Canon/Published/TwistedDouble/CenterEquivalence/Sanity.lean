/-
Tests for the braided equivalence of the centre with the modules over the twisted quantum double.
-/
import Canon.Lemmas.Links.TwistedDouble.CenterEquivalence
import Canon.Published.TwistedDouble.CenterEquivalence
import Canon.Published.TwistedDouble.CenterModule.Sanity
import Mathlib

/-!
# Tests for the braided equivalence of the centre with the modules over the twisted quantum double

* The functor is an equivalence and linear, and with its monoidal structure it respects the
  braidings, so that the two categories are braided equivalent.
* The module of the dual of an object `X` consists of the functions on `X`.
* The sign representation of the group of order two gives a module on which `-1` acts by `-1`.
-/

namespace Published.TwistedDouble

namespace CenterEquivalenceSanity

open CategoryTheory MonoidalCategory TensorCat groupCohomology Module

section

universe u v

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G] [DecidableEq G]
  {ω : mulCocycles₃ G kˣ} (hω : IsNormalizedMulCocycle₃ fun a b c => ω.1 a b c)

/-- Property. The functor is an equivalence. -/
theorem isEquivalence : (centerRepFunctor hω).IsEquivalence :=
  isEquivalence_centerRepFunctor hω

/-- Property. The functor is linear and exact. -/
theorem isTensorFunctor : IsTensorFunctor k (centerRepFunctor hω) :=
  isTensorFunctor_centerRepFunctor hω

/-- Property. The functor respects the braidings. -/
theorem braided (X Y : DrinfeldCenter (VecG k ω)) :
    Functor.LaxMonoidal.μ (centerRepFunctor hω) X Y ≫ (centerRepFunctor hω).map (β_ X Y).hom =
      (β_ ((centerRepFunctor hω).obj X) ((centerRepFunctor hω).obj Y)).hom ≫
        Functor.LaxMonoidal.μ (centerRepFunctor hω) Y X :=
  Functor.LaxBraided.braided X Y

/-- Value. The module of the dual of an object consists of the functions on the object. -/
theorem nonempty_iso (X : DrinfeldCenter (VecG k ω)) :
    Nonempty ((centerRepFunctor hω).obj Xᘁ ≅ centerModule hω X) :=
  ⟨centerRepFunctorDualIso hω X⟩

end

/-- Value. If `-1` acts on a line of degree `1` by the sign, it does so on the module of the dual of
this line. -/
theorem centerRepFunctor_sign
    (hω : IsNormalizedMulCocycle₃ fun a b c => (1 : mulCocycles₃ ℤˣ ℚˣ).1 a b c)
    (π : Representation ℚ ℤˣ ℚ) (h : π (-1) 1 = -1)
    (v : (centerRepFunctor hω).obj (centralRep 1 π (Basis.singleton PUnit ℚ))ᘁ) :
    ((centerRepFunctor hω).obj (centralRep 1 π (Basis.singleton PUnit ℚ))ᘁ).op 1 (-1) v = -v := by
  let L := centralRep 1 π (Basis.singleton PUnit ℚ)
  let f := centerRepFunctorDualIso hω L
  have key (w : PUnit → ℚ) : (centerModule hω L).op 1 (-1) w = -w := by
    have hw : w = w PUnit.unit • fun _ : PUnit => (1 : ℚ) := funext fun _ => (mul_one _).symm
    rw [hw]
    refine (map_smul _ _ _).trans ((congrArg _
      (CenterModuleSanity.centerModule_sign hω π h)).trans ?_)
    exact funext fun _ => mul_neg _ _
  have hf (u) : f.inv.1 (f.hom.1 u) = u := LinearMap.congr_fun (congrArg Subtype.val f.hom_inv_id) u
  rw [← hf v, ← TwistedQuantumDouble.RepObj.map_op]
  exact (congrArg _ (key _)).trans (map_neg _ _)

end CenterEquivalenceSanity

end Published.TwistedDouble
