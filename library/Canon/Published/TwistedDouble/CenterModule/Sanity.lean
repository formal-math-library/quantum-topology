/-
Tests for the modules over the twisted quantum double of the objects of the centre.
-/
import Canon.Lemmas.Links.TwistedDouble.CenterModule
import Canon.Published.TwistedDouble.CentralRep
import Canon.Published.TwistedDouble.CenterModule
import Mathlib

/-!
# Tests for the modules over the twisted quantum double of the objects of the centre

* The functor from the centre to modules is an equivalence.
* The element `e (g, 1)` projects to the functions of degree `g`.
* The sign representation of the group of order two gives a module on which `-1` acts by `-1`.
-/

namespace Published.TwistedDouble

namespace CenterModuleSanity

open CategoryTheory MonoidalCategory TensorCat groupCohomology Module Opposite

section

universe u v

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G] [DecidableEq G]
  {ω : mulCocycles₃ G kˣ} (hω : IsNormalizedMulCocycle₃ fun a b c => ω.1 a b c)

/-- Property. The functor from the centre to modules is an equivalence. -/
theorem isEquivalence : (centerModuleFunctor hω).IsEquivalence :=
  isEquivalence_centerModuleFunctor hω

/-- Property. Isomorphic modules come from isomorphic objects only. -/
theorem nonempty_iso_iff (X Y : DrinfeldCenter (VecG k ω)) :
    Nonempty (centerModule hω X ≅ centerModule hω Y) ↔ Nonempty (X ≅ Y) := by
  have := isEquivalence hω
  refine ⟨fun ⟨f⟩ => ⟨(Functor.preimageIso (centerModuleFunctor hω) (X := op Y) (Y := op X)
    f.symm).unop⟩, fun ⟨f⟩ => ⟨(centerModuleFunctor hω).mapIso f.symm.op⟩⟩

omit [Fintype G] in
include hω in
/-- Property. The element `e (g, 1)` projects to the functions of degree `g`. -/
theorem centerAction_one (X : DrinfeldCenter (VecG k ω)) (g : G) (f : (space X).ι → k)
    (i : (space X).ι) : centerAction X (TwistedQuantumDouble.e (onTriples ω) (g, 1)) f i =
      if (space X).deg i = g then f i else 0 := by
  rw [centerAction_e, exchange_one_eq_one hω]
  simp [Matrix.one_apply]

omit [Fintype G] in
/-- Value. The element `e (g, x)` with the half-braiding with the line of degree `x`. -/
theorem centerAction_eq (X : DrinfeldCenter (VecG k ω)) (x : G) (f : (space X).ι → k)
    (i : (space X).ι) :
    centerAction X (TwistedQuantumDouble.e (onTriples ω) ((space X).deg i, x)) f i =
      ∑ j, VecG.mat (DrinfeldCenter.halfBraiding X (VecG.single k ω x)).hom (i, PUnit.unit)
        (PUnit.unit, j) * f j := by
  rw [centerAction_e, if_pos rfl]
  rfl

end

/-- Value. If `-1` acts on the line by the sign, it does so on the functions on the line. -/
theorem centerAction_sign (π : Representation ℚ ℤˣ ℚ) (h : π (-1) 1 = -1) :
    centerAction (centralRep 1 π (Basis.singleton PUnit ℚ))
      (TwistedQuantumDouble.e (onTriples (1 : mulCocycles₃ ℤˣ ℚˣ)) (1, -1))
        (fun _ : PUnit => (1 : ℚ)) = fun _ : PUnit => (-1 : ℚ) := by
  have e : exchange (centralRep 1 π (Basis.singleton PUnit ℚ)) (-1) =
      (unitScalar (1 : mulCocycles₃ ℤˣ ℚˣ) (-1) : ℚ) •
        repMatrix π (Basis.singleton PUnit ℚ) (-1)⁻¹ :=
    exchange_halfBraidingOfExchange _ _ _ _ _
  refine funext fun i : PUnit => (centerAction_e (centralRep 1 π (Basis.singleton PUnit ℚ)) 1 (-1)
    (fun _ : PUnit => (1 : ℚ)) i).trans ((if_pos rfl).trans ?_)
  rw [e]
  refine (Fintype.sum_unique (ι := PUnit) _).trans ?_
  change (unitScalar (1 : mulCocycles₃ ℤˣ ℚˣ) (-1) : ℚ) *
    repMatrix π (Basis.singleton PUnit ℚ) (-1)⁻¹ i PUnit.unit * 1 = -1
  simp [unitScalar, repMatrix, LinearMap.toMatrix_apply, h]

/-- Value. The same for the module. -/
theorem centerModule_sign
    (hω : IsNormalizedMulCocycle₃ fun a b c => (1 : mulCocycles₃ ℤˣ ℚˣ).1 a b c)
    (π : Representation ℚ ℤˣ ℚ) (h : π (-1) 1 = -1) :
    (centerModule hω (centralRep 1 π (Basis.singleton PUnit ℚ))).op 1 (-1)
      (fun _ : PUnit => (1 : ℚ)) = fun _ : PUnit => (-1 : ℚ) :=
  centerAction_sign π h

/-- Value. The same for the functor. -/
theorem centerModuleFunctor_sign
    (hω : IsNormalizedMulCocycle₃ fun a b c => (1 : mulCocycles₃ ℤˣ ℚˣ).1 a b c)
    (π : Representation ℚ ℤˣ ℚ) (h : π (-1) 1 = -1) :
    ((centerModuleFunctor hω).obj (op (centralRep 1 π (Basis.singleton PUnit ℚ)))).op 1 (-1)
      (fun _ : PUnit => (1 : ℚ)) = fun _ : PUnit => (-1 : ℚ) :=
  centerAction_sign π h

end CenterModuleSanity

end Published.TwistedDouble
