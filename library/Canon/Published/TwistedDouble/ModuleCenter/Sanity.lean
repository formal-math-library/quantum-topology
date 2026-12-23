/-
Tests for the central objects of modules over the twisted quantum double.
-/
import Canon.Lemmas.Links.TwistedDouble.CenterEquivalence
import Canon.Published.TwistedDouble.ModuleCenter
import Mathlib

/-!
# Tests for the central objects of modules over the twisted quantum double

* The exchange isomorphisms in coordinates.
* The functor from the centre to modules sends the central object of a module to that module, and
  every central object is that of its module.
* The basis does not matter.
* The central object of the trivial module.
-/

namespace Published.TwistedDouble

namespace ModuleCenterSanity

open CategoryTheory MonoidalCategory TensorCat groupCohomology Module Opposite

section

universe u v

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G] [DecidableEq G]
  {ω : mulCocycles₃ G kˣ} {hω : IsNormalizedMulCocycle₃ fun a b c => ω.1 a b c}
  {M N : TwistedQuantumDouble.Rep (onTriples ω) hω}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {b : Basis ι k M} {d : ι → G} (hb : ∀ i, M.proj (d i) (b i) = b i)
  {c : Basis κ k N} {d' : κ → G} (hc : ∀ i, N.proj (d' i) (c i) = c i)

/-- Value. The element `i` of the dual basis is exchanged with a vector `u` of degree `x` by means
of the `i`-th coordinates of the vectors `x (b j)`. -/
theorem moduleExchange_apply (U : VecG k ω) (i j : ι) (u u' : U.ι) :
    VecG.mat (moduleExchange hb U).hom (i, u) (u', j) =
      if u = u' then b.repr (M.op (d i) (U.deg u) (b j)) i else 0 := by
  refine (halfBraiding_apply (DrinfeldCenter.mk _ (moduleHalfBraiding hb)) U i u u' j).trans
    (if_congr Iff.rfl ?_ rfl)
  rw [exchange_moduleHalfBraiding]
  rfl

/-- Property. The half-braiding consists of the exchange isomorphisms. -/
theorem moduleHalfBraiding_β (U : VecG k ω) : (moduleHalfBraiding hb).β U = moduleExchange hb U :=
  rfl

/-- Property. The module of the central object of a module is that module. -/
theorem nonempty_iso :
    Nonempty (centerModule hω (DrinfeldCenter.mk _ (moduleHalfBraiding hb)) ≅ M) :=
  ⟨centerModuleIso hb⟩

/-- Property. The braided equivalence of the centre with modules sends the dual of the central
object of a module to that module. -/
theorem nonempty_iso_centerRepFunctor :
    Nonempty ((centerRepFunctor hω).obj (DrinfeldCenter.mk _ (moduleHalfBraiding hb))ᘁ ≅ M) :=
  ⟨centerRepFunctorDualIso hω _ ≪≫ centerModuleIso hb⟩

/-- Property. The central objects of two modules are isomorphic exactly if the modules are. In
particular the basis does not matter. -/
theorem nonempty_iso_iff : Nonempty (DrinfeldCenter.mk _ (moduleHalfBraiding hb) ≅
    DrinfeldCenter.mk _ (moduleHalfBraiding hc)) ↔ Nonempty (M ≅ N) := by
  have := isEquivalence_centerModuleFunctor hω
  refine ⟨fun ⟨f⟩ => ⟨(centerModuleIso hb).symm ≪≫ (centerModuleFunctor hω).mapIso f.symm.op ≪≫
    centerModuleIso hc⟩, fun ⟨f⟩ => ⟨((centerModuleFunctor hω).preimageIso
      (X := op (DrinfeldCenter.mk _ (moduleHalfBraiding hc)))
      (Y := op (DrinfeldCenter.mk _ (moduleHalfBraiding hb)))
      (centerModuleIso hc ≪≫ f.symm ≪≫ (centerModuleIso hb).symm)).unop⟩⟩

/-- Property. Every object of the centre is the central object of its module of functions. -/
theorem nonempty_iso_of_center (X : DrinfeldCenter (VecG k ω)) :
    Nonempty (DrinfeldCenter.mk _ (moduleHalfBraiding (M := centerModule hω X)
      (b := Pi.basisFun k (space X).ι) (d := (space X).deg) fun i =>
        (congrArg _ (Pi.basisFun_apply k _ i)).trans ((proj_single hω X i).trans
          (Pi.basisFun_apply k _ i).symm)) ≅ X) := by
  have := isEquivalence_centerModuleFunctor hω
  exact ⟨((centerModuleFunctor hω).preimageIso (X := op X) (Y := op (DrinfeldCenter.mk _ _))
    (centerModuleIso _).symm).unop⟩

end

/-- Value. The line on which the double acts by the counit is exchanged with the vectors of degree
`-1` by means of the factor `1`. -/
theorem moduleExchange_trivial
    (hω : IsNormalizedMulCocycle₃ fun a b c => (1 : mulCocycles₃ ℤˣ ℚˣ).1 a b c) :
    VecG.mat (moduleExchange (M := TwistedQuantumDouble.RepObj.trivial (onTriples 1) hω)
      (b := Basis.singleton PUnit ℚ) (d := fun _ => 1)
        (fun _ => TwistedQuantumDouble.RepObj.proj_trivial _) (VecG.single ℚ 1 (-1))).hom
          (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) = 1 := by
  refine (moduleExchange_apply _ _ _ _ _ _).trans ((if_pos rfl).trans ?_)
  rw [TwistedQuantumDouble.RepObj.op_trivial, if_pos rfl]
  simp

/-- Value. The half-braiding of the line on which the double acts by the counit has the value `1` at
the line of degree `-1`. -/
theorem moduleHalfBraiding_trivial
    (hω : IsNormalizedMulCocycle₃ fun a b c => (1 : mulCocycles₃ ℤˣ ℚˣ).1 a b c) :
    VecG.mat ((moduleHalfBraiding (M := TwistedQuantumDouble.RepObj.trivial (onTriples 1) hω)
      (b := Basis.singleton PUnit ℚ) (d := fun _ => 1)
        (fun _ => TwistedQuantumDouble.RepObj.proj_trivial _)).β (VecG.single ℚ 1 (-1))).hom
          (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) = 1 :=
  moduleExchange_trivial hω

end ModuleCenterSanity

end Published.TwistedDouble
