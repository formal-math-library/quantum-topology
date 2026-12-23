/-
Classes of the first singular cohomology as functions on loops.
-/
import Canon.AlgebraicTopology.RelativePath
import Canon.Lemmas.SingularCohomology.EvalLoop
import Canon.RelativeModular.Spherical.ClassPullback

/-!
# First cohomology classes as functions on loops

A class of the first singular cohomology of a space has a value on every loop.  A colouring of the
edges of a triangulation represents a class when it has the right values on the loops along edges,
so classes are read on loops.

## Main definitions

* `RelativeModular.onLoops φ`: the class `φ ∈ H¹(X; A)` as a function on loops.

## Main results

* `RelativeModular.onLoops_map`: the pullback of a class has on a loop the value of the class on
  the image of the loop.
-/

open AlgebraicTopology SingularCochain

namespace RelativeModular

universe u v

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {A : Type v} [AddCommGroup A]

/-- The class `φ ∈ H¹(X; A)` of singular cohomology as a function on loops: its value on a loop is
that of a cocycle of the class on the singular simplex of the loop.

See more: bcgp-non-semisimple-tqft p.8 -/
noncomputable def onLoops (φ : singularCohomologyB ℤ X A 1) : FirstCohomologyClass X A where
  toFun γ := singularCohomologyB.evalLoop ℤ A γ φ
  homotopic h := by
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ φ
    exact map_ofPath_eq_of_homotopic
      ((mem_oneCocyclesSubmodule ℤ).1 ((singularCocycles_one_eq ℤ X A).le φ.2)) h
  trans γ γ' := by
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ φ
    exact map_ofPath_trans
      ((mem_oneCocyclesSubmodule ℤ).1 ((singularCocycles_one_eq ℤ X A).le φ.2)) γ γ'
  conj p γ := by
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ φ
    have h := (mem_oneCocyclesSubmodule ℤ).1 ((singularCocycles_one_eq ℤ X A).le φ.2)
    simp only [singularCohomologyB.evalLoop_mk]
    rw [map_ofPath_trans h, map_ofPath_trans h, map_ofPath_symm h]
    abel

/-- The pullback of a class has on a loop the value of the class on the image of the loop. -/
theorem onLoops_map (f : C(X, Y)) (φ : singularCohomologyB ℤ Y A 1) :
    onLoops (singularCohomologyB.map ℤ A 1 f φ) = (onLoops φ).comap f := by
  have h : @(onLoops (singularCohomologyB.map ℤ A 1 f φ)).toFun = @((onLoops φ).comap f).toFun :=
    funext fun x => funext fun γ => singularCohomologyB.evalLoop_map f γ φ
  cases e : onLoops (singularCohomologyB.map ℤ A 1 f φ)
  cases e' : (onLoops φ).comap f
  rw [e, e'] at h
  cases h
  rfl

end RelativeModular
