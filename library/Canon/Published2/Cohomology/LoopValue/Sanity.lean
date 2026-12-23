/-
Tests for the values of first cohomology classes on loops.
-/
import Canon.Export.CGP.SurgeryData
import Canon.Lemmas.SingularCohomology.EvalLoop
import Canon.Lemmas.SingularCohomology.LoopKronecker
import Canon.Published2.Cohomology.LoopValue

/-!
# Tests for the values of first cohomology classes on loops

The value is that of a cocycle, and the Kronecker pairing with the homology class of the loop.  It
is additive under concatenation, invariant under homotopy and natural.  Classes of the circle are
determined by their value on the loop that turns once, and every value occurs.
-/

namespace Published2.Cohomology.LoopValueTest

universe u v w

open AlgebraicTopology

variable {R : Type w} [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Type v} [AddCommGroup A] [Module R A] {x : X}

/-- The value of the class of a cocycle is the value of the cocycle on the singular simplex of the
loop. -/
theorem loopValue_mk (γ : Path x x) (φ : singularCocyclesB R X A 1) :
    loopValue R A γ (Submodule.Quotient.mk φ) =
      (φ : singularCochain X A 1) (SingularSimplex.ofPath γ) :=
  rfl

/-- The value that the library uses without a source. -/
theorem loopValue_eq (γ : Path x x) : loopValue R A γ = singularCohomologyB.evalLoop R A γ :=
  rfl

/-- For a closed curve `μ`, a map of the circle, the value on the loop that runs once around it is
the value of the class on `μ`. -/
theorem loopValue_circleLoop (c : singularCohomologyB ℤ X A 1) (μ : C(Circle, X)) :
    loopValue ℤ A (FundamentalGroup.circleLoop μ) c = Export.loopValue c μ :=
  rfl

/-- The value is the Kronecker pairing with the homology class of the loop, the class of the cycle
whose chain is the singular simplex of the loop. -/
theorem kronecker_eq_loopValue (γ : Path x x) (c : singularCohomologyB R X A 1)
    (z : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).cycles 1)
    (hz : ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).iCycles 1).hom z =
        singularSimplexChain R (SingularSimplex.ofPath γ)) :
    singularCohomologyB.kronecker R X A 1 c
        (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).homologyπ 1).hom z) =
      loopValue R A γ c :=
  singularCohomologyB.kronecker_homologyπ_eq_evalLoop R c γ z hz

/-- The cocycles of degree one in the form that the lemmas on paths use. -/
theorem mem_oneCocycles (φ : singularCocyclesB R X A 1) :
    (φ : singularCochain X A 1) ∈ SingularCochain.oneCocycles X A := by
  have h : (φ : singularCochain X A 1) ∈ SingularCochain.oneCocyclesSubmodule R X A :=
    singularCocycles_one_eq R X A ▸ φ.2
  exact h

/-- The value on one loop followed by another is the sum of the values. -/
theorem loopValue_trans (γ δ : Path x x) (c : singularCohomologyB R X A 1) :
    loopValue R A (γ.trans δ) c = loopValue R A γ c + loopValue R A δ c := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  exact SingularCochain.map_ofPath_trans (mem_oneCocycles φ) γ δ

/-- Homotopic loops have the same value. -/
theorem loopValue_eq_of_homotopic {γ δ : Path x x} (h : γ.Homotopic δ)
    (c : singularCohomologyB R X A 1) : loopValue R A γ c = loopValue R A δ c := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  exact SingularCochain.map_ofPath_eq_of_homotopic (mem_oneCocycles φ) h

/-- The value of the pull-back of a class along a continuous map is the value of the class on the
image of the loop. -/
theorem loopValue_map (f : C(X, Y)) (γ : Path x x) (c : singularCohomologyB R Y A 1) :
    loopValue R A γ (singularCohomologyB.map R A 1 f c) =
      loopValue R A (γ.map f.continuous) c :=
  singularCohomologyB.evalLoop_map f γ c

/-- On the circle there is exactly one class with a given value on the loop that turns once
counterclockwise. -/
theorem existsUnique_loopValue_circle (a : A) :
    ∃! c : singularCohomologyB R Circle A 1, loopValue R A (Circle.loop 0 1) c = a := by
  have h : ∀ c, loopValue R A (Circle.loop 0 1) c = singularCohomologyOneCircle R A c := fun c => by
    obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
    exact (singularCohomologyOneCircle_mk φ).symm
  exact ⟨(singularCohomologyOneCircle R A).symm a, by simp [h],
    fun c hc => by rw [← hc, h, LinearEquiv.symm_apply_apply]⟩

/-- With coefficients modulo two, the class of the circle with value one on the loop that turns once
takes on the loop that turns twice the value zero. -/
theorem loopValue_twice (c : singularCohomologyB (ZMod 2) Circle (ZMod 2) 1) :
    loopValue (ZMod 2) (ZMod 2) ((Circle.loop 0 1).trans (Circle.loop 0 1)) c = 0 := by
  rw [loopValue_trans, CharTwo.add_self_eq_zero]

end Published2.Cohomology.LoopValueTest
