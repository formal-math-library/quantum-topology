import Canon.Skein.WRT.HilbertSchmidt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section

open CategoryTheory

namespace NonSimpleLoopWitness

def doubledLoop : C(Circle, ℂ) := ⟨fun z => (z : ℂ) ^ 2, by fun_prop⟩

def inclusionLoop : C(Circle, ℂ) := ⟨fun z => (z : ℂ), by fun_prop⟩

abbrev trivialPair : Skein.FlatSU2Bundle ℂ := (Functor.const _).obj (SingleObj.star _)

theorem doubledLoop_not_injective : ¬ Function.Injective doubledLoop := by
  intro h
  have h1 : doubledLoop (Circle.exp 0) = doubledLoop (Circle.exp Real.pi) := by
    simp [doubledLoop, Circle.coe_exp, Complex.exp_pi_mul_I]
  have h2 := congrArg (fun z : Circle => (z : ℂ)) (h h1)
  simp [Circle.coe_exp, Complex.exp_pi_mul_I] at h2
  norm_num at h2

theorem holonomy_trivialPair_doubledLoop :
    trivialPair.holonomy (Canon.Skein.loopPath doubledLoop) = 1 := by
  simp [Skein.FlatSU2Bundle.holonomy, SingleObj.id_as_one]

theorem traceAngle_doubledLoop_trivialPair :
    Skein.traceAngle doubledLoop (Quotient.mk _ trivialPair) = 0 := by
  simp [Skein.traceAngle, Skein.FlatSU2Bundle.holonomy, SingleObj.id_as_one, Matrix.trace_one]

theorem inclusionLoop_injective : Function.Injective inclusionLoop :=
  fun _ _ h => Circle.ext h

theorem traceAngle_inclusionLoop_trivialPair :
    Skein.traceAngle inclusionLoop (Quotient.mk _ trivialPair) = 0 := by
  simp [Skein.traceAngle, Skein.FlatSU2Bundle.holonomy, SingleObj.id_as_one, Matrix.trace_one]

end NonSimpleLoopWitness
