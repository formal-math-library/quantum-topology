import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Published2.WhitneyPath.Classes

/-!
# Tests for the classes of Whitney disks as classes of paths

The class of a disk goes to the class of its path, a constant disk to the constant loop, and the
juxtaposition of classes to the composite of classes of paths.
-/

namespace Published2.WhitneyPath.Test

open HeegaardFloer Metric

variable {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {x y z : X}

/-- The class of a disk goes to the class of its path. -/
theorem ofClass_mk (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ)
    (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u}) :
    ofClass hx hy (Quot.mk _ u) = Path.Homotopic.Quotient.mk (ofDisk hx hy u) :=
  rfl

/-- The class of the constant disk goes to the class of the constant loop. -/
theorem ofClass_const (hx : x ∈ Tα ∩ Tβ) : ofClass hx hx (Quot.mk _ ⟨ContinuousMap.const _ x,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hx.1, fun _ _ _ => hx.2⟩) =
      Path.Homotopic.Quotient.refl _ :=
  rfl

/-- The juxtaposition of classes of disks goes to the composite of classes of paths. -/
theorem ofClass_juxtapose (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ)
    (φ : WhitneyClass Tα Tβ x y) (ψ : WhitneyClass Tα Tβ y z) :
    ofClass hx hz (FloerAnalysis.juxtapose φ ψ) = (ofClass hx hy φ).trans (ofClass hy hz ψ) :=
  FloerAnalysis.classEquiv_juxtapose hx hy hz φ ψ

end Published2.WhitneyPath.Test
