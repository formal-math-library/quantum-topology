import Canon.Other.Proofs.Lemmas.Skein.Stated.ReversedCap
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.Embedded

/-!
# Stated tangles in position are combinations of embedded diagrams

When every boundary circle has a marked point, a stated tangle is moved so that its ends are in
positive position, put in general position with these ends, framed vertically and resolved. So its
class is a combination of embedded diagrams without trivial loops with the signed ends of an
isotopic positively ordered tangle.

## Main results

* `Canon.Skein.StatedSkeinAlgebra.exists_positioned_mem_span_loopFreeClasses`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.StatedSkeinAlgebra

variable {S : MarkedSurface} {R : Type*} [CommRing R] (u : Rˣ)

/-- A stated tangle whose ends lie at distinct points is a combination of embedded diagrams
without trivial loops with its signed ends. -/
theorem mk_mem_span_loopFreeClasses_of_injective {α : StatedTangle S.punctured}
    (hα : Injective fun p : α.End => (α.endPoint p).proj.1) :
    mk S.puncturedOrientation u α ∈ Submodule.span R (loopFreeClasses u α.statedEnds) :=
  mk_mem_span_loopFreeClasses_of_bw u
    (BWStatedSkein.mk_mem_span_loopFreeClasses_of_injective (u ^ 2) hα)

/-- With a marked point on every boundary circle a stated tangle is isotopic to a positively
ordered one with distinct end positions, and is a combination of embedded diagrams without trivial
loops with the signed ends of that one. -/
theorem exists_positioned_mem_span_loopFreeClasses
    (hb : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x)
    (α : StatedTangle S.punctured) :
    ∃ α₁, α.IsIsotopic α₁ ∧ α₁.toTangle.IsPositivelyOrdered ∧
      (Injective fun p : α₁.End => (α₁.endPoint p).proj.1) ∧
      mk S.puncturedOrientation u α ∈ Submodule.span R (loopFreeClasses u α₁.statedEnds) := by
  obtain ⟨α₁, hiso, hp, hinj⟩ := exists_isotopic_positive_ends hb α
  exact ⟨α₁, hiso, hp, hinj, (mk_congr (R := R) (u := u) (o := S.puncturedOrientation) hiso) ▸
    mk_mem_span_loopFreeClasses_of_injective u hinj⟩

end Canon.Skein.StatedSkeinAlgebra

end
