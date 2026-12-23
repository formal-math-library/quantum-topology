import Canon.Jacobi.ChordSubstitution
import Canon.Jacobi.GaussianIntegral
import Canon.Jacobi.WheelDiagram
import Canon.NumberTheory.ModifiedBernoulli
import Canon.RingTheory.GradedCompletionExp

/-!
# The wheels element with one of several colours

The wheels element is the exponential of a series of wheels whose coefficients are the modified
Bernoulli numbers. Here the legs of all wheels are at one of several colours.

## Main definitions

* `Published3.JacobiDiagram.wheelsSeries k x`: the series of wheels at the colour `x`.
* `Published3.JacobiDiagram.wheelsElement k x`: the wheels element at the colour `x`.
-/

noncomputable section

namespace Published3

namespace JacobiDiagram

open _root_.Jacobi

/-- The series `∑ b_{2n} ω_{2n}`, the sum over `n ≥ 1`, in the degree completion of the space of
open diagrams whose legs have one of `p` colours: `ω_{2n}` is the wheel with `2n` spokes, all of
whose legs have the colour `x`, and `b_{2n}` is the modified Bernoulli number. The exponential of
this series for the disjoint union is the wheels element `Ω` with its legs at the colour `x`.

See more: bar-natan-le-thurston-wheels p.5
See more: cdm-vassiliev-book p.326
Convention: the term of degree `m` is `b_m ω_m`, which is zero for `m = 0` and for odd `m`. -/
def wheelsSeries (k : Type*) [Field k] [CharZero k] {p : ℕ} (x : Colour p) :
    GradedCompletion (TangleSpace.degreePart k (colourKinds p)) :=
  ⟨PowerSeries.mk fun m => algebraMap ℚ k (modifiedBernoulli m) •
      TangleSpace.of k (colourKinds p) ((wheelDiagram m).colourLegs x), fun m => by
    rw [PowerSeries.coeff_mk]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
    change (Fintype.card (Fin m) + Fintype.card (Fin m)) / 2 = m
    rw [Fintype.card_fin]
    omega⟩

/-- The **wheels element** `Ω = exp (∑ b_{2n} ω_{2n})` with its legs at the colour `x`, in the degree
completion of the space of open diagrams whose legs have one of `p` colours. The sum is the series
of wheels `Published3.JacobiDiagram.wheelsSeries`, and products of diagrams are disjoint unions.

See more: bar-natan-le-thurston-wheels p.5
See more: cdm-vassiliev-book p.326
Convention: the sources have one colour; `Ω` is read here among the diagrams with `p` colours. -/
def wheelsElement (k : Type*) [Field k] [CharZero k] {p : ℕ} (x : Colour p) :
    GradedCompletion (TangleSpace.degreePart k (colourKinds p)) :=
  GradedCompletion.exp (wheelsSeries k x)

end JacobiDiagram

end Published3

end
