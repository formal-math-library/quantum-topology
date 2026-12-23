/-
The system of local coefficients of a representation of the fundamental group.
-/
import Canon.Published2.LocalCoefficients.LocalSystem
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.RepresentationTheory.Basic

/-!
# The local system of a representation of the fundamental group

Let `X` be a path-connected space with base point `x₀`.  The systems of local coefficients on `X`
correspond to the representations of the fundamental group of `X` at `x₀`.  With a class of paths
from `x₀` to every point, every path of `X` gives a loop at `x₀`, and acts in the system of a
representation as this loop does in the representation.

## Main definitions

* `Published2.LocalCoefficients.ofRepresentation γ ρ`: the local system of the representation `ρ`.
-/

universe u v w

open CategoryTheory FundamentalGroupoid

noncomputable section

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] {x₀ : X} {A : Type w}
  [AddCommGroup A] [Module R A]

/-- The **local system of a representation** `ρ` of the fundamental group of `X` at the point `x₀`
on the `R`-module `A`.  Let `γ x` be a class of paths from `x₀` to `x`, for each point `x`.  Every
fibre of the system is `A`, and a path `c` from `x` to `y` acts as `ρ` does on the loop that runs
along `γ x`, then along `c`, and back along `γ y`.

See more: decataldo-migliorini-decomposition p.11
Convention: modules over a commutative ring; the paths `γ` exist when `X` is path-connected, and other ones give an isomorphic system. -/
def ofRepresentation (γ : ∀ x, Path.Homotopic.Quotient x₀ x)
    (ρ : Representation R (FundamentalGroup X x₀) A) : LocalSystem.{u, v, w} R X where
  obj _ := ModuleCat.of R A
  map {x y} c := ModuleCat.ofHom (ρ (fromPath (γ x.as) ≫ c ≫ Groupoid.inv (fromPath (γ y.as))))
  map_id x := by
    rw [Category.id_comp, Groupoid.comp_inv, ← End.one_def, map_one]
    rfl
  map_comp {x y z} c d := by
    rw [← ModuleCat.ofHom_comp, ← Module.End.mul_eq_comp, ← map_mul, End.mul_def]
    simp

end Published2.LocalCoefficients
