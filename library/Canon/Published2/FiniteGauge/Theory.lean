/-
Finite gauge theory as a topological quantum field theory.
-/
import Canon.Bordism.TQFT
import Canon.Published2.FiniteGauge.TheoryMonoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Finite gauge theory

The gauge theory of a finite group `G`, twisted by a cocycle of degree `d + 1`, is a topological
quantum field theory of dimension `d + 1`.  For `d = 2` this is Dijkgraaf–Witten theory.

## Main definition

* `Published2.FiniteGauge.theory α hα`: the theory, for the cocycle `α`.
-/

open BordismB CategoryTheory ModuleCat.MonoidalCategory

namespace Published2.FiniteGauge

variable {G : Type} [Group G] [Finite G] {d : ℕ}

/-- **Finite gauge theory** (Dijkgraaf–Witten theory for `d = 2`), for a finite group `G` and a
cocycle `α` of degree `d + 1` with values in the circle, as a topological quantum field theory: a
symmetric monoidal functor from the category of closed oriented manifolds of dimension `d` and
classes of bordisms to the complex vector spaces.  A manifold goes to its state space, and the class
of a bordism goes to the amplitude of the bordism.

See more: freed-quinn-finite-gauge-group p.12
Convention: the hermitian metrics of the state spaces are left out; the vector of a bordism is read as a linear map from the states of the incoming end to those of the outgoing end. -/
noncomputable def theory (α : (Fin (d + 1) → G) → Circle)
    (hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α) : TQFT d (ModuleCat ℂ) :=
  TQFT.ofBraided (theoryFunctor α hα)
    { (theoryMonoidal α hα).toMonoidal with
      braided := fun _ _ => tensor_ext fun φ φ' => classAmplitude_sumComm φ φ' }

end Published2.FiniteGauge
