import Canon.Lemmas.LieSuper.OfSubmodule

/-!
# The matrices of supertrace zero

Let the basis vectors of a super vector space `V` be indexed by `ι` and have the degrees `ε`. The
matrices form the general linear Lie superalgebra `gl(V)` with the supercommutator as bracket, and
the matrices of supertrace zero form an ideal `sl(V)` in it. For `m` even and `n` odd basis vectors
these are `gl(m|n)` and `sl(m|n)`.

## Main definitions

* `Published2.LieSuper.specialLinear R ε`: the matrices of supertrace zero.
* `Published2.LieSuper.specialLinearAdjoint ε`: the action `X ↦ [X, ·]` of all matrices on those of
  supertrace zero.
* `Published2.LieSuper.specialLinearComponent ε i`: the component of degree `i` of a matrix of
  supertrace zero.
-/

noncomputable section

namespace Published2.LieSuper

open Matrix _root_.LieSuper LieSuperalgebraB

variable (R : Type*) {ι : Type*} [CommRing R] [Fintype ι]

/-- The **special linear Lie superalgebra** `sl(V)` of a super vector space `V` whose basis vectors
have the degrees `ε`: the space of the matrices of supertrace zero, in which the bracket is the
supercommutator.

See more: standard textbooks -/
def specialLinear (ε : ι → ZMod 2) : Submodule R (Matrix ι ι R) :=
  LinearMap.ker (supertrace ε)

variable {R} [DecidableEq ι]

/-- The supercommutator of two matrices has supertrace zero. -/
theorem superCommutator_mem_specialLinear (ε : ι → ZMod 2) (X Y : Matrix ι ι R) :
    superCommutator (parityPart (R := R) ε) X Y ∈ specialLinear R ε :=
  supertrace_superCommutator ε X Y

/-- The components of a matrix of supertrace zero have supertrace zero. -/
theorem proj_mem_specialLinear (ε : ι → ZMod 2) (i : ZMod 2) {X : Matrix ι ι R}
    (hX : X ∈ specialLinear R ε) :
    GradedAlgebra.proj (parityPart (R := R) ε) i X ∈ specialLinear R ε := by
  have h1 := supertrace_of_mem_parityPart_one ε (proj_mem (parityPart (R := R) ε) 1 X)
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl
  · rwa [specialLinear, LinearMap.mem_ker, ← proj_zero_add_proj_one (parityPart (R := R) ε) X,
      map_add, h1, add_zero] at hX
  · exact h1

/-- The **adjoint action** of the general linear Lie superalgebra `gl(V)` on its ideal `sl(V)`: a
matrix `X` acts on the matrices `Y` of supertrace zero by the supercommutator, `Y ↦ [X, Y]`.

See more: standard textbooks -/
def specialLinearAdjoint (ε : ι → ZMod 2) :
    Matrix ι ι R →ₗ[R] Module.End R (specialLinear R ε) where
  toFun X := (superCommutator (parityPart (R := R) ε) X).restrict fun Y _ =>
    superCommutator_mem_specialLinear ε X Y
  map_add' X X' := LinearMap.ext fun Y => Subtype.ext <|
    (superCommutator (parityPart (R := R) ε)).map_add₂ X X' Y
  map_smul' c X := LinearMap.ext fun Y => Subtype.ext <|
    (superCommutator (parityPart (R := R) ε)).map_smul₂ c X Y

/-- The **component of degree `i`** of a matrix of supertrace zero: its even component for `i = 0`
and its odd component for `i = 1`. Both have supertrace zero again.

See more: standard textbooks -/
def specialLinearComponent (ε : ι → ZMod 2) (i : ZMod 2) : Module.End R (specialLinear R ε) :=
  (GradedAlgebra.proj (parityPart (R := R) ε) i).restrict fun _ => proj_mem_specialLinear ε i

end Published2.LieSuper
