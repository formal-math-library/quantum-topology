/-
The tensor of a labelled planar tangle, after V. F. R. Jones, Planar algebras I, Example 2.6.
-/
import Canon.Lemmas.Links.PlanarAlgebra.StateSum
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Matrix.Basic

/-!
# The tensor of a labelled planar tangle

The state sum of a labelled planar tangle does not depend on the list of slices that represents
the tangle. It is a tensor with one upper index for each end point at the top and one lower index
for each end point at the bottom. Stacking tangles multiplies their tensors, read as matrices, so
that the tangles on `k` strings are represented by an algebra homomorphism.

## Main definitions

* `Published.PlanarAlgebra.tangleTensor`: the tensor of a labelled planar tangle, for given tensors
  at its boxes.
* `Published.PlanarAlgebra.tensorHom`: its linear extension to the formal combinations of tangles.
-/

universe u v w

namespace Published.PlanarAlgebra

open PlanarAlgebraB

variable {L : ℕ → Type u} {K : Type v} {I : Type w} [CommRing K] [Fintype I] [DecidableEq I]

/-- The tensor of a labelled planar tangle, for tensors `A k l` at the boxes labelled `l`. Its
entry at given indices of the upper and the lower end points is the sum, over the states of the
tangle with these indices at the end points, of the products of the entries of the tensors at the
boxes. The state sum is the same for all lists of slices that represent the tangle.

See more: jones-planar-algebras-i p.38
Convention: the first index of the matrix lists the indices at the top of the tangle, the second those at the bottom, both from the left, so that stacking tangles multiplies matrices. -/
def tangleTensor (A : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K) {s : Bool} {a b : ℕ} :
    TangleB L s a b → Matrix (Fin a → I) (Fin b → I) K :=
  Quot.lift (fun w => Matrix.of fun x y => stateSum A w.1 (List.ofFn x) (List.ofFn y))
    fun w w' h => by
      ext x y
      exact stateSum_eq_of_step _ h w.2 List.length_ofFn _

/-- The presenting map `Φ` of tensors on the formal combinations of labelled planar tangles on `k`
strings: the linear extension of the tensor of a tangle, for tensors `A k l` at the boxes labelled
`l`. It is an algebra homomorphism.

See more: jones-planar-algebras-i p.38
Convention: the labels are any sets with a tensor for each label; the source takes the tensors themselves as labels. -/
noncomputable def tensorHom (A : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K) (k : ℕ) :
    MonoidAlgebra K (TangleB L false k k) →ₐ[K] Matrix (Fin k → I) (Fin k → I) K :=
  MonoidAlgebra.lift K _ _
    { toFun := tangleTensor A
      map_one' := by
        ext x y
        exact if_congr List.ofFn_inj rfl rfl
      map_mul' := by
        rintro ⟨w⟩ ⟨w'⟩
        ext x y
        exact stateSum_append _ w.2 _ List.length_ofFn _ }

end Published.PlanarAlgebra
