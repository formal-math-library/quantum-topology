/-
The derived module of a homomorphism to the infinite cyclic group.
-/
import Canon.Alexander.FoxCalculus
import Canon.Alexander.GroupRing
import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# The derived module

Let `φ` be a homomorphism of a group `G` to the infinite cyclic group `⟨t⟩`.  A crossed homomorphism
of `G` to a module over `ℤ[t, t⁻¹]` is a map `d` with `d (g h) = d g + t^(φ g) d h`.  Crowell's
derived module of `φ` is the universal module with a crossed homomorphism of `G`.  For a
presentation `⟨x | r⟩` of `G` it is the module that the Alexander matrix presents.  It is the
homology of the infinite cyclic covering of the presentation complex relative to the points over
the base point.

## Main definitions

* `Published.Alexander.DerivedModule r e φ`: the derived module, presented by the Alexander matrix.
* `Published.Alexander.DerivedModule.d r e φ v`: the value of the universal crossed homomorphism at
  the element of `G` for which the word `v` stands.
-/

open LaurentPolynomial

namespace Published.Alexander

variable {G : Type*} [Group G] {α ι : Type*} [DecidableEq α] [Finite α]

/-- The **derived module** of a homomorphism `φ` of a group `G` to the infinite cyclic group `⟨t⟩`:
the module over `ℤ[t, t⁻¹]` that the Alexander matrix of a presentation of `G` presents.  The group
has finitely many generators `x_j` and the relators `r i`, and `e` identifies the presented group
with `G`.  The module is the quotient of the free module on the generators by the submodule that the
rows of the matrix generate, whose entries `∂(r i)/∂x_j` are read in `ℤ[t, t⁻¹]` along `φ`.

See more: R. H. Crowell, The derived module of a homomorphism, Advances in Mathematics 6 (1971)
Original citation: Crowell, Fox, Introduction to Knot Theory.
See more: Kontogeorgis, Paramantzoglou, A non-commutative differential module approach to Alexander
modules, arXiv:1904.06665, §1
Convention: rows are written as finitely supported functions on the set of generators. -/
abbrev DerivedModule (r : ι → FreeGroup α) (e : PresentedGroup (Set.range r) ≃* G)
    (φ : G →* Multiplicative ℤ) : Type _ :=
  (α →₀ ℤ[T;T⁻¹]) ⧸ Submodule.span ℤ[T;T⁻¹]
    (Set.range fun i => Finsupp.equivFunOnFinite.symm fun j => _root_.Alexander.groupRingHom
      (Abelianization.lift (φ.comp e.toMonoidHom)) (_root_.Alexander.matrix r i j))

/-- The **universal crossed homomorphism** `d` of a group `G` to the derived module of `φ`, at the
element of `G` for which the word `v` in the generators stands: the class of the row of the Fox
derivatives `∂v/∂x_j`, read in `ℤ[t, t⁻¹]` along `φ`.

See more: R. H. Crowell, The derived module of a homomorphism, Advances in Mathematics 6 (1971)
Original citation: Crowell, Fox, Introduction to Knot Theory.
See more: Kontogeorgis, Paramantzoglou, A non-commutative differential module approach to Alexander
modules, arXiv:1904.06665, §1
Convention: the derivatives are Fox's left derivatives, `∂(u v) = ∂u + u ∂v`. -/
noncomputable def DerivedModule.d (r : ι → FreeGroup α) (e : PresentedGroup (Set.range r) ≃* G)
    (φ : G →* Multiplicative ℤ) (v : FreeGroup α) : DerivedModule r e φ :=
  Submodule.Quotient.mk (Finsupp.equivFunOnFinite.symm fun j => _root_.Alexander.groupRingHom
    (φ.comp (e.toMonoidHom.comp (PresentedGroup.mk (Set.range r))))
    (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) v)))

end Published.Alexander
