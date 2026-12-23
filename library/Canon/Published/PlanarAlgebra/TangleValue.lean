/-
The value of a planar tangle whose boxes carry elements of a planar algebra, after V. F. R. Jones,
Planar algebras I, section 1.
-/
import Canon.Lemmas.PlanarAlgebra.SelfLabelled
import Canon.PlanarAlgebra.PlanarHom

/-!
# The value of a tangle labelled by elements

A general planar algebra `P` is presented on some set of labels. Elements of `P` may then be put
into the boxes of a tangle as well: each of them is a combination of values of labelled tangles,
and these tangles go into the box in its place. So a tangle with `k` end points on each edge whose
boxes carry elements of `P` has a value in `P k`, and stacking tangles multiplies the values. In
other words, every presentation of `P` extends to exactly one on the elements of `P` in which each
box has its label as value and which defines the same planar algebra structure.

## Main results and definitions

* `Published.PlanarAlgebra.existsUnique_extension`: the extension of a presentation to the elements
  as labels.
* `Published.PlanarAlgebra.tangleValue Φ k`: the value in `P k` of a tangle labelled by elements.
-/

namespace Published.PlanarAlgebra

open PlanarAlgebraB

universe u v w

variable {K : Type w} [CommRing K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- **The extension of a presentation to the elements as labels.** There is exactly one presentation
`Ψ` of a planar algebra on its own elements in which the box labelled `x` has the value `x` and
which defines the same planar algebra structure as the given presentation `Φ`: a tangle on the
labels of `Φ` keeps its value when each label is replaced by the value of its box. -/
theorem existsUnique_extension (Φ : Presentation K L P incl) :
    ∃! Ψ : Presentation K P P incl,
      (∀ (k : ℕ) (x : P k), Ψ.toFun k (MonoidAlgebra.of K _ (TangleB.box x)) = x) ∧
        Φ.IsPlanarHom Ψ fun _ => LinearMap.id := by
  obtain ⟨Ψ, hbox, h⟩ := Φ.exists_selfLabelled
  refine ⟨Ψ, ⟨hbox, hbox, h⟩, fun Ψ' h' => ?_⟩
  have e := fun k => Φ.selfLabelled_unique hbox h h'.1 h'.2.2 k
  cases Ψ
  cases Ψ'
  congr
  exact funext e

/-- The *value of a tangle labelled by elements* of a planar algebra `P`, presented by `Φ` on some
set of labels, as a homomorphism of monoids from the tangles with `k` end points on each edge,
under stacking, to the algebra `P k`. It is the value of the tangle in the extension of `Φ` to the
elements of `P` as labels: the one presentation of `P` on its own elements that gives to the box
labelled `x` the value `x`, for every `x`, and that defines the same planar algebra structure as
`Φ`.

See more: jones-planar-algebras-i p.18
See more: jones-planar-algebras-i p.20
Convention: the value is stated for general planar algebras over a commutative ring, and for single tangles; it extends linearly to their formal combinations. -/
noncomputable def tangleValue (Φ : Presentation K L P incl) (k : ℕ) :
    TangleB P false k k →* P k :=
  ((existsUnique_extension Φ).choose.toFun k : _ →* P k).comp (MonoidAlgebra.of K _)

end Published.PlanarAlgebra
