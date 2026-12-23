/-
The annular Temperley–Lieb tangles and their composition, after V. F. R. Jones, The annular
structure of subfactors.
-/
import Canon.PlanarAlgebra.AnnularTL.Compose
import Canon.PlanarAlgebra.AnnularTL.Shaded
import Canon.Lemmas.PlanarAlgebra.Annular.Shading.Closure
import Canon.Lemmas.PlanarAlgebra.Annular.Winding.Laws
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Composition in the annular Temperley–Lieb category

The morphisms of the annular Temperley–Lieb category `ATL(δ)` are the linear combinations of annular
tangles. An isotopy of tangles may move the inner disc, and so turn it through whole turns: a tangle
is a shaded annular diagram up to whole turns of the circles. Two tangles are composed by gluing the
annuli. A closed curve of the result that bounds a disc is erased, at the price of a factor `δ`; the
closed curves around the hole stay.

## Main definitions

* `Published.AnnularTL.Tangle x y`: the annular Temperley–Lieb tangles from `x` to `y`.
* `Published.AnnularTL.comp δ`: the composition of `ATL(δ)`, a bilinear map.
-/

namespace Published.AnnularTL

open _root_.AnnularTL

variable {R : Type*} [CommRing R] {x y z : ShadedObj}

/-- Two shaded annular diagrams are the same up to whole turns of the circles. -/
def wholeTurns (x y : ShadedObj) : Setoid (ShadedDiagram x y) where
  r D D' := D.1.LooselyEquivalent D'.1
  iseqv := ⟨fun D => .refl D.1, .symm, .trans⟩

/-- An *annular Temperley–Lieb tangle* from `x` to `y`: disjoint curves in the annulus between an
inner circle with the marked points of `x` and an outer circle with those of `y`. The curves join the
marked points in pairs or are closed, none of them bounds a disc, and the regions between them have
a checkerboard shading that agrees with `x` and `y`. Tangles are taken up to isotopies that fix the
outer circle and may move the inner disc with its marked points. As the disc may be turned through
whole turns, these are the shaded annular diagrams up to whole turns of the circles.

See more: jones-annular-structure-subfactors p.5
See more: jones-planar-algebras-i p.3
Convention: the inner boundary is named first. -/
def Tangle (x y : ShadedObj) : Type :=
  Quotient (wholeTurns x y)

/-- The tangle that a shaded annular diagram shows. -/
def Tangle.mk (D : ShadedDiagram x y) : Tangle x y :=
  Quotient.mk _ D

/-- Every tangle is shown by a diagram. -/
theorem Tangle.exists_mk (T : Tangle x y) : ∃ D, Tangle.mk D = T :=
  Quotient.exists_rep T

/-- The *composition of the annular Temperley–Lieb category* `ATL(δ)`. A morphism from `x` to `y` is a
linear combination of the annular Temperley–Lieb tangles from `x` to `y`. The composite of two
tangles `E` and `D`, the annulus of `D` being put inside that of `E`, is `δ ^ m` times the tangle that
is left of the glued one when its `m` closed curves that bound discs are erased. This is extended to
the linear combinations so as to be linear in each of them.

See more: jones-annular-structure-subfactors p.5
Convention: the first argument is the outer tangle, which is applied last; the coefficients may form any commutative ring. -/
noncomputable def comp (δ : R) :
    (Tangle y z →₀ R) →ₗ[R] (Tangle x y →₀ R) →ₗ[R] Tangle x z →₀ R :=
  Finsupp.linearCombination R fun E : Tangle y z =>
    Finsupp.linearCombination R fun D : Tangle x y =>
      Quotient.liftOn₂ E D
        (fun E D => Finsupp.single (Tangle.mk ⟨E.1.comp D.1, E.2.comp D.2⟩) (δ ^ E.1.circles D.1))
        fun _ _ _ _ hE hD => by
          obtain ⟨h, h'⟩ := Diagram.LooselyEquivalent.comp hE hD
          exact congrArg₂ _ (Quotient.sound h) (congrArg _ h'.symm)

end Published.AnnularTL
