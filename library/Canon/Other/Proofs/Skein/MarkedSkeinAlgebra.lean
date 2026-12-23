import Canon.Other.Proofs.Manifold.Surface.Marked
import Canon.Other.Proofs.Skein.Stated.Relations
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.RingQuot

/-!
# The skein algebra of a marked surface

For a surface with marked points on its boundary a link consists of framed circles and of framed
arcs with ends above the boundary edges of the marked boundary components, at different heights
over each edge. The skein algebra imposes the Kauffman bracket relations alone, with stacking as
product; there is no relation at the boundary.
-/

noncomputable section

open scoped Manifold ContDiff
open Canon.Skein

namespace Canon.MarkedSurface

variable (S : MarkedSurface)

/-- A tangle over the surface without its marked points is a link of the marked surface: all its
signs are `+`, so that they carry no information, and each of its ends lies over a component of
the boundary of the surface that contains a marked point.

-/
def IsLink (α : StatedTangle S.punctured) : Prop :=
  α.IsPlus ∧ ∀ p : α.End, ∃ b ∈ S.marked,
    b ∈ connectedComponentIn S.boundary ((α.endPoint p).proj.1 : S.carrier)

/-- The monoid of isotopy classes of links of a marked surface, under stacking. -/
def linkClasses : Submonoid (TangleClass S.punctured) :=
  Submonoid.closure {x | ∃ α, S.IsLink α ∧ x = TangleClass.mk α}

/-- The basis vector of a link in the free module on link classes, the second factor of a product
lying on top. -/
def linkVector (R : Type*) [CommRing R] (α : StatedTangle S.punctured) (h : S.IsLink α) :
    MonoidAlgebra R (S.linkClasses)ᵐᵒᵖ :=
  MonoidAlgebra.single (.op ⟨TangleClass.mk α, Submonoid.subset_closure ⟨α, by simp_all [IsLink], rfl⟩⟩) 1

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The two Kauffman bracket relations between links of a marked surface: a crossing is `A` times
its A-smoothing plus `A⁻¹` times its B-smoothing, and a trivial circle is `-(A² + A⁻²)`. -/
def skeinRelation (a b : MonoidAlgebra R (S.linkClasses)ᵐᵒᵖ) : Prop :=
  (∃ α αA αB, ∃ (h : S.IsLink α) (hA : S.IsLink αA) (hB : S.IsLink αB),
    IsStatedKauffmanTriple S.puncturedOrientation α αA αB ∧ a = S.linkVector R α h ∧
      b = (A : R) • S.linkVector R αA hA + (↑A⁻¹ : R) • S.linkVector R αB hB) ∨
  (∃ β α, ∃ (h : S.IsLink α) (h' : S.IsLink β),
    IsStatedTrivialLoop S.puncturedOrientation β α ∧ a = S.linkVector R α h ∧
      b = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • S.linkVector R β h')

/-- The Kauffman bracket skein algebra `S(F, B)` of a marked surface over `R` at the unit `A`:
combinations of isotopy classes of links modulo the two Kauffman bracket relations, with no
relation at the boundary. The product is stacking and the empty link is the unit.

-/
def MarkedSkeinAlgebra : Type _ := RingQuot (S.skeinRelation R A)

instance : Ring (S.MarkedSkeinAlgebra R A) :=
  inferInstanceAs (Ring (RingQuot (S.skeinRelation R A)))

instance : Algebra R (S.MarkedSkeinAlgebra R A) :=
  inferInstanceAs (Algebra R (RingQuot (S.skeinRelation R A)))

variable {S}

/-- The class of a link in the skein algebra of a marked surface.
-/
def MarkedSkeinAlgebra.mk (α : StatedTangle S.punctured) (h : S.IsLink α) :
    S.MarkedSkeinAlgebra R A :=
  RingQuot.mkAlgHom R (S.skeinRelation R A) (S.linkVector R α h)

end Canon.MarkedSurface

end
