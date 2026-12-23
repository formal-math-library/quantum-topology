/-
Gluing the mapping cylinder of a surface diffeomorphism to a 3-manifold.
-/
import Canon.WRT.MappingClassOperator

/-!
# Mapping cylinders glued to 3-manifolds

In the universal construction the space of a surface is spanned by the 3-manifolds with boundary
the surface.  A diffeomorphism of the surface and an integer act on them by gluing on the mapping
cylinder of the diffeomorphism with that weight.

## Main definitions

* `Published3.WRT.IsMappedFilling F f hf n F'`: the 3-manifold `F'` is `F` with the mapping
  cylinder of `f` of weight `n` glued on.
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace Published3.WRT

variable {S : ExtendedSurface} {P : _root_.WRT.BandedPoints S}

/-- The 3-manifold `F'` with boundary the surface `S` is obtained from the 3-manifold `F` by gluing
on the **mapping cylinder** of the diffeomorphism `f` of `S`, with the weight `n`.  Here `f`
preserves orientation and the coloured banded points `P` of the surface, and the tangle of `F'` is
made of the tangle of `F` and the strands over the banded points in the cylinder.  In this way the
pair `(f, n)` acts on the vectors of the universal construction.

See more: gmw-integral-bases-tqft p.11
See more: koberda-santharoubane-quotients-surface-groups-homology p.7
Convention: gluing is a relation between representatives, and determines `F'` up to diffeomorphism; `f` acts on the left, the boundary point `x` of `F` becoming `f x` (the second source's cylinder of `f⁻¹`, read from the other end). -/
def IsMappedFilling (F : _root_.WRT.PointFilling P)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hf : S.surface.orientation.Preserves S.surface.orientation f) (n : ℤ)
    (F' : _root_.WRT.PointFilling P) : Prop :=
  P.IsPreserved f ∧ ∃ (X : ExtendedBordismB F.1.1 S)
    (L : {L : Set X.toBordismB.carrier // P.IsTangle X.toBordismB.outCollar L})
    (j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier)
    (j₂ : (BordismB.cylinder S.surface).carrier → X.toBordismB.carrier),
    F.2.1.IsGluing { ExtendedBordismB.mappingCylinder f hf with weight := n } X j₁ j₂ ∧
    L.1 = j₁ '' F.2.2.1 ∪ j₂ '' P.slidStrands f ∧ F' = ⟨F.1, X, L⟩

end Published3.WRT
