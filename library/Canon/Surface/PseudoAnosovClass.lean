/-
Pseudo-Anosov mapping classes, by measured foliations.
-/
import Canon.Surface.MeasuredFoliationPair
import Canon.Surface.Homeotopy
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Pseudo-Anosov mapping classes

A mapping class of a closed surface less finitely many points is pseudo-Anosov when one of its
representatives is a pseudo-Anosov homeomorphism in the sense of measured foliations.  The definition by exclusion,
for classes of diffeomorphisms, is `Surface.Mod.IsPseudoAnosov`; that the two agree is the
classification theorem of Nielsen and Thurston and is not used.

## Main definitions

* `Surface.IsPseudoAnosovClass ι f`: the mapping class `f` is pseudo-Anosov.
-/

open scoped Manifold

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] {o : Manifold.Orientation (𝓡 2) S} {Sbar : Type*} [TopologicalSpace Sbar]

/-- The mapping class `f` of the marked surface `Σ = (Sbar, P)` is *pseudo-Anosov* when
`ι : S → Sbar` presents `S` as the closed surface `Sbar` less the finite set `P` and some
homeomorphism representing `f` is pseudo-Anosov: it multiplies the transverse measures of a
transverse pair of measured foliations on `Σ` by `c` and `c⁻¹`, where `c > 1`.

See more: bmw-thurston-s-theorem p.3
Convention: Mod(Σ) is the group of orientation-preserving homeomorphisms of S = Sbar ∖ P up to isotopy, so the marked points are punctures, which may be permuted; the definition by measured foliations and one representative, not by excluding periodic and reducible classes. -/
def IsPseudoAnosovClass (ι : S → Sbar)
    (f : HomeoMod o (∅ : Set S)) : Prop :=
  (∃ g n : ℕ, IsPuncturedSurface ι g n) ∧ ∃ φ : homeoGroup o (∅ : Set S),
    (QuotientGroup.mk φ : HomeoMod o (∅ : Set S)) = f ∧ IsPseudoAnosovMap ι φ.1

end Surface
