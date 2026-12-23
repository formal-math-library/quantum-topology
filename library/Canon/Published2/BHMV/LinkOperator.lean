/-
The operators of framed links of the boundary surface on the state space of standard handlebodies.
-/
import Canon.Export.TQFT.StandardStateSpace
import Canon.Published2.Collar.BoundaryCollar

/-!
# The operator of a framed link of the thickened surface

The surface `F` that bounds the standard handlebodies has a collar in them.  A framed link of the
thickened surface `F × ℝ` can be put into the collar, above the links of the handlebodies, which
are pushed off it.  This makes it act on the state space of Blanchet, Habegger, Masbaum and Vogel:
it is the operator that the theory attaches to the cylinder over `F` with the link inside.

## Main definitions

* `Published2.BHMV.IsLinkOperator oF e L T`: the endomorphism `T` of the state space is the operator
  of the framed link `L`, along the collar `e`.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.BHMV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {genera : List ℕ} {R : Type*} [CommRing R] {A : Rˣ}

/-- The endomorphism `T` of the Blanchet–Habegger–Masbaum–Vogel space of the surface that bounds the
standard handlebodies is **the operator of the framed link** `L` of the thickened surface `F × ℝ`.
Here `e` is a collar of the boundary of the handlebodies, parametrised by the oriented surface `F`.
The operator puts `L` into the collar, above the links of the handlebodies: if `L` lies above the
height `a` and the framed link `K` of the handlebodies does not meet the part of the collar from the
height `a` on, then `T` sends the vector of `K` to that of the framed link `e (L) ∪ K`.

See more: korinman-stated-skein-survey p.39
Convention: the source's tubular neighbourhood of the boundary is the part of the collar from a height below `L` on, heights increasing towards the boundary; a relation between `L` and `T`, which the vectors of the links off that part determine; several handlebodies, any ring and unit `A`. -/
def IsLinkOperator (oF : Manifold.Orientation I F) (e : F × ℝ → Export.standardHandlebodies genera)
    (L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (T : Module.End R (Export.StandardStateSpace genera R A)) : Prop :=
  Collar.IsBoundaryCollar oF (Export.standardHandlebodiesOrientation genera) e ∧
    ∀ (a : ℝ) (K W : Skein.FramedLink (𝓡 3) (Export.standardHandlebodies genera)),
      (L : Set (F × ℝ)) ⊆ {q | a < q.2} →
      Disjoint (e '' {q | a ≤ q.2}) (K : Set (Export.standardHandlebodies genera)) →
      (W : Set (Export.standardHandlebodies genera)) =
        e '' (L : Set (F × ℝ)) ∪ (K : Set (Export.standardHandlebodies genera)) →
      T (Export.StandardStateSpace.ofLink R A K) = Export.StandardStateSpace.ofLink R A W

end Published2.BHMV
