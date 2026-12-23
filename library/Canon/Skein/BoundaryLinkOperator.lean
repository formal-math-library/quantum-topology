/-
The operator of a framed link of the boundary on the skein module of a 3-manifold.
-/
import Canon.Lemmas.Skein.BoundaryLink

/-!
# The operator of a framed link of the boundary

Let `M` be an oriented 3-manifold with boundary, and let `Φ` be a framed link lying in the
boundary, a union of disjoint annuli in the boundary surface.  Pushed into the interior of `M`
along a collar of the boundary, `Φ` becomes a framed link `Φ'` of `M`, and every framed link of
`M` can be moved off the collar.  The union with `Φ'` then defines a linear operator on the
Kauffman bracket skein module of `M`.

The manifold is taken without its boundary, and the boundary surface `F` with its collar is
recorded as an end collar `e : F × ℝ → M` (`Skein.IsCollarOfEnd`).

## Main definition

* `Skein.boundaryLinkOperator h R A Φ`: the operator of the framed link `Φ` of the surface `F`
  on the skein module of `M`, along the end collar `e`, where `h : Skein.IsCollarOfEnd oF o e`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] {oF : Manifold.Orientation I F} {o : Manifold.Orientation I' M}
  {e : F × ℝ → M}

/-- **The operator of a framed link of the boundary** on the Kauffman bracket skein module of an
oriented 3-manifold `M`, along an end collar `e : F × ℝ → M` of `M` (`Skein.IsCollarOfEnd`).  A
framed link `Φ` of the boundary surface `F`, a union of disjoint annuli in `F`, is pushed into
`M` along the collar, to the framed link `Φ' = e (Φ × {2})` at the height `2` of the collar.
The operator of `Φ` is the linear endomorphism of the skein module of `M` which sends the class
of a framed link `L` of `M` to the class of the disjoint union `Φ' ∪ s (L)`.  Here `s` is the
shrinking of `M` along the collar (`Skein.Collar.shrink`): it moves `e (x, t)` to `e (x, σ t)`,
where `σ t = t` for `t ≤ 0` and `σ t = t (1 - exp (-1 / t)) < 1` for `t > 0`, and fixes the
points outside the collar.  So `s (L)` lies off the part of the collar above the height `1`,
where `Φ'` lies, and `s (L) = L` for a framed link `L` which does not meet the closed part
`N = e (F × [0, ∞))` of the collar: the class of such a link goes to the class of `Φ' ∪ L`.
There is exactly one such endomorphism
(`Skein.IsCollarOfEnd.existsUnique_linearMap_boundaryLink`).

See more: le-roots-of-unity p.7
See more: le-roots-of-unity p.7
Convention: M is taken without its boundary, with an end collar e : F × ℝ → M of the boundary surface F, heights increasing towards the boundary; Φ' is e (Φ × {2}), a link L is moved off it by the shrinking s along e, which fixes L if L misses the collar at the heights t ≥ 0; any surface, ring, unit A.
-/
def boundaryLinkOperator [T2Space F] [T2Space M] (h : IsCollarOfEnd oF o e) (R : Type*)
    [CommRing R] (A : Rˣ) (Φ : FramedLink I F) : Module.End R (SkeinModule o R A) :=
  Classical.choose
    (p := fun T : Module.End R (SkeinModule o R A) => ∀ L K : FramedLink I' M,
      (K : Set M) = e '' ((Φ : Set F) ×ˢ {2}) ∪ Collar.shrink e '' (L : Set M) →
        T (SkeinModule.mk o R A L) = SkeinModule.mk o R A K)
    (h.existsUnique_linearMap_boundaryLink R A Φ).exists

end Skein
