/-
The framed link of a marked diagram in an oriented thickening of the surface.
-/
import Canon.Diagram.Marked
import Canon.Manifold.IBundle
import Canon.Manifold.Orientation.Euclidean
import Canon.Skein.FramedLink
import Canon.Skein.TwistedBand

/-!
# The framed link of a marked diagram

Let `M` be an oriented three-manifold which is an `I`-bundle over a surface `F`, with projection
`p : M → F`.  A marked diagram on `F` stands for a framed link in `M`: a link which projects onto
the diagram, whose two branches over a vertex lie one above the other in the way prescribed by
the marked corner and the orientation of `M`, with the framing parallel to the surface (the
blackboard framing).  Over a curve which reverses the orientation of `F` the framing band is a
Möbius band.

The rule at a vertex is expressed in coordinates `(x, y, z)` of `M` near the fibre over the
vertex in which the fibres of `p` are the vertical lines and which agree with the orientation of
`M`: the marked corner is the quadrant `x, y ≥ 0`, bounded by the half-axis `x ≥ 0` of the upper
branch and by the half-axis `y ≥ 0` of the lower branch.  So, seen from above, turning
counterclockwise from the upper branch one sweeps the marked corner.

## Main definition

* `Diagram.MarkedDiagram.IsRealization D o p L`: the map `p` is the projection of an `I`-bundle
  and the subset `L` of `M` is a framed link of the marked diagram `D`.
-/

open scoped Manifold ContDiff Topology

namespace Diagram

namespace MarkedDiagram

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}

/-- The subset `L` of the oriented manifold `M` is a framed link of the marked diagram `D` on the
surface `F`, for the map `p : M → F`: the map `p` is the projection of a smooth `I`-bundle with a
zero section, and `L` is the union of a family `b` of pairwise disjoint embedded annuli and
Möbius bands in `M`, one for each component of `D`, such that

* the core of the `i`-th band projects to the `i`-th curve of `D`, parameter by parameter;
* the projection `p ∘ b i` of each band to `F` has injective differential on the strip (the
  blackboard framing);
* at every vertex, with branches through `(i, s)` and `(j, t)`, there is a smooth map
  `Ψ : ℝ³ → M` which sends vertical lines into fibres of `p`, preserves orientation along the
  segment from `(0, 0, 0)` to `(0, 0, 1)`, and near the origin sends the line `(τ, 0, 1)` to the
  core of the `i`-th band and the line `(0, τ, 0)` to the core of the `j`-th band, with `τ > 0`
  on the half-branches which bound the marked corner.

If `p` is no such projection, nothing is a framed link of `D`.

See more: przytycki-fundamentals-kbsm p.11
See more: przytycki-skein-modules-handbook p.28
See more: przytycki-skein-modules-handbook p.29
Convention: in coordinates of `M` near a vertex which agree with the orientation of `M` and whose third axis runs along the fibre, the marked corner is the quadrant between the positive first half-axis, on the upper branch, and the positive second half-axis, on the lower branch. -/
def IsRealization (D : MarkedDiagram J F n) (o : Manifold.Orientation I M) (p : M → F)
    (L : Set M) : Prop :=
  (∃ s : F → M, Manifold.IsIBundleWithZeroSection I J p s) ∧
    ∃ b : Fin n → ℝ × ℝ → M, Skein.IsTwistedBandFamily I b ∧ L = Skein.bandSet b ∧
      (∀ i s, p (b i (s, 0)) = D i s) ∧
      (∀ i s, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
        Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun x => p (b i x)) (s, u))) ∧
      ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
        ∃ Ψ : EuclideanSpace ℝ (Fin 3) → M,
          ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ Ψ ∧
          (∀ q, p (Ψ q) = p (Ψ !₂[q 0, q 1, 0])) ∧
          (∀ z ∈ Set.Icc (0 : ℝ) 1,
            (Manifold.Orientation.euclidean 3).PreservesAt o Ψ !₂[0, 0, z]) ∧
          ∀ᶠ τ in 𝓝 (0 : ℝ), Ψ !₂[τ, 0, 1] = b i (s + D.aheadSign i s * τ, 0) ∧
            Ψ !₂[0, τ, 0] = b j (t + D.aheadSign j t * τ, 0)

end MarkedDiagram

end Diagram
