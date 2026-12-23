/-
Systems of meridians of a handlebody in the 3-sphere as framed links.
-/
import Canon.FoamCategories.Kirby.FramedTube
import Canon.WRT.SkeinHermitianForm

/-!
# Systems of meridians as framed links

Let `S³ = H ∪ H'` be a Heegaard splitting of genus `g` with the Heegaard surface `Σ`.  A system of
meridians of `H` consists of `g` disjoint circles on `Σ` that bound discs in `H` and together do not
separate `Σ`.  Each of them has a parallel on `Σ`, and so the system is a framed link of the
3-sphere.

## Main definition

* `ComparisonTheorems.SkeinHermitianForm.IsMeridianLink s L`: the framed link `L` is a system of meridians
  of the first handlebody of the splitting `s` with the framing of the surface.
-/

open scoped Manifold ContDiff
open Metric WRT

namespace ComparisonTheorems.SkeinHermitianForm

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- The framed link `L` of the 3-sphere is a **system of meridians** of the first handlebody `H` of
the Heegaard splitting `s`, with the framing of the Heegaard surface `Σ`: its components are `g`
disjoint smooth circles on `Σ`, the curves `γ`, each of which bounds a disc in `H` and which
together do not separate `Σ`, and the framing of a component is its linking number with a parallel
on `Σ`.

The parallels are those of a tube `T` of the link: the bands made of the points `T i (t, r)` with
`r` real, `-1 ≤ r ≤ 1`, lie on `Σ`.

See more: ozsvath-szabo-holomorphic-disks p.5
Convention: the attaching circles of `H`, on the level `0` of the collar and framed by the surface; components are parametrised, in any direction; the source asks that the circles be independent in homology, here that together they do not separate `Σ`, which is the same; the discs may be singular inside. -/
def IsMeridianLink (s : HeegaardSplitting oF g)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) g) : Prop :=
  ∃ (γ : Fin g → Set F) (T : Knot.Tube L.toLink), s.IsMeridianSystem γ ∧ L.IsFramedBy T ∧
    ∀ i, Set.range (L.toLink i) = (fun x => s.bicollar (x, 0)) '' γ i ∧
      ∀ t : ℝ, ∀ r ∈ Set.Icc (-1 : ℝ) 1, T i (t, (r : ℂ)) ∈ Set.range fun x => s.bicollar (x, 0)

end ComparisonTheorems.SkeinHermitianForm
