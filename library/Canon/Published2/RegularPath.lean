/-
Paths of nearly symmetric almost complex structures with transversally cut out moduli spaces.
-/
import Canon.FloerAnalysis.Naturality.StripTransversality
import Canon.Published2.NearlySymmetricPaths

/-!
# Regular paths of nearly symmetric almost complex structures

Heegaard Floer homology counts the holomorphic disks in the symmetric product for a path of nearly
symmetric almost complex structures.  The path is regular when the moduli spaces of these disks are
smoothly cut out by their equations.

## Main definition

* `Published2.RegularPath.IsRegular a b B V g J`: the path `J` is regular for the curves `a`, `b`.
-/

open scoped Manifold ContDiff

open FloerAnalysis HeegaardFloer

namespace Published2.RegularPath

/-- The path `J_s`, `0 ≤ s ≤ 1`, of almost complex structures on the symmetric product `Sym^d(S)` is
*regular* for the curves `a`, `b` and the data `(j, η, V)` with the marked points `B`: each `J_s` is
`(j, η, V)`-nearly symmetric, and the moduli spaces `M_J(x, y)` of holomorphic disks, for all points
`x`, `y` of `T_α ∩ T_β`, are smoothly cut out by their defining equations.  That is, the linearised
equation is onto at every disk in every homotopy class.

For a Heegaard diagram it is a theorem that regular paths are dense among the paths of nearly
symmetric structures, and another that they have finitely many disks, up to translation, in each
class of Maslov index one.  Neither is part of the notion.

See more: ozsvath-szabo-holomorphic-disks p.32 ; ozsvath-szabo-holomorphic-disks p.22
Convention: `a` and `b` are any two families of subsets of a Riemann surface, `η` is given by its Hermitian metric `g`, and the path is a function of all real `s`, of which only the values for `0 ≤ s ≤ 1` matter. -/
structure IsRegular {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} (a b : Fin d → Set S) (B : Set S) (V : Set (SymmetricProductSpace S d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) : Prop where
  /-- The path consists of nearly symmetric almost complex structures. -/
  mem_pathSpace : J ∈ NearlySymmetricPaths.pathSpace a b B V g
  /-- The moduli spaces are smoothly cut out. -/
  isTransverse : IsTransverseStripFamily (fun s _ => J s) (torus a) (torus b)

end Published2.RegularPath
