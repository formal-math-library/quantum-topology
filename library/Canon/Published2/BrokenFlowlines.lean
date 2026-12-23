/-
Broken flow-lines: pairs of consecutive holomorphic disks of index one.
-/
import Canon.FloerAnalysis.Juxtaposition
import Canon.Published2.IndexOneDisks

/-!
# Broken flow-lines

The square of the differential of Heegaard Floer homology counts pairs of holomorphic disks of
Maslov index one, the second of which begins where the first one ends.  Such a pair is a broken
flow-line in the class that the two disks make together.

## Main definition

* `Published2.BrokenFlowlines a b J w φ`: the broken flow-lines in the class `φ`.
-/

open scoped Manifold
open HeegaardFloer

namespace Published2

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ}

/-- The *broken flow-lines* in a class `φ` of Whitney disks from `x` to `z`, for the tori of the
families `a` and `b` of curves and the path `J` of almost complex structures: the pairs `(u, v)` of
unparametrised holomorphic disks of Maslov index one, `u` from `x` to some point `y` of `T_a ∩ T_b`
and `v` from `y` to `z`, for which the juxtaposition of the class of `u` with the class of `v` is
`φ`.  The two disks have multiplicity zero at the basepoints `w`; without basepoints there is no
such condition.

See more: ozsvath-szabo-holomorphic-disks p.34 ; ozsvath-szabo-holomorphic-disks p.35
Convention: the disks are taken modulo translation, as they are counted; the source has no basepoints in the pairs for `CF^∞`, and those of multiplicity zero for the hat complex; `φ` may have any index. -/
abbrev BrokenFlowlines (a b : Fin d → Set S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (w : Fin l → S) {x z : SymmetricProductSpace S d} (φ : WhitneyClass (torus a) (torus b) x z) :
    Type _ :=
  Σ y : ↥(torus a ∩ torus b),
    {p : IndexOneDisks.DisksOver a b J w x y 0 × IndexOneDisks.DisksOver a b J w y z 0 //
      FloerAnalysis.juxtapose p.1.1.1 p.2.1.1 = φ}

end Published2
