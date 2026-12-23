import Canon.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Homotopy.Contractible

universe u v

open Set Topology

namespace ContinuousMap

variable {X : Type u} {Z : Type v} [TopologicalSpace X] [TopologicalSpace Z]

/-- A map `f : X → Z` out of a CW complex `X` is a *phantom map* (*skeletally phantom*) if its
restriction to the `n`-skeleton `Xⁿ` is nullhomotopic for every `n : ℕ`. The skeleta are those of
the CW structure carried by `CWSpace X`. For a based map of a based CW complex with a vertex as
basepoint this agrees with the usual based notion.

Original citation: May, Ponto, More Concise Algebraic Topology, Definition 2.1.12.
See more: Iriye–Kishimoto–Matsushita, Relative phantom maps, arXiv:1710.00475, §2.1; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-phantom-map-2. -/
def IsSkeletallyPhantom [CWSpace X] (f : C(X, Z)) : Prop :=
  ∀ n : ℕ, (f.restrict (CWComplex.skeleton (univ : Set X) (n : ℕ∞) : Set X)).Nullhomotopic

/-- A map `f : X → Z` is *finitely phantom* (a *phantom map* in part of the recent literature) if
`f ∘ g` is nullhomotopic for every map `g : W → X` out of a finite CW complex `W`: a Hausdorff
space with a CW structure having finitely many cells. `X` is an arbitrary space. For a based map
this agrees with the usual based notion.

Original citation: May, Ponto, More Concise Algebraic Topology, 2.1.13.
See more: Weibel, The K-book, Chapter IV; Iriye–Kishimoto–Matsushita, Relative phantom maps,
arXiv:1710.00475, §2.1; Christensen, Ideals in triangulated categories: phantoms, ghosts and
skeleta, arXiv:math/9807071.
Catalogue: ht-def-phantom-map. -/
def IsFinitelyPhantom (f : C(X, Z)) : Prop :=
  ∀ (W : Type u) [TopologicalSpace W] [CWSpace W] [RelCWComplex.Finite (univ : Set W)]
    (g : C(W, X)), (f.comp g).Nullhomotopic

end ContinuousMap
