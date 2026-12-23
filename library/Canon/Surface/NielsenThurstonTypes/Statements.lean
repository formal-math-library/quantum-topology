/-
The Nielsen–Thurston trichotomy and the exclusions of pseudo-Anosov classes.
-/
import Canon.Surface.NielsenThurstonTypes
import Canon.Surface.PseudoAnosovClass
import Canon.Surface.Punctured

/-!
# The Nielsen–Thurston trichotomy

Throughout, `S` is the closed connected orientable surface `Sbar` of genus `g` with `n` points
removed, presented by `ι : S → Sbar`, with a differentiable structure and an orientation `o`, and
`Surface.HomeoMod o ∅` is its mapping class group: orientation-preserving homeomorphisms modulo
isotopy.  All `g` and `n` are allowed.

* `Surface.isPeriodicClass_or_isReducibleClass_or_isPseudoAnosovClass`: the trichotomy.
* `Surface.pow_ne_one_of_isPseudoAnosovClass`: pseudo-Anosov classes have infinite order.
* `Surface.not_isReducibleClass_of_isPseudoAnosovClass`: they fix no multicurve.
-/

open scoped Manifold

namespace Surface

/-- **Nielsen–Thurston trichotomy.** Every mapping class of a closed orientable surface with
finitely many marked points is periodic, reducible or pseudo-Anosov.

Catalogue: qt-thm-w-nielsenthurston-trichotomy-existence
Convention: marked points are read as punctures: homeomorphisms and isotopies of the punctured surface extend uniquely over them; every surface has a differentiable structure, used only to say orientation-preserving.
First proved or stated (we believe): Thurston (1988), On the geometry and dynamics of diffeomorphisms of surfaces [announcement, preprint 1976]; Bers (1978), An extremal problem for quasiconformal mappings and a theorem by Thurston [complete proof by Teichmüller theory]; Fathi, Laudenbach, Poénaru (1979), Travaux de Thurston sur les surfaces [details of Thurston's proof]. -/
theorem isPeriodicClass_or_isReducibleClass_or_isPseudoAnosovClass {S Sbar : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
    [TopologicalSpace Sbar] (o : Manifold.Orientation (𝓡 2) S) (ι : S → Sbar) (g n : ℕ)
    (hS : IsPuncturedSurface ι g n) (f : HomeoMod o (∅ : Set S)) :
    IsPeriodicClass f ∨ IsReducibleClass f ∨ IsPseudoAnosovClass ι f := sorry

/-- **Pseudo-Anosov mapping classes have infinite order.** No positive power of a pseudo-Anosov
class is the identity of the mapping class group.

Catalogue: qt-thm-w-pseudo-anosov-mapping-classes-have-infinite-orde
Convention: every surface has a differentiable structure, used only to say orientation-preserving.
First proved or stated (we believe): Thurston (1988), On the geometry and dynamics of diffeomorphisms of surfaces [announcement, preprint 1976]; Fathi, Laudenbach, Poénaru (1979), Travaux de Thurston sur les surfaces [details of Thurston's proof]. -/
theorem pow_ne_one_of_isPseudoAnosovClass {S Sbar : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
    [TopologicalSpace Sbar] (o : Manifold.Orientation (𝓡 2) S) (ι : S → Sbar) (g n : ℕ)
    (hS : IsPuncturedSurface ι g n) (f : HomeoMod o (∅ : Set S))
    (hf : IsPseudoAnosovClass ι f) (m : ℕ) (hm : 1 ≤ m) : f ^ m ≠ 1 := sorry

/-- **Pseudo-Anosov mapping classes fix no multicurve**: no pseudo-Anosov class is reducible.

Catalogue: qt-thm-w-pseudo-anosov-mapping-classes-fix-no-multicurve
Convention: marked points are read as punctures: homeomorphisms and isotopies of the punctured surface extend uniquely over them; every surface has a differentiable structure, used only to say orientation-preserving.
First proved or stated (we believe): Thurston (1988), On the geometry and dynamics of diffeomorphisms of surfaces [announcement, preprint 1976]; Fathi, Laudenbach, Poénaru (1979), Travaux de Thurston sur les surfaces [details of Thurston's proof]. -/
theorem not_isReducibleClass_of_isPseudoAnosovClass {S Sbar : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
    [TopologicalSpace Sbar] (o : Manifold.Orientation (𝓡 2) S) (ι : S → Sbar) (g n : ℕ)
    (hS : IsPuncturedSurface ι g n) (f : HomeoMod o (∅ : Set S))
    (hf : IsPseudoAnosovClass ι f) : ¬ IsReducibleClass f := sorry

end Surface
