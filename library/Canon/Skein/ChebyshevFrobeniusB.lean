/-
Chebyshev-Frobenius maps between Kauffman bracket skein modules.
-/
import Canon.Skein.Threading
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Chebyshev-Frobenius maps

A linear map between the Kauffman bracket skein modules of one oriented manifold at two
parameters is a Chebyshev-Frobenius map of degree `N` when it sends the class of every framed link
to the element obtained by threading the `N`-th Chebyshev polynomial of the first kind along all
components of the link.

## Main definitions

* `Skein.IsChebyshevFrobenius N f`: the linear map `f` threads the Chebyshev polynomial `T_N`
  along every framed link.
-/

open scoped Manifold ContDiff
open Polynomial

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {R : Type*} [CommRing R]

/-- The linear map `f`, from the skein module of the oriented manifold `M` at the parameter `ε`
to its skein module at the parameter `ζ`, is a Chebyshev-Frobenius map of degree `N`: for every
framed link `L` in `M` and every parametrisation `b` of the bands of `L`, it sends the class of
`L` to the element obtained by threading the polynomial `T_N` along every component of `L`.  Here
`T_N` is the Chebyshev polynomial of the first kind in the normalisation `T_0 = 2`, `T_1 = X`,
`T_(n+1) = X * T_n - T_(n-1)`, which is Mathlib's `Polynomial.Chebyshev.C R N`.  The sources take
`ζ ^ 4` a primitive `N`-th root of unity and `ε = ζ ^ (N ^ 2)`, and prove that there is then
exactly one such map; neither assumption is part of this definition.

See more: le-roots-of-unity p.2
See more: bonahon-wong-representations-I p.9
See more: fkl-unicity p.15
Convention: for any degree `N` and parameters `ε`, `ζ`; the sources' case, `ζ ^ 4` a root of unity of order `N` and `ε = ζ ^ (N ^ 2)`, is the hypothesis of their theorem, assumed where this notion is used; imposed for all framed links, not only simple loops on a surface; threading is `Skein.thread`. -/
def IsChebyshevFrobenius [T2Space M] {o : Manifold.Orientation I M} {ε ζ : Rˣ} (N : ℕ)
    (f : SkeinModule o R ε →ₗ[R] SkeinModule o R ζ) : Prop :=
  ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (L : FramedLink I M), IsBandFamily I b →
    (L : Set M) = bandSet b →
      f (SkeinModule.mk o R ε L) = thread o ζ (Chebyshev.C R N) b

end Skein
