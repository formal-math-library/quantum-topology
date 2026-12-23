/-
Transparent polynomials for the Kauffman bracket skein module.
-/
import Canon.Skein.Threading
import Mathlib.Analysis.Complex.Basic

/-!
# Transparent polynomials

Let `ξ` be a nonzero complex number.  For a framed knot `K` in an oriented 3-manifold `M` and a
polynomial `p`, the element `p(K)` of the skein module of `M` at `ξ` is obtained by threading `p`
along `K`: the monomial `z ^ j` stands for `j` parallel copies of `K`.  The polynomial `p` is
transparent at `ξ` when `p(K)` does not notice a framed knot passing through `K`: for framed
knots `K₁` and `K₂` disjoint from `K` and from each other which are isotopic in `M`, by an
isotopy that may cross `K`, the elements `p(K) ∪ K₁` and `p(K) ∪ K₂` agree.

## Main definitions

* `Skein.IsTransparent ξ p`: the polynomial `p` is transparent at `ξ`.
-/

open scoped Manifold ContDiff
open Polynomial

noncomputable section

namespace Skein

/-- The complex polynomial `p` is **transparent** at the nonzero complex number `ξ`.  Let `M` be
an oriented 3-manifold and let `K`, `K₁`, `K₂` be three pairwise disjoint framed knots in `M`,
with bands parametrised by `b 0`, `b 1`, `b 2`, such that `K₁` is isotopic to `K₂` in `M`; the
isotopy need not avoid `K`.  Then `p(K) ∪ K₁ = p(K) ∪ K₂` in the Kauffman bracket skein module
of `M` over the complex numbers at `ξ`.  Here `p(K) ∪ K_i` is the sum, over the monomials
`a_j z ^ j` of `p`, of `a_j` times the class of the framed link made of `j` parallel copies of
`K`, pushed off along its framing inside its band, together with `K_i`: it is the threading
`Skein.threadFamily` of `p` along `K` and of the polynomial `z` along `K_i`.

See more: le-roots-of-unity p.5
Convention: `ξ` is a unit of `ℂ`; the skein module at `ξ` is `Skein.SkeinModule` over `ℂ` at `ξ`; the oriented 3-manifold is smooth, Hausdorff and second countable, with or without boundary; `K`, `K₁`, `K₂` are three bands `b`, and `L₁`, `L₂` the framed links swept out by `b 1`, `b 2`. -/
def IsTransparent (ξ : ℂˣ) (p : ℂ[X]) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] (o : Manifold.Orientation I M)
    (b : Fin 3 → ℝ × ℝ → M) (L₁ L₂ : FramedLink I M),
    Module.finrank ℝ E = 3 → IsBandFamily I b →
    (L₁ : Set M) = bandSet (fun _ : Fin 1 => b 1) →
    (L₂ : Set M) = bandSet (fun _ : Fin 1 => b 2) → L₁.IsotopicB L₂ →
    threadFamily o ξ ![p, X] ![b 0, b 1] = threadFamily o ξ ![p, X] ![b 0, b 2]

end Skein
