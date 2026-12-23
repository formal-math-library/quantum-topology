/-
Polynomials that are transparent up to a sign for the Kauffman bracket skein module.
-/
import Canon.Knot.Mod2Intersection
import Canon.Skein.Threading
import Mathlib.Analysis.Complex.Basic

/-!
# Polynomials transparent up to a sign

Let `ξ` be a nonzero complex number and let `μ` be `1` or `-1`.  For a framed knot `K` in an
oriented 3-manifold `M` and a polynomial `p`, the element `p(K)` of the skein module of `M` at
`ξ` is obtained by threading `p` along `K`.  The polynomial `p` is `μ`-transparent at `ξ` when a
framed knot that is moved by an isotopy through `K` changes `p(K)` by the sign `μ` at each
crossing: if `H` is an isotopy from `K₁` to `K₂`, two framed knots disjoint from `K` and from
each other, then `p(K) ∪ K₁ = μ ^ n • (p(K) ∪ K₂)`, where `n` is the mod 2 intersection number
of `H` and `K`.

## Main definitions

* `Skein.IsSignTransparent μ ξ p`: the polynomial `p` is `μ`-transparent at `ξ`.
-/

open scoped Manifold ContDiff
open Polynomial

noncomputable section

namespace Skein

/-- The complex polynomial `p` is **`μ`-transparent** at the nonzero complex number `ξ`, for a
sign `μ`, a unit of the integers.  Let `M` be an oriented 3-manifold and let `K`, `K₁`, `K₂` be
three pairwise disjoint framed knots in `M`, with bands parametrised by `b 0`, `b 1`, `b 2`.
Let `F` be an isotopy of framed knots from `K₁` to `K₂`: the bands `F u`, for the times
`1 ≤ u ≤ 2`, depend smoothly on `u` jointly with the two variables of the band, each is an
embedded annulus, `F 1 = b 1` and `F 2 = b 2`; the bands in between may meet `K`.  Let `n` be a
mod 2 intersection number, in the sense of `Knot.IsMod2IntersectionNumber`, of the isotopy of
the core curves, `(x, t) ↦ F t (x / 2π, 0)`, with the core curve `x ↦ b 0 (x / 2π, 0)` of `K`.
Then `p(K) ∪ K₁ = μ ^ n • (p(K) ∪ K₂)` in the Kauffman bracket skein module of `M` over the
complex numbers at `ξ`, the exponent being `0` or `1`.  Here `p(K) ∪ K_i` is the sum, over the
monomials `a_j z ^ j` of `p`, of `a_j` times the class of the framed link made of `j` parallel
copies of `K`, pushed off along its framing inside its band, together with `K_i`: it is the
threading `Skein.threadFamily` of `p` along `K` and of the polynomial `z` along `K_i`.

An oriented 3-manifold is a Hausdorff, second countable smooth manifold in Mathlib's sense, with
or without boundary, whose model vector space has dimension three, with an orientation.  The
band variable has period `1` and the circle of a knot is the real line modulo `2π`, whence the
factor `2π` in the core curves.  The mod 2 intersection number enters as a relation: the
identity is asked for every residue `n` that is a mod 2 intersection number of the isotopy of
the core curves and `K`.

See more: le-roots-of-unity p.7
Convention: the skein module at `ξ` is `Skein.SkeinModule` over `ℂ` at the unit `ξ`, the source's `S(M)/(t - ξ)`; the isotopy is a smooth family `F` of bands from `K₁` to `K₂` over the times `1` to `2`; the identity is asked for every mod 2 intersection number `n` of its core curves with `K`. -/
def IsSignTransparent (μ : ℤˣ) (ξ : ℂˣ) (p : ℂ[X]) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] (o : Manifold.Orientation I M)
    (b : Fin 3 → ℝ × ℝ → M) (F : ℝ → ℝ × ℝ → M) (K : Knot.Link I M 1) (n : ZMod 2),
    Module.finrank ℝ E = 3 → IsBandFamily I b →
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => F q.1 q.2) →
    (∀ u ∈ Set.Icc (1 : ℝ) 2, IsBandFamily I fun _ : Fin 1 => F u) →
    F 1 = b 1 → F 2 = b 2 →
    (∀ x, K 0 x = b 0 (x / (2 * Real.pi), 0)) →
    Knot.IsMod2IntersectionNumber I (fun x t => F t (x / (2 * Real.pi), 0)) K n →
    threadFamily o ξ ![p, X] ![b 0, b 1] =
      ((μ ^ n.val : ℤˣ) : ℤ) • threadFamily o ξ ![p, X] ![b 0, b 2]

end Skein
