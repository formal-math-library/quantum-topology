/-
Totally descending tangles, and the standard tangles of the cylinder over a disc.
-/
import Canon.Published2.PlaneDrawing.Morse
import Canon.Skein.Relative
import Mathlib.Data.Prod.Lex

/-!
# Totally descending tangles

A tangle over a disc is seen from above. Its strands are run through one after the other, each from
its base point. The tangle is totally descending if every crossing is met first on its upper strand.
Without closed strands, and if its bands lie flat and do not cross themselves, such a tangle is
determined up to isotopy by its connector, the pairing of its end points. These tangles, one for
each connector, are a basis of the Kauffman tangle algebra.

## Main definitions

* `Published2.DescendingTangle.IsTotallyDescending K γ`: the strands `γ` are totally descending.
* `Published2.DescendingTangle.IsStandard ξ d L`: `L` is a standard tangle with the connector `d`.
-/

namespace Published2.DescendingTangle

open Set Skein
open scoped Manifold

/-- A system of strands in space is **totally descending** if, when the strands are run through in
their order, each crossing is met first on the strand that passes over the other.

See more: morton-wassermann-basis-birman-wenzl-algebra p.8
See more: goodman-hauschild-affine-bmw p.35
Convention: the diagram is the drawing of the strands in the plane of the first two coordinates, and the third coordinate is the height; the strand `γ i` is run through in increasing time, its times are those in `K i`. -/
def IsTotallyDescending {ι : Type*} [LinearOrder ι] (K : ι → Set ℝ)
    (γ : ι → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ a b : ι × ℝ, PlaneDrawing.IsDoublePoint K (fun i s ↦ (γ i s 0, γ i s 1)) a b →
    toLex a < toLex b → γ b.1 b.2 2 < γ a.1 a.2 2

/-- The framed tangle `L` in the cylinder over the unit disc is a **standard tangle** with the
connector `d`. The connector joins the `2 n` end points in pairs: it sends each of them to its
partner.

* `L` has no closed strands, and its strands join the end points as the connector does.
* `L` is totally descending with respect to the standard orientation: each strand is run through
  from its lower end point to its higher one, and the strands follow each other in the order of
  their initial points. The order of the end points is that of their numbers.
* Each band lies flat over the disc and does not cross itself.

See more: goodman-hauschild-affine-bmw p.36
See more: morton-wassermann-basis-birman-wenzl-algebra p.8
See more: morton-wassermann-basis-birman-wenzl-algebra p.9
Convention: the rectangle of the sources is the disc, and its end points are framed points `ξ` on the side of the cylinder, numbered in any way: this gives all choices of base points of the second source. `L` is the union of the bands; the sources take its isotopy class. -/
def IsStandard {n : ℕ} (ξ : Fin (2 * n) → ℝ → EuclideanSpace ℝ (Fin 3))
    (d : Fin (2 * n) → Fin (2 * n)) (L : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  (∀ i, d (d i) = i ∧ d i ≠ i) ∧ (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1) ∧
  ∃ (α : Fin n → Fin (2 * n)) (a : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
    (StrictMono α ∧ ∀ j, α j < d (α j)) ∧
    IsRelLinkParam 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} ξ
      (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) a ∧ L = arcSet a ∧
    (∀ j, a j (0, 0) = ξ (α j) 0 ∧ a j (1, 0) = ξ (d (α j)) 0) ∧
    IsTotallyDescending (fun _ ↦ Icc 0 1) (fun j s ↦ a j (s, 0)) ∧
    ∀ j, InjOn (fun p ↦ (a j p 0, a j p 1)) (Icc 0 1 ×ˢ Icc (-1) 1)

end Published2.DescendingTangle
