/-
The parallels of a framed knot.
-/
import Canon.Knot.Framed

/-!
# Parallels of a framed knot

The framing of a knot `K` determines, up to isotopy, the framed link `K^k` that consists of `k`
parallel copies of `K`.

## Main definition

* `Published2.FramedCable.IsParallel K ε C`: the framed link `C` consists of the parallel copies of
  the framed knot `K` at the levels `ε, 2ε, …, kε` of its framing.
-/

open scoped Manifold

namespace Published2.FramedCable

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The framed link `C` with `k` components is the **`k`-parallel `K^k`** of the framed knot `K`,
with the step `ε`.  Its components are `k` push-offs of `K` along the framing: the point with the
parameter `t` of the `j`-th copy, `j = 1, …, k`, is `K(t) + jε v(t)`, where `v(t)` is the vector of
the framing of `K`, and this is the vector of the framing of the copy as well.  The step is so small
that the segments from `K(t)` to `K(t) + kε v(t)` are pairwise disjoint: the copies lie in a band
without self-intersections along `K`.

See more: standard textbooks
See more: bullock-frohman-kania-bartoszynska-understanding p.11
Convention: the ambient manifold is a normed space, such as `ℝ³`; the sources do not say how far the copies are pushed off, here it is by `ε, 2ε, …, kε` times the vectors of the framing, whatever their lengths; for `k = 0` it is the empty link. -/
structure IsParallel (K : Knot.FramedLink F 1) (ε : ℝ) {k : ℕ} (C : Knot.FramedLink F k) :
    Prop where
  /-- The step is positive. -/
  pos : 0 < ε
  /-- The components are the push-offs at the levels `ε, 2ε, …, kε`. -/
  apply_eq (j : Fin k) (t : ℝ) : C.toFun j t = K.toFun 0 t + ((j + 1) * ε) • K.framing 0 t
  /-- The components are framed like the knot. -/
  framing_eq (j : Fin k) (t : ℝ) : C.framing j t = K.framing 0 t
  /-- The band between the knot and the last copy does not meet itself. -/
  band_injective {a b : ℝ} (ha : a ∈ Set.Icc 0 (k * ε)) (hb : b ∈ Set.Icc 0 (k * ε)) {s t : ℝ}
    (h : K.toFun 0 s + a • K.framing 0 s = K.toFun 0 t + b • K.framing 0 t) :
    a = b ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi)

end Published2.FramedCable
