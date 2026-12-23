/-
Parallel copies of the framed core of a solid torus.
-/
import Canon.Lemmas.Links2.LensCores
import Canon.Skein.Cable

/-!
# Parallel copies of the core of a solid torus

The open solid torus is `S¹ × ℝ × ℝ`, a circle times a plane, and its core is the circle times `0`.
A framing of the core is counted from the one in which its band is the circle times a fixed segment
of the plane: in the framing `n` the segment makes `n` full turns while the band runs once along the
core.

## Main definitions

* `Published2.SolidTorusCores.parallelCores n k`: the framed link of `k` parallel copies of the core
  with framing `n`.
-/

open Skein
open scoped Manifold

namespace Published2.SolidTorusCores

/-- The framed link made of `k` parallel copies of the **core of the solid torus** `S¹ × ℝ × ℝ`
with framing `n`.

The band of the core has width `1` and turns `n` times in the meridian disc while it runs once along
the core, from the first axis of the plane to the second.  Its parallel copies are `k` thinner bands
inside it.  In the skein module of the solid torus the copies with framing `0` give the powers of
the core.

See more: detcherry-kalfagianni-yang-tv-volume p.5
See more: le-colored-jones-a-polynomial p.6
Convention: the solid torus is the open one, circle times plane, and the band of framing `0` is `S¹ × 0 × [-1/2, 1/2]`, isotopic to the source's `[0, ε] × S¹`; a positive framing is a right-handed turn. -/
noncomputable def parallelCores (n : ℤ) (k : ℕ) :
    FramedLink (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ) :=
  cable _ (fun _ : Fin 1 => LensCores.turning n) fun _ => k

end Published2.SolidTorusCores
