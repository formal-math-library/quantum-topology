/-
The cores of the two solid tori of a lens space, as framed links.
-/
import Canon.Lemmas.Links2.LensCores
import Canon.Skein.Cable

/-!
# The cores of the two solid tori of a lens space

The lens space `L(p, q)` is the union of two solid tori.  Each solid torus is a copy of
`(Circle × ℝ) × ℝ`, a circle times a plane, and its core is the circle times `0`.

The framings of the core are counted from the one in which the band is the circle times a fixed
segment of the plane, so that it lies along a segment in every meridian disc; in the framing `n` the
segment makes `n` full turns while the band runs once along the circle.

## Main definitions

* `Published2.LensCores.firstCores h n k`: the `k` parallel copies of the core of the first solid
  torus with framing `n`.
* `Published2.LensCores.twoCores h`: the cores of both solid tori with framing `0`.
-/

open FurtherNotions FurtherNotions.GluedLensSpace Skein
open scoped Manifold

noncomputable section

namespace Published2.LensCores

variable {a b p q : ℤ}

/-- The framed link made of `k` parallel copies of the core of the first solid torus of the lens
space `L(p, q)`, with framing `n`.

The band of the core has width `1` and turns `n` times in the meridian disc while it runs once along
the core.  Its parallel copies are `k` thinner bands inside it.

See more: standard textbooks
Convention: the framing `0` is the band `S¹ × 0 × [-1/2, 1/2]` of the solid torus `S¹ × ℝ × ℝ`; a positive framing is a right-handed turn for the orientation of the lens space. -/
def firstCores (h : a * q - b * p = -1) (n : ℤ) (k : ℕ) :
    FramedLink (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (GluedLensSpace h) :=
  cable _ (fun (_ : Fin 1) x => first h (turning n x)) fun _ => k

/-- The framed link made of the cores of the two solid tori of the lens space `L(p, q)`, each framed
along the meridian discs: the union of the bands `S¹ × 0 × [-1/2, 1/2]` of the two solid tori
`S¹ × ℝ × ℝ`.

See more: standard textbooks -/
def twoCores (h : a * q - b * p = -1) :
    FramedLink (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (GluedLensSpace h) where
  carrier := first h '' {x | x.1.2 = 0 ∧ |x.2| ≤ 1 / 2} ∪
    second h '' {x | x.1.2 = 0 ∧ |x.2| ≤ 1 / 2}
  exists_bands := ⟨_, _, (isBandFamily_cores (isTorusGluing h)).1,
    (isBandFamily_cores (isTorusGluing h)).2.symm⟩

end Published2.LensCores
