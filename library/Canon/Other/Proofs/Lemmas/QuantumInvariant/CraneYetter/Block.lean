import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Bundles

/-!
# The block of a 4-simplex in the Crane–Yetter word

The network of a 4-simplex as a tangle without bottom ends: an arc for each of its ten triangles
and, for each of its five tetrahedra, a bundle of the four strands of the faces of the tetrahedron
on the top line. Nine arcs lie in one layer and do not meet. The arc of `123` is below them and
passes under those of `134` and `034`; the arcs of `014` and `012` are above them and each passes
over one whole bundle. So only `034` with `123` and `123` with `134` cross outside whole bundles.
The block of a negative simplex is the mirror image with all arcs reversed.

A bundle `a b c d` has `a` and `b` pointing down and `c`, `d` pointing up; it takes a morphism
from `c ⊗ d` to `b ⊗ a`. Reversed and flipped it is the bundle `d c b a`.

## Main definitions

* `Canon.CraneYetter.bundle`, `Canon.CraneYetter.bundleCaps`
* `Canon.CraneYetter.positiveBlock`, `Canon.CraneYetter.negativeBlock`
-/

namespace Canon.CraneYetter

open SlicedTangle
open ChainMail (crossBundles)

universe w w'

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}

/-- The bundle of a tetrahedron: `a` and `b` point down, `c` and `d` up. -/
abbrev bundle (a b c d : κ) : List (TangleEnd κ) :=
  [(a, false), (b, false), (c, true), (d, true)]

/-- The nested caps that close the two bundles of a tetrahedron. -/
def bundleCaps (a b c d : κ) : SlicedTangle κ Coupon (bundle a b c d ++ bundle d c b a) [] where
  slices :=
    [⟨[(a, false), (b, false), (c, true)], .cap (d, true), [(c, false), (b, true), (a, true)]⟩,
     ⟨[(a, false), (b, false)], .cap (c, true), [(b, true), (a, true)]⟩,
     ⟨[(a, false)], .cap (b, false), [(a, true)]⟩,
     ⟨[], .cap (a, false), []⟩]
  isPath := by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]

variable (a012 a013 a014 a023 a024 a034 a123 a124 a134 a234 : κ)

/-- The nine arcs of a positive block that are made before the crossings: all but that of `014`. -/
def positiveCups : SlicedTangle κ Coupon []
    ([(a013, false), (a123, false), (a023, true), (a023, false), (a034, false), (a234, true),
      (a024, true), (a012, true), (a012, false), (a024, false), (a124, true), (a124, false),
      (a234, false), (a134, true)] ++
      (([(a134, false), (a034, true)] ++ [(a123, true)]) ++ [(a013, true)])) where
  slices :=
    [⟨[], .cup (a013, false), []⟩,
     ⟨[(a013, false)], .cup (a123, false), [(a013, true)]⟩,
     ⟨[(a013, false), (a123, false)], .cup (a023, true), [(a123, true), (a013, true)]⟩,
     ⟨[(a013, false), (a123, false), (a023, true), (a023, false)], .cup (a034, false),
       [(a123, true), (a013, true)]⟩,
     ⟨[(a013, false), (a123, false), (a023, true), (a023, false), (a034, false)],
       .cup (a234, true), [(a034, true), (a123, true), (a013, true)]⟩,
     ⟨[(a013, false), (a123, false), (a023, true), (a023, false), (a034, false), (a234, true),
        (a234, false)],
       .cup (a134, true), [(a034, true), (a123, true), (a013, true)]⟩,
     ⟨[(a013, false), (a123, false), (a023, true), (a023, false), (a034, false), (a234, true)],
       .cup (a024, true),
       [(a234, false), (a134, true), (a134, false), (a034, true), (a123, true), (a013, true)]⟩,
     ⟨[(a013, false), (a123, false), (a023, true), (a023, false), (a034, false), (a234, true),
        (a024, true)],
       .cup (a012, true),
       [(a024, false), (a234, false), (a134, true), (a134, false), (a034, true), (a123, true),
        (a013, true)]⟩,
     ⟨[(a013, false), (a123, false), (a023, true), (a023, false), (a034, false), (a234, true),
        (a024, true), (a012, true), (a012, false), (a024, false)],
       .cup (a124, true),
       [(a234, false), (a134, true), (a134, false), (a034, true), (a123, true), (a013, true)]⟩]
  isPath := by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]

/-- The block of a positive 4-simplex `01234`: the bundles of the faces `4`, `1`, `3`, `0`, `2`,
with the colours of its triangles. Above the nine arcs: `123` passes under `134` and `034`, the
arc of `014` is made, and `014` and `012` pass over the bundles of the faces `0` and `1`. -/
def positiveBlock : SlicedTangle κ Coupon []
    (bundle a013 a123 a023 a012 ++ (bundle a023 a034 a234 a024 ++
      (bundle a012 a024 a124 a014 ++
        (bundle a124 a234 a134 a123 ++ bundle a014 a134 a034 a013)))) :=
  let L : List (TangleEnd κ) := [(a013, false), (a123, false), (a023, true), (a023, false),
    (a034, false), (a234, true), (a024, true), (a012, true), (a012, false), (a024, false),
    (a124, true)]
  ((positiveCups a012 a013 a023 a024 a034 a123 a124 a134 a234).comp
    (((crossBundles true [(a134, false), (a034, true)] [(a123, true)]).whiskerRight
      [(a013, true)]).whiskerLeft
      [(a013, false), (a123, false), (a023, true), (a023, false), (a034, false), (a234, true),
        (a024, true), (a012, true), (a012, false), (a024, false), (a124, true), (a124, false),
        (a234, false), (a134, true)])).comp
    ((((((ofGenerator (.cup (a014, true))).whiskerLeft
        (L ++ bundle a124 a234 a134 a123)).whiskerRight
      [(a134, false), (a034, true), (a013, true)]).copy
        (by simp [L, Generator.src])
        (t' := L ++ (((bundle a124 a234 a134 a123 ++ [(a014, true)]) ++
          bundle a014 a134 a034 a013)))
        (by simp [Generator.tgt, TangleEnd.flip])).comp
      (((((crossBundles false (bundle a124 a234 a134 a123) [(a014, true)]).whiskerRight
          (bundle a014 a134 a034 a013)).whiskerLeft L).copy rfl
          (t' := [(a013, false), (a123, false), (a023, true)] ++
            ((bundle a023 a034 a234 a024 ++ [(a012, true)]) ++
              ([(a012, false), (a024, false), (a124, true), (a014, true)] ++
                (bundle a124 a234 a134 a123 ++ bundle a014 a134 a034 a013))))
          (by simp [L])).comp
        ((((crossBundles false (bundle a023 a034 a234 a024) [(a012, true)]).whiskerRight
          ([(a012, false), (a024, false), (a124, true), (a014, true)] ++
            (bundle a124 a234 a134 a123 ++ bundle a014 a134 a034 a013))).whiskerLeft
          [(a013, false), (a123, false), (a023, true)]).copy rfl (by simp)))))

/-- The nine arcs of a negative block, the mirror image of those of a positive one, reversed. -/
def negativeCups : SlicedTangle κ Coupon []
    ([(a013, false)] ++ (([(a123, false)] ++ [(a034, false), (a134, true)]) ++
      [(a134, false), (a234, true), (a124, true), (a124, false), (a024, true), (a012, true),
        (a012, false), (a024, false), (a234, false), (a034, true), (a023, true), (a023, false),
        (a123, true), (a013, true)])) where
  slices :=
    [⟨[], .cup (a013, false), []⟩,
     ⟨[(a013, false)], .cup (a123, false), [(a013, true)]⟩,
     ⟨[(a013, false), (a123, false)], .cup (a023, true), [(a123, true), (a013, true)]⟩,
     ⟨[(a013, false), (a123, false)], .cup (a034, false),
       [(a023, true), (a023, false), (a123, true), (a013, true)]⟩,
     ⟨[(a013, false), (a123, false), (a034, false)], .cup (a234, true),
       [(a034, true), (a023, true), (a023, false), (a123, true), (a013, true)]⟩,
     ⟨[(a013, false), (a123, false), (a034, false)], .cup (a134, true),
       [(a234, true), (a234, false), (a034, true), (a023, true), (a023, false), (a123, true),
        (a013, true)]⟩,
     ⟨[(a013, false), (a123, false), (a034, false), (a134, true), (a134, false), (a234, true)],
       .cup (a024, true),
       [(a234, false), (a034, true), (a023, true), (a023, false), (a123, true), (a013, true)]⟩,
     ⟨[(a013, false), (a123, false), (a034, false), (a134, true), (a134, false), (a234, true),
        (a024, true)],
       .cup (a012, true),
       [(a024, false), (a234, false), (a034, true), (a023, true), (a023, false), (a123, true),
        (a013, true)]⟩,
     ⟨[(a013, false), (a123, false), (a034, false), (a134, true), (a134, false), (a234, true)],
       .cup (a124, true),
       [(a024, true), (a012, true), (a012, false), (a024, false), (a234, false), (a034, true),
        (a023, true), (a023, false), (a123, true), (a013, true)]⟩]
  isPath := by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]

/-- The block of a negative 4-simplex `01234`: the bundles of the faces `2`, `0`, `3`, `1`, `4`,
with the colours of its triangles. It is the mirror image of a positive block, reversed. -/
def negativeBlock : SlicedTangle κ Coupon []
    (bundle a013 a034 a134 a014 ++ (bundle a123 a134 a234 a124 ++
      (bundle a014 a124 a024 a012 ++
        (bundle a024 a234 a034 a023 ++ bundle a012 a023 a123 a013)))) :=
  let R : List (TangleEnd κ) := [(a124, false), (a024, true), (a012, true), (a012, false),
    (a024, false), (a234, false), (a034, true), (a023, true), (a023, false), (a123, true),
    (a013, true)]
  ((negativeCups a012 a013 a023 a024 a034 a123 a124 a134 a234).comp
    (((crossBundles false [(a123, false)] [(a034, false), (a134, true)]).whiskerRight
      [(a134, false), (a234, true), (a124, true), (a124, false), (a024, true), (a012, true),
        (a012, false), (a024, false), (a234, false), (a034, true), (a023, true), (a023, false),
        (a123, true), (a013, true)]).whiskerLeft [(a013, false)])).comp
    ((((((ofGenerator (.cup (a014, true))).whiskerLeft
        [(a013, false), (a034, false), (a134, true)]).whiskerRight
          (bundle a123 a134 a234 a124 ++ R)).copy
        (by simp [R, Generator.src])
        (t' := bundle a013 a034 a134 a014 ++
          (([(a014, false)] ++ bundle a123 a134 a234 a124) ++ R))
        (by simp [Generator.tgt, TangleEnd.flip])).comp
      (((((crossBundles true [(a014, false)] (bundle a123 a134 a234 a124)).whiskerRight
          R).whiskerLeft (bundle a013 a034 a134 a014)).copy rfl
          (t' := (bundle a013 a034 a134 a014 ++ (bundle a123 a134 a234 a124 ++
              [(a014, false), (a124, false), (a024, true), (a012, true)])) ++
            (([(a012, false)] ++ bundle a024 a234 a034 a023) ++
              [(a023, false), (a123, true), (a013, true)]))
          (by simp [R])).comp
        ((((crossBundles true [(a012, false)] (bundle a024 a234 a034 a023)).whiskerRight
          [(a023, false), (a123, true), (a013, true)]).whiskerLeft
          (bundle a013 a034 a134 a014 ++ (bundle a123 a134 a234 a124 ++
            [(a014, false), (a124, false), (a024, true), (a012, true)]))).copy rfl (by simp)))))

end Canon.CraneYetter
