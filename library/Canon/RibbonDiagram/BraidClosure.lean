import Canon.RibbonDiagram.Basic

/-!
# The closure of a braid as a diagram of a coloured ribbon graph

A word in the generators `σ₀, …, σ_{n-2}` of the braid group on `n` strands and their
inverses is drawn with all strands directed upwards and coloured by one object `V`: a generator
is the positive crossing of two neighbouring strands, its inverse the negative crossing, and
the letters are stacked.  Joining the ends on the top to the ends on the bottom by arcs that run
on the right of the braid, without entanglement, gives the closure of the braid, a closed
coloured ribbon graph with the framing of the plane.  This file writes that graph as a
`RibbonDiagramB`; closing all strands but the first gives the graph with one incoming and one
outgoing end used to evaluate the closure when the quantum dimension of `V` vanishes.

## Main definitions

* `RibbonDiagramB.braidWord V k w`: the braid diagram of a word on `k` strands coloured `V`.
* `RibbonDiagramB.braidTangle V w`: the diagram of the word with all strands but the first closed.
* `RibbonDiagramB.braidClosure V w`: the closure of the braid; the closure of the braid on no
  strand is the empty diagram.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The row of `k` ends `(V, +)`, bracketed from the left: the empty row for `k = 0`, and the
row of `k` ends followed by one more end for `k + 1`. -/
def strands (V : C) : ℕ → FreeMonoidalCategory (C × Bool)
  | 0 => FreeMonoidalCategory.unit
  | k + 1 => (strands V k).tensor (FreeMonoidalCategory.of (V, true))

/-- The diagram of one letter of a braid word on `k` strands coloured `V`, all directed upwards:
the strands at the positions `i` and `i + 1`, counted from the left from `0`, cross, by the
positive crossing for `s = true` (the generator `σ_i`) and by the negative crossing for
`s = false` (its inverse), and the other strands are parallel.  For `i + 1 ≥ k` there are no
such two strands and all the strands are parallel. -/
def braidLetter (V : C) (s : Bool) : (k i : ℕ) → RibbonDiagramB C (strands V k) (strands V k)
  | 0, _ => RibbonDiagramB.id _
  | 1, _ => RibbonDiagramB.id _
  | k + 2, i =>
    if i = k then
      (RibbonDiagramB.struct (α_ (strands V k) (FreeMonoidalCategory.of (V, true))
          (FreeMonoidalCategory.of (V, true))).hom).comp
        (((RibbonDiagramB.id (strands V k)).tensor
            (bif s then RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
                (FreeMonoidalCategory.of (V, true))
              else RibbonDiagramB.crossingInv (FreeMonoidalCategory.of (V, true))
                (FreeMonoidalCategory.of (V, true)))).comp
          (RibbonDiagramB.struct (α_ (strands V k) (FreeMonoidalCategory.of (V, true))
            (FreeMonoidalCategory.of (V, true))).inv))
    else (braidLetter V s (k + 1) i).tensor (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true)))

/-- The braid diagram of a word on `k` strands coloured `V`, all directed upwards: the diagrams
of the letters `(i, s)` of the word, stacked with the first letter on top, so that the last
letter of the word is the first crossing met along the strands. -/
def braidWord (V : C) (k : ℕ) : List (ℕ × Bool) → RibbonDiagramB C (strands V k) (strands V k)
  | [] => RibbonDiagramB.id _
  | x :: w => (braidWord V k w).comp (braidLetter V x.2 k x.1)

/-- The diagram obtained from a diagram `f` whose source and target rows both end with an end
`(V, +)` by joining these two ends by an arc that runs on the right of `f`.  As in
`RibbonDiagramB.closure`: a cup creates the strand `(V, +)` with a strand `(V, -)` on its right,
`f` acts on the rows extended by the first of them, and the two strands are joined by the cap
of the other side, which is the full twist of `(V, +)`, the positive crossing of `(V, +)` over
`(V, -)` and the cap. -/
def closeLast (V : C) {X Y : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB C (X.tensor (FreeMonoidalCategory.of (V, true)))
      (Y.tensor (FreeMonoidalCategory.of (V, true)))) : RibbonDiagramB C X Y :=
  (RibbonDiagramB.struct (ρ_ X).inv).comp
    (((RibbonDiagramB.id X).tensor (RibbonDiagramB.cup V)).comp
      ((RibbonDiagramB.struct (α_ X (FreeMonoidalCategory.of (V, true))
          (FreeMonoidalCategory.of (V, false))).inv).comp
        ((f.tensor (RibbonDiagramB.id (FreeMonoidalCategory.of (V, false)))).comp
          ((RibbonDiagramB.struct (α_ Y (FreeMonoidalCategory.of (V, true))
              (FreeMonoidalCategory.of (V, false))).hom).comp
            (((RibbonDiagramB.id Y).tensor
                (((RibbonDiagramB.twist (FreeMonoidalCategory.of (V, true))).tensor
                    (RibbonDiagramB.id (FreeMonoidalCategory.of (V, false)))).comp
                  ((RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
                      (FreeMonoidalCategory.of (V, false))).comp (RibbonDiagramB.cap V)))).comp
              (RibbonDiagramB.struct (ρ_ Y).hom))))))

/-- The diagram obtained from a diagram on `k + 1` strands coloured `V` by closing the last `k`
strands, one after the other from the right, each by an arc that runs on the right of what has
been drawn so far; the first strand stays open. -/
def closeStrands (V : C) : (k : ℕ) → RibbonDiagramB C (strands V (k + 1)) (strands V (k + 1)) →
    RibbonDiagramB C (strands V 1) (strands V 1)
  | 0, f => f
  | k + 1, f => closeStrands V k (closeLast V f)

/-- The braid diagram of a word `w` on `m + 1` strands coloured `V` with all strands but the
first closed: a diagram with one incoming and one outgoing end, both `(V, +)`, whose closure is
the closure of the braid.  A letter `(i, s)` is the generator `σ_i` for `s = true` and its
inverse for `s = false`. -/
def braidTangle (V : C) {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool)) :
    RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true)) :=
  (RibbonDiagramB.struct (λ_ (FreeMonoidalCategory.of (V, true))).inv).comp
    ((closeStrands V m (braidWord V (m + 1) (w.map fun x => (x.1.val, x.2)))).comp
      (RibbonDiagramB.struct (λ_ (FreeMonoidalCategory.of (V, true))).hom))

/-- The closure of the braid of a word `w` on `n` strands, with all its strands coloured by the
object `V`, as a closed diagram of a coloured ribbon graph: the `n` ends on the top of the braid
diagram are joined to the `n` ends on its bottom by arcs that do not cross each other and run on
the right of the braid.  For `n = 0` this is the empty diagram.  A letter `(i, s)` of the word is
the generator `σ_i` of the braid group for `s = true`, drawn as the positive crossing of the
strands at the positions `i` and `i + 1`, and its inverse for `s = false`, drawn as the negative
crossing.

Convention: strands directed upwards, as in entries p.4289 and p.4762 (Murakami draws them downwards), so the closing arcs run downwards; numbered from the left from `0`; first letter on top; a generator is the positive crossing, sent to the braiding of `V` with itself; closing arcs on the right, the first strand's outermost; blackboard framing, a component has its writhe as framing; the braid on no strand closes to the empty diagram.

See more: standard textbooks
See more: murakami-intro-volume-conjecture p.3
See more: murakami-intro-volume-conjecture p.3 -/
def braidClosure (V : C) :
    {n : ℕ} → List (Fin (n - 1) × Bool) →
      RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit
  | 0, _ => RibbonDiagramB.id FreeMonoidalCategory.unit
  | _ + 1, w => closure (braidTangle V w)

end RibbonDiagramB
