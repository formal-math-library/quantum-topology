import Canon.WKnot.Expansion

/-!
# The arrow `D_A` and the wheels in `𝒜ˢʷ(↑)`

Two kinds of elements of the space `𝒜ˢʷ(↑)` of arrow diagrams on a long line, from Bar-Natan
and Dancso, *Finite type invariants of w-knotted objects I*, Sections 3.2 and 3.5: the class
`D_A` of the diagram with a single arrow, and the wheels `w_k`. Together they generate
`𝒜ˢʷ(↑)` as an algebra, freely and commutatively once the wheel with one spoke, which
vanishes, is left out. Their images in the graded completion are
`WKnot.ArrowSpace.Completion.arrow` and `WKnot.ArrowSpace.Completion.wheel`.

## Main definitions

* `WKnot.ArrowSpace.arrowDA`: the element `D_A`.
* `WKnot.ArrowSpace.wheel k`: the wheel `w_k` with `k` spokes.
-/

namespace WKnot

namespace ArrowSpace

/-- The element `D_A` of `𝒜ˢʷ(↑)`: the class of the arrow diagram that has one arrow. The
arrow may point right (`D_R`, its tail first along the skeleton) or left (`D_L`, its head
first): the RI relation identifies the two diagrams, and `D_A` is their common class, an
element of degree one.

See more: bar-natan-dancso-w-knotted-i p.26
See more: bar-natan-dancso-w-knotted-i p.32
See more: bar-natan-dancso-w-knotted-i p.32
Convention: written with the arrow pointing right, whose tail comes before its head along the skeleton; by RI the arrow pointing left has the same class. -/
noncomputable def arrowDA : ArrowSpace :=
  of (ArrowDiagram.ofWord ([Sum.inl 0, Sum.inr 0] : List (ℕ ⊕ ℕ)))

/-- The **wheel** `w_k` with `k` spokes, as an element of `𝒜ˢʷ(↑)`. Drawn with trivalent
vertices it is an oriented cycle through `k` vertices, each joined to the skeleton by a spoke
that starts on the skeleton and ends at the vertex. The →STU relation turns such a vertex,
at which one arrow of the cycle arrives and the next one leaves, into a difference of two
arrow diagrams: the head of the arriving arrow followed by the tail of the leaving arrow,
minus the same two ends in the other order. Applied at the `k` vertices, which lie along the
skeleton in their order around the cycle, this writes `w_k` as an alternating sum of `2 ^ k`
arrow diagrams, and that sum is the definition.

See more: bar-natan-dancso-w-knotted-i p.26
See more: bar-natan-dancso-w-knotted-i p.32
See more: bar-natan-dancso-w-knotted-i p.32
Convention: every vertex is expanded by →STU as head of the arriving arrow first minus tail of the leaving arrow first, so `w_1 = D_L - D_R`, which is zero by RI; for `k = 0`, outside the source's `k ≥ 1`, the value is the unit, the empty diagram. -/
noncomputable def wheel (k : ℕ) : ArrowSpace :=
  ∑ s : Finset (Fin k), ((-1) ^ s.card : ℚ) • of (ArrowDiagram.ofWord (wheelWord k s))

end ArrowSpace

end WKnot
