import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationBraiding

/-!
# The block of a tetrahedron in the chain mail of a triangulation

For each edge of a tetrahedron an arc, and for each face a bundle of the three strands of its
edges, the bundles side by side on the top line. The arcs follow the tetrahedral graph, so one of
them has to cross one bundle, and it crosses all three strands of it from the same side.

A triangle is given by its edge colours `a`, `b`, `c` on the edges `12`, `02`, `01`, as in
`StateSum.faceSpace`. At a face of positive induced sign its bundle leaves the block, at one of
negative sign the mirrored bundle, so that the two bundles of a triangle are closed by nested caps.

## Main definitions

* `Canon.ChainMail.bundle`, `Canon.ChainMail.dualBundle`, `Canon.ChainMail.bundleCaps`
* `Canon.ChainMail.positiveBlock`, `Canon.ChainMail.negativeBlock`
-/

namespace Canon.ChainMail

universe w w'

open SlicedTangle

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}

/-- The bundle of a triangle with edge colours `a`, `b`, `c` at a face of positive sign: `a` and
`c` point up, `b` down. -/
abbrev bundle (a b c : κ) : List (TangleEnd κ) := [(a, true), (c, true), (b, false)]

/-- The bundle of a triangle at a face of negative sign: the reverse of `bundle`, flipped. -/
abbrev dualBundle (a b c : κ) : List (TangleEnd κ) := [(b, true), (c, false), (a, false)]

/-- The nested caps that close the two bundles of a triangle. -/
def bundleCaps (a b c : κ) : SlicedTangle κ Coupon (bundle a b c ++ dualBundle a b c) [] where
  slices :=
    [⟨[(a, true), (c, true)], .cap (b, false), [(c, false), (a, false)]⟩,
     ⟨[(a, true)], .cap (c, true), [(a, false)]⟩,
     ⟨[], .cap (a, true), []⟩]
  isPath := by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]

/-- The six arcs of a block, before the crossing. -/
def blockCups (σ : Bool) (p q r s t u : κ) : SlicedTangle κ Coupon []
    ([(p, true), (q, σ), (r, false)] ++ ([(r, true), (s, false), (u, false)] ++
      (((u, true) :: [(s, true), (q, !σ), (t, false)]) ++ [(t, true), (p, false)]))) where
  slices :=
    [⟨[], .cup (p, true), []⟩,
     ⟨[(p, true)], .cup (q, σ), [(p, false)]⟩,
     ⟨[(p, true), (q, σ)], .cup (r, false), [(q, !σ), (p, false)]⟩,
     ⟨[(p, true), (q, σ), (r, false), (r, true)], .cup (s, false), [(q, !σ), (p, false)]⟩,
     ⟨[(p, true), (q, σ), (r, false), (r, true), (s, false), (s, true), (q, !σ)],
       .cup (t, false), [(p, false)]⟩,
     ⟨[(p, true), (q, σ), (r, false), (r, true), (s, false)],
       .cup (u, false), [(s, true), (q, !σ), (t, false), (t, true), (p, false)]⟩]
  isPath := by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]

/-- A block with six arcs `p`, `q`, `r`, `s`, `t`, `u`, the last of which passes over the third
bundle. The flag is the direction of `q` at its left end. -/
def tetrahedronBlock (σ : Bool) (p q r s t u : κ) : SlicedTangle κ Coupon []
    ([(p, true), (q, σ), (r, false)] ++ ([(r, true), (s, false), (u, false)] ++
      ([(s, true), (q, !σ), (t, false)] ++ [(u, true), (t, true), (p, false)]))) :=
  (blockCups σ p q r s t u).comp
    ((((passDiagram (u, true) true [(s, true), (q, !σ), (t, false)]).whiskerRight
      [(t, true), (p, false)]).whiskerLeft [(r, true), (s, false), (u, false)]).whiskerLeft
        [(p, true), (q, σ), (r, false)])

/-- The block of a positively oriented tetrahedron with edge colours `a = e₀₁`, `b = e₀₂`,
`c = e₁₂`, `d = e₂₃`, `e = e₁₃`, `f = e₀₃`: the bundles of the faces `2`, `1`, `3`, `0`. -/
def positiveBlock (a b c d e f : κ) : SlicedTangle κ Coupon []
    (bundle e f a ++ (dualBundle d f b ++ (dualBundle c b a ++ bundle d e c))) :=
  tetrahedronBlock true e a f b c d

/-- The block of a negatively oriented tetrahedron with the same edge colours: the bundles of the
faces `2`, `0`, `3`, `1`. -/
def negativeBlock (a b c d e f : κ) : SlicedTangle κ Coupon []
    (dualBundle e f a ++ (dualBundle d e c ++ (bundle c b a ++ bundle d f b))) :=
  tetrahedronBlock false f a e c b d

end Canon.ChainMail
