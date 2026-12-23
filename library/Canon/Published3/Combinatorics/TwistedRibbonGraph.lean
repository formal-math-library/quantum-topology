/-
Ribbon graphs with half-twisted edges, and local switching.
-/
import Canon.Combinatorics.RibbonGraph

/-!
# Ribbon graphs with half-twisted edges

A graph in a closed surface that need not be orientable is described by a signed rotation system
(an embedding scheme): at every vertex a cyclic order of the ends of edges, and for every edge a
sign.  A neighbourhood of the graph is a union of discs, one for each vertex, joined by bands, one
for each edge.  The cyclic order orients the disc of a vertex, and the sign tells whether the band
of an edge is flat for the orientations of the discs at its two ends or has a half twist.  Reversing
the orientation of some of the discs gives another description of the same surface: this is a local
switching.

## Main definitions

* `Published3.Combinatorics.TwistedRibbonGraph V H`: a ribbon graph with half-twisted edges, with
  vertices `V` and half-edges `H`.
* `Published3.Combinatorics.TwistedRibbonGraph.switch G S`: the local switching of `G` at the
  vertices in `S`.
-/

namespace Published3.Combinatorics

variable {V H : Type*} [Finite V] [Finite H]

/-- A ribbon graph with half-twisted edges (a signed rotation system, or embedding scheme): a
ribbon graph in which some edges are marked as half-twisted.  It stands for the surface made of an
oriented disc for every vertex and a band for every edge: the cyclic order at a vertex is the order
of the ends of the bands on the boundary of its disc, and a band is flat, so that the orientations
of the discs at its two ends agree along it, or has a half twist, so that they do not.

See more: standard textbooks
Convention: the mark is `true` for a half-twisted edge, the sign `-1` of a signed rotation system. -/
structure TwistedRibbonGraph (V H : Type*) [Finite V] [Finite H] extends
    _root_.Combinatorics.RibbonGraph V H where
  /-- The edge with the end `h` is half-twisted. -/
  twisted : H → Bool
  twisted_flip : ∀ h, twisted (flip h) = twisted h

namespace TwistedRibbonGraph

variable (G : TwistedRibbonGraph V H) (S : V → Bool)

/-- The half-edge before `h` in the cyclic order lies at the same vertex. -/
theorem vert_next_symm (h : H) : G.vert (G.next.symm h) = G.vert h := by
  rw [← G.vert_next, Equiv.apply_symm_apply]

/-- The successor map of the half-edges when the cyclic orders at the vertices in `S` are
reversed. -/
def switchNext : Equiv.Perm H where
  toFun h := if S (G.vert h) then G.next.symm h else G.next h
  invFun h := if S (G.vert h) then G.next h else G.next.symm h
  left_inv h := by
    by_cases hS : S (G.vert h) <;> simp [hS, G.vert_next_symm, G.vert_next]
  right_inv h := by
    by_cases hS : S (G.vert h) <;> simp [hS, G.vert_next_symm, G.vert_next]

/-- Repeated use of the new successor map runs through the cyclic order backwards at the vertices
in `S` and forwards at the others. -/
theorem switchNext_pow_apply (n : ℕ) (h : H) :
    (G.switchNext S ^ n) h =
      if S (G.vert h) then (G.next.symm ^ n) h else (G.next ^ n) h := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ, pow_succ, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply]
    by_cases hS : S (G.vert h) <;> simp [switchNext, hS, G.vert_next_symm, G.vert_next]

/-- The local switching of a ribbon graph with half-twisted edges at the set `S` of vertices: the
discs of the vertices in `S` get the opposite orientation.  So the cyclic order at these vertices is
reversed, and an edge changes between flat and half-twisted when exactly one of its two ends lies at
a vertex in `S`.

See more: standard textbooks -/
def switch : TwistedRibbonGraph V H where
  vert := G.vert
  flip := G.flip
  flip_flip := G.flip_flip
  flip_ne := G.flip_ne
  next := G.switchNext S
  vert_next h := by
    by_cases hS : S (G.vert h) <;> simp [switchNext, hS, G.vert_next_symm, G.vert_next]
  exists_pow_next_eq h h' hh := by
    by_cases hS : S (G.vert h)
    · obtain ⟨n, hn⟩ := G.exists_pow_next_eq h' h hh.symm
      refine ⟨n, ?_⟩
      rw [switchNext_pow_apply, if_pos hS, ← hn, ← Equiv.Perm.mul_apply]
      simp [← Equiv.Perm.inv_def]
    · obtain ⟨n, hn⟩ := G.exists_pow_next_eq h h' hh
      exact ⟨n, by rw [switchNext_pow_apply, if_neg hS, hn]⟩
  twisted h := xor (G.twisted h) (xor (S (G.vert h)) (S (G.vert (G.flip h))))
  twisted_flip h := by rw [G.twisted_flip, G.flip_flip, Bool.xor_comm (S (G.vert h))]

end TwistedRibbonGraph

end Published3.Combinatorics
