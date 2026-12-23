/-
The action of shaded planar tangles on the Fuss–Catalan algebras by doubling every string.
-/
import Canon.PlanarAlgebra.Tangle
import Canon.TemperleyLieb.FussCatalan.Trace

/-!
# Planar tangles acting on Fuss–Catalan diagrams

In a shaded tangle every string is replaced by `k` parallel strings, coloured `0, 1, …, k - 1`
from the unshaded side, and a box with `j` strings on each edge is filled with a combination of
Fuss–Catalan diagrams on `j` blocks.  The result is a combination of Fuss–Catalan diagrams, each
closed loop being removed for the value of its colour.

* `TemperleyLiebB.FussCatalan.wordValue`: the value of a list of slices, slice by slice;
* `TemperleyLiebB.FussCatalan.tangleValue`: the value of a list of slices that describes a
  tangle with `n` end points on each edge.
-/

namespace TemperleyLiebB.FussCatalan

open PlanarAlgebraB

universe u

variable {k : ℕ} [NeZero k]

/-- In a tangle with unshaded left side the region with `i` strings on its left is unshaded
exactly for even `i`. -/
theorem even_of_shade_eq_false : ∀ {i : ℕ}, shade false i = false → Even i
  | 0, _ => ⟨0, rfl⟩
  | 1, h => Bool.noConfusion h
  | i + 2, h => by
    have h' : shade false i = false := by simpa [shade] using h
    exact (even_of_shade_eq_false h').add ⟨1, rfl⟩

/-- A string with both ends on the upper side, doubled, between `i` and `q` blocks of vertical
strands: the diagram respects the colouring. -/
theorem isColoured_insertArcs (i q : ℕ) :
    (((Diagram.id (i * k)).tensor (Diagram.rainbowCup k)).tensor (Diagram.id q)).IsColoured
      (colour k) := by
  refine ((Diagram.isColoured_id _ _).tensor ?_ fun _ => rfl).tensor
    (Diagram.isColoured_id _ _) fun t => ?_
  · rintro (t | t)
    · exact t.elim0
    · show colour k (i * k + (Fin.rev t : Fin (k + k))) = colour k (i * k + t)
      rw [Fin.val_rev]
      have h1 : (i + 1) * k = i * k + k := Nat.succ_mul i k
      rcases Nat.lt_or_ge (t : ℕ) k with h | h
      · rw [show i * k + (k + k - (t + 1)) = (i + 1) * k + (k - 1 - t) by omega,
          ← colour_mirror (by omega) (by omega : k - 1 - (t : ℕ) < k)]
        congr 1; omega
      · rw [show i * k + (k + k - (t + 1)) = (i + 1) * k - 1 - (t - k) by omega,
          colour_mirror (by omega) (by omega : (t : ℕ) - k < k)]
        congr 1; omega
  · have per : ∀ u, colour k (k + k + u) = colour k u := fun u => by
      rw [← Nat.two_mul]; exact colour_add_mul_of_even even_two u
    rcases Nat.even_or_odd i with hi | hi
    · rw [Nat.add_assoc, colour_add_mul_of_even hi, per, Nat.add_zero,
        colour_add_mul_of_even hi]
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by obtain ⟨m, rfl⟩ := hi; omega⟩
      have hi' : Even i' := by simpa [Nat.odd_add_one] using hi
      rw [show (i' + 1) * k + (k + k) + t = i' * k + (k + k + (k + t)) by ring,
        colour_add_mul_of_even hi', per, ← colour_add_mul_of_even hi' (k + t)]
      congr 1; ring

variable {K : Type u} [CommRing K] (a : Fin k → K)

/-- The value of one slice below a row of `c` end points: nested arcs for a cup or a cap, and
the label of a box placed among vertical strands. -/
noncomputable def sliceValue : (g : Slice fun j => FussCatalan K a j) → (c : ℕ) →
    g.Fits false c →
      (ColouredDiagram (colour k) ((c - g.top + g.bot) * k) (c * k) →₀ K)
  | (i, Sum.inl false), c, h =>
    have h' : i + 2 ≤ c := h
    Finsupp.single (ColouredDiagram.cast (m := i * k + 0 + (c - 2 - i) * k)
      (n := i * k + (k + k) + (c - 2 - i) * k)
      (by rw [Nat.add_zero, ← Nat.add_mul]; congr 1; show i + (c - 2 - i) = c - 2 + 0; omega)
      (by rw [← Nat.two_mul, ← Nat.add_mul, ← Nat.add_mul]; congr 1; omega)
      ⟨_, isColoured_insertArcs i _⟩) 1
  | (i, Sum.inl true), c, h =>
    have h' : i ≤ c := h
    Finsupp.single (ColouredDiagram.flip (ColouredDiagram.cast (m := i * k + 0 + (c - i) * k)
      (n := i * k + (k + k) + (c - i) * k)
      (by rw [Nat.add_zero, ← Nat.add_mul]; congr 1; omega)
      (by rw [← Nat.two_mul, ← Nat.add_mul, ← Nat.add_mul]; congr 1; show i + 2 + (c - i) = c - 0 + 2; omega)
      ⟨_, isColoured_insertArcs i _⟩)) 1
  | (i, Sum.inr ⟨j, x⟩), c, h =>
    have h' : i + j ≤ c ∧ shade false i = false := h
    Finsupp.mapDomain
      (fun D : ColouredDiagram (colour k) (j * k) (j * k) =>
        ColouredDiagram.cast (m := i * k + j * k + (c - i - j) * k)
          (n := i * k + j * k + (c - i - j) * k)
          (by rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; show i + j + (c - i - j) = c - j + j;
              omega)
          (by rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega)
          ⟨((Diagram.id (i * k)).tensor D.1).tensor (Diagram.id ((c - i - j) * k)),
            ((Diagram.isColoured_id _ _).tensor (fun y => by
              have e : (fun t => colour k (i * k + t)) = colour k :=
                funext fun t => colour_add_mul_of_even (even_of_shade_eq_false h'.2) t
              rw [e]; exact D.2 y) fun _ => rfl).tensor (Diagram.isColoured_id _ _) fun _ => rfl⟩)
      (x : ColouredDiagram (colour k) (j * k) (j * k) →₀ K)

/-- The value of a list of slices read from the top, from `c` end points on the upper edge to
`b` on the lower one: the composite of the values of the slices. -/
noncomputable def wordValue : (w : List (Slice fun j => FussCatalan K a j)) → (c b : ℕ) →
    Valid false c w b → (ColouredDiagram (colour k) (b * k) (c * k) →₀ K)
  | [], _, _, h =>
    Finsupp.single (ColouredDiagram.cast (congrArg (· * k) (h : _ = _)) rfl
      (ColouredDiagram.id (colour k) _)) 1
  | g :: w, c, b, h =>
    colouredCompose (colour k) a (wordValue w _ b h.2) (sliceValue a g c h.1)

/-- The action of a labelled planar tangle on the Fuss–Catalan algebras, read from a list of
slices for the tangle: every string is replaced by one string of each colour, the first colour
on the unshaded side, every box is filled with its label, and each closed loop of colour `i` is
removed for a factor `a i`.

See more: standard textbooks
Convention: the tangle has its unshaded region on the left, boxes have it there too; the doubling of two colours is Bisch–Jones's; given on lists of slices, and it depends only on the tangle up to isotopy; stacking tangles multiplies values, and a tangle inside a tangle may be replaced by a box of its value. -/
noncomputable def tangleValue {n : ℕ} (w : List (Slice fun j => FussCatalan K a j))
    (h : Valid false n w n) : FussCatalan K a n :=
  wordValue a w n n h

end TemperleyLiebB.FussCatalan
