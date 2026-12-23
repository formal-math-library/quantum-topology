/-
The graph planar algebra on tangles with half of the points of every disc on its bottom edge.
-/
import Canon.PlanarAlgebra.GraphPlanarAlgebra
import Canon.PlanarAlgebra.Shaded.Subfactor

/-!
# Standard forms with half of the points below

V. F. R. Jones and D. Penneys let a tangle act on the loops of a bipartite graph through another
standard form: every disc, the output disc included, has one half of its points on its top edge and
the other half on its bottom edge, and its distinguished interval is its left edge.  Here these
standard forms and their state sum are written out.

## Main definitions

* `BipartiteMultigraph.HalfPicture`: tangles in this standard form.
* `BipartiteMultigraph.HalfPicture.turnUp`, `BipartiteMultigraph.HalfPicture.ofPicture`: the same
  tangle with all points on top edges, and back.
* `BipartiteMultigraph.halfAct`: their action, a sum over states in which every extremum contributes
  the square root of the weight of the vertex inside over that of the vertex outside.
* `BipartiteMultigraph.halfPlanarAlgebra`: the graph planar algebra with this action.
-/

universe u

open ShadedPlanar
open scoped ComplexConjugate

namespace BipartiteMultigraph

variable {ι : Type}

/-- The slices of `w`, read upwards, fit one above the other, starting from `a` strands and ending
with `b`, when a disc with `2 * n` points has `n` of them on its bottom edge and `n` on its top
edge. -/
def HalfValid (X : ι → Colour) (s : Bool) : ℕ → List (Slice ι) → ℕ → Prop
  | a, [], b => a = b
  | a, Slice.min p :: w, b => p ≤ a ∧ HalfValid X s (a + 2) w b
  | a, Slice.max p :: w, b => p + 2 ≤ a ∧ HalfValid X s (a - 2) w b
  | a, Slice.disc p i :: w, b =>
    (p + (X i).2 ≤ a ∧ shade s p = (X i).1) ∧ HalfValid X s a w b

/-- A tangle in the standard form with half of the points of every disc on its bottom edge: the
strands enter from the lower half of the output disc and leave through its upper half. -/
structure HalfPicture (X : ι → Colour) (Y : Colour) : Type where
  /-- The slices, read upwards. -/
  word : List (Slice ι)
  valid : HalfValid X Y.1 Y.2 word Y.2
  nodup : (discs word).Nodup
  mem : ∀ i, i ∈ discs word

/-! ### From half of the points below to all points above -/

/-- The slices with the strands on the bottom edge of every disc led up on its right: the disc gets
all its points on top, and its last points are joined to the strands which come from below. -/
def turnUp (X : ι → Colour) (w : List (Slice ι)) : List (Slice ι) :=
  w.flatMap fun
    | Slice.min p => [Slice.min p]
    | Slice.max p => [Slice.max p]
    | Slice.disc p i => Slice.disc p i :: maxes (p + (X i).2) (X i).2

theorem valid_turnUp {X : ι → Colour} {s : Bool} {a b : ℕ} {w : List (Slice ι)}
    (h : HalfValid X s a w b) (r : ℕ) : Valid X s (a + r) (turnUp X w) (b + r) := by
  induction w generalizing a with
  | nil => exact congrArg (· + r) h
  | cons g w ih =>
    cases g with
    | min p =>
      have h1 := ih h.2
      rw [show a + 2 + r = a + r - 0 + 2 by omega] at h1
      exact ⟨Nat.le_add_right_of_le h.1, h1⟩
    | max p =>
      have h1 := ih h.2
      have h2 : p + 2 ≤ a := h.1
      rw [show a - 2 + r = a + r - 2 + 0 by omega] at h1
      exact ⟨Nat.le_add_right_of_le h2, h1⟩
    | disc p i =>
      have h2 : p + (X i).2 ≤ a + r := Nat.le_add_right_of_le h.1.1
      exact ⟨⟨Nat.le_of_add_right_le h2, h.1.2⟩, (valid_maxes X s h2 _).append (ih h.2)⟩

theorem discs_turnUp (X : ι → Colour) (w : List (Slice ι)) : discs (turnUp X w) = discs w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [turnUp, List.flatMap_cons, discs_append, ← turnUp, ih]
    cases g with
    | min p => rfl
    | max p => rfl
    | disc p i => simp [discs_cons, discs_maxes, Slice.name?]

/-- The same tangle with all points of every disc on its top edge: the lower strands of the input
discs and of the output disc are led up on the right. -/
def HalfPicture.turnUp {X : ι → Colour} {Y : Colour} (T : HalfPicture X Y) : Picture X Y where
  word := mins 0 Y.2 ++ BipartiteMultigraph.turnUp X T.word
  valid := by
    have h := valid_mins X Y.1 (Nat.le_refl 0) Y.2
    rw [Nat.zero_add, Nat.two_mul] at h
    rw [Nat.two_mul]
    exact h.append (valid_turnUp T.valid Y.2)
  nodup := by simpa [discs_append, discs_mins, discs_turnUp] using T.nodup
  mem i := by simpa [discs_append, discs_mins, discs_turnUp] using T.mem i

/-! ### From all points above to half of the points below -/

/-- The slices with the second half of the strands of every disc led down on its right and to its
bottom edge. -/
def turnDown (X : ι → Colour) (w : List (Slice ι)) : List (Slice ι) :=
  w.flatMap fun
    | Slice.min p => [Slice.min p]
    | Slice.max p => [Slice.max p]
    | Slice.disc p i => mins p (X i).2 ++ [Slice.disc p i]

section

variable {X : ι → Colour} {s : Bool} {a b c p : ℕ} {w w' : List (Slice ι)}

theorem HalfValid.append (h : HalfValid X s a w b) (h' : HalfValid X s b w' c) :
    HalfValid X s a (w ++ w') c := by
  induction w generalizing a with
  | nil => exact Eq.symm (show a = b from h) ▸ h'
  | cons g w ih => cases g <;> exact ⟨h.1, ih h.2⟩

theorem halfValid_mins (h : p ≤ a) (n : ℕ) : HalfValid X s a (mins p n) (a + 2 * n) := by
  induction n generalizing p a with
  | zero => rfl
  | succ n ih =>
    rw [mins_succ, show a + 2 * (n + 1) = a + 2 + 2 * n by omega]
    exact ⟨h, ih (by omega)⟩

theorem halfValid_maxes (h : p ≤ a) (n : ℕ) : HalfValid X s (a + 2 * n) (maxes p n) a := by
  induction n generalizing p a with
  | zero => rfl
  | succ n ih =>
    rw [maxes_succ, show a + 2 * (n + 1) = a + 2 + 2 * n by omega]
    exact (ih (by omega)).append ⟨by omega, rfl⟩

theorem halfValid_turnDown (h : Valid X s a w b) (r : ℕ) :
    HalfValid X s (a + r) (turnDown X w) (b + r) := by
  induction w generalizing a with
  | nil => exact congrArg (· + r) h
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    refine HalfValid.append (b := a - g.inp + g.out X + r) ?_ (ih hw)
    cases g with
    | min p => exact ⟨Nat.le_add_right_of_le hg, show a + r + 2 = a - 0 + 2 + r by omega⟩
    | max p =>
      have h2 : p + 2 ≤ a := hg
      exact ⟨Nat.le_add_right_of_le h2, show a + r - 2 = a - 2 + 0 + r by omega⟩
    | disc p i =>
      have h2 : p ≤ a := hg.1
      exact (halfValid_mins (by omega) _).append ⟨⟨by omega, hg.2⟩,
        show a + r + 2 * (X i).2 = a - 0 + 2 * (X i).2 + r by omega⟩

theorem discs_turnDown (X : ι → Colour) (w : List (Slice ι)) :
    discs (turnDown X w) = discs w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [turnDown, List.flatMap_cons, discs_append, ← turnDown, ih]
    cases g with
    | min p => rfl
    | max p => rfl
    | disc p i => simp [discs_append, discs_cons, discs_mins, discs_nil, Slice.name?]

end

/-- A tangle with all points above, redrawn with half of the points of every disc below: the last
strands of the input discs and of the output disc are led down on the right. -/
def HalfPicture.ofPicture {X : ι → Colour} {Y : Colour} (T : Picture X Y) : HalfPicture X Y where
  word := turnDown X T.word ++ maxes Y.2 Y.2
  valid := by
    have h := halfValid_turnDown T.valid Y.2
    rw [Nat.zero_add, Nat.add_comm] at h
    exact h.append (halfValid_maxes le_rfl Y.2)
  nodup := by simpa [discs_append, discs_maxes, discs_turnDown] using T.nodup
  mem i := by simpa [discs_append, discs_maxes, discs_turnDown] using T.mem i

/-! ### The action -/

variable {V : Type u} (G : BipartiteMultigraph V) [Fintype V] (lam : V → ℝ)

/-- The sum of `f` over the edge paths with `n` edges which start at `v`. -/
def pathSum : ℕ → V → (List G.Dart → ℂ) → ℂ
  | 0, _, f => f []
  | n + 1, v, f => ∑ e : Σ w : V, Fin (G.adj v w), pathSum n e.1 fun β => f (⟨v, e.1, e.2⟩ :: β)

variable {G} {X : ι → Colour} (x : ∀ i, G.Loop (X i) → ℂ)

/-- The effect of one slice on the sums of weights `Ψ` of partial states.  A disc sums over the
edges `β` on the strands of its bottom edge, with the value of its argument on the loop read
clockwise from its left edge: along its top edge, then back along `β`. -/
noncomputable def halfStep (g : Slice ι) (Ψ : G.Row → ℂ) (r : G.Row) : ℂ :=
  match g with
  | Slice.disc p i =>
    G.pathSum (X i).2 (vertexAt r p) fun β =>
      extend (x i) (vertexAt r p, (r.2.drop p).take (X i).2 ++ β.reverse.map Dart.rev) *
        Ψ (r.1, r.2.take p ++ β ++ r.2.drop (p + (X i).2))
  | g => sliceStep lam x g Ψ r

open Classical in
/-- The action of a tangle in this standard form on functions on loops.  The value at a loop `l` is
the sum over the states which have `l` on the output disc: its first half on the top edge and its
second half, run through backwards, on the bottom edge. -/
noncomputable def halfAct {Y : Colour} (T : HalfPicture X Y) (l : G.Loop Y) : ℂ :=
  T.word.foldl (fun Ψ g => halfStep lam x g Ψ)
    (fun r => if r = (l.1.1, (l.1.2.drop Y.2).reverse.map Dart.rev) then 1 else 0)
    (l.1.1, l.1.2.take Y.2)

variable (G) in
/-- The graph planar algebra with this action, and the adjoint which conjugates the values and
reverses the loops. -/
noncomputable def halfPlanarAlgebra : Operations fun c => G.Loop c → ℂ where
  act T x := halfAct lam x (HalfPicture.ofPicture T)
  star f l := conj (f l.reverse)

/-- A function on loops, multiplied at every loop by the square root of the weight of its base over
that of its middle vertex. -/
noncomputable def rescale {c : Colour} (f : G.Loop c → ℂ) (l : G.Loop c) : ℂ :=
  Real.sqrt (lam l.1.1 / lam (vertexAt l.1 c.2)) * f l

end BipartiteMultigraph
