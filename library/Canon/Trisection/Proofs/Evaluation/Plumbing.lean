/-
Links plumbed at finitely many handles.
-/
import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Trisection.Proofs.Algebra.HandleCode

/-!
# Plumbed links

A link is plumbed at handles when each handle has a chart of the plane, with a level, in whose
unit square all double points of the projection lie, one strand below the level and one above.
Below it the strands run across the first axis, above it across the second one.  Such links are
what curves on a standard Heegaard surface look like: the band of a handle is below, its arch
above.

At every handle the first colour crosses the strands below along the first axis in the negative
direction, and at a dual handle the second colour crosses those above along the second axis in
the positive direction.  At a dotted handle the second colour runs parallel to the first, after
it in the positive direction of the second axis.

## Main definitions

* `HandleCalculus.PlumbingCharts`: charts and levels of finitely many handles.
* `HandleCalculus.IsPlumbed`: a link is plumbed in them.
* `HandleCalculus.IsPlumbedReading`: data in handle form are read from a plumbed link.
-/

noncomputable section

open Set
open scoped ContDiff

namespace HandleCalculus

open Canon.Link (planeCross)

/-- A linear map of the plane multiplies the cross product by that of its values at the axes. -/
theorem planeCross_map (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) (a b : ℝ × ℝ) :
    planeCross (A a) (A b) = planeCross (A (1, 0)) (A (0, 1)) * planeCross a b := by
  have h : ∀ z : ℝ × ℝ, A z = z.1 • A (1, 0) + z.2 • A (0, 1) := fun z => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  rw [h a, h b]
  simp only [planeCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The open square of half side `r` about the origin. -/
def openSquare (r : ℝ) : Set (ℝ × ℝ) := Ioo (-r) r ×ˢ Ioo (-r) r

/-- The closed square of half side `r` about the origin. -/
def closedSquare (r : ℝ) : Set (ℝ × ℝ) := Icc (-r) r ×ˢ Icc (-r) r

/-- Charts of the plane at `n` handles, each defined on the square of half side three and keeping
the orientation, those of the squares of half side two disjoint, with a level and a depth below
it. -/
structure PlumbingCharts (n : ℕ) where
  /-- The charts. -/
  map : Fin n → ℝ × ℝ → ℝ × ℝ
  /-- Their inverses. -/
  inv : Fin n → ℝ × ℝ → ℝ × ℝ
  /-- The levels. -/
  level : Fin n → ℝ
  /-- The depths. -/
  depth : Fin n → ℝ
  depth_pos : ∀ i, 0 < depth i
  contDiff_map : ∀ i, ContDiff ℝ ∞ (map i)
  isOpen_image : ∀ i, IsOpen (map i '' openSquare 3)
  contDiffOn_inv : ∀ i, ContDiffOn ℝ ∞ (inv i) (map i '' openSquare 3)
  inv_map : ∀ i, ∀ q ∈ openSquare 3, inv i (map i q) = q
  det_pos : ∀ i, ∀ q ∈ openSquare 3,
    0 < planeCross (fderiv ℝ (map i) q (1, 0)) (fderiv ℝ (map i) q (0, 1))
  disjoint : Pairwise fun i i' =>
    Disjoint (map i '' closedSquare 2) (map i' '' closedSquare 2)

namespace PlumbingCharts

variable {n : ℕ} (P : PlumbingCharts n)

/-- The coordinates at a handle of the shadow of a point of space. -/
def coord (i : Fin n) (x : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ := P.inv i (x 0, x 1)

/-- The points over the square of half side `r` at a handle. -/
def over (i : Fin n) (r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (x 0, x 1) ∈ P.map i '' closedSquare r}

/-- The arc of the first colour: below the level on the first axis of the unit square. -/
def alphaArc (i : Fin n) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x ∈ P.over i 1 ∧ (P.coord i x).2 = 0 ∧ x 2 < P.level i}

/-- The arc of the second colour: above the level on the second axis of the unit square. -/
def betaArc (i : Fin n) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x ∈ P.over i 1 ∧ (P.coord i x).1 = 0 ∧ P.level i < x 2}

end PlumbingCharts

/-- The link `M` is plumbed in the charts `P`: over the square of half side two of a handle no
point is at the level and the points below are above the depth; those below meet the middle strip
of the second coordinate inside the unit square, those above the middle strip of the first one;
the corners hold points of one kind only; and the double points of the shadow lie over the unit
squares, one strand below the level and one above it. -/
structure IsPlumbed {n : ℕ} (P : PlumbingCharts n) (M : Canon.Link) : Prop where
  /-- The shadow is immersed. -/
  immersed : ∀ j t, deriv (M.shadow j) t ≠ 0
  /-- No point over a square is at its level. -/
  level_ne : ∀ i j t, M.curve j t ∈ P.over i 2 → M.curve j t 2 ≠ P.level i
  /-- The points below the level are above the depth. -/
  depth_lt : ∀ i j t, M.curve j t ∈ P.over i 2 → M.curve j t 2 < P.level i →
    P.level i - P.depth i < M.curve j t 2
  /-- Points below in the middle strip are in the unit square. -/
  below_strip : ∀ i j t, M.curve j t ∈ P.over i 2 → M.curve j t 2 < P.level i →
    |(P.coord i (M.curve j t)).2| ≤ 1 → |(P.coord i (M.curve j t)).1| < 1
  /-- Points above in the middle strip are in the unit square. -/
  above_strip : ∀ i j t, M.curve j t ∈ P.over i 2 → P.level i < M.curve j t 2 →
    |(P.coord i (M.curve j t)).1| ≤ 1 → |(P.coord i (M.curve j t)).2| < 1
  /-- The corners hold points of one kind only. -/
  corner : ∀ i, ∃ below : Bool, ∀ j t, M.curve j t ∈ P.over i 2 →
    1 < |(P.coord i (M.curve j t)).1| → 1 < |(P.coord i (M.curve j t)).2| →
      (M.curve j t 2 < P.level i ↔ below = true)
  /-- The double points lie over the unit squares, one strand on either side of the level. -/
  double : ∀ j j' t t', M.shadow j t = M.shadow j' t' → ¬(j = j' ∧ ∃ z : ℤ, t' = t + z) →
    ∃ i, M.curve j t ∈ P.over i 1 ∧
      (M.curve j t 2 < P.level i ↔ P.level i < M.curve j' t' 2)

variable {p q : ℕ}

/-- The meetings of data in handle form. -/
abbrev HandleForm.Meet {g : ℕ} (F : HandleForm p q g) : Type :=
  ((Σ i, Fin (F.n i)) ⊕ (Σ i, Fin (F.m i))) ⊕ (Σ i, Fin (F.r i))

/-- The handle of a dual pair among all handles. -/
abbrev dualHandle (i : Fin p) : Fin (p + q) := Fin.castAdd q i

/-- The handle of a dotted pair among all handles. -/
abbrev dottedHandle (i : Fin q) : Fin (p + q) := Fin.natAdd p i

/-- The data `F`, with the component and parameter of every meeting, are read from the link `M`
plumbed in the charts `P` at `p` dual and `q` dotted handles, in this order. -/
structure IsPlumbedReading (P : PlumbingCharts (p + q)) (M : Canon.Link)
    (F : HandleForm p q M.numComponents) (place : F.Meet → Fin M.numComponents × ℝ) : Prop where
  /-- The link is plumbed. -/
  isPlumbed : IsPlumbed P M
  /-- The parameters lie in one period. -/
  place_mem : ∀ x, (place x).2 ∈ Ico (0 : ℝ) 1
  /-- Different meetings are at different places. -/
  injective : Function.Injective place
  /-- The meetings are all the points on the arcs. -/
  exists_iff : ∀ j, ∀ t ∈ Ico (0 : ℝ) 1, (∃ x, place x = (j, t)) ↔
    (∃ i, M.curve j t ∈ P.alphaArc i) ∨ ∃ i : Fin p, M.curve j t ∈ P.betaArc (dualHandle i)
  /-- The meetings with the first colour at a dual handle. -/
  mem_alpha : ∀ a : Σ i, Fin (F.n i),
    M.curve (place (.inl (.inl a))).1 (place (.inl (.inl a))).2 ∈ P.alphaArc (dualHandle a.1)
  /-- The meetings with the second colour at a dual handle. -/
  mem_beta : ∀ b : Σ i, Fin (F.m i),
    M.curve (place (.inl (.inr b))).1 (place (.inl (.inr b))).2 ∈ P.betaArc (dualHandle b.1)
  /-- The strands through a dotted handle. -/
  mem_dotted : ∀ w : Σ i, Fin (F.r i),
    M.curve (place (.inr w)).1 (place (.inr w)).2 ∈ P.alphaArc (dottedHandle w.1)
  /-- They are listed along the first colour. -/
  alpha_lt : ∀ i, StrictAnti fun l => (P.coord (dualHandle i)
    (M.curve (place (.inl (.inl ⟨i, l⟩))).1 (place (.inl (.inl ⟨i, l⟩))).2)).1
  /-- They are listed along the second colour. -/
  beta_lt : ∀ i, StrictMono fun l => (P.coord (dualHandle i)
    (M.curve (place (.inl (.inr ⟨i, l⟩))).1 (place (.inl (.inr ⟨i, l⟩))).2)).2
  /-- The strands through a dotted handle are listed along the first colour. -/
  dotted_lt : ∀ i, StrictAnti fun l => (P.coord (dottedHandle i)
    (M.curve (place (.inr ⟨i, l⟩)).1 (place (.inr ⟨i, l⟩)).2)).1
  /-- The signs at the first colour. -/
  signA_eq_one : ∀ a, F.signA a = 1 ↔
    0 < (deriv (fun t => P.coord (dualHandle a.1) (M.curve (place (.inl (.inl a))).1 t))
      (place (.inl (.inl a))).2).2
  /-- The signs at the second colour. -/
  signB_eq_one : ∀ b, F.signB b = 1 ↔
    (deriv (fun t => P.coord (dualHandle b.1) (M.curve (place (.inl (.inr b))).1 t))
      (place (.inl (.inr b))).2).1 < 0
  /-- The signs at the dotted handles. -/
  signW_eq_one : ∀ w, F.signW w = 1 ↔
    0 < (deriv (fun t => P.coord (dottedHandle w.1) (M.curve (place (.inr w)).1 t))
      (place (.inr w)).2).2
  /-- The second colour of a dotted handle comes after the first. -/
  alphaFirst_eq : ∀ i, F.alphaFirst i = true
  /-- The link is transversal to the arcs of the first colour. -/
  transverse_alpha : ∀ j t i, M.curve j t ∈ P.alphaArc i →
    (deriv (fun s => P.coord i (M.curve j s)) t).2 ≠ 0
  /-- The link is transversal to the arcs above, also at the dotted handles. -/
  transverse_beta : ∀ j t i, M.curve j t ∈ P.betaArc i →
    (deriv (fun s => P.coord i (M.curve j s)) t).1 ≠ 0
  /-- Every curve lists its meetings in the order of the parameters. -/
  meets_sorted : ∀ j, (F.meets j).Pairwise fun x y => (place x).2 < (place y).2
  /-- Every curve lists exactly its meetings. -/
  mem_meets : ∀ j x, x ∈ F.meets j ↔ (place x).1 = j

end HandleCalculus
