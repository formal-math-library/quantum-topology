/-
A planar algebra which is not its own dual.
-/
import Canon.PlanarAlgebra.Shaded.Witnesses.Scalar
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Planar algebras weighted by the shading

A minimum or maximum counts `1` when the region that it bends around is shaded and `-1` when that
region is unshaded.  The sum over a tangle depends only on its isotopy class and adds up under
gluing, so a non-zero real number `r` gives a planar ∗-algebra with one-dimensional spaces: a
tangle multiplies the numbers in its discs and `r` to the power of this sum.  A closed string
around a shaded region is worth `r ^ 2`, around an unshaded one `r ^ (-2)`.

## Main definitions

* `FurtherTheory.shadingWeight`: the sum over a list of slices.
* `FurtherTheory.weightedScalar`: the planar ∗-algebra.

## Main results

* `FurtherTheory.weightedScalar_isPlanarStarAlgebra`.
-/

namespace FurtherTheory

open ShadedPlanar

variable {ι κ : Type}

/-- The contribution of a slice when the far-left region has shading `s`: `1` for an extremum
around a shaded region, `-1` for one around an unshaded region, `0` for a disc. -/
def sliceWeight (s : Bool) : Slice ι → ℤ
  | Slice.min p => if shade s p then -1 else 1
  | Slice.max p => if shade s p then -1 else 1
  | Slice.disc _ _ => 0

/-- The sum of the contributions of the slices. -/
def shadingWeight (s : Bool) (w : List (Slice ι)) : ℤ :=
  (w.map (sliceWeight s)).sum

/-- The shading changes from one region to the next. -/
theorem shade_succ (s : Bool) (p : ℕ) : shade s (p + 1) = !shade s p := by
  cases s <;> simp [shade, Nat.bodd_succ]

/-- Exchanging the shading negates the contribution of a slice. -/
theorem sliceWeight_not (s : Bool) (g : Slice ι) : sliceWeight (!s) g = -sliceWeight s g := by
  have h : ∀ p, shade (!s) p = !shade s p := fun p => by cases s <;> simp [shade]
  cases g with
  | min p => simp only [sliceWeight, h]; cases shade s p <;> rfl
  | max p => simp only [sliceWeight, h]; cases shade s p <;> rfl
  | disc p i => rfl

/-- Exchanging the shading negates the weight. -/
theorem shadingWeight_not (s : Bool) (w : List (Slice ι)) :
    shadingWeight (!s) w = -shadingWeight s w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    simp only [shadingWeight, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, sliceWeight_not]
    ring

/-- A slice moved an even number of strands keeps its contribution. -/
theorem sliceWeight_setPos (s : Bool) (g : Slice ι) {p q : ℕ} (h : p.bodd = q.bodd) :
    sliceWeight s (g.setPos p) = sliceWeight s (g.setPos q) := by
  cases g <;> simp [sliceWeight, Slice.setPos, shade, h]

/-- A renamed slice moved `p` strands to the right contributes as seen from the shading there. -/
theorem sliceWeight_map_shift (s : Bool) (f : ι → κ) (p : ℕ) (g : Slice ι) :
    sliceWeight s ((g.map f).shift p) = sliceWeight (shade s p) g := by
  cases g <;> simp [sliceWeight, Slice.map, Slice.shift, Slice.setPos, Slice.pos, shade_add]

/-- The weight of a list moved `p` strands to the right. -/
theorem shadingWeight_map_shift (s : Bool) (f : ι → κ) (p : ℕ) (w : List (Slice ι)) :
    shadingWeight s (w.map fun g => (g.map f).shift p) = shadingWeight (shade s p) w := by
  simp only [shadingWeight, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun g _ => sliceWeight_map_shift s f p g)

/-- The contributions of two neighbouring bends cancel. -/
theorem bend_cancel (s : Bool) (p : ℕ) :
    (if shade s p then -1 else 1 : ℤ) + (if shade s (p + 1) then -1 else 1) = 0 := by
  rw [shade_succ]
  cases shade s p <;> rfl

/-- An even number of successive bends weighs nothing. -/
theorem sum_range_bend (s : Bool) (p k : ℕ) :
    ((List.range (2 * k)).map fun t => (if shade s (p + t) then -1 else 1 : ℤ)).sum = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := bend_cancel s (p + 2 * k)
    rw [Nat.mul_succ, List.range_succ, List.range_succ]
    simp only [List.map_append, List.sum_append, ih, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    rw [show p + (2 * k + 1) = p + 2 * k + 1 by omega]
    omega

/-- An even number of nested minima weighs nothing. -/
theorem shadingWeight_mins (s : Bool) (p k : ℕ) :
    shadingWeight s (mins p (2 * k) : List (Slice ι)) = 0 := by
  simp only [shadingWeight, mins, List.map_map]
  exact sum_range_bend s p k

/-- An even number of nested maxima weighs nothing. -/
theorem shadingWeight_maxes (s : Bool) (p k : ℕ) :
    shadingWeight s (maxes p (2 * k) : List (Slice ι)) = 0 := by
  simp only [shadingWeight, maxes, List.map_map]
  rw [List.map_reverse, List.sum_reverse]
  exact sum_range_bend s p k

/-- The weight of a concatenation. -/
theorem shadingWeight_append (s : Bool) (u v : List (Slice ι)) :
    shadingWeight s (u ++ v) = shadingWeight s u + shadingWeight s v := by
  simp [shadingWeight]

/-- The weight does not change in a move of isotopy. -/
theorem shadingWeight_step (s : Bool) {X : ι → Colour} {w w' : List (Slice ι)}
    (h : Step X w w') : shadingWeight s w = shadingWeight s w' := by
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  suffices hl : shadingWeight s l = shadingWeight s l' by
    simp only [shadingWeight_append, hl]
  rcases h with ⟨⟨p, rfl | rfl⟩, rfl⟩ | ⟨g, k, d, rfl, rfl⟩ | ⟨p, i, rfl, h⟩
  · simpa [shadingWeight, sliceWeight] using bend_cancel s p
  · simpa [shadingWeight, sliceWeight, add_comm] using bend_cancel s p
  · have e : (g.pos + g.out X + d).bodd = (g.pos + g.inp + d).bodd := by
      cases g <;> simp [Slice.inp, Slice.out, Nat.bodd_succ]
    simp only [shadingWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sliceWeight_setPos s k e]
    omega
  · rcases h with rfl | rfl <;>
    · rw [shadingWeight_append]
      have := shadingWeight_mins (ι := ι) s p (X i).2
      have h1 := shadingWeight_maxes (ι := ι) s (p + 2 * (X i).2) (X i).2
      have h2 := shadingWeight_maxes (ι := ι) s p (X i).2
      simp only [shadingWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sliceWeight] at *
      omega

/-- Weights add up under gluing. -/
theorem shadingWeight_glueWord {J : Type} {I : J → Type} {X : ∀ j, I j → Colour} {Y : J → Colour}
    (S : ∀ j, Picture (X j) (Y j)) {s : Bool} {a b : ℕ} {w : List (Slice J)}
    (h : Valid Y s a w b) :
    shadingWeight s (glueWord (fun j => (S j).word) w) = shadingWeight s w +
      ((discs w).map fun j => shadingWeight (Y j).1 (S j).word).sum := by
  induction w generalizing a with
  | nil => rfl
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    have ih := ih hw
    simp only [glueWord, List.flatMap_cons] at ih ⊢
    rw [shadingWeight_append, ih, discs_cons]
    cases g with
    | min p => simp [shadingWeight, sliceWeight, Slice.name?, add_assoc]
    | max p => simp [shadingWeight, sliceWeight, Slice.name?, add_assoc]
    | disc p j =>
      have hp : p ≤ a ∧ shade s p = (Y j).1 := hg
      rw [shadingWeight_map_shift, hp.2]
      simp [shadingWeight, sliceWeight, Slice.name?]
      ring

/-- Reflection keeps the weight. -/
theorem shadingWeight_mirrorWord {X : ι → Colour} {s : Bool} {a b : ℕ} {w : List (Slice ι)}
    (h : Valid X s a w b) (ha : a.bodd = false) :
    shadingWeight s (mirrorWord X a w) = shadingWeight s w := by
  induction w generalizing a with
  | nil => rfl
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    have hle := hg.inp_le
    have hpar : (a - g.inp + g.out X).bodd = false := by
      have h₁ : (a - g.inp + g.inp).bodd = false := by rw [Nat.sub_add_cancel hle]; exact ha
      have hin : g.inp.bodd = false := by cases g <;> simp [Slice.inp, Nat.bodd_succ]
      have hout : (g.out X).bodd = false := by cases g <;> simp [Slice.out]
      rw [Nat.bodd_add, hin] at h₁
      rw [Nat.bodd_add, hout]
      simpa using h₁
    have ih := ih hw hpar
    simp only [shadingWeight] at ih
    simp only [shadingWeight, mirrorWord, List.map_cons, List.sum_cons, ih, add_left_inj]
    have key : ∀ p, p ≤ a → shade s (a - p) = shade s p := by
      intro p hp
      have h₁ : (a - p + p).bodd = false := by rw [Nat.sub_add_cancel hp]; exact ha
      rw [Nat.bodd_add] at h₁
      simp only [shade]
      revert h₁
      cases (a - p).bodd <;> cases p.bodd <;> simp
    cases g with
    | min p => simp only [Slice.mirror, sliceWeight, key p hg]
    | max p =>
      have hp : p + 2 ≤ a := hg
      simp only [Slice.mirror, sliceWeight, key (p + 2) hp]
      simp [shade, Nat.bodd_succ]
    | disc p i => rfl

/-- The planar ∗-algebra of weight `r`: every space is `ℂ`, a tangle multiplies the numbers in
its discs and `r` to the power of its weight. -/
noncomputable def weightedScalar (r : ℝ) : Operations fun _ : Colour => ℂ where
  act {_ _ Y} T x := (r : ℂ) ^ shadingWeight Y.1 T.word * scalarOperations.act T x
  star z := (starRingEnd ℂ) z

/-- For every non-zero weight it is a planar ∗-algebra. -/
theorem weightedScalar_isPlanarStarAlgebra {r : ℝ} (hr : r ≠ 0) :
    IsPlanarStarAlgebra (weightedScalar r) where
  multilinear {ι X Y} T := by
    obtain ⟨f, hf⟩ := scalarOperations_multilinear T
    exact ⟨((r : ℂ) ^ shadingWeight Y.1 T.word) • f, fun x =>
      congrArg ((r : ℂ) ^ shadingWeight Y.1 T.word * ·) (hf x)⟩
  isotopic {ι X Y T T'} h x := by
    have hw : shadingWeight Y.1 T.word = shadingWeight Y.1 T'.word := by
      induction h with
      | rel a b hab => exact shadingWeight_step _ hab
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    show _ * _ = _ * _
    rw [hw, scalarOperations_act_isotopic h x]
  act_one {c} x := by
    show (r : ℂ) ^ (0 : ℤ) * _ = _
    rw [zpow_zero, one_mul]
    exact scalarOperations_isPlanarStarAlgebra.act_one (c := c) x
  act_relabel {ι κ X Y} T e x := by
    show (r : ℂ) ^ shadingWeight Y.1 (T.word.map fun g => (g.map e.symm).shift 0) * _ = _ * _
    rw [shadingWeight_map_shift, scalarOperations_isPlanarStarAlgebra.act_relabel T e x,
      show shade Y.1 0 = Y.1 by simp [shade]]
  act_glue {J I X Y Z} T S x := by
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
    show (r : ℂ) ^ shadingWeight Z.1 (glueWord (fun j => (S j).word) T.word) *
        scalarOperations.act (T.glue S) x = _ * ((discs T.word).map fun j =>
          (r : ℂ) ^ shadingWeight (Y j).1 (S j).word *
            scalarOperations.act (S j) fun i => x ⟨j, i⟩).prod
    rw [shadingWeight_glueWord S T.valid, scalarOperations_isPlanarStarAlgebra.act_glue T S x,
      zpow_add₀ hr', List.prod_map_mul]
    have key : ∀ (l : List J) (f : J → ℤ),
        (l.map fun j => (r : ℂ) ^ f j).prod = (r : ℂ) ^ (l.map f).sum := by
      intro l f
      induction l with
      | nil => simp
      | cons a l ih => simp [ih, zpow_add₀ hr']
    rw [key]
    show _ = _ * (_ * ((discs T.word).map _).prod)
    rw [mul_assoc]
    rfl
  star_star z := Complex.conj_conj z
  star_add := map_add _
  star_smul a z := map_mul _ a z
  act_mirror {ι X Y} T x := by
    show (r : ℂ) ^ shadingWeight Y.1 (mirrorWord X 0 T.word) * _ =
      (starRingEnd ℂ) (_ * scalarOperations.act T x)
    rw [shadingWeight_mirrorWord T.valid rfl, map_mul, map_zpow₀, Complex.conj_ofReal]
    exact congrArg _ (scalarOperations_isPlanarStarAlgebra.act_mirror T x)

end FurtherTheory
