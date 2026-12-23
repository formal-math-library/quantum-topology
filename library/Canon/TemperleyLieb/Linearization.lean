/-
The linearization functor from the Temperley–Lieb category of flat tangles to the linear
Temperley–Lieb category.
-/
import Canon.TemperleyLieb.Linear
import Canon.PlanarAlgebra.FlatTangleCategory
import Canon.Lemmas.TemperleyLieb.SliceStack

/-!
# The linearization functor

A flat tangle may contain circles. Removing them leaves a crossingless diagram, and the
linearization functor `lin` sends the tangle to that crossingless diagram times `q + q⁻¹` to the
number of circles removed.

A flat tangle up to isotopy is a morphism of `PlanarAlgebraB.flatTangleCat`, given by a list of
cups and caps read from top to bottom. Its crossingless diagram and the number of its circles are
found by stacking the diagrams of the cups and caps one after the other and counting the loops
that close.

* `TemperleyLiebB.lin.sliceDiagram`: the crossingless diagram of one cup or cap.
* `TemperleyLiebB.lin.stackWord`: the crossingless diagram and the number of circles of a list of
  cups and caps.
* `TemperleyLiebB.lin.removeCircles`: the same for a flat tangle up to isotopy.
* `TemperleyLiebB.lin`: the functor to the linear Temperley–Lieb category `TemperleyLiebB.LTL`.
-/

namespace TemperleyLiebB

open CategoryTheory PlanarAlgebraB

open scoped LaurentPolynomial

/-- The crossingless diagram of one slice of a flat tangle, below a row of `a` end points. A cup
with `i` strings on its left is the diagram with `a - 2` bottom points and `a` top points that
joins the top points `i` and `i + 1` and carries every other top point straight down; a cap with
`i` strings on its left is the diagram with `a + 2` bottom points and `a` top points that joins
the bottom points `i` and `i + 1` and carries every other bottom point straight up. -/
def lin.sliceDiagram (a : ℕ) :
    (g : Slice NoLabel) → g.Fits false a → Diagram (a - g.top + g.bot) a
  | (i, Sum.inl false), h =>
    (((Diagram.id i).tensor (Diagram.rainbowCup 1)).tensor (Diagram.id (a - 2 - i))).cast
      (by have h' : i + 2 ≤ a := h; show i + 0 + (a - 2 - i) = a - 2 + 0; omega)
      (by have h' : i + 2 ≤ a := h; show i + (1 + 1) + (a - 2 - i) = a; omega)
  | (i, Sum.inl true), h =>
    (((Diagram.id i).tensor (Diagram.rainbowCap 1)).tensor (Diagram.id (a - i))).cast
      (by have h' : i ≤ a := h; show i + (1 + 1) + (a - i) = a - 0 + 2; omega)
      (by have h' : i ≤ a := h; show i + 0 + (a - i) = a; omega)
  | (_, Sum.inr x), _ => x.2.elim

/-- The circle-free diagram and the number of circles of a flat tangle given by its slices, read
from the top edge with `a` end points to the bottom edge with `b` end points. The empty list
gives the diagram of vertical strands and no circle. A list `g :: w` gives the diagram of `w`
stacked under the diagram of the slice `g`, and the circles of `w` together with the loops that
this stacking closes. -/
def lin.stackWord :
    (a : ℕ) → (w : List (Slice NoLabel)) → (b : ℕ) → Valid false a w b → Diagram b a × ℕ
  | a, [], _, h => ((Diagram.id a).cast h rfl, 0)
  | a, g :: w, b, h =>
    ((lin.stackWord (a - g.top + g.bot) w b h.2).1.comp (lin.sliceDiagram a g h.1),
      (lin.stackWord (a - g.top + g.bot) w b h.2).2 +
        (lin.stackWord (a - g.top + g.bot) w b h.2).1.loops (lin.sliceDiagram a g h.1))

/-- The colourings compatible with the diagram of a slice. -/
theorem lin.isRel_sliceDiagram (a : ℕ) (g : Slice NoLabel) (h : g.Fits false a) :
    IsRel (Finsupp.single (lin.sliceDiagram a g h) (1 : ℤ)) (sliceRel a g.pos g.top g.bot) := by
  rcases g with ⟨i, (_ | _) | x⟩
  · have hi : i + 2 ≤ a := h
    show IsRel (Finsupp.single (lin.sliceDiagram a (i, Sum.inl false) h) (1 : ℤ))
      (sliceRel a i 2 0)
    have h0 := ((isRel_id (k := ℤ) i).tensor (isRel_rainbowCup (k := ℤ) 1)).tensor
      (isRel_id (k := ℤ) (a - 2 - i))
    rw [tensorLin_single_single, mul_one, tensorLin_single_single, mul_one] at h0
    refine (isRel_single_cast _ _ h0).congr fun X Y => ⟨?_, ?_⟩
    · rintro ⟨⟨c1, c2⟩, c3⟩
      refine ⟨c1, fun t ht1 ht2 => ?_, fun _ => c2 0 1 rfl, fun h0 => absurd h0 (by omega)⟩
      have := c3 (t - i) (by omega)
      convert this using 2 <;> omega
    · rintro ⟨s1, s2, s3, -⟩
      refine ⟨⟨s1, fun p q hpq => ?_⟩, fun t ht => ?_⟩
      · have hpq' : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by omega
        rcases hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact s3 rfl
        · exact (s3 rfl).symm
      · have := s2 (i + t) (by omega) (by omega)
        convert this using 2 <;> omega
  · have hi : i ≤ a := h
    show IsRel (Finsupp.single (lin.sliceDiagram a (i, Sum.inl true) h) (1 : ℤ))
      (sliceRel a i 0 2)
    have h0 := ((isRel_id (k := ℤ) i).tensor (isRel_rainbowCap (k := ℤ) 1)).tensor
      (isRel_id (k := ℤ) (a - i))
    rw [tensorLin_single_single, mul_one, tensorLin_single_single, mul_one] at h0
    refine (isRel_single_cast _ _ h0).congr fun X Y => ⟨?_, ?_⟩
    · rintro ⟨⟨c1, c2⟩, c3⟩
      refine ⟨c1, fun t ht1 ht2 => ?_, fun h0 => absurd h0 (by omega), fun _ => c2 0 1 rfl⟩
      have := c3 (t - i) (by omega)
      convert this using 2 <;> omega
    · rintro ⟨s1, s2, -, s4⟩
      refine ⟨⟨s1, fun p q hpq => ?_⟩, fun t ht => ?_⟩
      · have hpq' : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by omega
        rcases hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact s4 rfl
        · exact (s4 rfl).symm
      · have := s2 (i + t) (by omega) (by omega)
        convert this using 2 <;> omega
  · exact x.2.elim

/-- Lists of slices that differ by one isotopy move have the same circle-free diagram and the
same number of circles. -/
theorem lin.stackWord_eq_of_step {a b : ℕ} {w w' : List (Slice NoLabel)}
    (hst : Step (fun _ => True) w w') (hw : Valid false a w b) (hw' : Valid false a w' b) :
    lin.stackWord a w b hw = lin.stackWord a w' b hw' :=
  stack_eq_of_step lin.sliceDiagram lin.stackWord lin.isRel_sliceDiagram (fun _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) hst hw hw'

/-- The circle removal of a flat tangle up to isotopy, with `a` end points on its top edge and `b`
on its bottom edge: the circle-free diagram that is left when the circles of the tangle are
removed, a crossingless diagram with `b` bottom points and `a` top points, and the number of the
circles removed. They are read off from any list of slices of the tangle. -/
def lin.removeCircles {a b : ℕ} (x : TangleB NoLabel false a b) : Diagram b a × ℕ :=
  Quot.lift (fun w : { w : List (Slice NoLabel) // Valid false a w b } => lin.stackWord a w.1 b w.2)
    (fun w w' h => lin.stackWord_eq_of_step h w.2 w'.2) x

/-- The circle removal of a stack of two flat tangles: the circle-free diagrams are stacked, and
the circles are those of the two tangles together with the loops that the stacking closes. -/
theorem lin.removeCircles_comp {a b c : ℕ} (x : TangleB NoLabel false a b)
    (y : TangleB NoLabel false b c) :
    lin.removeCircles (x.comp y) =
      ((lin.removeCircles y).1.comp (lin.removeCircles x).1,
        (lin.removeCircles y).2 + (lin.removeCircles x).2 +
          (lin.removeCircles y).1.loops (lin.removeCircles x).1) := by
  obtain ⟨wx⟩ := x
  obtain ⟨wy⟩ := y
  exact stack_append lin.sliceDiagram lin.stackWord (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    wx.2 wy.2

/-- Two flat tangle diagrams, each a power of the loop value times a crossingless diagram,
compose in the linear Temperley–Lieb category to the power that counts all the circles of the
stack times the crossingless diagram of the stack. -/
theorem lin.smul_single_comp {n m p : ℕ} (a : Diagram (2 * n) (2 * m))
    (b : Diagram (2 * m) (2 * p)) (i j : ℕ) (δ : ℤ[T;T⁻¹]) :
    compose δ (δ ^ i • Finsupp.single a (1 : ℤ[T;T⁻¹])) (δ ^ j • Finsupp.single b 1) =
      δ ^ (i + j + a.loops b) • Finsupp.single (a.comp b) 1 := by
  rw [map_smul, LinearMap.map_smul₂, compose_single_single, smul_smul, Finsupp.smul_single,
    Finsupp.smul_single, smul_eq_mul, smul_eq_mul, one_mul, one_mul, mul_one, pow_add, pow_add]
  congr 1
  ring

/-- The linearization functor `lin` from the Temperley–Lieb category of flat tangles to the
linear Temperley–Lieb category. It is the identity on objects. It sends a flat tangle `a` with
`i` circles to `(q + q⁻¹) ^ i` times the crossingless diagram `rm(a)` that is left when the
circles of `a` are removed.

See more: standard textbooks
Convention: the variable `q` is the variable `T` of `LaurentPolynomial ℤ`; the circle-free diagram `rm(a)` and the number of circles of `a` are the two components of `TemperleyLiebB.lin.removeCircles a`. -/
noncomputable def lin : PlanarAlgebraB.flatTangleCat ⥤ LTL where
  obj n := n
  map := fun {n m : ℕ} (a : TangleB NoLabel false (2 * m) (2 * n)) =>
    (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) ^ (lin.removeCircles a).2 •
      Finsupp.single (lin.removeCircles a).1 (1 : ℤ[T;T⁻¹])
  map_id := fun (n : ℕ) => by
    show (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) ^ 0 •
      Finsupp.single (Diagram.id (2 * n)) (1 : ℤ[T;T⁻¹]) = Finsupp.single (Diagram.id (2 * n)) 1
    rw [pow_zero, one_smul]
  map_comp := fun {n m p : ℕ} (a : TangleB NoLabel false (2 * m) (2 * n))
      (b : TangleB NoLabel false (2 * p) (2 * m)) =>
    (congrArg (fun r : Diagram (2 * n) (2 * p) × ℕ =>
        (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) ^ r.2 •
          Finsupp.single r.1 (1 : ℤ[T;T⁻¹])) (lin.removeCircles_comp b a)).trans
      (lin.smul_single_comp (lin.removeCircles a).1 (lin.removeCircles b).1
        (lin.removeCircles a).2 (lin.removeCircles b).2 _).symm

end TemperleyLiebB
