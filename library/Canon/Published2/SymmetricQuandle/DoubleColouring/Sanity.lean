/-
Tests for the colourings of oriented diagrams as colourings by the symmetric double.
-/
import Canon.Published2.SymmetricQuandle.DoubleColouring

/-!
# Tests for colourings by the symmetric double

* In the direction of the orientation an arc with the colour `x` has the colour `(x, 1)`, and so has
  a circle with the colour `x`.  The arcs of the other direction have the sign `-1`.
* For a given orientation the colourings by `X` correspond to the colourings by the double whose
  signs are given by the orientation.
* The double of a quandle with one element colours a diagram once for each of its orientations.
-/

namespace Published2.SymmetricQuandle.DoubleColouringSanity

open Quandles Diagram

variable {X : Type*} [Quandle X] {D : PD}

/-- The colours in the direction of the orientation have the sign `1`. -/
theorem colouringEquivDouble_of_out {o : D.Orientation} (Q : D.QuandleColouring o X) :
    (∀ d, o.out d = true → (colouringEquivDouble D X ⟨o, Q⟩).dart d = ⟨Q.dart d, 1⟩) ∧
      ∀ i, o.loopDir i = true → (colouringEquivDouble D X ⟨o, Q⟩).loop i = ⟨Q.loop i, 1⟩ :=
  ⟨fun _ hd => Double.ext rfl (if_pos hd), fun _ hi => Double.ext rfl (if_pos hi)⟩

/-- The colours in the opposite direction have the sign `-1`. -/
theorem colouringEquivDouble_of_not_out {o : D.Orientation} (Q : D.QuandleColouring o X)
    (d : D.Dart) (hd : o.out d = false) :
    (colouringEquivDouble D X ⟨o, Q⟩).dart d = ⟨Q.dart d, -1⟩ :=
  Double.ext rfl (if_neg (Bool.eq_false_iff.1 hd))

/-- For an orientation of the diagram, the colourings by `X` correspond to the colourings by the
double in which exactly the arcs directed by the orientation have the sign `1`. -/
theorem existsUnique_colouring (o : D.Orientation) (C : Colouring D (flip X))
    (h : ∀ d, (C.dart d).sign = 1 ↔ o.out d = true)
    (h' : ∀ i, (C.loop i).sign = 1 ↔ o.loopDir i = true) :
    ∃! Q : D.QuandleColouring o X, colouringEquivDouble D X ⟨o, Q⟩ = C := by
  obtain ⟨⟨⟨out, h1, h2, dir⟩, Q⟩, rfl⟩ := (colouringEquivDouble D X).surjective C
  have h0 (b : Bool) : (if b then (1 : ℤˣ) else -1) = 1 ↔ b = true := by cases b <;> decide
  obtain rfl : o = ⟨out, h1, h2, dir⟩ := by
    obtain ⟨out', _, _, dir'⟩ := o
    obtain rfl : out' = out := funext fun d => Bool.eq_iff_iff.2 ((h d).symm.trans (h0 _))
    obtain rfl : dir' = dir := funext fun i => Bool.eq_iff_iff.2 ((h' i).symm.trans (h0 _))
    rfl
  exact ⟨Q, rfl, fun Q' hQ' =>
    eq_of_heq (Sigma.ext_iff.1 ((colouringEquivDouble D X).injective hQ')).2⟩

/-- The double of a quandle with one element colours a diagram once for each orientation. -/
theorem numColourings_flip_of_unique [Unique X] (D : PD) :
    numColourings D (flip X) = Nat.card D.Orientation := by
  have (o : D.Orientation) : Unique (D.QuandleColouring o X) :=
    { default := ⟨fun _ => default, fun _ => default, fun _ => rfl, fun _ _ => rfl,
        fun _ => Subsingleton.elim _ _⟩
      uniq := fun _ => PD.QuandleColouring.ext (funext fun _ => Subsingleton.elim _ _)
        (funext fun _ => Subsingleton.elim _ _) }
  exact Nat.card_congr ((colouringEquivDouble D X).symm.trans (Equiv.sigmaUnique _ _))

end Published2.SymmetricQuandle.DoubleColouringSanity
