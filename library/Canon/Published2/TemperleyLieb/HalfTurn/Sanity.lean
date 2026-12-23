/-
Tests for the half turn of Temperley–Lieb diagrams.
-/
import Canon.Published2.TemperleyLieb.HalfTurn
import Canon.Lemmas.TemperleyLieb.Bend
import Canon.Lemmas.TemperleyLieb.LoopSign
import Canon.Lemmas.TemperleyLieb.Pivotal

/-!
# Tests for the half turn of a Temperley–Lieb diagram

Where the ends of an arc go, the half turn of the identity, of the cup, of the generators and of
an asymmetric diagram, the laws for composition and juxtaposition, the half turn as the composite
of the two reflections, and its agreement with the dual of a morphism of the Temperley–Lieb
category.
-/

namespace Published2.TemperleyLieb.Sanity

open TemperleyLiebB CategoryTheory MonoidalCategory

variable {l m n m' n' : ℕ}

/-! ### Diagrams -/

/-- Two bottom points are joined exactly when the corresponding top points, counted from the
right, are joined after the half turn. -/
theorem halfTurn_bottom_bottom (D : Diagram m n) (i j : Fin m) :
    (halfTurn D).1 (Sum.inr i.rev) = Sum.inr j.rev ↔ D.1 (Sum.inl i) = Sum.inl j := by
  change rotEquiv m n (D.1 (Sum.inl i.rev.rev)) = rotEquiv m n (Sum.inl j) ↔ _
  rw [Fin.rev_rev, (rotEquiv m n).injective.eq_iff]

/-- A bottom point is joined to a top point exactly when, after the half turn, the corresponding
top point is joined to the corresponding bottom point. -/
theorem halfTurn_bottom_top (D : Diagram m n) (i : Fin m) (j : Fin n) :
    (halfTurn D).1 (Sum.inr i.rev) = Sum.inl j.rev ↔ D.1 (Sum.inl i) = Sum.inr j := by
  change rotEquiv m n (D.1 (Sum.inl i.rev.rev)) = rotEquiv m n (Sum.inr j) ↔ _
  rw [Fin.rev_rev, (rotEquiv m n).injective.eq_iff]

/-- Two top points are joined exactly when the corresponding bottom points, counted from the
right, are joined after the half turn. -/
theorem halfTurn_top_top (D : Diagram m n) (i j : Fin n) :
    (halfTurn D).1 (Sum.inl i.rev) = Sum.inl j.rev ↔ D.1 (Sum.inr i) = Sum.inr j := by
  change rotEquiv m n (D.1 (Sum.inr i.rev.rev)) = rotEquiv m n (Sum.inr j) ↔ _
  rw [Fin.rev_rev, (rotEquiv m n).injective.eq_iff]

/-- Two half turns are a full turn, which changes nothing. -/
theorem halfTurn_halfTurn (D : Diagram m n) : halfTurn (halfTurn D) = D :=
  D.rot_rot

/-- The half turn is the reflection in a vertical line followed by the reflection in a horizontal
line. -/
theorem halfTurn_eq_flip_mirrorCast (D : Diagram m n) :
    halfTurn D = (D.mirrorCast rfl rfl).flip := by
  have key : ∀ (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n) (x : Fin n ⊕ Fin m),
      rotPartner f x = flipPartner (mirrorCast rfl rfl f) x := by
    intro f x
    have h : ∀ y : Fin m ⊕ Fin n, rotEquiv m n y = Sum.swap (mirrorEquiv rfl rfl y) := by
      rintro (i | j) <;> rfl
    have h' : rotEquiv n m x = mirrorEquiv rfl rfl (Sum.swap x) := by
      rcases x with i | j <;> rfl
    rw [rotPartner, flipPartner, mirrorCast_rfl_apply, h, h']
  exact Subtype.ext (funext (key D.1))

/-- The half turn of vertical strands: vertical strands. -/
theorem halfTurn_id (n : ℕ) : halfTurn (Diagram.id n) = Diagram.id n := by
  rw [halfTurn_eq_flip_mirrorCast, Diagram.mirrorCast_id, Diagram.flip_id]

/-- The half turn of two stacked diagrams: the upper one, turned, lies below the lower one,
turned. -/
theorem halfTurn_comp (a : Diagram l m) (b : Diagram m n) :
    halfTurn (a.comp b) = (halfTurn b).comp (halfTurn a) := by
  simp only [halfTurn_eq_flip_mirrorCast]
  rw [← Diagram.mirrorCast_comp rfl rfl rfl, Diagram.flip_comp]

/-- The turned diagrams close as many loops as the diagrams. -/
theorem loops_halfTurn (a : Diagram l m) (b : Diagram m n) :
    (halfTurn b).loops (halfTurn a) = a.loops b := by
  simp only [halfTurn_eq_flip_mirrorCast]
  rw [Diagram.loops_flip, Diagram.mirrorCast_loops]

/-- The half turn of the cup is the cap: two bottom points joined by an arc. -/
theorem halfTurn_cup : (halfTurn Diagram.cup).1 (Sum.inl 0) = Sum.inl 1 := by
  decide

/-- The half turn of the generator that joins the points `i` and `i + 1` from the left is the
generator that joins the points `i` and `i + 1` from the right. -/
theorem halfTurn_cupCap (i : ℕ) (h : i + 1 < n) :
    halfTurn (Diagram.cupCap i h) = Diagram.cupCap (n - 2 - i) (by omega) := by
  rw [halfTurn_eq_flip_mirrorCast, Diagram.mirrorCast_cupCap, Diagram.flip_cupCap]

/-- The diagram with three bottom points and one top point that joins the first two bottom
points. -/
def leftArc : Diagram 3 1 :=
  ⟨fun x => Sum.elim ![Sum.inl 1, Sum.inl 0, Sum.inr 0] (fun _ => Sum.inl 2) x, by decide⟩

/-- Turned by a half turn, it joins the last two of three top points, where its reflection in a
horizontal line joins the first two. -/
theorem halfTurn_leftArc :
    (halfTurn leftArc).1 (Sum.inr 1) = Sum.inr 2 ∧ (halfTurn leftArc).1 (Sum.inl 0) = Sum.inr 0 ∧
      leftArc.flip.1 (Sum.inr 0) = Sum.inr 1 := by
  decide

/-! ### Linear combinations of diagrams -/

variable {k : Type*} [CommRing k]

/-- The coefficient of a diagram is that of the turned diagram in the combination. -/
theorem halfTurnLin_apply (f : Diagram m n →₀ k) (D : Diagram n m) :
    halfTurnLin f D = f (halfTurn D) := by
  have h : Function.Injective (halfTurn : Diagram m n → Diagram n m) :=
    Function.LeftInverse.injective halfTurn_halfTurn
  have := Finsupp.mapDomain_apply h f (halfTurn D)
  rwa [halfTurn_halfTurn] at this

/-- The first of the two generators on three strands becomes the second. -/
theorem halfTurnLin_generator :
    halfTurnLin (Finsupp.single (Diagram.cupCap (n := 3) 0 (by decide)) (1 : ℤ)) =
      Finsupp.single (Diagram.cupCap 1 (by decide)) 1 := by
  rw [halfTurnLin, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, halfTurn_cupCap]

/-- The half turn of a combination, turned again, is the combination. -/
theorem halfTurnLin_halfTurnLin (f : Diagram m n →₀ k) : halfTurnLin (halfTurnLin f) = f := by
  ext D
  rw [halfTurnLin_apply, halfTurnLin_apply, halfTurn_halfTurn]

/-- The half turn reverses the order of composition. -/
theorem halfTurnLin_compose (δ : k) (f : Diagram l m →₀ k) (g : Diagram m n →₀ k) :
    halfTurnLin (compose δ f g) = compose δ (halfTurnLin g) (halfTurnLin f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
  | single a r =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => simp [h₁, h₂]
    | single b s =>
      simp only [compose_single_single, halfTurnLin, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, halfTurn_comp, loops_halfTurn]
      rw [mul_comm r s]

/-- In the Temperley–Lieb category the half turn of a morphism is its dual, for the duality in
which every object is its own dual through nested arcs. -/
theorem halfTurnLin_eq_rightAdjointMate {k : Type} [CommRing k] {δ : k}
    (f : TLCat.obj k δ m ⟶ TLCat.obj k δ n) :
    (fᘁ : ((TLCat.obj k δ n)ᘁ : TLCat k δ) ⟶ ((TLCat.obj k δ m)ᘁ : TLCat k δ)) = halfTurnLin f :=
  TLCat.rightAdjointMate_eq_rotLin f

end Published2.TemperleyLieb.Sanity
