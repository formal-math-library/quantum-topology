/-
Tests for colourings of unoriented link diagrams by symmetric quandles.
-/
import Canon.Published2.SymmetricQuandle.Colouring
import Canon.Lemmas.Links2.SymmetricQuandle.UnderRule
import Canon.Diagram.FoxColouring
import Canon.Diagram.Witnesses.Standard

/-!
# Tests for colourings by symmetric quandles

* For every orientation of the diagram the colourings by a symmetric quandle `X` are the colourings
  of the oriented diagram by the quandle `X`: each arc has the colour of its direction.
* The colourings by the dihedral quandle with the identity are the Fox colourings.
* An unlink of `k` circles has `|X| ^ k` colourings, and the diagram of the unknot with one crossing
  has `|X|`, whatever the involution is.
* A circle has infinitely many colourings by an infinite quandle, and these count as `0`.
-/

namespace Published2.SymmetricQuandle.ColouringSanity

open Quandles Diagram Diagram.Example

variable {X : Type*} [Quandle X]

/-- For every orientation of the diagram the colourings by a quandle `X` with a good involution are
the colourings of the oriented diagram by `X`: each arc has the colour of its direction. -/
theorem exists_equiv_quandleColouring (ρ : GoodInvolution X) (D : PD) (o : D.Orientation) :
    ∃ e : Colouring D ρ ≃ D.QuandleColouring o X, ∀ C,
      (∀ d, (e C).dart d = if o.out d then C.dart d else ρ (C.dart d)) ∧
        ∀ i, (e C).loop i = if o.loopDir i then C.loop i else ρ (C.loop i) := by
  have hρ (b : Bool) (x : X) :
      (if b then (if b then x else ρ x) else ρ (if b then x else ρ x)) = x := by
    cases b
    exacts [ρ.involutive x, rfl]
  have hnot (b : Bool) (x : X) :
      (if (!b) = true then ρ x else ρ (ρ x)) = if b then x else ρ x := by
    cases b
    exacts [rfl, ρ.involutive x]
  have hnot' (b : Bool) (x : X) :
      (if (!b) = true then x else ρ x) = ρ (if b then x else ρ x) := by
    cases b
    exacts [(ρ.involutive x).symm, rfl]
  let e : Colouring D ρ ≃ D.QuandleColouring o X :=
    { toFun := fun C =>
        have hover (d) (hd : D.isOver d = true) :
            (if o.out (D.opp d) then C.dart (D.opp d) else ρ (C.dart (D.opp d))) =
              if o.out d then C.dart d else ρ (C.dart d) := by
          rw [o.out_opp, C.dart_over d hd, hnot]
        { dart := fun d => if o.out d then C.dart d else ρ (C.dart d)
          loop := fun i => if o.loopDir i then C.loop i else ρ (C.loop i)
          dart_edge := fun d => by rw [o.out_edge, C.dart_edge, hnot]
          dart_opp := hover
          dart_act := (under_rule_iff o
              (f := fun d => if o.out d then C.dart d else ρ (C.dart d)) hover).2 fun d hd => by
            have h (y x : X) : ρ y ◃⁻¹ x = y ◃ x := by rw [← ρ.act_map, ρ.involutive]
            rw [o.out_opp, C.dart_under d hd, hnot]
            cases o.out d <;> cases o.out (D.rot d) <;> simp [ρ.map_act, h] }
      invFun := fun Q =>
        { dart := fun d => if o.out d then Q.dart d else ρ (Q.dart d)
          loop := fun i => if o.loopDir i then Q.loop i else ρ (Q.loop i)
          dart_edge := fun d => by rw [o.out_edge, Q.dart_edge, hnot']
          dart_over := fun d hd => by rw [o.out_opp, Q.dart_opp d hd, hnot']
          dart_under := fun d hd => by
            have h (y x : X) : ρ (y ◃⁻¹ x) = y ◃⁻¹ ρ x := by
              rw [← ρ.act_map, ρ.map_act, ρ.act_map]
            rw [o.out_opp, (under_rule_iff o Q.dart_opp).1 Q.dart_act d hd]
            cases o.out d <;> cases o.out (D.rot d) <;>
              simp [ρ.map_act, ρ.act_map, ρ.involutive _, h] }
      left_inv := fun C => Colouring.ext (funext fun d => hρ ..) (funext fun i => hρ ..)
      right_inv := fun Q => PD.QuandleColouring.ext (funext fun d => hρ ..) (funext fun i => hρ ..) }
  exact ⟨e, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩

/-- The colourings by the dihedral quandle with the identity are the Fox colourings. -/
theorem exists_equiv_foxColouring (n : ℕ) (ρ : GoodInvolution (Quandle.Dihedral n))
    (hρ : ∀ x, ρ x = x) (D : PD) :
    ∃ e : Colouring D ρ ≃ D.FoxColouring n, ∀ C, (∀ d, (e C).dart d = C.dart d) ∧
      ∀ i, (e C).loop i = C.loop i :=
  ⟨{ toFun := fun C => ⟨C.dart, C.loop, fun d => (C.dart_edge d).trans (hρ _),
        fun d hd => (C.dart_over d hd).trans (hρ _), fun d hd =>
          (eq_sub_iff_add_eq' (G := ZMod n)).1 ((C.dart_under d hd).trans (hρ _))⟩
     invFun := fun F => ⟨F.dart, F.loop, fun d => (F.dart_edge d).trans (hρ _).symm,
        fun d hd => (F.dart_opp d hd).trans (hρ _).symm, fun d hd =>
          (eq_sub_of_add_eq' (F.dart_add d hd)).trans (hρ _).symm⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩

/-- An unlink of `k` circles has `|X| ^ k` colourings. -/
theorem numColourings_unlink (ρ : GoodInvolution X) (k : ℕ) :
    numColourings (unlink k) ρ = Nat.card X ^ k := by
  let e : Colouring (unlink k) ρ ≃ (Fin k → X) :=
    { toFun := Colouring.loop
      invFun := fun f => ⟨fun d => d.1.elim0, f, fun d => d.1.elim0, fun d => d.1.elim0,
        fun d => d.1.elim0⟩
      left_inv := fun _ => Colouring.ext (funext fun d => d.1.elim0) rfl
      right_inv := fun _ => rfl }
  rw [numColourings, Nat.card_congr e, Nat.card_fun, Nat.card_fin]

/-- The circle has infinitely many colourings by an infinite quandle, which count as `0`. -/
theorem numColourings_unknot_of_infinite [Infinite X] (ρ : GoodInvolution X) :
    numColourings unknot ρ = 0 := by
  rw [unknot, numColourings_unlink, Nat.card_eq_zero_of_infinite, pow_one]

/-- The diagram of the unknot with one crossing has as many colourings as `X` has elements. -/
theorem numColourings_kink (ρ : GoodInvolution X) : numColourings kink ρ = Nat.card X := by
  let e : Colouring kink ρ ≃ X :=
    { toFun := fun C => C.dart ((0 : Fin 1), 1)
      invFun := fun x => ⟨fun d => if d.2 = 1 ∨ d.2 = 2 then x else ρ x, fun i => i.elim0,
        fun d => by
          obtain ⟨c, i⟩ := d
          fin_cases c; fin_cases i
          exacts [(ρ.involutive x).symm, rfl, rfl, (ρ.involutive x).symm],
        fun d hd => by
          obtain ⟨c, i⟩ := d
          fin_cases c; fin_cases i
          exacts [Bool.noConfusion hd, rfl, Bool.noConfusion hd, (ρ.involutive x).symm],
        fun d hd => by
          obtain ⟨c, i⟩ := d
          fin_cases c; fin_cases i
          · change x = ρ (x ◃ ρ x)
            rw [← ρ.map_act, Quandle.fix, ρ.involutive]
          · exact Bool.noConfusion hd
          · change ρ x = ρ (ρ x ◃ x)
            rw [ρ.act_map, Quandle.fix_inv]
          · exact Bool.noConfusion hd⟩
      left_inv := fun C => Colouring.ext (funext fun d => by
        have h0 : C.dart ((0 : Fin 1), 0) = ρ (C.dart ((0 : Fin 1), 1)) := C.dart_edge ((0 : Fin 1), 1)
        have h3 : C.dart ((0 : Fin 1), 3) = ρ (C.dart ((0 : Fin 1), 1)) := C.dart_over ((0 : Fin 1), 1) rfl
        have h2 : C.dart ((0 : Fin 1), 2) = ρ (C.dart ((0 : Fin 1), 3)) := C.dart_edge ((0 : Fin 1), 3)
        rw [h3, ρ.involutive] at h2
        obtain ⟨c, i⟩ := d
        fin_cases c; fin_cases i
        exacts [h0.symm, rfl, h2.symm, h3.symm]) (funext fun i => i.elim0)
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

end Published2.SymmetricQuandle.ColouringSanity
