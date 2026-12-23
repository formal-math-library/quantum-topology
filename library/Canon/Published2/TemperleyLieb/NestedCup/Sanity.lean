/-
Tests for nested cups and caps.
-/
import Canon.Lemmas.TemperleyLieb.Pivotal
import Canon.Published2.PlanarDiagram
import Canon.Published2.TemperleyLieb.NestedCup

/-!
# Tests for nested cups and caps

* One nested arc is a cup; two nested arcs are not two cups side by side.
* The nested cup and the nested cap with `n` arcs make `n` its own dual, and form `n` circles.
-/

namespace Published2.NestedCupSanity

open TemperleyLiebB TemperleyLieb CategoryTheory

universe u

variable {k : Type u} [CommRing k] {δ : k}

/-- Value: the nested cup with one arc is the cup. -/
theorem nestedCup_one :
    nestedCup δ 1 = (Finsupp.single PlanarDiagram.cup 1 : Diagram 0 2 →₀ k) := by
  have h : Diagram.rainbowCup 1 = PlanarDiagram.cup := by decide
  exact congrArg (fun D => (Finsupp.single D 1 : Diagram 0 2 →₀ k)) h

/-- Property: the nested cup and the nested cap with `n` arcs make the object `n` of the
Temperley–Lieb category its own dual. -/
theorem exists_exactPairing (n : ℕ) :
    ∃ p : ExactPairing (TLCat.obj k δ n) (TLCat.obj k δ n),
      p.coevaluation' = nestedCup δ n ∧ p.evaluation' = nestedCap δ n :=
  ⟨TLCat.exactPairing n, rfl, rfl⟩

/-- Value: a nested cup and a nested cap with `n` arcs form `n` circles. -/
theorem nestedCup_comp_nestedCap (n : ℕ) : nestedCup δ n ≫ nestedCap δ n = δ ^ n • 𝟙 _ := by
  obtain ⟨e, he, hn⟩ := exists_rainbow_closure_right δ (Diagram.id n)
  have h : (Diagram.id n).tensor (Diagram.id n) = Diagram.id (n + n) :=
    Subtype.ext (tensorPartner_idPartner n n)
  rw [tensorLin_single_single, h, mul_one, compose_id_left] at he
  have hw (U : Fin n → Bool) : colMatrix Bool (Diagram.id n).1 U U = 1 := by
    refine if_pos ?_
    rintro (i | i) <;> rfl
  simp only [hw, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, smul_eq_mul, mul_one] at hn
  rw [Nat.pow_right_injective le_rfl hn] at he
  exact he

/-- Non-example: the nested cup with two arcs is not the diagram of two cups side by side. -/
theorem nestedCup_two_ne [Nontrivial k] : nestedCup δ 2 ≠
    (Finsupp.single (PlanarDiagram.cup.tensor PlanarDiagram.cup) 1 : Diagram 0 4 →₀ k) := by
  intro h
  have h' := Finsupp.single_left_injective (one_ne_zero (α := k)) h
  revert h'
  decide

end Published2.NestedCupSanity
