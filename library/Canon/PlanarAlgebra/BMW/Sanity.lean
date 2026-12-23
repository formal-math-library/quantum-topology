/-
Tests for the labels and relations of the planar algebra BMW.
-/
import Canon.PlanarAlgebra.BMW
import Canon.PlanarAlgebra.Presented
import Canon.Lemmas.PlanarAlgebra.AnnularOps
import Canon.Lemmas.BMWPlanar.QuarterTurn
import Canon.Lemmas.PlanarAlgebra.EmptyTangle
import Mathlib.Data.Rat.Cast.CharZero
import Canon.Lemmas.PlanarAlgebra.TensorEval
import Canon.Lemmas.BMWPlanar.Main
import Canon.Lemmas.BMWPlanar.ClosedString
import Canon.Lemmas.BMWPlanar.RelationsAlone
import Canon.Lemmas.BMWPlanar.SingleLabel
import Mathlib.Tactic.Abel
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Tests for the labels and relations of BMW

The main example is the Kauffman bracket: colouring strings by two colours, with the crossing
`A • id + A⁻¹ • (cup above cap)`, gives a tensor model in which all relations of BMW hold for
`a = -A³` and `x = A + A⁻¹`.  It is written out over the integers modulo 17 with `A = 3`, where
`A⁻¹ = 6`, `a = 7`, `a⁻¹ = 5`, `x = 9` and a closed string has the value `6`.

The parameter `x` is any scalar.  At `A = 4` modulo 17, where `A² = -1`, the same model has
`a = 4` and `x = A + A⁻¹ = 0`, and all relations hold with `x = 0`; there `Q = -R`.  In the
planar algebra presented with `x = 0` the sum `R + Q` vanishes and, closing it, `a + a⁻¹`
vanishes on one string, so that over a field this algebra is zero unless `a² = -1`.

The later sections read the relations in the planar algebra that they present: there `R` and `Q`
are inverse to each other, `R + Q` is `x` times the sum of the unit and the cup above the cap,
the closures of `R` and of `Q` around the right are `a` and `a⁻¹`, `Q` and `R` with their two
lower end points joined are `a` and `a⁻¹`, by the half turn of relation (i) the same holds with
their two upper end points joined, and a closed string beside a string, on either side, is
`(a + a⁻¹) / x - 1` times the string.  No relation is about closed
tangles, so the relations alone say nothing about a closed string in size 0; its value is forced
as soon as the closed networks embed in the algebra on one string, as they do in a planar algebra
of the source, and every other value makes that algebra zero.  With this value beside the
relations the planar algebra is the one of the source: its algebras are the
Birman–Murakami–Wenzl algebras, of dimension `1 · 3 · 5 ⋯ (2 n - 1)`, and its closed networks
are the multiples of the empty one.
-/

namespace PlanarAlgebraB

namespace BMW

/-! ### Labels -/

/-- A box with two end points above and two below is labelled `R` or `Q`. -/
theorem label_eq_R_or_Q (l : Label 2) : l = Label.R ∨ l = Label.Q := by
  cases l
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The two labels are different. -/
theorem label_R_ne_Q : Label.R ≠ Label.Q := by
  decide

/-- Boxes of any other size carry no label. -/
theorem label_isEmpty (k : ℕ) (h : k ≠ 2) : IsEmpty (Label k) :=
  ⟨fun l => by cases l <;> exact h rfl⟩

/-- The words `[R]` and `[Q]` are 2-tangles, and not 1-tangles or 3-tangles with a string on
the left. -/
theorem label_words_valid :
    Valid false 2 [Slice.box 0 Label.R] 2 ∧ Valid false 2 [Slice.box 0 Label.Q] 2 ∧
      ¬ Valid false 1 [Slice.box 0 Label.R] 1 ∧ ¬ Valid false 3 [Slice.box 1 Label.Q] 3 := by
  decide

/-! ### The Kauffman bracket model -/

/-- The cup of the bracket model at `A = 3` modulo 17. -/
def bracketCup (a b : Fin 2) : ZMod 17 :=
  if a = 0 ∧ b = 1 then 3 else if a = 1 ∧ b = 0 then -6 else 0

/-- The cap of the bracket model at `A = 3` modulo 17: the inverse matrix of the cup. -/
def bracketCap (a b : Fin 2) : ZMod 17 :=
  if a = 0 ∧ b = 1 then -3 else if a = 1 ∧ b = 0 then 6 else 0

/-- The Kauffman bracket model at `A = 3` modulo 17: `R` is `A • id + A⁻¹ • (cup above cap)`
and `Q` is `A⁻¹ • id + A • (cup above cap)`. -/
def bracket : TensorData Label (Fin 2) (ZMod 17) where
  cup := bracketCup
  cap := bracketCap
  box := fun k l α β =>
    match k, l, α, β with
    | _, Label.R, α, β => 3 * (if α 0 = β 0 ∧ α 1 = β 1 then 1 else 0) +
        6 * (bracketCup (α 0) (α 1) * bracketCap (β 0) (β 1))
    | _, Label.Q, α, β => 6 * (if α 0 = β 0 ∧ α 1 = β 1 then 1 else 0) +
        3 * (bracketCup (α 0) (α 1) * bracketCap (β 0) (β 1))

/-- The parameter `a = -A³ = 7` of the bracket model, with inverse `5`. -/
def bracketA : (ZMod 17)ˣ :=
  ⟨7, 5, by decide, by decide⟩

/-- The parameter `x = A + A⁻¹ = 9` of the bracket model, with inverse `2`. -/
def bracketX : (ZMod 17)ˣ :=
  ⟨9, 2, by decide, by decide⟩

/-- The cup of the bracket model at `A = 4` modulo 17, where `A² = -1` and `A⁻¹ = 13`. -/
def bracketCupI (a b : Fin 2) : ZMod 17 :=
  if a = 0 ∧ b = 1 then 4 else if a = 1 ∧ b = 0 then -13 else 0

/-- The cap of the bracket model at `A = 4` modulo 17: the inverse matrix of the cup. -/
def bracketCapI (a b : Fin 2) : ZMod 17 :=
  if a = 0 ∧ b = 1 then -4 else if a = 1 ∧ b = 0 then 13 else 0

/-- The Kauffman bracket model at `A = 4` modulo 17: `R` is `A • id + A⁻¹ • (cup above cap)`
and `Q` is `A⁻¹ • id + A • (cup above cap)`.  Here `A + A⁻¹ = 0`. -/
def bracketI : TensorData Label (Fin 2) (ZMod 17) where
  cup := bracketCupI
  cap := bracketCapI
  box := fun k l α β =>
    match k, l, α, β with
    | _, Label.R, α, β => 4 * (if α 0 = β 0 ∧ α 1 = β 1 then 1 else 0) +
        13 * (bracketCupI (α 0) (α 1) * bracketCapI (β 0) (β 1))
    | _, Label.Q, α, β => 13 * (if α 0 = β 0 ∧ α 1 = β 1 then 1 else 0) +
        4 * (bracketCupI (α 0) (α 1) * bracketCapI (β 0) (β 1))

/-- The parameter `a = -A³ = 4` of the bracket model at `A = 4`, with inverse `13`. -/
def bracketAI : (ZMod 17)ˣ :=
  ⟨4, 13, by decide, by decide⟩

/-- In the bracket model the cup and the cap are inverse matrices, so zigzags are straight. -/
theorem bracket_snake : ∀ a c : Fin 2,
    (∑ b, bracketCap a b * bracketCup b c = if a = c then 1 else 0) ∧
      (∑ b, bracketCup a b * bracketCap b c = if a = c then 1 else 0) := by
  decide

/-! ### The relations -/

/-- The sizes of the relations: (i) and (ii) are about 2-boxes, (iii) about single strings,
(iv) about three strings and (v) about 2-boxes.  No relation is about closed tangles. -/
theorem relationList_sizes {K : Type*} [CommRing K] (a : Kˣ) (x : K) :
    (relationList a x).map Prod.fst = [2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2] :=
  rfl

/-- Every word of every relation is a tangle of the size of its relation. -/
theorem relationList_valid :
    ∀ p ∈ relationList bracketA bracketX, ∀ cw ∈ p.2, Valid false p.1 cw.2 p.1 := by
  decide

/-- For all parameters, every word of every relation is a tangle of the size of its relation,
made of cups, caps and the boxes `R` and `Q` on two strings: no term of a relation is lost when
the relation is formed. -/
theorem relationList_valid_of_parameters {K : Type*} [CommRing K] (a : Kˣ) (x : K) :
    ∀ p ∈ relationList a x, ∀ cw ∈ p.2, Valid false p.1 cw.2 p.1 := by
  have key : ∀ q ∈ (relationList a x).map (fun p => (p.1, p.2.map Prod.snd)),
      ∀ w ∈ q.2, Valid false q.1 w q.1 := by
    rw [show (relationList a x).map (fun p => (p.1, p.2.map Prod.snd)) =
      (relationList bracketA bracketX).map (fun p => (p.1, p.2.map Prod.snd)) from rfl]
    decide
  intro p hp cw hcw
  exact key (p.1, p.2.map Prod.snd) (List.mem_map_of_mem hp) cw.2 (List.mem_map_of_mem hcw)

/-- All relations of BMW hold in the Kauffman bracket model. -/
theorem relations_hold_in_bracket :
    ∀ p ∈ relationList bracketA bracketX, vanishes bracket [0, 1] p.1 p.2 = true := by
  decide

/-- With the wrong parameter `x` the relations fail in the bracket model. -/
theorem relations_fail_for_wrong_x :
    ¬ ∀ p ∈ relationList bracketA bracketA, vanishes bracket [0, 1] p.1 p.2 = true := by
  decide

/-- With `a` replaced by its inverse the relations fail in the bracket model. -/
theorem relations_fail_for_inverse_a :
    ¬ ∀ p ∈ relationList bracketA⁻¹ bracketX, vanishes bracket [0, 1] p.1 p.2 = true := by
  decide

/-- Relation (iii) in the bracket model, where `a = 7` and `a⁻¹ = 5`: `Q` with its two lower end
points joined is `7` times a string, `R` with its two lower end points joined is `5` times a
string, and not the other way round; the same holds for the two upper end points. -/
theorem lower_joined_in_bracket :
    vanishes bracket [0, 1] 1
        [(1, [Slice.cap 1, Slice.box 0 Label.Q, Slice.cup 0]), (-7, [])] = true ∧
      vanishes bracket [0, 1] 1
        [(1, [Slice.cap 1, Slice.box 0 Label.R, Slice.cup 0]), (-5, [])] = true ∧
      vanishes bracket [0, 1] 1
        [(1, [Slice.cap 1, Slice.box 0 Label.Q, Slice.cup 0]), (-5, [])] = false ∧
      vanishes bracket [0, 1] 1
        [(1, [Slice.cap 1, Slice.box 0 Label.R, Slice.cup 0]), (-7, [])] = false ∧
      vanishes bracket [0, 1] 1
        [(1, [Slice.cap 0, Slice.box 0 Label.Q, Slice.cup 1]), (-7, [])] = true ∧
      vanishes bracket [0, 1] 1
        [(1, [Slice.cap 0, Slice.box 0 Label.R, Slice.cup 1]), (-5, [])] = true := by
  decide

/-- Relation (iii) for the two upper end points, in the bracket model: `Q` with its two upper
end points joined is `7` times a string and `R` with its two upper end points joined is `5`
times a string, as in `lower_joined_in_bracket`, and not the other way round. -/
theorem upper_joined_in_bracket :
    vanishes bracket [0, 1] 1
        [(1, [Slice.cap 0, Slice.box 0 Label.Q, Slice.cup 1]), (-7, [])] = true ∧
      vanishes bracket [0, 1] 1
        [(1, [Slice.cap 0, Slice.box 0 Label.R, Slice.cup 1]), (-5, [])] = true ∧
      vanishes bracket [0, 1] 1
        [(1, [Slice.cap 0, Slice.box 0 Label.Q, Slice.cup 1]), (-5, [])] = false ∧
      vanishes bracket [0, 1] 1
        [(1, [Slice.cap 0, Slice.box 0 Label.R, Slice.cup 1]), (-7, [])] = false := by
  decide

/-- The parameter `x` need not be invertible: in the Kauffman bracket model at `A = 4` modulo
17, where `A² = -1`, all relations of BMW hold with `a = -A³ = 4` and `x = A + A⁻¹ = 0`. -/
theorem relations_hold_in_bracketI :
    ∀ p ∈ relationList bracketAI (0 : ZMod 17), vanishes bracketI [0, 1] p.1 p.2 = true := by
  decide

/-- In the model with `x = 0` the sum `R + Q` vanishes, while `R` itself and `R - Q` do not. -/
theorem bracketI_R_add_Q :
    vanishes bracketI [0, 1] 2 [(1, [Slice.box 0 Label.R]), (1, [Slice.box 0 Label.Q])] = true ∧
      vanishes bracketI [0, 1] 2 [(1, [Slice.box 0 Label.R])] = false ∧
        vanishes bracketI [0, 1] 2
          [(1, [Slice.box 0 Label.R]), (-1, [Slice.box 0 Label.Q])] = false := by
  decide

/-- The value of `x` matters at zero as well: with `x = 0` the relations fail in the model at
`A = 3`, where `x = 9`, and with `x = 9` they fail in the model at `A = 4`. -/
theorem relations_fail_for_zero_x :
    (¬ ∀ p ∈ relationList bracketA (0 : ZMod 17), vanishes bracket [0, 1] p.1 p.2 = true) ∧
      ¬ ∀ p ∈ relationList bracketAI (9 : ZMod 17), vanishes bracketI [0, 1] p.1 p.2 = true := by
  decide

/-- In the bracket model `R` and `Q` are different, so the relations do not force `R = Q`. -/
theorem bracket_R_ne_Q :
    vanishes bracket [0, 1] 2 [(1, [Slice.box 0 Label.R]), (-1, [Slice.box 0 Label.Q])] =
      false := by
  decide

/-- The relations form a finite set. -/
theorem relations_finite {K : Type*} [CommRing K] (a : Kˣ) (x : K) : (relations a x).Finite := by
  refine ((relationList a x).finite_toSet.image fun p =>
    (⟨p.1, combination p.1 p.2⟩ : Σ j : ℕ, MonoidAlgebra K (TangleB Label false j j))).subset ?_
  rintro r ⟨p, hp, rfl⟩
  exact ⟨p, hp, rfl⟩

/-- Relation (v) as it is printed: `R + Q - x • 1 - x • (cup above cap)` is a relation. -/
theorem skein_mem_relations {K : Type*} [CommRing K] (a : Kˣ) (x : K) :
    (⟨2, MonoidAlgebra.single (TangleB.ofWord [Slice.box 0 Label.R] (by decide)) 1 +
        (MonoidAlgebra.single (TangleB.ofWord [Slice.box 0 Label.Q] (by decide)) 1 +
          (MonoidAlgebra.single (TangleB.ofWord [] (by decide)) (-x) +
            MonoidAlgebra.single (TangleB.ofWord cupCap (by decide)) (-x)))⟩ :
      Σ j : ℕ, MonoidAlgebra K (TangleB Label false j j)) ∈ relations a x := by
  refine ⟨(2, [(1, [Slice.box 0 Label.R]), (1, [Slice.box 0 Label.Q]), (-x, []),
    (-x, cupCap)]), by simp [relationList], ?_⟩
  have h1 : Valid false 2 [Slice.box 0 Label.R] 2 := by decide
  have h2 : Valid false 2 [Slice.box 0 Label.Q] 2 := by decide
  have h3 : Valid false 2 ([] : List (Slice Label)) 2 := by decide
  have h4 : Valid false 2 cupCap 2 := by decide
  simp only [combination, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dif_pos h1,
    dif_pos h2, dif_pos h3, dif_pos h4, add_zero]

/-! ### Placing a label on two strings -/

/-- The slices of placed labels are tangles on any number of strings that contains the two
strings. -/
theorem placeWord_valid :
    Valid false 2 (placeWord Label.R 0) 2 ∧ Valid false 3 (placeWord Label.R 1) 3 ∧
      Valid false 4 (placeWord Label.Q 2) 4 ∧ Valid false 5 (placeWord Label.Q 3) 5 ∧
        Valid false 6 (placeWord Label.R 3) 6 := by
  decide

/-- A label cannot be placed on strings that are not there. -/
theorem placeWord_not_valid :
    ¬ Valid false 2 (placeWord Label.R 1) 2 ∧ ¬ Valid false 4 (placeWord Label.Q 3) 4 := by
  decide

/-- On the first two of two strings a placed label is the tangle with that box alone. -/
theorem place_zero (l : Label 2) :
    place l 2 0 = TangleB.ofWord [Slice.box 0 l] (by cases l <;> decide) := by
  cases l <;> exact dif_pos _

/-- On the strings 1 and 2 of three strings the box is turned: a cap on its right, the box on
the last two strings, a cup on its left. -/
theorem place_one (l : Label 2) :
    place l 3 1 = TangleB.ofWord [Slice.cap 3, Slice.box 2 l, Slice.cup 1]
      (by cases l <;> decide) := by
  cases l <;> exact dif_pos _

/-- Outside the range of the strings the value is the identity tangle. -/
theorem place_out_of_range (l : Label 2) : place l 2 1 = 1 ∧ place l 3 2 = 1 := by
  cases l <;> exact ⟨dif_neg (by decide), dif_neg (by decide)⟩

/-- In the bracket model a quarter turn exchanges the two crossings, so that the placed labels
`R₀` and `Q₁` satisfy the braid relation `R₀ Q₁ R₀ = Q₁ R₀ Q₁`. -/
theorem place_braid_in_bracket :
    vanishes bracket [0, 1] 3
      [(1, placeWord Label.R 0 ++ placeWord Label.Q 1 ++ placeWord Label.R 0),
        (-1, placeWord Label.Q 1 ++ placeWord Label.R 0 ++ placeWord Label.Q 1)] = true := by
  decide

/-- The braid relation fails in the bracket model when the same label is placed on both pairs
of strings. -/
theorem place_same_label_not_braid_in_bracket :
    vanishes bracket [0, 1] 3
      [(1, placeWord Label.R 0 ++ placeWord Label.R 1 ++ placeWord Label.R 0),
        (-1, placeWord Label.R 1 ++ placeWord Label.R 0 ++ placeWord Label.R 1)] = false := by
  decide

/-- In the bracket model the two labels placed on the same strings are inverse to each other,
also after the quarter turn. -/
theorem place_inverse_in_bracket :
    vanishes bracket [0, 1] 3 [(1, placeWord Label.R 1 ++ placeWord Label.Q 1), (-1, [])] = true ∧
      vanishes bracket [0, 1] 3 [(1, placeWord Label.Q 1 ++ placeWord Label.R 1), (-1, [])] =
        true := by
  decide

/-! ### The relations in the planar algebra that they present -/

section Quotient

variable {K : Type*} [CommRing K] (a : Kˣ) (x : K)

/-- Every relation of the list vanishes in the planar algebra presented by the relations. -/
theorem mk_combination {p : ℕ × List (K × List (Slice Label))} (hp : p ∈ relationList a x) :
    Presented.mk K (relations a x) p.1 (combination p.1 p.2) = 0 := by
  obtain ⟨A, hA⟩ := AnnularTangle.exists_act_eq_self (L := Label) p.1
  refine (Presented.mk_eq_zero_iff K _ _ _).2
    (Submodule.subset_span ⟨p.1, combination p.1 p.2, A, ⟨p, hp, rfl⟩, ?_⟩)
  rw [show A.act = id from funext hA]
  ext
  simp

theorem mk_single (k : ℕ) (T : TangleB Label false k k) (c : K) :
    Presented.mk K (relations a x) k (MonoidAlgebra.single T c) =
      c • Presented.mk K (relations a x) k (MonoidAlgebra.of K _ T) := by
  rw [← map_smul, MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- Relation (i) in the planar algebra: `R` above `Q` is the unit. -/
theorem mk_R_mul_mk_Q :
    Presented.mk K (relations a x) 2 (MonoidAlgebra.of K _ (place Label.R 2 0)) *
        Presented.mk K (relations a x) 2 (MonoidAlgebra.of K _ (place Label.Q 2 0)) = 1 := by
  have h := mk_combination a x (p := (2, [(1, [Slice.box 0 Label.R, Slice.box 0 Label.Q]),
    (-1, [])])) (by simp [relationList])
  have h1 : Valid false 2 [Slice.box 0 Label.R, Slice.box 0 Label.Q] 2 := by decide
  have h3 : Valid false 2 ([] : List (Slice Label)) 2 := by decide
  simp only [combination, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dif_pos h1,
    dif_pos h3, add_zero, map_add, mk_single, one_smul, neg_smul] at h
  rw [← map_mul, ← map_mul]
  have e : place Label.R 2 0 * place Label.Q 2 0 =
      TangleB.ofWord [Slice.box 0 Label.R, Slice.box 0 Label.Q] h1 := by
    unfold place
    rw [dif_pos (by decide), dif_pos (by decide)]
    rfl
  rw [e]
  have e1 : Presented.mk K (relations a x) 2 (MonoidAlgebra.of K _ (TangleB.ofWord [] h3)) = 1 :=
    map_one _
  rw [e1] at h
  exact add_neg_eq_zero.1 h

/-- Relation (v) in the planar algebra: `R + Q` is `x` times the sum of the unit and the cup
above the cap. -/
theorem mk_R_add_mk_Q :
    Presented.mk K (relations a x) 2 (MonoidAlgebra.of K _ (place Label.R 2 0)) +
        Presented.mk K (relations a x) 2 (MonoidAlgebra.of K _ (place Label.Q 2 0)) =
      x • (1 + Presented.mk K (relations a x) 2 (MonoidAlgebra.of K _ (TangleB.jonesE 2 1))) := by
  have h := mk_combination a x (p := (2, [(1, [Slice.box 0 Label.R]), (1, [Slice.box 0 Label.Q]),
    (-x, []), (-x, cupCap)])) (by simp [relationList])
  have h1 : Valid false 2 [Slice.box 0 Label.R] 2 := by decide
  have h2 : Valid false 2 [Slice.box 0 Label.Q] 2 := by decide
  have h3 : Valid false 2 ([] : List (Slice Label)) 2 := by decide
  have h4 : Valid false 2 cupCap 2 := by decide
  simp only [combination, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dif_pos h1,
    dif_pos h2, dif_pos h3, dif_pos h4, add_zero, map_add, mk_single, one_smul, neg_smul] at h
  have e1 : Presented.mk K (relations a x) 2 (MonoidAlgebra.of K _ (TangleB.ofWord [] h3)) = 1 :=
    map_one _
  have eR : place Label.R 2 0 = TangleB.ofWord [Slice.box 0 Label.R] h1 := dif_pos _
  have eQ : place Label.Q 2 0 = TangleB.ofWord [Slice.box 0 Label.Q] h2 := dif_pos _
  have eE : (TangleB.jonesE 2 1 : TangleB Label false 2 2) = TangleB.ofWord cupCap h4 :=
    dif_pos (by decide)
  rw [eR, eQ, eE, smul_add]
  rw [e1] at h
  rw [← sub_eq_zero, ← h]
  abel

/-- The remark of the source after relation (v): `Q` is expressed by `R`. -/
theorem mk_Q_eq :
    Presented.mk K (relations a x) 2 (MonoidAlgebra.of K _ (place Label.Q 2 0)) =
      x • (1 + Presented.mk K (relations a x) 2 (MonoidAlgebra.of K _ (TangleB.jonesE 2 1))) -
        Presented.mk K (relations a x) 2 (MonoidAlgebra.of K _ (place Label.R 2 0)) :=
  eq_sub_of_add_eq' (mk_R_add_mk_Q a x)

/-- Relation (v) for `x = 0`, which is not a unit: in the planar algebra presented with `x = 0`
the sum `R + Q` vanishes, so `Q` is `-R`. -/
theorem mk_R_add_mk_Q_of_x_eq_zero :
    Presented.mk K (relations a 0) 2 (MonoidAlgebra.of K _ (place Label.R 2 0)) +
        Presented.mk K (relations a 0) 2 (MonoidAlgebra.of K _ (place Label.Q 2 0)) = 0 := by
  rw [mk_R_add_mk_Q, zero_smul]

/-- The note of the source after relation (v), for every label: in the planar algebra a box with
any label is a combination of the box `R`, the unit and the cup above the cap, so that the one
label `R` would do. -/
theorem mk_place_mem_span (l : Label 2) :
    Presented.mk K (relations a x) 2 (MonoidAlgebra.of K _ (place l 2 0)) ∈
      Submodule.span K
        {Presented.mk K (relations a x) 2 (MonoidAlgebra.of K _ (place Label.R 2 0)), 1,
          Presented.mk K (relations a x) 2 (MonoidAlgebra.of K _ (TangleB.jonesE 2 1))} := by
  rcases label_eq_R_or_Q l with rfl | rfl
  · exact Submodule.subset_span (Set.mem_insert _ _)
  · rw [mk_Q_eq]
    refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)) ?_
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (Set.mem_insert _ _)

/-- Relation (iii) in the planar algebra: `R` with its last string closed around the right is
`a` times a string, and `Q` closed likewise is `a⁻¹` times a string. -/
theorem mk_closeRight_place :
    Presented.mk K (relations a x) 1
        (MonoidAlgebra.of K _ (TangleB.closeRight (a := 1) (b := 1) (place Label.R 2 0))) =
      algebraMap K _ (a : K) ∧
    Presented.mk K (relations a x) 1
        (MonoidAlgebra.of K _ (TangleB.closeRight (a := 1) (b := 1) (place Label.Q 2 0))) =
      algebraMap K _ ((a⁻¹ : Kˣ) : K) := by
  have h3 : Valid false 1 ([] : List (Slice Label)) 1 := by decide
  have e1 : Presented.mk K (relations a x) 1 (MonoidAlgebra.of K _ (TangleB.ofWord [] h3)) = 1 :=
    map_one _
  constructor
  · have h := mk_combination a x (p := (1, [(1, [Slice.cap 1, Slice.box 0 Label.R, Slice.cup 1]),
      (-(a : K), [])])) (by simp [relationList])
    have h1 : Valid false 1 [Slice.cap 1, Slice.box 0 Label.R, Slice.cup 1] 1 := by decide
    simp only [combination, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dif_pos h1,
      dif_pos h3, add_zero, map_add, mk_single, one_smul, neg_smul, e1] at h
    have e : TangleB.closeRight (a := 1) (b := 1) (place Label.R 2 0) =
        TangleB.ofWord [Slice.cap 1, Slice.box 0 Label.R, Slice.cup 1] h1 := by
      unfold place
      rw [dif_pos (by decide)]
      rfl
    rw [e, Algebra.algebraMap_eq_smul_one]
    exact add_neg_eq_zero.1 h
  · have h := mk_combination a x (p := (1, [(1, [Slice.cap 1, Slice.box 0 Label.Q, Slice.cup 1]),
      (-((a⁻¹ : Kˣ) : K), [])])) (by simp [relationList])
    have h1 : Valid false 1 [Slice.cap 1, Slice.box 0 Label.Q, Slice.cup 1] 1 := by decide
    simp only [combination, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dif_pos h1,
      dif_pos h3, add_zero, map_add, mk_single, one_smul, neg_smul, e1] at h
    have e : TangleB.closeRight (a := 1) (b := 1) (place Label.Q 2 0) =
        TangleB.ofWord [Slice.cap 1, Slice.box 0 Label.Q, Slice.cup 1] h1 := by
      unfold place
      rw [dif_pos (by decide)]
      rfl
    rw [e, Algebra.algebraMap_eq_smul_one]
    exact add_neg_eq_zero.1 h

/-- Relation (iii) in the planar algebra, for the two lower end points: `Q` with its two lower
end points joined, its second upper end point led round the right, is `a` times a string, and
`R` joined likewise is `a⁻¹` times a string. -/
theorem mk_lower_joined :
    Presented.mk K (relations a x) 1 (MonoidAlgebra.of K _
        (TangleB.ofWord [Slice.cap 1, Slice.box 0 Label.Q, Slice.cup 0] (by decide))) =
      algebraMap K _ (a : K) ∧
    Presented.mk K (relations a x) 1 (MonoidAlgebra.of K _
        (TangleB.ofWord [Slice.cap 1, Slice.box 0 Label.R, Slice.cup 0] (by decide))) =
      algebraMap K _ ((a⁻¹ : Kˣ) : K) := by
  have h3 : Valid false 1 ([] : List (Slice Label)) 1 := by decide
  have e1 : Presented.mk K (relations a x) 1 (MonoidAlgebra.of K _ (TangleB.ofWord [] h3)) = 1 :=
    map_one _
  constructor
  · have h := mk_combination a x (p := (1, [(1, [Slice.cap 1, Slice.box 0 Label.Q, Slice.cup 0]),
      (-(a : K), [])])) (by simp [relationList])
    have h1 : Valid false 1 [Slice.cap 1, Slice.box 0 Label.Q, Slice.cup 0] 1 := by decide
    simp only [combination, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dif_pos h1,
      dif_pos h3, add_zero, map_add, mk_single, one_smul, neg_smul, e1] at h
    rw [Algebra.algebraMap_eq_smul_one]
    exact add_neg_eq_zero.1 h
  · have h := mk_combination a x (p := (1, [(1, [Slice.cap 1, Slice.box 0 Label.R, Slice.cup 0]),
      (-((a⁻¹ : Kˣ) : K), [])])) (by simp [relationList])
    have h1 : Valid false 1 [Slice.cap 1, Slice.box 0 Label.R, Slice.cup 0] 1 := by decide
    simp only [combination, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dif_pos h1,
      dif_pos h3, add_zero, map_add, mk_single, one_smul, neg_smul, e1] at h
    rw [Algebra.algebraMap_eq_smul_one]
    exact add_neg_eq_zero.1 h

/-- The half turn of relation (i) turns relation (iii) for the two lower end points into the
same relation for the two upper end points: in the planar algebra, `Q` with its two upper end
points joined, its second lower end point led round the right, is `a` times a string, and `R`
joined likewise is `a⁻¹` times a string.  So relation (iii) may be read on either of these two
sides of a box. -/
theorem mk_upper_joined :
    Presented.mk K (relations a x) 1 (MonoidAlgebra.of K _
        (TangleB.ofWord [Slice.cap 0, Slice.box 0 Label.Q, Slice.cup 1] (by decide))) =
      algebraMap K _ (a : K) ∧
    Presented.mk K (relations a x) 1 (MonoidAlgebra.of K _
        (TangleB.ofWord [Slice.cap 0, Slice.box 0 Label.R, Slice.cup 1] (by decide))) =
      algebraMap K _ ((a⁻¹ : Kˣ) : K) := by
  have key : ∀ l : Label 2, ∀ (h : Valid false 1 [Slice.cap 0, Slice.box 0 l, Slice.cup 1] 1)
      (h' : Valid false 1 [Slice.cap 1, Slice.box 0 l, Slice.cup 0] 1),
      Presented.mk K (relations a x) 1 (MonoidAlgebra.of K _ (TangleB.ofWord _ h)) =
        Presented.mk K (relations a x) 1 (MonoidAlgebra.of K _ (TangleB.ofWord _ h')) := by
    intro l h h'
    have e := ofWord_curl_top_eq_bottom (S := relations a x) subset_rfl l
      (k := 1) (c := 1) (i := 0) (u := []) (v := []) (by decide)
    rw [← Presented.ofWord_of_valid h, ← Presented.ofWord_of_valid h']
    exact e
  exact ⟨(key Label.Q _ _).trans (mk_lower_joined a x).1,
    (key Label.R _ _).trans (mk_lower_joined a x).2⟩

/-- Every relation of the list, put into the hole of an annular tangle, vanishes in the planar
algebra presented by the relations. -/
theorem mk_mapDomain_act_combination {p : ℕ × List (K × List (Slice Label))}
    (hp : p ∈ relationList a x) {k : ℕ} (A : AnnularTangle Label p.1 k) :
    Presented.mk K (relations a x) k (MonoidAlgebra.mapDomain A.act (combination p.1 p.2)) = 0 :=
  (Presented.mk_eq_zero_iff K _ _ _).2
    (Submodule.subset_span ⟨p.1, combination p.1 p.2, A, ⟨p, hp, rfl⟩, rfl⟩)

/-- The cup above the cap with its last string closed around the right is a zigzag twice, so a
straight string. -/
theorem closeRight_cupCap :
    TangleB.closeRight (a := 1) (b := 1) (TangleB.ofWord cupCap (by decide)) =
      (1 : TangleB Label false 1 1) := by
  have v1 :
      Valid false 1 [(Slice.cap 1 : Slice Label), Slice.cup 0, Slice.cap 0, Slice.cup 1] 1 := by
    decide
  have v2 : Valid false 1 [(Slice.cap 0 : Slice Label), Slice.cup 1] 1 := by decide
  have v3 : Valid false 1 ([] : List (Slice Label)) 1 := by decide
  refine (TangleB.ofWord_eq_of_step v1 v2 ⟨[], [Slice.cap 0, Slice.cup 1],
    [Slice.cap 1, Slice.cup 0], [], rfl, rfl, Or.inl ⟨⟨0, Or.inr rfl⟩, rfl⟩⟩).trans ?_
  exact TangleB.ofWord_eq_of_step v2 v3 ⟨[], [], [Slice.cap 0, Slice.cup 1], [], rfl, rfl,
    Or.inl ⟨⟨0, Or.inl rfl⟩, rfl⟩⟩

/-- A consequence of (iii) and (v), found by closing (v) around the right, for every `x`: in
the planar algebra, `x` times the sum of a string and a closed string on its right is `a + a⁻¹`
times the string. -/
theorem smul_one_add_mk_closeRight_one :
    x • (1 + Presented.mk K (relations a x) 1
        (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB Label false 2 2)))) =
      algebraMap K _ ((a : K) + ((a⁻¹ : Kˣ) : K)) := by
  obtain ⟨A, hA⟩ := AnnularTangle.exists_act_eq_closeRight (L := Label) 1
  have h := mk_mapDomain_act_combination a x (p := (2, [(1, [Slice.box 0 Label.R]),
    (1, [Slice.box 0 Label.Q]), (-x, []), (-x, cupCap)])) (by simp [relationList]) A
  have h1 : Valid false 2 [Slice.box 0 Label.R] 2 := by decide
  have h2 : Valid false 2 [Slice.box 0 Label.Q] 2 := by decide
  have h3 : Valid false 2 ([] : List (Slice Label)) 2 := by decide
  have h4 : Valid false 2 cupCap 2 := by decide
  have eR : TangleB.ofWord [Slice.box 0 Label.R] h1 = place Label.R 2 0 := (dif_pos _).symm
  have eQ : TangleB.ofWord [Slice.box 0 Label.Q] h2 = place Label.Q 2 0 := (dif_pos _).symm
  have e1 : TangleB.ofWord ([] : List (Slice Label)) h3 = 1 := rfl
  simp only [combination, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dif_pos h1,
    dif_pos h2, dif_pos h3, dif_pos h4, add_zero, MonoidAlgebra.mapDomain_add,
    MonoidAlgebra.mapDomain_single, hA, map_add, mk_single, one_smul, neg_smul, eR, eQ, e1,
    closeRight_cupCap, (mk_closeRight_place a x).1, (mk_closeRight_place a x).2] at h
  have e0 : Presented.mk K (relations a x) 1
      (MonoidAlgebra.of K _ (1 : TangleB Label false 1 1)) = 1 := by
    rw [map_one, map_one]
  rw [e0] at h
  generalize Presented.mk K (relations a x) 1
    (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB Label false 2 2))) = Z at h ⊢
  rw [map_add, ← sub_eq_zero, ← neg_eq_zero, ← h, smul_add]
  abel

/-- For `x = 0` the relations give `a + a⁻¹ = 0` on one string: closing `R + Q = 0` around the
right turns `R` into `a` and `Q` into `a⁻¹`. -/
theorem algebraMap_add_inv_eq_zero_of_x_eq_zero :
    algebraMap K (Presented K (relations a 0) 1) ((a : K) + ((a⁻¹ : Kˣ) : K)) = 0 := by
  rw [← smul_one_add_mk_closeRight_one a 0, zero_smul]

/-- All relations are about tangles with strings. -/
theorem relations_fst_ne_zero : ∀ r ∈ relations a x, r.1 ≠ 0 := by
  rintro r ⟨p, hp, rfl⟩
  have h : p.1 ∈ (relationList a x).map Prod.fst := List.mem_map.2 ⟨p, hp, rfl⟩
  rw [relationList_sizes] at h
  intro h0
  have h1 : p.1 = 0 := h0
  rw [h1] at h
  simp at h

/-- No consequence of the relations involves the empty tangle: on a combination of closed
tangles that vanishes in the planar algebra, the coefficient of the empty tangle vanishes. -/
theorem coeff_one_eq_zero_of_mk_eq_zero {y : MonoidAlgebra K (TangleB Label false 0 0)}
    (h : Presented.mk K (relations a x) 0 y = 0) : y.coeff 1 = 0 :=
  Presented.coeff_one_eq_zero_of_mk_eq_zero K _ (relations_fst_ne_zero a x) h

end Quotient

/-- The relations with `x = 0` can present the zero algebra, as the source allows at this
stage: over a field, if `a + a⁻¹ ≠ 0` then the algebra on one string presented with `x = 0` is
zero. -/
theorem subsingleton_presented_one_of_x_eq_zero {F : Type*} [Field F] (a : Fˣ)
    (h : (a : F) + ((a⁻¹ : Fˣ) : F) ≠ 0) : Subsingleton (Presented F (relations a 0) 1) := by
  have h0 := algebraMap_add_inv_eq_zero_of_x_eq_zero a
  have h1 : (1 : Presented F (relations a 0) 1) = 0 := by
    have h2 := congrArg (fun y => ((a : F) + ((a⁻¹ : Fˣ) : F))⁻¹ • y) h0
    simp only [smul_zero, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ h,
      one_smul] at h2
    exact h2
  exact subsingleton_of_zero_eq_one h1.symm

section QuotientUnit

variable {K : Type*} [CommRing K] (a x : Kˣ)

/-- The direction of the quarter turn in `place` does not matter in the planar algebra: whenever
the label turned counter-clockwise on the strings `i` and `i + 1`, between a cap on its left and
a cup on its right, is an `n`-tangle, it has the same class as `place l n i`, where the label is
turned clockwise.  The two differ by a half turn of the box, which relation (i) allows. -/
theorem mk_place_eq_mk_counterclockwise (l : Label 2) (n i : ℕ)
    (h : Valid false n [Slice.cap i, Slice.box (i + 1) l, Slice.cup (i + 2)] n) :
    Presented.mk K (relations a x) n (MonoidAlgebra.of K _ (place l n i)) =
      Presented.mk K (relations a x) n (MonoidAlgebra.of K _
        (TangleB.ofWord [Slice.cap i, Slice.box (i + 1) l, Slice.cup (i + 2)] h)) :=
  mk_place_eq_mk_ofWord_quarterTurn subset_rfl l n i h

/-- When `x` is invertible the value of a closed string beside a string follows: in the planar
algebra a closed string on the right of a string is `(a + a⁻¹) / x - 1` times the string. -/
theorem mk_closeRight_one :
    Presented.mk K (relations a x) 1
        (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB Label false 2 2))) =
      algebraMap K _ (((a : K) + ((a⁻¹ : Kˣ) : K)) * ((x⁻¹ : Kˣ) : K) - 1) := by
  have h := smul_one_add_mk_closeRight_one a (x : K)
  generalize Presented.mk K (relations a x) 1
    (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB Label false 2 2))) = Z at h ⊢
  have h' : (x : K) • Z = algebraMap K _ ((a : K) + ((a⁻¹ : Kˣ) : K)) -
      (x : K) • (1 : Presented K (relations a x) 1) := by
    rw [← h, smul_add]
    abel
  calc Z = ((x⁻¹ : Kˣ) : K) • ((x : K) • Z) := by rw [smul_smul, Units.inv_mul, one_smul]
    _ = algebraMap K _ (((a : K) + ((a⁻¹ : Kˣ) : K)) * ((x⁻¹ : Kˣ) : K) - 1) := by
      rw [h', Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← sub_smul,
        smul_smul]
      congr 1
      rw [mul_sub, Units.inv_mul]
      ring

end QuotientUnit

/-- The relations (i) to (v) give the value of a closed string only beside a string.  Over the
rationals with `a = x = 1`, where a closed string beside a string is the string itself, the
closed string alone is not the empty tangle. -/
theorem mk_closeRight_one_ne_one :
    Presented.mk ℚ (relations (1 : ℚˣ) (1 : ℚ)) 0
        (MonoidAlgebra.of ℚ _ (TangleB.closeRight (1 : TangleB Label false 1 1))) ≠ 1 := by
  intro h
  have h0 : Presented.mk ℚ (relations (1 : ℚˣ) (1 : ℚ)) 0
      (MonoidAlgebra.of ℚ _ (TangleB.closeRight (1 : TangleB Label false 1 1)) - 1) = 0 := by
    rw [map_sub, h, map_one, sub_self]
  have h1 := coeff_one_eq_zero_of_mk_eq_zero (1 : ℚˣ) (1 : ℚ) h0
  have hne : TangleB.closeRight (1 : TangleB Label false 1 1) ≠ 1 := by
    have hv : Valid false 0 [(Slice.cap 0 : Slice Label), Slice.cup 0] 0 := by decide
    exact fun e => by simpa using (TangleB.ofWord_eq_one_iff hv).1 e
  rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm hne), MonoidAlgebra.one_def,
    MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h1
  norm_num at h1

/-! ### The value of a closed string is forced

The relations (i) to (v) are about tangles with strings, and the source's planar algebras are
increasing unions: the closed networks lie in the algebra on one string (Definition 1.12 and
the lines before Definition 1.26).  There the relations give the closed string its value. -/

section Forced

variable {K : Type*} [CommRing K] (a x : Kˣ)

/-- A consequence of (iii) and (v): a closed network with a string added on its right lies in
the algebra on one string, and there the closed string is `(a + a⁻¹) / x - 1` times the
string.  With `mk_closeRight_one`, a closed string has this value on both sides of a string. -/
theorem incl_mk_closeRight_one_relations :
    Presented.incl K (relations a x) 0 (Presented.mk K (relations a x) 0
        (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB Label false 1 1)))) =
      algebraMap K _ (((a : K) + ((a⁻¹ : Kˣ) : K)) * ((x⁻¹ : Kˣ) : K) - 1) :=
  incl_mk_closeRight_one subset_rfl

/-- The value of a closed string is forced by the relations: in the planar algebra presented by
any set of relations that contains (i) to (v), if the closed networks embed in the algebra on
one string, as in the increasing union of the source, then the closed string is
`(a + a⁻¹) / x - 1` times the empty network. -/
theorem mk_closeRight_one_eq_of_incl_injective
    {S : Set (Σ j : ℕ, MonoidAlgebra K (TangleB Label false j j))} (hS : relations a x ⊆ S)
    (hinj : Function.Injective (Presented.incl K S 0)) :
    Presented.mk K S 0 (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB Label false 1 1))) =
      algebraMap K _ (((a : K) + ((a⁻¹ : Kˣ) : K)) * ((x⁻¹ : Kˣ) : K) - 1) :=
  hinj ((incl_mk_closeRight_one hS).trans (AlgHom.commutes _ _).symm)

/-- No other value of a closed string is consistent with the relations: over a field, in a
planar algebra presented by relations that contain (i) to (v) whose algebra on one string is
not zero, a closed string that is `c` times the empty network has `c = (a + a⁻¹) / x - 1`. -/
theorem closed_string_value_unique {F : Type*} [Field F] (a x : Fˣ)
    {S : Set (Σ j : ℕ, MonoidAlgebra F (TangleB Label false j j))} (hS : relations a x ⊆ S)
    [Nontrivial (Presented F S 1)] (c : F)
    (hc : Presented.mk F S 0
      (MonoidAlgebra.of F _ (TangleB.closeRight (1 : TangleB Label false 1 1))) =
        algebraMap F _ c) :
    c = ((a : F) + ((a⁻¹ : Fˣ) : F)) * ((x⁻¹ : Fˣ) : F) - 1 := by
  have h := incl_mk_closeRight_one (S := S) hS
  rw [hc, AlgHom.commutes] at h
  exact (algebraMap F (Presented F S 1)).injective h

/-- A wrong value of a closed string collapses the planar algebra: over a field, with the
closed string set to `c` times the empty network beside the relations (i) to (v), the algebra
on one string is zero unless `c = (a + a⁻¹) / x - 1`. -/
theorem subsingleton_presented_of_closed_string_ne {F : Type*} [Field F] (a x : Fˣ) (c : F)
    (hc : c ≠ ((a : F) + ((a⁻¹ : Fˣ) : F)) * ((x⁻¹ : Fˣ) : F) - 1) :
    Subsingleton (Presented F
      (insert ⟨0, MonoidAlgebra.of F _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
        algebraMap F _ c⟩ (relations a x)) 1) := by
  by_contra hn
  have hnt := not_subsingleton_iff_nontrivial.1 hn
  refine hc (closed_string_value_unique a x (S := insert ⟨0, MonoidAlgebra.of F _
    (TangleB.closeRight (1 : TangleB Label false 1 1)) - algebraMap F _ c⟩ (relations a x))
    (Set.subset_insert _ _) c ?_)
  obtain ⟨A, hA⟩ := AnnularTangle.exists_act_eq_self (L := Label) 0
  have h0 := (Presented.mk_eq_zero_iff F (insert ⟨0, MonoidAlgebra.of F _
      (TangleB.closeRight (1 : TangleB Label false 1 1)) - algebraMap F _ c⟩ (relations a x)) 0
    (MonoidAlgebra.of F _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
      algebraMap F _ c)).2 (Submodule.subset_span ⟨0, _, A, Set.mem_insert _ _, by
        rw [show A.act = id from funext hA]
        ext
        simp⟩)
  rw [map_sub, sub_eq_zero, AlgHom.commutes] at h0
  exact h0

/-- For the relations (i) to (v) alone the closed networks do not embed in the algebra on one
string: over the rationals with `a = x = 1` the closed string and the empty network are
different and become equal beside a string.  So the value of a closed string, which a planar
algebra of the source has among its parameters, is given beside the relations where the planar
algebra is formed. -/
theorem incl_relations_not_injective :
    ¬ Function.Injective (Presented.incl ℚ (relations (1 : ℚˣ) (1 : ℚ)) 0) := by
  intro hinj
  refine mk_closeRight_one_ne_one ?_
  have h := mk_closeRight_one_eq_of_incl_injective (1 : ℚˣ) 1 (S := relations (1 : ℚˣ) (1 : ℚ))
    (fun _ hr => hr) hinj
  rw [h]
  norm_num

end Forced

/-! ### The planar algebra of the source: the relations beside the value of a closed string

A planar algebra of the source has the value of a closed string among its data (its parameters,
Definition 1.22 and the lines after Proposition 1.23).  The relations (i) to (v) fix that value
beside a string (`mk_closeRight_one`, `incl_mk_closeRight_one_relations`) and leave no other
choice in size 0 (`closed_string_value_unique`).  With the value `(a + a⁻¹) / x - 1` given to
the closed string in size 0 as well, the relations present the object of the source: the tests
below recover its dimensions, its isomorphism with the Birman–Murakami–Wenzl algebras and the
one-dimensional space of closed networks. -/

section ClosedString

variable (a x : ℂˣ)

/-- The closed networks of the source: with the value of a closed string beside the relations
(i) to (v), the space of closed networks has dimension one, so the planar algebra is
connected. -/
theorem finrank_presented_relations_zero :
    Module.finrank ℂ (Presented ℂ
      (insert ⟨0, MonoidAlgebra.of ℂ _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
        algebraMap ℂ _ (((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) / x - 1)⟩ (relations a x)) 0) = 1 :=
  finrank_presented_insert_loop_zero a x _ rfl

/-- The dimension count of the source, attained: with the value of a closed string beside the
relations (i) to (v), the algebra on `n` strings has dimension `1 · 3 · 5 ⋯ (2 n - 1)`. -/
theorem finrank_presented_relations (n : ℕ) :
    Module.finrank ℂ (Presented ℂ
      (insert ⟨0, MonoidAlgebra.of ℂ _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
        algebraMap ℂ _ (((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) / x - 1)⟩ (relations a x)) n) =
      Nat.doubleFactorial (2 * n - 1) :=
  finrank_presented_insert_loop a x _ rfl n

/-- The dimensions on two and on three strings are 3 and 15. -/
theorem finrank_presented_relations_two_three :
    Module.finrank ℂ (Presented ℂ
      (insert ⟨0, MonoidAlgebra.of ℂ _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
        algebraMap ℂ _ (((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) / x - 1)⟩ (relations a x)) 2) = 3 ∧
    Module.finrank ℂ (Presented ℂ
      (insert ⟨0, MonoidAlgebra.of ℂ _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
        algebraMap ℂ _ (((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) / x - 1)⟩ (relations a x)) 3) = 15 :=
  ⟨finrank_presented_insert_loop a x _ rfl 2, finrank_presented_insert_loop a x _ rfl 3⟩

/-- The relations do not collapse the planar algebra: with the value of a closed string beside
the relations (i) to (v), no algebra of the planar algebra is zero. -/
theorem nontrivial_presented_relations (n : ℕ) :
    Nontrivial (Presented ℂ
      (insert ⟨0, MonoidAlgebra.of ℂ _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
        algebraMap ℂ _ (((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) / x - 1)⟩ (relations a x)) n) :=
  nontrivial_presented_insert_loop a x _ rfl n

/-- The homomorphism of the source: with the value of a closed string beside the relations (i)
to (v), the algebra on `n` strings is isomorphic to the Birman–Murakami–Wenzl algebra on `n`
strands, `R` and `Q` on the first two strings going to the first generator and its inverse. -/
theorem exists_algEquiv_presented_relations
    (S : Set (Σ j : ℕ, MonoidAlgebra ℂ (TangleB Label false j j)))
    (hS : S = insert ⟨0, MonoidAlgebra.of ℂ _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
      algebraMap ℂ _ (((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) / x - 1)⟩ (relations a x)) (n : ℕ) :
    ∃ e : Presented ℂ S n ≃ₐ[ℂ] BMWAlgebraB ℂ a x n, ∀ i : Fin (n - 1), (i : ℕ) % 2 = 0 →
      e (Presented.mk ℂ S n (MonoidAlgebra.of ℂ _ (place Label.R n i))) =
          (BMWAlgebraB.g a x i : (BMWAlgebraB ℂ a x n)ˣ) ∧
        e (Presented.mk ℂ S n (MonoidAlgebra.of ℂ _ (place Label.Q n i))) =
          ((BMWAlgebraB.g a x i)⁻¹ : (BMWAlgebraB ℂ a x n)ˣ) := by
  obtain ⟨e, he⟩ := exists_algEquiv_presented_insert_loop a x S hS n
  refine ⟨e, fun i hi => ?_⟩
  have h := he i
  rw [if_pos hi, if_pos hi] at h
  exact h

/-- With the value of a closed string beside the relations (i) to (v), every closed network is
a multiple of the empty network. -/
theorem exists_algebraMap_eq_presented_relations_zero
    (X : Presented ℂ
      (insert ⟨0, MonoidAlgebra.of ℂ _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
        algebraMap ℂ _ (((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) / x - 1)⟩ (relations a x)) 0) :
    ∃ c : ℂ, algebraMap ℂ _ c = X :=
  exists_algebraMap_eq_presented_insert_loop_zero a x _ rfl X

/-- The planar algebra of the source: with the value of a closed string beside the relations
(i) to (v), the quotient maps present a planar algebra as soon as the value of a closed string
is not zero, that is `a + a⁻¹ ≠ x`. -/
theorem exists_presentation_isPlanar_relations
    (S : Set (Σ j : ℕ, MonoidAlgebra ℂ (TangleB Label false j j)))
    (hS : S = insert ⟨0, MonoidAlgebra.of ℂ _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
      algebraMap ℂ _ (((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) / x - 1)⟩ (relations a x)) :
    ∃ Φ : Presentation ℂ Label (fun k => Presented ℂ S k) (Presented.incl ℂ S),
      (∀ k : ℕ, Φ.toFun k = Presented.mk ℂ S k) ∧
        ((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ) ≠ x → Φ.IsPlanar) := by
  obtain ⟨Φ, h1, h2, -⟩ := (presented_insert_loop_bijective_bmwAlgebra a x S hS).2
  exact ⟨Φ, h1, h2⟩

/-- The invariant of the source: with the value of a closed string beside the relations (i) to
(v), the partition function of a closed network that is not empty is the value of a closed
string times Kauffman's invariant of regular isotopy of its link diagram. -/
theorem exists_partitionFunction_eq_relations
    (S : Set (Σ j : ℕ, MonoidAlgebra ℂ (TangleB Label false j j)))
    (hS : S = insert ⟨0, MonoidAlgebra.of ℂ _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
      algebraMap ℂ _ (((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) / x - 1)⟩ (relations a x)) :
    ∃ Φ : Presentation ℂ Label (fun k => Presented ℂ S k) (Presented.incl ℂ S),
      (∀ k : ℕ, Φ.toFun k = Presented.mk ℂ S k) ∧
        ∃ Λ : Diagram.PD → ℂ, LinkPoly.IsKauffmanLambda a (x : ℂ) Λ ∧
          ∀ (s : Bool) (T : TangleB Label s 0 0), T ≠ 1 → ∀ D ∈ linkDiagrams T,
            Φ.partitionFunction s (MonoidAlgebra.of ℂ _ T) =
              (((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) / x - 1) * Λ D := by
  obtain ⟨Φ, h1, -, -, -, h5⟩ := (presented_insert_loop_bijective_bmwAlgebra a x S hS).2
  exact ⟨Φ, h1, h5⟩

end ClosedString

/-! ### The relations alone, among tangles with a string

In a tangle with at least one string every closed string can be brought beside a string, where
the relations (i) to (v) give it the value `(a + a⁻¹) / x - 1`.  So among tangles with `n ≥ 1`
strings nothing has to be added: the tests below give, for `relations a x` itself, the
isomorphism with the Birman–Murakami–Wenzl algebras, the dimension count
`1 · 3 · 5 ⋯ (2 n - 1)`, the braid relation, and the closed networks as they lie in the algebra
on one string, where they form a space of dimension one.  Size 0, taken by itself, is the one
place where (i) to (v) say nothing about a closed string (`mk_closeRight_one_ne_one`,
`incl_relations_not_injective`). -/

section Alone

/-- The value of a closed string is a consequence of the relations wherever there is a string:
a closed string in the hole of an annular tangle with `k ≥ 1` strings on its outer edges is
`(a + a⁻¹) / x - 1` times the annular tangle with nothing in its hole. -/
theorem mk_act_closeRight_one_relations {K : Type*} [CommRing K] (a x : Kˣ) {k : ℕ}
    (hk : 1 ≤ k) (A : AnnularTangle Label 0 k) :
    Presented.mk K (relations a x) k (MonoidAlgebra.of K _
        (A.act (TangleB.closeRight (1 : TangleB Label false 1 1)))) =
      (((a : K) + ((a⁻¹ : Kˣ) : K)) * ((x⁻¹ : Kˣ) : K) - 1) •
        Presented.mk K (relations a x) k (MonoidAlgebra.of K _ (A.act 1)) :=
  mk_act_closeRight_one subset_rfl hk A

/-- Among tangles with at least one string, giving the closed string its value beside the
relations (i) to (v) adds no consequence: the two sets of relations have the same span. -/
theorem relationSpan_insert_closed_string_relations {K : Type*} [CommRing K] (a x : Kˣ)
    {k : ℕ} (hk : 1 ≤ k) :
    relationSpan K
        (insert ⟨0, MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
          algebraMap K _ (((a : K) + ((a⁻¹ : Kˣ) : K)) * ((x⁻¹ : Kˣ) : K) - 1)⟩
          (relations a x)) k =
      relationSpan K (relations a x) k :=
  relationSpan_relationsWithLoop hk

/-- The third Reidemeister move on the single label `R`, as in the remark after the relations:
on three strings, for `R` on the first two strings and `R` placed on the last two, the two
products of three boxes add up to a combination of tangles with at most two boxes; `e₀` and
`e₁` are the cup above the cap on the first two and on the last two strings. -/
theorem relations_triangle_single_label {K : Type*} [CommRing K] (a x : Kˣ)
    {r₀ r₁ e₀ e₁ : Presented K (relations a x) 3}
    (hr₀ : r₀ = Presented.mk K (relations a x) 3 (MonoidAlgebra.of K _ (place Label.R 3 0)))
    (hr₁ : r₁ = Presented.mk K (relations a x) 3 (MonoidAlgebra.of K _ (place Label.R 3 1)))
    (he₀ : e₀ = Presented.mk K (relations a x) 3 (MonoidAlgebra.of K _ (TangleB.jonesE 3 1)))
    (he₁ : e₁ = Presented.mk K (relations a x) 3 (MonoidAlgebra.of K _ (TangleB.jonesE 3 2))) :
    r₀ * r₁ * r₀ + r₁ * r₀ * r₁ =
      (x : K) • ((1 + e₁) * r₀ * r₁ + (1 + e₀) * r₁ * r₀ + r₀ * (1 + e₁) * r₀) -
        ((x : K) * x) • ((1 + e₀) * (1 + e₁) * r₀) :=
  mk_place_triangle_single_label subset_rfl hr₀ hr₁ he₀ he₁

variable (a x : ℂˣ)

/-- The homomorphism of the source, for the relations (i) to (v) alone: on `n ≥ 1` strings the
algebra that they present is isomorphic to the Birman–Murakami–Wenzl algebra on `n` strands,
the boxes `R` and `Q` placed on two neighbouring strings going to a generator and its
inverse. -/
theorem exists_algEquiv_presented_relations_of_pos {n : ℕ} (hn : 1 ≤ n) :
    ∃ e : Presented ℂ (relations a x) n ≃ₐ[ℂ] BMWAlgebraB ℂ a x n, ∀ i : Fin (n - 1),
      e (Presented.mk ℂ (relations a x) n (MonoidAlgebra.of ℂ _ (place Label.R n i))) =
          (if (i : ℕ) % 2 = 0 then BMWAlgebraB.g a x i else (BMWAlgebraB.g a x i)⁻¹ :
            (BMWAlgebraB ℂ a x n)ˣ) ∧
        e (Presented.mk ℂ (relations a x) n (MonoidAlgebra.of ℂ _ (place Label.Q n i))) =
          (if (i : ℕ) % 2 = 0 then (BMWAlgebraB.g a x i)⁻¹ else BMWAlgebraB.g a x i :
            (BMWAlgebraB ℂ a x n)ˣ) :=
  exists_algEquiv_presented_of_pos a x hn

/-- The dimension count of the source, for the relations (i) to (v) alone: on `n ≥ 1` strings
the algebra that they present has dimension `1 · 3 · 5 ⋯ (2 n - 1)`. -/
theorem finrank_presented_relations_of_pos {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℂ (Presented ℂ (relations a x) n) = Nat.doubleFactorial (2 * n - 1) :=
  finrank_presented_of_pos a x hn

/-- For the relations (i) to (v) alone the dimensions on one, two and three strings are 1, 3
and 15. -/
theorem finrank_presented_relations_one_two_three :
    Module.finrank ℂ (Presented ℂ (relations a x) 1) = 1 ∧
      Module.finrank ℂ (Presented ℂ (relations a x) 2) = 3 ∧
        Module.finrank ℂ (Presented ℂ (relations a x) 3) = 15 :=
  ⟨finrank_presented_of_pos a x le_rfl, finrank_presented_of_pos a x (Nat.le_succ 1),
    finrank_presented_of_pos a x (Nat.le_add_left 1 2)⟩

/-- The relations (i) to (v) alone do not collapse any algebra: on `n ≥ 1` strings by the
dimension count, and among the closed networks because no consequence of the relations
involves the empty network. -/
theorem nontrivial_presented_relations_alone (n : ℕ) :
    Nontrivial (Presented ℂ (relations a x) n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨⟨1, 0, fun h => ?_⟩⟩
    have h0 : Presented.mk ℂ (relations a x) 0 1 = 0 := by rw [map_one, h]
    have h1 := coeff_one_eq_zero_of_mk_eq_zero a x h0
    rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h1
    exact one_ne_zero h1
  · refine Module.nontrivial_of_finrank_pos (R := ℂ) ?_
    rw [finrank_presented_of_pos a x hn]
    exact Nat.doubleFactorial_pos _

/-- The third Reidemeister move as a braid relation, from the relations (i) to (v) alone: on
three strings `R` on the first two strings and `Q` placed on the last two, which is the same
crossing there, satisfy the braid relation. -/
theorem mk_place_braid_relations {r q : Presented ℂ (relations a x) 3}
    (hr : r = Presented.mk ℂ (relations a x) 3 (MonoidAlgebra.of ℂ _ (place Label.R 3 0)))
    (hq : q = Presented.mk ℂ (relations a x) 3 (MonoidAlgebra.of ℂ _ (place Label.Q 3 1))) :
    r * q * r = q * r * q := by
  rw [hr, hq]
  exact mk_place_braid a x

/-- The planar algebra of (i) to (v) alone is connected where the source looks at it, inside
the algebra on one string: every closed network with a string added on its right is a multiple
of the string. -/
theorem exists_incl_eq_algebraMap_relations (X : Presented ℂ (relations a x) 0) :
    ∃ c : ℂ, Presented.incl ℂ (relations a x) 0 X = algebraMap ℂ _ c :=
  exists_incl_eq_algebraMap a x X

/-- Connected in the increasing union of the source, for the relations (i) to (v) alone: the
closed networks, as they lie in the algebra on one string, form a space of dimension one. -/
theorem finrank_range_incl_relations_zero :
    Module.finrank ℂ (LinearMap.range (Presented.incl ℂ (relations a x) 0).toLinearMap) = 1 :=
  finrank_range_incl_zero a x

end Alone

end BMW

end PlanarAlgebraB
