/-
Tests for the Fuss–Catalan algebras.
-/
import Canon.TemperleyLieb.FussCatalan
import Canon.Lemmas.TemperleyLieb.FussCatalan
import Canon.Lemmas.TemperleyLieb.FussCatalanCount

/-!
# Tests for the Fuss–Catalan algebras

The colouring: for two colours the places of an edge are coloured `1 2 2 1 1 2 2 1 …`, for three
colours `1 2 3 3 2 1 1 2 3 …` (here counted from `0`); in the words of the source, the place
`j k + p` for even `j` and the place `(j + 1) k + 1 - p` for odd `j` have the colour `p`; the
places of one block have different colours, and the two places at the boundary of two blocks
have one colour.

Admissible diagrams: the identity is admissible; a generator diagram is admissible at the
boundary of two blocks and not inside a block; for two colours and `n = 2` the generator in the
middle and the diagram of two nested arcs on each edge are admissible, the generators at the two
sides are not, and the algebra has dimension `3`; for `n = 1` the identity is the only admissible
diagram and the algebra is the ground ring; with one colour every diagram is admissible and the
algebra is the Temperley–Lieb algebra.

The product: stacking admissible diagrams gives an admissible diagram, the loops of all the
colours together are the closed loops, and each loop counts for the value of its colour: the
generator at the boundary of the blocks `j - 1` and `j` squares to itself times `a_k` for odd
`j` and times `a_1` for even `j`; for two colours and `n = 2` the square of the middle generator
is `a_2` times itself and the square of the nested diagram is `a_1 a_2` times itself. With one
loop value for all the colours the algebra is the subalgebra of the Temperley–Lieb algebra on
`n k` strands spanned by the admissible diagrams.
-/

namespace TemperleyLiebB.FussCatalanSanity

open TemperleyLiebB

universe u

variable {K : Type u} [CommRing K]

/-! ### The colouring -/

/-- With two colours the places are coloured `0 1 1 0 0 1 1 0`: the source's `a b b a a b b a`. -/
theorem colour_two :
    (List.range 8).map (fun t => (FussCatalan.colour 2 t : ℕ)) = [0, 1, 1, 0, 0, 1, 1, 0] := by
  decide

/-- With three colours the places are coloured `0 1 2 2 1 0 0 1 2`. -/
theorem colour_three :
    (List.range 9).map (fun t => (FussCatalan.colour 3 t : ℕ)) = [0, 1, 2, 2, 1, 0, 0, 1, 2] := by
  decide

/-- The source's set `S_p`, for even `j`: counted from `1`, the place `j k + p` has the colour
`p`. -/
theorem colour_even_block (k : ℕ) [NeZero k] {j p : ℕ} (hj : Even j) (hp : 1 ≤ p) (hpk : p ≤ k) :
    (FussCatalan.colour k (j * k + p - 1) : ℕ) + 1 = p :=
  FussCatalan.colour_even_block k hj hp hpk

/-- The source's set `S_p`, for odd `j`: counted from `1`, the place `(j + 1) k + 1 - p` has the
colour `p`. -/
theorem colour_odd_block (k : ℕ) [NeZero k] {j p : ℕ} (hj : Odd j) (hp : 1 ≤ p) (hpk : p ≤ k) :
    (FussCatalan.colour k ((j + 1) * k + 1 - p - 1) : ℕ) + 1 = p :=
  FussCatalan.colour_odd_block k hj hp hpk

/-- The `k` places of one block have `k` different colours. -/
theorem colour_injOn_block (k : ℕ) [NeZero k] {t t' : ℕ} (hb : t / k = t' / k)
    (hc : FussCatalan.colour k t = FussCatalan.colour k t') : t = t' :=
  FussCatalan.colour_injOn_block k hb hc

/-- The source's set `S_p` has `n` elements: among the `n k` places of an edge, each colour has
exactly `n` places. -/
theorem card_colour (k : ℕ) [NeZero k] (n : ℕ) (p : Fin k) :
    ((Finset.range (n * k)).filter fun t => FussCatalan.colour k t = p).card = n :=
  FussCatalan.card_filter_colour k n p

/-- The last place of a block and the first place of the next block have one colour. -/
theorem colour_boundary (k : ℕ) [NeZero k] {j : ℕ} (hj : 1 ≤ j) :
    FussCatalan.colour k (j * k - 1) = FussCatalan.colour k (j * k) := by
  have h := FussCatalan.colour_boundary k hj
  rwa [Nat.sub_add_cancel (Nat.mul_pos hj (Nat.pos_of_ne_zero (NeZero.ne k)))] at h

/-- At the boundary of the blocks `j - 1` and `j` with `j` even the colour is the first one. -/
theorem colour_boundary_of_even (k : ℕ) [NeZero k] {j : ℕ} (hj : Even j) :
    FussCatalan.colour k (j * k) = 0 :=
  Fin.ext (FussCatalan.colour_mul_of_even k hj)

/-- At the boundary of the blocks `j - 1` and `j` with `j` odd the colour is the last one. -/
theorem colour_boundary_of_odd (k : ℕ) [NeZero k] {j : ℕ} (hj : Odd j) :
    FussCatalan.colour k (j * k) = Fin.rev 0 := by
  apply Fin.ext
  rw [FussCatalan.colour_mul_of_odd k hj, Fin.val_rev]
  simp

/-! ### Admissible diagrams -/

/-- The identity diagram is admissible. -/
theorem isColoured_id (k : ℕ) [NeZero k] (n : ℕ) :
    (Diagram.id n).IsColoured (FussCatalan.colour k) :=
  Diagram.isColoured_id _ n

/-- Stacking admissible diagrams gives an admissible diagram: composition respects colours. -/
theorem isColoured_comp (k : ℕ) [NeZero k] {l m p : ℕ} {a : Diagram l m} {b : Diagram m p}
    (ha : a.IsColoured (FussCatalan.colour k)) (hb : b.IsColoured (FussCatalan.colour k)) :
    (a.comp b).IsColoured (FussCatalan.colour k) :=
  ha.comp hb

/-- The generator diagram at the boundary of the blocks `j - 1` and `j` is admissible. -/
theorem isColoured_cupCap_boundary (k : ℕ) [NeZero k] {n j : ℕ} (hj : 1 ≤ j)
    (h : j * k - 1 + 1 < n) :
    (Diagram.cupCap (j * k - 1) h).IsColoured (FussCatalan.colour k) :=
  Diagram.isColoured_cupCap _ _ (FussCatalan.colour_boundary k hj)

/-- A generator diagram that joins two places of one block is not admissible. -/
theorem not_isColoured_cupCap_of_block (k : ℕ) [NeZero k] {n t : ℕ} (h : t + 1 < n)
    (hb : t / k = (t + 1) / k) : ¬ (Diagram.cupCap t h).IsColoured (FussCatalan.colour k) := by
  intro hc
  have h1 := hc (Sum.inl ⟨t, Nat.lt_of_succ_lt h⟩)
  rw [show (Diagram.cupCap t h).1 (Sum.inl ⟨t, Nat.lt_of_succ_lt h⟩) = Sum.inl ⟨t + 1, h⟩ from
    cupCapPartner_inl_left t h] at h1
  have := FussCatalan.colour_injOn_block k hb h1.symm
  omega

/-- Two colours, `n = 2`: the generator in the middle joins two places of the second colour; it
is admissible. -/
theorem isColoured_cupCap_one :
    (Diagram.cupCap 1 (by norm_num) : Diagram (2 * 2) (2 * 2)).IsColoured
      (FussCatalan.colour 2) := by
  decide

/-- Two colours, `n = 2`: the generator on the left joins places of two colours; it is not
admissible. -/
theorem not_isColoured_cupCap_zero :
    ¬ (Diagram.cupCap 0 (by norm_num) : Diagram (2 * 2) (2 * 2)).IsColoured
      (FussCatalan.colour 2) := by
  decide

/-- Two colours, `n = 2`: the generator on the right joins places of two colours; it is not
admissible. -/
theorem not_isColoured_cupCap_two :
    ¬ (Diagram.cupCap 2 (by norm_num) : Diagram (2 * 2) (2 * 2)).IsColoured
      (FussCatalan.colour 2) := by
  decide

/-- The diagram on four strands with two nested arcs on the bottom and two nested arcs on the
top. -/
def nest : Diagram (2 * 2) (2 * 2) :=
  (⟨fun x => match x with
    | Sum.inl 0 => Sum.inl 3
    | Sum.inl 1 => Sum.inl 2
    | Sum.inl 2 => Sum.inl 1
    | Sum.inl 3 => Sum.inl 0
    | Sum.inr 0 => Sum.inr 3
    | Sum.inr 1 => Sum.inr 2
    | Sum.inr 2 => Sum.inr 1
    | Sum.inr 3 => Sum.inr 0, by decide⟩ : Diagram 4 4)

/-- Two colours, `n = 2`: the nested diagram is admissible; its outer arcs have the first colour
and its inner arcs the second. -/
theorem isColoured_nest : nest.IsColoured (FussCatalan.colour 2) := by
  decide

/-- The nested diagram is not admissible for the colouring `0 1 2 2` with three colours. -/
theorem not_isColoured_nest_three : ¬ nest.IsColoured (FussCatalan.colour 3) := by
  decide

/-- With one colour every diagram is admissible. -/
theorem isColoured_one {l m : ℕ} (D : Diagram l m) : D.IsColoured (FussCatalan.colour 1) :=
  FussCatalan.isColoured_one D

/-- For `n = 1` the identity is the only admissible diagram. -/
theorem eq_id_of_one (k : ℕ) [NeZero k]
    (D : ColouredDiagram (FussCatalan.colour k) (1 * k) (1 * k)) :
    D = ColouredDiagram.id (FussCatalan.colour k) (1 * k) :=
  FussCatalan.eq_id_of_one D

/-- For `n = 1` the Fuss–Catalan algebra is the ground ring. -/
theorem bijective_algebraMap_one (k : ℕ) [NeZero k] (a : Fin k → K) :
    Function.Bijective (algebraMap K (FussCatalan K a 1)) :=
  FussCatalan.bijective_algebraMap_one

/-- Over the rational numbers with two colours and `n = 1` the algebra is the ground field. -/
theorem bijective_algebraMap_one_rat :
    Function.Bijective (algebraMap ℚ (FussCatalan ℚ ![2, 3] 1)) :=
  bijective_algebraMap_one 2 _

/-- Over the rational numbers with two colours and `n = 2` the algebra has dimension `3`, the
Fuss–Catalan number `C(6, 2) / 5`: the admissible diagrams are the identity, the middle generator
and the nested diagram. -/
theorem finrank_two_two_rat : Module.finrank ℚ (FussCatalan ℚ ![2, 3] 2) = 3 :=
  FussCatalan.finrank_two_two _

/-! ### The product -/

/-- The unit is the identity diagram. -/
theorem one_eq_basis_id (k : ℕ) [NeZero k] (a : Fin k → K) (n : ℕ) :
    (1 : FussCatalan K a n) =
      FussCatalan.basis K a n (ColouredDiagram.id (FussCatalan.colour k) (n * k)) :=
  FussCatalan.basis_id.symm

/-- The closed loops of all the colours together are the closed loops of the stacking: every
closed loop carries exactly one colour. -/
theorem sum_colouredLoops (k : ℕ) [NeZero k] {l m p : ℕ} (a : Diagram l m) (b : Diagram m p) :
    ∑ i, a.colouredLoops (FussCatalan.colour k) i b = a.loops b :=
  Diagram.sum_colouredLoops _ a b

/-- The product of two basis diagrams: the left one is stacked on the right one, and each closed
loop of colour `i` gives a factor `a i`. -/
theorem basis_mul_basis (k : ℕ) [NeZero k] (a : Fin k → K) (n : ℕ)
    (x y : ColouredDiagram (FussCatalan.colour k) (n * k) (n * k)) :
    FussCatalan.basis K a n x * FussCatalan.basis K a n y =
      (∏ i, a i ^ y.1.colouredLoops (FussCatalan.colour k) i x.1) •
        FussCatalan.basis K a n (y.comp x) :=
  FussCatalan.basis_mul_basis x y

/-- The generator at the boundary of the blocks `j - 1` and `j` with `j` odd squares to itself
times the loop value of the last colour: the source's `a_k`. -/
theorem boundaryGen_mul_self_of_odd (k : ℕ) [NeZero k] (a : Fin k → K) {n j : ℕ} (hj : 1 ≤ j)
    (hjn : j < n) (hodd : Odd j) :
    FussCatalan.boundaryGen K a j hj hjn * FussCatalan.boundaryGen K a j hj hjn =
      a (Fin.rev 0) • FussCatalan.boundaryGen K a j hj hjn := by
  rw [FussCatalan.boundaryGen_mul_self, colour_boundary_of_odd k hodd]

/-- The generator at the boundary of the blocks `j - 1` and `j` with `j` even squares to itself
times the loop value of the first colour: the source's `a_1`. -/
theorem boundaryGen_mul_self_of_even (k : ℕ) [NeZero k] (a : Fin k → K) {n j : ℕ} (hj : 1 ≤ j)
    (hjn : j < n) (heven : Even j) :
    FussCatalan.boundaryGen K a j hj hjn * FussCatalan.boundaryGen K a j hj hjn =
      a 0 • FussCatalan.boundaryGen K a j hj hjn := by
  rw [FussCatalan.boundaryGen_mul_self, colour_boundary_of_even k heven]

/-- The square of an admissible generator diagram is the diagram times the loop value of the
colour of the two places that it joins. -/
theorem cupCap_mul_self (k : ℕ) [NeZero k] (a : Fin k → K) {n t : ℕ} (ht : t + 1 < n * k)
    (h : (Diagram.cupCap t ht).IsColoured (FussCatalan.colour k)) :
    FussCatalan.basis K a n ⟨Diagram.cupCap t ht, h⟩ *
        FussCatalan.basis K a n ⟨Diagram.cupCap t ht, h⟩ =
      a (FussCatalan.colour k (t + 1)) • FussCatalan.basis K a n ⟨Diagram.cupCap t ht, h⟩ :=
  FussCatalan.basis_cupCap_mul_self t ht h

/-- Three colours, `n = 2`: the places are coloured `0 1 2 2 1 0`, and the square of the middle
generator is the generator times the third loop value, the source's `a_3`. -/
theorem cupCap_two_mul_self_three (a : Fin 3 → K)
    (h : (Diagram.cupCap 2 (by norm_num) : Diagram (2 * 3) (2 * 3)).IsColoured
      (FussCatalan.colour 3)) :
    FussCatalan.basis K a 2 ⟨Diagram.cupCap 2 (by norm_num), h⟩ *
        FussCatalan.basis K a 2 ⟨Diagram.cupCap 2 (by norm_num), h⟩ =
      a 2 • FussCatalan.basis K a 2 ⟨Diagram.cupCap 2 (by norm_num), h⟩ := by
  rw [cupCap_mul_self 3 a (n := 2) (by norm_num) h]
  rfl

/-- Over the rational numbers with the loop values `2`, `3`, `5` of three colours: for `n = 2`
the middle generator is admissible and its square is `5` times the generator. -/
theorem cupCap_two_mul_self_three_rat :
    ∃ h : (Diagram.cupCap 2 (by norm_num) : Diagram (2 * 3) (2 * 3)).IsColoured
        (FussCatalan.colour 3),
      FussCatalan.basis ℚ ![2, 3, 5] 2 ⟨Diagram.cupCap 2 (by norm_num), h⟩ *
          FussCatalan.basis ℚ ![2, 3, 5] 2 ⟨Diagram.cupCap 2 (by norm_num), h⟩ =
        (5 : ℚ) • FussCatalan.basis ℚ ![2, 3, 5] 2 ⟨Diagram.cupCap 2 (by norm_num), h⟩ := by
  refine ⟨by decide, ?_⟩
  have := cupCap_two_mul_self_three (K := ℚ) ![2, 3, 5] (by decide)
  simpa using this

/-- The product of two basis diagrams for two colours, from the two numbers of loops. -/
theorem basis_mul_basis_two (a : Fin 2 → K) {n : ℕ}
    (x y z : ColouredDiagram (FussCatalan.colour 2) (n * 2) (n * 2)) (e₀ e₁ : ℕ)
    (h₀ : y.1.colouredLoops (FussCatalan.colour 2) 0 x.1 = e₀)
    (h₁ : y.1.colouredLoops (FussCatalan.colour 2) 1 x.1 = e₁)
    (hz : y.1.comp x.1 = z.1) :
    FussCatalan.basis K a n x * FussCatalan.basis K a n y =
      (a 0 ^ e₀ * a 1 ^ e₁) • FussCatalan.basis K a n z := by
  rw [FussCatalan.basis_mul_basis, Fin.prod_univ_two, h₀, h₁]
  congr 2
  exact Subtype.ext hz

/-- Two colours, `n = 2`: the square of the middle generator is the generator times the second
loop value, the source's `a_2`. -/
theorem cupCap_one_mul_self (a : Fin 2 → K)
    (h : (Diagram.cupCap 1 (by norm_num) : Diagram (2 * 2) (2 * 2)).IsColoured
      (FussCatalan.colour 2)) :
    FussCatalan.basis K a 2 ⟨Diagram.cupCap 1 (by norm_num), h⟩ *
        FussCatalan.basis K a 2 ⟨Diagram.cupCap 1 (by norm_num), h⟩ =
      a 1 • FussCatalan.basis K a 2 ⟨Diagram.cupCap 1 (by norm_num), h⟩ := by
  have h₀ : (Diagram.cupCap 1 (by norm_num) : Diagram (2 * 2) (2 * 2)).colouredLoops
      (FussCatalan.colour 2) 0 (Diagram.cupCap 1 (by norm_num)) = 0 := by decide
  have h₁ : (Diagram.cupCap 1 (by norm_num) : Diagram (2 * 2) (2 * 2)).colouredLoops
      (FussCatalan.colour 2) 1 (Diagram.cupCap 1 (by norm_num)) = 1 := by decide
  have hz : (Diagram.cupCap 1 (by norm_num) : Diagram (2 * 2) (2 * 2)).comp
      (Diagram.cupCap 1 (by norm_num)) = Diagram.cupCap 1 (by norm_num) := by decide
  rw [basis_mul_basis_two a ⟨Diagram.cupCap 1 (by norm_num), h⟩ ⟨Diagram.cupCap 1 (by norm_num), h⟩
    ⟨Diagram.cupCap 1 (by norm_num), h⟩ 0 1 h₀ h₁ hz]
  simp

/-- Two colours, `n = 2`: the square of the nested diagram is the diagram times both loop
values: the outer loop has the first colour and the inner loop the second. -/
theorem nest_mul_self (a : Fin 2 → K) (h : nest.IsColoured (FussCatalan.colour 2)) :
    FussCatalan.basis K a 2 ⟨nest, h⟩ * FussCatalan.basis K a 2 ⟨nest, h⟩ =
      (a 0 * a 1) • FussCatalan.basis K a 2 ⟨nest, h⟩ := by
  have h₀ : nest.colouredLoops (FussCatalan.colour 2) 0 nest = 1 := by decide
  have h₁ : nest.colouredLoops (FussCatalan.colour 2) 1 nest = 1 := by decide
  have hz : nest.comp nest = nest := by decide
  rw [basis_mul_basis_two a ⟨nest, h⟩ ⟨nest, h⟩ ⟨nest, h⟩ 1 1 h₀ h₁ hz]
  simp

/-- Two colours, `n = 2`: the middle generator times the nested diagram is the nested diagram
times the second loop value. -/
theorem cupCap_one_mul_nest (a : Fin 2 → K)
    (h : (Diagram.cupCap 1 (by norm_num) : Diagram (2 * 2) (2 * 2)).IsColoured
      (FussCatalan.colour 2))
    (h' : nest.IsColoured (FussCatalan.colour 2)) :
    FussCatalan.basis K a 2 ⟨Diagram.cupCap 1 (by norm_num), h⟩ *
        FussCatalan.basis K a 2 ⟨nest, h'⟩ =
      a 1 • FussCatalan.basis K a 2 ⟨nest, h'⟩ := by
  have h₀ : nest.colouredLoops (FussCatalan.colour 2) 0
      (Diagram.cupCap 1 (by norm_num) : Diagram (2 * 2) (2 * 2)) = 0 := by decide
  have h₁ : nest.colouredLoops (FussCatalan.colour 2) 1
      (Diagram.cupCap 1 (by norm_num) : Diagram (2 * 2) (2 * 2)) = 1 := by decide
  have hz : nest.comp (Diagram.cupCap 1 (by norm_num) : Diagram (2 * 2) (2 * 2)) = nest := by
    decide
  rw [basis_mul_basis_two a ⟨Diagram.cupCap 1 (by norm_num), h⟩ ⟨nest, h'⟩ ⟨nest, h'⟩ 0 1 h₀ h₁ hz]
  simp

/-- Over the rational numbers with the loop values `2` and `3`: for `n = 2` the middle generator
is admissible and its square is `3` times the generator. -/
theorem cupCap_one_mul_self_rat :
    ∃ h : (Diagram.cupCap 1 (by norm_num) : Diagram (2 * 2) (2 * 2)).IsColoured
        (FussCatalan.colour 2),
      FussCatalan.basis ℚ ![2, 3] 2 ⟨Diagram.cupCap 1 (by norm_num), h⟩ *
          FussCatalan.basis ℚ ![2, 3] 2 ⟨Diagram.cupCap 1 (by norm_num), h⟩ =
        (3 : ℚ) • FussCatalan.basis ℚ ![2, 3] 2 ⟨Diagram.cupCap 1 (by norm_num), h⟩ := by
  refine ⟨isColoured_cupCap_one, ?_⟩
  have := cupCap_one_mul_self (K := ℚ) ![2, 3] isColoured_cupCap_one
  simpa using this

/-- Over the rational numbers with the loop values `2` and `3`: the nested diagram is admissible
and its square is `6` times the diagram. -/
theorem nest_mul_self_rat :
    ∃ h : nest.IsColoured (FussCatalan.colour 2),
      FussCatalan.basis ℚ ![2, 3] 2 ⟨nest, h⟩ * FussCatalan.basis ℚ ![2, 3] 2 ⟨nest, h⟩ =
        (6 : ℚ) • FussCatalan.basis ℚ ![2, 3] 2 ⟨nest, h⟩ := by
  refine ⟨isColoured_nest, ?_⟩
  have := nest_mul_self (K := ℚ) ![2, 3] isColoured_nest
  norm_num at this
  exact this

/-- Over the rational numbers with the loop values `2` and `3`, the square of the middle
generator is not `2` times the generator: its loop does not have the first colour. -/
theorem cupCap_one_mul_self_rat_ne :
    ∃ h : (Diagram.cupCap 1 (by norm_num) : Diagram (2 * 2) (2 * 2)).IsColoured
        (FussCatalan.colour 2),
      FussCatalan.basis ℚ ![2, 3] 2 ⟨Diagram.cupCap 1 (by norm_num), h⟩ *
          FussCatalan.basis ℚ ![2, 3] 2 ⟨Diagram.cupCap 1 (by norm_num), h⟩ ≠
        (2 : ℚ) • FussCatalan.basis ℚ ![2, 3] 2 ⟨Diagram.cupCap 1 (by norm_num), h⟩ := by
  obtain ⟨h, e3⟩ := cupCap_one_mul_self_rat
  refine ⟨h, ?_⟩
  rw [e3]
  intro e
  have h1 := congrArg (fun x => (FussCatalan.basis ℚ ![2, 3] 2).repr x
    ⟨Diagram.cupCap 1 (by norm_num), h⟩) e
  simp at h1

/-- The diagram on six strands with two nested arcs on the first four bottom points, two nested
arcs on the first four top points, and two vertical strands on the right. -/
def nestId : Diagram (3 * 2) (3 * 2) :=
  (⟨fun x => match x with
    | Sum.inl 0 => Sum.inl 3
    | Sum.inl 1 => Sum.inl 2
    | Sum.inl 2 => Sum.inl 1
    | Sum.inl 3 => Sum.inl 0
    | Sum.inl 4 => Sum.inr 4
    | Sum.inl 5 => Sum.inr 5
    | Sum.inr 0 => Sum.inr 3
    | Sum.inr 1 => Sum.inr 2
    | Sum.inr 2 => Sum.inr 1
    | Sum.inr 3 => Sum.inr 0
    | Sum.inr 4 => Sum.inl 4
    | Sum.inr 5 => Sum.inl 5, by decide⟩ : Diagram 6 6)

/-- The diagram on six strands with arcs between the bottom points `1`, `2` and `3`, `4`, two
nested arcs on the first four top points, a strand from the bottom point `0` to the top point
`4`, and a vertical strand on the right. -/
def nestOverCup : Diagram (3 * 2) (3 * 2) :=
  (⟨fun x => match x with
    | Sum.inl 0 => Sum.inr 4
    | Sum.inl 1 => Sum.inl 2
    | Sum.inl 2 => Sum.inl 1
    | Sum.inl 3 => Sum.inl 4
    | Sum.inl 4 => Sum.inl 3
    | Sum.inl 5 => Sum.inr 5
    | Sum.inr 0 => Sum.inr 3
    | Sum.inr 1 => Sum.inr 2
    | Sum.inr 2 => Sum.inr 1
    | Sum.inr 3 => Sum.inr 0
    | Sum.inr 4 => Sum.inl 0
    | Sum.inr 5 => Sum.inl 5, by decide⟩ : Diagram 6 6)

/-- Two colours, `n = 3`: the places are coloured `0 1 1 0 0 1`; the nested diagram beside two
strands, the generator that joins the places `3` and `4`, and the diagram `nestOverCup` are
admissible. -/
theorem isColoured_three :
    nestId.IsColoured (FussCatalan.colour 2) ∧
      (Diagram.cupCap 3 (by norm_num) : Diagram (3 * 2) (3 * 2)).IsColoured
        (FussCatalan.colour 2) ∧
      nestOverCup.IsColoured (FussCatalan.colour 2) := by
  decide

/-- In a product the left factor is on top: the nested diagram beside two strands times the
generator that joins the places `3` and `4` has the nested arcs on top and the arc of the
generator on the bottom; no loop appears. -/
theorem nestId_mul_cupCap_three (a : Fin 2 → K) (h : nestId.IsColoured (FussCatalan.colour 2))
    (h' : (Diagram.cupCap 3 (by norm_num) : Diagram (3 * 2) (3 * 2)).IsColoured
      (FussCatalan.colour 2))
    (h'' : nestOverCup.IsColoured (FussCatalan.colour 2)) :
    FussCatalan.basis K a 3 ⟨nestId, h⟩ *
        FussCatalan.basis K a 3 ⟨Diagram.cupCap 3 (by norm_num), h'⟩ =
      FussCatalan.basis K a 3 ⟨nestOverCup, h''⟩ := by
  have h₀ : (Diagram.cupCap 3 (by norm_num) : Diagram (3 * 2) (3 * 2)).colouredLoops
      (FussCatalan.colour 2) 0 nestId = 0 := by decide
  have h₁ : (Diagram.cupCap 3 (by norm_num) : Diagram (3 * 2) (3 * 2)).colouredLoops
      (FussCatalan.colour 2) 1 nestId = 0 := by decide
  have hz : (Diagram.cupCap 3 (by norm_num) : Diagram (3 * 2) (3 * 2)).comp nestId =
      nestOverCup := by decide
  rw [basis_mul_basis_two a ⟨nestId, h⟩ ⟨Diagram.cupCap 3 (by norm_num), h'⟩ ⟨nestOverCup, h''⟩
    0 0 h₀ h₁ hz]
  simp

/-- Over the rational numbers with the loop values `2` and `3`, for `n = 3`: the three diagrams
are admissible, and the nested diagram beside two strands times the generator that joins the
places `3` and `4` is the diagram `nestOverCup`, with the nested arcs on top. -/
theorem nestId_mul_cupCap_three_rat :
    ∃ (h : nestId.IsColoured (FussCatalan.colour 2))
      (h' : (Diagram.cupCap 3 (by norm_num) : Diagram (3 * 2) (3 * 2)).IsColoured
        (FussCatalan.colour 2))
      (h'' : nestOverCup.IsColoured (FussCatalan.colour 2)),
      FussCatalan.basis ℚ ![2, 3] 3 ⟨nestId, h⟩ *
          FussCatalan.basis ℚ ![2, 3] 3 ⟨Diagram.cupCap 3 (by norm_num), h'⟩ =
        FussCatalan.basis ℚ ![2, 3] 3 ⟨nestOverCup, h''⟩ :=
  ⟨isColoured_three.1, isColoured_three.2.1, isColoured_three.2.2,
    nestId_mul_cupCap_three _ _ _ _⟩

/-- The algebra for two colours and `n = 3` is not commutative. -/
theorem nestId_mul_cupCap_three_ne [Nontrivial K] (a : Fin 2 → K)
    (h : nestId.IsColoured (FussCatalan.colour 2))
    (h' : (Diagram.cupCap 3 (by norm_num) : Diagram (3 * 2) (3 * 2)).IsColoured
      (FussCatalan.colour 2)) :
    FussCatalan.basis K a 3 ⟨nestId, h⟩ *
        FussCatalan.basis K a 3 ⟨Diagram.cupCap 3 (by norm_num), h'⟩ ≠
      FussCatalan.basis K a 3 ⟨Diagram.cupCap 3 (by norm_num), h'⟩ *
        FussCatalan.basis K a 3 ⟨nestId, h⟩ := by
  have h₀ : nestId.colouredLoops (FussCatalan.colour 2) 0
      (Diagram.cupCap 3 (by norm_num) : Diagram (3 * 2) (3 * 2)) = 0 := by decide
  have h₁ : nestId.colouredLoops (FussCatalan.colour 2) 1
      (Diagram.cupCap 3 (by norm_num) : Diagram (3 * 2) (3 * 2)) = 0 := by decide
  have hne : nestId.comp (Diagram.cupCap 3 (by norm_num) : Diagram (3 * 2) (3 * 2)) ≠
      nestOverCup := by decide
  rw [nestId_mul_cupCap_three a h h' isColoured_three.2.2,
    basis_mul_basis_two a ⟨Diagram.cupCap 3 (by norm_num), h'⟩ ⟨nestId, h⟩
      ⟨nestId.comp (Diagram.cupCap 3 (by norm_num)), h.comp h'⟩ 0 0 h₀ h₁ rfl]
  simp only [pow_zero, mul_one, one_smul]
  exact fun e => hne (congrArg Subtype.val ((FussCatalan.basis K a 3).injective e)).symm

/-- Over the rational numbers with the loop values `2` and `3`, the algebra for `n = 3` is not
commutative: the nested diagram beside two strands and the generator that joins the places `3`
and `4` are admissible and do not commute. -/
theorem nestId_mul_cupCap_three_rat_ne :
    ∃ (h : nestId.IsColoured (FussCatalan.colour 2))
      (h' : (Diagram.cupCap 3 (by norm_num) : Diagram (3 * 2) (3 * 2)).IsColoured
        (FussCatalan.colour 2)),
      FussCatalan.basis ℚ ![2, 3] 3 ⟨nestId, h⟩ *
          FussCatalan.basis ℚ ![2, 3] 3 ⟨Diagram.cupCap 3 (by norm_num), h'⟩ ≠
        FussCatalan.basis ℚ ![2, 3] 3 ⟨Diagram.cupCap 3 (by norm_num), h'⟩ *
          FussCatalan.basis ℚ ![2, 3] 3 ⟨nestId, h⟩ :=
  ⟨isColoured_three.1, isColoured_three.2.1, nestId_mul_cupCap_three_ne _ _ _⟩

/-! ### The Temperley–Lieb algebras -/

/-- With one loop value for all the colours, the Fuss–Catalan algebra is a subalgebra of the
Temperley–Lieb algebra on `n k` strands: every admissible diagram goes to itself, so basis
diagrams are multiplied by composing them as Temperley–Lieb diagrams. -/
theorem exists_algHom_TL (k : ℕ) [NeZero k] (δ : K) (n : ℕ) :
    ∃ f : FussCatalan K (fun _ : Fin k => δ) n →ₐ[K] TL K δ (n * k), Function.Injective f ∧
      ∀ D, f (FussCatalan.basis K _ n D) = TL.basis K δ (n * k) D.1 :=
  ⟨FussCatalan.toTL K k δ n, FussCatalan.toTL_injective δ, FussCatalan.toTL_basis δ⟩

/-- With one colour the Fuss–Catalan algebra is the Temperley–Lieb algebra. -/
theorem exists_algEquiv_TL_one (δ : K) (n : ℕ) :
    ∃ e : FussCatalan K (fun _ : Fin 1 => δ) n ≃ₐ[K] TL K δ (n * 1),
      ∀ D, e (FussCatalan.basis K _ n D) = TL.basis K δ (n * 1) D.1 :=
  ⟨AlgEquiv.ofBijective (FussCatalan.toTL K 1 δ n) (FussCatalan.toTL_one_bijective δ),
    FussCatalan.toTL_basis δ⟩

end TemperleyLiebB.FussCatalanSanity
