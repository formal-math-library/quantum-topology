/-
Wajnryb's relations in an arbitrary group.
-/
import Canon.Lemmas.Braid.ArtinFamily
import Canon.Surface.Wajnryb.Proofs.Words
import Mathlib.Algebra.Group.Commutator
import Mathlib.Data.List.Range

/-!
# Wajnryb's relations in a group

A family `x 0, …, x (2 g)` of elements of a group satisfies Wajnryb's relations if it satisfies
the braid relations of Humphries' configuration (the chain `1, …, 2 g`, with `0` meeting only
`4`), the three-chain relation, the lantern relation and the hyperelliptic relation, the
auxiliary twists being the words of `Surface.Wajnryb.otherWord`, `Surface.Wajnryb.lanternWord`
and `Surface.Wajnryb.holesWord`. Everything said about such families applies both to the
presented group and to the mapping class group.

## Main definitions

* `Surface.Wajnryb.upWord`, `Surface.Wajnryb.downWord`: the products along the chain.
* `Surface.Wajnryb.hyperWord`: the word of the hyperelliptic involution.
* `Surface.Wajnryb.Relations`: the relations.

## Main statements

* `Surface.Wajnryb.conj_mul_of_braid`: the product of a braiding pair carries the first onto the
  second.
* `Surface.Wajnryb.Relations.artinRel`: the chain is a braid family.
* `Surface.Wajnryb.Relations.upWord_mul`, `Surface.Wajnryb.Relations.mul_downWord`: the products
  along the chain move each curve to a neighbour.
* `Surface.Wajnryb.Relations.commute_hyper`: the hyperelliptic relation for the product there
  and back.
-/

namespace Surface.Wajnryb

variable {G : Type*} [Group G]

section Pair

variable {a b c : G}

/-- The product of a braiding pair carries the first element onto the second. -/
theorem conj_mul_of_braid (h : a * b * a = b * a * b) : a * b * a * (a * b)⁻¹ = b := by
  rw [h]; group

/-- The inverse of the product of a braiding pair carries the second element onto the first. -/
theorem conj_inv_mul_of_braid (h : a * b * a = b * a * b) : (a * b)⁻¹ * b * (a * b) = a := by
  rw [show (a * b)⁻¹ * b * (a * b) = (a * b)⁻¹ * (b * a * b) by group, ← h]; group

/-- Conjugating a braiding element by the other is conjugating the other way round. -/
theorem conj_eq_inv_conj_of_braid (h : a * b * a = b * a * b) : a * b * a⁻¹ = b⁻¹ * a * b := by
  rw [show a * b * a⁻¹ = b⁻¹ * (b * a * b) * a⁻¹ by group, ← h]; group

/-- Conjugation preserves the braid relation. -/
theorem braid_conj (h : a * b * a = b * a * b) (c : G) :
    c * a * c⁻¹ * (c * b * c⁻¹) * (c * a * c⁻¹) =
      c * b * c⁻¹ * (c * a * c⁻¹) * (c * b * c⁻¹) := by
  have := congrArg (MulAut.conj c) h
  simpa only [map_mul, MulAut.conj_apply] using this

end Pair

variable (g : ℕ) (x : ℕ → G)

/-- The product `x 1 * x 2 * ⋯ * x (2 g)` up the chain. -/
def upWord : G := ((List.range' 1 (2 * g)).map x).prod

/-- The product `x (2 g) * ⋯ * x 2 * x 1` down the chain. -/
def downWord : G := ((List.range' 1 (2 * g)).map x).reverse.prod

/-- The word of the hyperelliptic involution. -/
def hyperWord : G := holesWord x g * downWord g x * upWord g x * holesWord x g

/-- **Wajnryb's relations** for `x 0, …, x (2 g)` in genus `g ≥ 3`. -/
structure Relations : Prop where
  /-- The genus is at least three. -/
  three_le : 3 ≤ g
  /-- Neighbours in the chain braid. -/
  braid : ∀ i, 1 ≤ i → i + 1 ≤ 2 * g → x i * x (i + 1) * x i = x (i + 1) * x i * x (i + 1)
  /-- Members of the chain that are not neighbours commute. -/
  comm : ∀ i j, 1 ≤ i → i + 2 ≤ j → j ≤ 2 * g → Commute (x i) (x j)
  /-- The extra generator braids with the fourth. -/
  braid_zero : x 0 * x 4 * x 0 = x 4 * x 0 * x 4
  /-- The extra generator commutes with the others. -/
  comm_zero : ∀ i, 1 ≤ i → i ≠ 4 → i ≤ 2 * g → Commute (x 0) (x i)
  /-- The three-chain relation. -/
  chain : (x 1 * x 2 * x 3) ^ 4 = x 0 * otherWord x
  /-- The lantern relation. -/
  lantern : x 0 * lanternWord x 1 * lanternWord x 0 = x 1 * x 3 * x 5 * lanternWord x 2
  /-- The hyperelliptic relation. -/
  hyper : Commute (hyperWord g x) (holesWord x g)

variable {g x}

/-- The product up the chain commutes with homomorphisms. -/
theorem map_upWord {H : Type*} [Group H] (f : G →* H) : f (upWord g x) = upWord g (f ∘ x) := by
  simp [upWord, map_list_prod, List.map_map]

/-- The product down the chain commutes with homomorphisms. -/
theorem map_downWord {H : Type*} [Group H] (f : G →* H) :
    f (downWord g x) = downWord g (f ∘ x) := by
  simp [downWord, map_list_prod, List.map_map, List.map_reverse]

/-- The word of the involution commutes with homomorphisms. -/
theorem map_hyperWord {H : Type*} [Group H] (f : G →* H) :
    f (hyperWord g x) = hyperWord g (f ∘ x) := by
  simp [hyperWord, map_upWord, map_downWord, map_holesWord]

/-- The product down the chain as a descending product. -/
theorem downWord_eq : downWord g x = ArtinFamily.descProd (ArtinFamily.shift 1 x) (2 * g) := by
  rw [ArtinFamily.descProd_shift_eq_prod, downWord, List.map_reverse]

namespace Relations

variable (R : Relations g x)
include R

/-- Members of the chain that are not neighbours commute, in either order. -/
theorem commute {i j : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 2 * g) (hj : 1 ≤ j) (hj' : j ≤ 2 * g)
    (hij : i + 1 ≠ j) (hji : j + 1 ≠ i) : Commute (x i) (x j) := by
  rcases lt_trichotomy i j with h | h | h
  · exact R.comm i j hi (by omega) hj'
  · subst h; rfl
  · exact (R.comm j i hj (by omega) hi').symm

/-- Neighbours in the chain braid, the second first. -/
theorem braid' {i : ℕ} (hi : 1 ≤ i) (hi' : i + 1 ≤ 2 * g) :
    x (i + 1) * x i * x (i + 1) = x i * x (i + 1) * x i :=
  (R.braid i hi hi').symm

/-- The chain is a braid family. -/
theorem artinRel : ArtinFamily.Rel (ArtinFamily.shift 1 x) (2 * g) where
  comm i j hij hj := R.comm (1 + i) (1 + j) (by omega) (by omega) (by omega)
  braid i hi := R.braid (1 + i) (by omega) (by omega)

/-- The product down the chain moves each curve to the one before. -/
theorem mul_downWord {i : ℕ} (hi : 1 ≤ i) (hi' : i + 1 ≤ 2 * g) :
    downWord g x * x (i + 1) = x i * downWord g x := by
  have h := R.artinRel.descProd_mul_succ (i := i - 1) (k := 2 * g) (by omega) le_rfl
  rw [← downWord_eq, ArtinFamily.shift_apply, ArtinFamily.shift_apply,
    show 1 + (i - 1 + 1) = i + 1 by omega, show 1 + (i - 1) = i by omega] at h
  exact h

omit R in
/-- The product up the first `n` members, with one more. -/
theorem prod_range_succ (n : ℕ) : ((List.range' 1 (n + 1)).map x).prod =
    ((List.range' 1 n).map x).prod * x (n + 1) := by
  rw [List.range'_concat, List.map_append, List.prod_append]
  simp [add_comm]

omit R in
/-- An element commuting with the first `n` members commutes with their product. -/
theorem commute_prod_range {c : G} {n : ℕ} (hc : ∀ i, 1 ≤ i → i ≤ n → Commute c (x i)) :
    Commute c ((List.range' 1 n).map x).prod :=
  Commute.list_prod_right _ _ fun y hy => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    obtain ⟨hi1, hi2⟩ := List.mem_range'_1.1 hi
    exact hc i hi1 (by omega)

/-- The product up an initial segment moves each curve in it to the next. -/
theorem prod_range_mul {n i : ℕ} (hi : 1 ≤ i) (hin : i + 1 ≤ n) (hn : n ≤ 2 * g) :
    ((List.range' 1 n).map x).prod * x i = x (i + 1) * ((List.range' 1 n).map x).prod := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [prod_range_succ]
    rcases Nat.lt_or_ge i n with h | h
    · rw [mul_assoc, ← (R.comm i (n + 1) hi (by omega) (by omega)).eq, ← mul_assoc,
        ih (by omega) (by omega), mul_assoc]
    · obtain rfl : i = n := by omega
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      have hc := commute_prod_range (c := x (m + 1 + 1)) (n := m) fun j hj hj' =>
        R.commute (by omega) (by omega) hj (by omega) (by omega) (by omega)
      rw [prod_range_succ]
      calc ((List.range' 1 m).map x).prod * x (m + 1) * x (m + 1 + 1) * x (m + 1)
          = ((List.range' 1 m).map x).prod * (x (m + 1) * x (m + 1 + 1) * x (m + 1)) := by
            group
        _ = ((List.range' 1 m).map x).prod * x (m + 1 + 1) * (x (m + 1) * x (m + 1 + 1)) := by
            rw [R.braid (m + 1) (by omega) (by omega)]; group
        _ = x (m + 1 + 1) * (((List.range' 1 m).map x).prod * x (m + 1) * x (m + 1 + 1)) := by
            rw [← hc.eq]; group

/-- The product up the chain moves each curve to the next. -/
theorem upWord_mul {i : ℕ} (hi : 1 ≤ i) (hi' : i + 1 ≤ 2 * g) :
    upWord g x * x i = x (i + 1) * upWord g x :=
  R.prod_range_mul hi hi' le_rfl

/-- The product up the chain conjugates each curve to the next. -/
theorem upWord_conj {i : ℕ} (hi : 1 ≤ i) (hi' : i + 1 ≤ 2 * g) :
    upWord g x * x i * (upWord g x)⁻¹ = x (i + 1) := by
  rw [R.upWord_mul hi hi', mul_inv_cancel_right]

/-- The product there and back commutes with every member of the chain but the last. -/
theorem commute_downWord_mul_upWord {i : ℕ} (hi : 1 ≤ i) (hi' : i + 1 ≤ 2 * g) :
    Commute (downWord g x * upWord g x) (x i) := by
  rw [Commute, SemiconjBy, mul_assoc, R.upWord_mul hi hi', ← mul_assoc, R.mul_downWord hi hi',
    mul_assoc]

/-- The hyperelliptic relation says that the product there and back commutes with the twist
about the last curve. -/
theorem commute_hyper : Commute (downWord g x * upWord g x) (holesWord x g) := by
  have h : hyperWord g x * holesWord x g = holesWord x g * hyperWord g x := R.hyper.eq
  simp only [hyperWord, mul_assoc] at h
  have h' := mul_left_cancel h
  rw [Commute, SemiconjBy]
  apply mul_right_cancel (b := holesWord x g)
  simpa only [mul_assoc] using h'

end Relations

end Surface.Wajnryb
