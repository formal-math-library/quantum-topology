import Canon.RepresentationTheory.FiniteGroup.Jennings
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith

namespace JenningsSanity

open Multiplicative

section General

variable (G : Type*) [Group G] (p : ℕ) [hp : Fact p.Prime]

/-- The Jennings series is a central series: `[κ_r, G] ⊆ κ_{r+1}`.
Catalogue: rt-con-jennings-series. -/
theorem commutator_jenningsSeries_le (r : ℕ) :
    ⁅jenningsSeries G p r, ⊤⁆ ≤ jenningsSeries G p (r + 1) := by
  rcases r with _ | r
  · show ⁅jenningsSeries G p 0, ⊤⁆ ≤ jenningsSeries G p 1
    conv_rhs => rw [jenningsSeries]
    exact le_top
  · show ⁅jenningsSeries G p (r + 1), ⊤⁆ ≤ jenningsSeries G p (r + 2)
    rw [jenningsSeries]
    exact le_sup_left

/-- Webb's condition (2): `g ∈ κ_i` implies `g^p ∈ κ_{ip}`, for `i ≥ 1`.
Catalogue: rt-con-jennings-series. -/
theorem pow_mem_jenningsSeries {i : ℕ} (hi : 1 ≤ i) {g : G} (hg : g ∈ jenningsSeries G p i) :
    g ^ p ∈ jenningsSeries G p (i * p) := by
  have h2 := hp.out.two_le
  obtain ⟨m, hm⟩ : ∃ m, i * p = m + 2 := ⟨i * p - 2, (Nat.sub_add_cancel (by nlinarith)).symm⟩
  have hdiv : (m + 2 + p - 1) / p = i := by
    have e : m + 2 + p - 1 = p * i + (p - 1) := by
      rw [← hm, Nat.mul_comm, Nat.add_sub_assoc (by omega)]
    rw [e, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  rw [hm, jenningsSeries, hdiv]
  exact Subgroup.mem_sup_right (Subgroup.subset_closure ⟨g, hg, rfl⟩)

/-- Webb's ⸢most rapidly descending⸣: every descending series `N` with `N₁ = G`,
`[N_r, G] ⊆ N_{r+1}` and `N_i^{(p)} ⊆ N_{ip}` contains the Jennings series termwise.
Catalogue: rt-con-jennings-series. -/
theorem jenningsSeries_le_of_central_pow (N : ℕ → Subgroup G) (hanti : Antitone N)
    (h1 : N 1 = ⊤) (hcomm : ∀ r, 1 ≤ r → ⁅N r, ⊤⁆ ≤ N (r + 1))
    (hpow : ∀ i, 1 ≤ i → ∀ g ∈ N i, g ^ p ∈ N (i * p)) :
    ∀ r, 1 ≤ r → jenningsSeries G p r ≤ N r := by
  have h2 := hp.out.two_le
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr
    rcases r with _ | _ | m
    · omega
    · show jenningsSeries G p 1 ≤ N 1
      rw [jenningsSeries, h1]
    · show jenningsSeries G p (m + 2) ≤ N (m + 2)
      rw [jenningsSeries]
      apply sup_le
      · exact (Subgroup.commutator_mono (ih (m + 1) (by omega) (by omega)) le_rfl).trans
          (hcomm (m + 1) (by omega))
      · rw [Subgroup.closure_le]
        rintro _ ⟨g, hg, rfl⟩
        have e : m + 2 + p - 1 = m + p + 1 := by omega
        rw [e] at hg
        have hc1 : 1 ≤ (m + p + 1) / p := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
        have hclt : (m + p + 1) / p < m + 2 := Nat.div_lt_of_lt_mul (by nlinarith)
        have hcp : m + 2 ≤ (m + p + 1) / p * p := by
          have hd := Nat.div_add_mod (m + p + 1) p
          have hl := Nat.mod_lt (m + p + 1) (by omega : p > 0)
          generalize (m + p + 1) / p = q at *
          generalize (m + p + 1) % p = s at *
          rw [Nat.mul_comm]
          omega
        exact hanti hcp (hpow _ hc1 g (ih _ hclt hc1 hg))

/-- The weight of the single factor `x̄_j` is its layer `i`.
Catalogue: rt-con-jennings-basis. -/
theorem weight_single {n : ℕ} (X : JenningsGenerators G 2 n) (j : Fin n) :
    X.weight (Pi.single j 1) = X.layer j := by
  simp [JenningsGenerators.weight, Pi.single_apply, apply_ite, Finset.sum_ite_eq']

/-- No Jennings generating set lists the same element twice in one layer (the layer-`r`
elements must be independent in `κ_r / κ_{r+1}`).
Catalogue: rt-con-jennings-basis. -/
theorem not_repeated_generator (X : JenningsGenerators G 2 2) (hx : X.x 0 = X.x 1)
    (hl : X.layer 0 = X.layer 1) : False := by
  obtain ⟨a, -, huniq⟩ := X.existsUnique (X.layer 0) (X.one_le_layer 0) (X.x 0) (X.mem 0)
  have key : ∀ b : Fin 2 → Fin 2, (b = ![1, 0] ∨ b = ![0, 1]) → b = a := by
    rintro b (rfl | rfl) <;> refine huniq _ ⟨?_, ?_⟩
    all_goals first
      | (rw [Fin.forall_fin_two]; simp [hl])
      | simp [List.ofFn_succ, hx]
  have h := congrFun ((key _ (Or.inl rfl)).trans (key _ (Or.inr rfl)).symm) 0
  exact absurd h (by decide)

end General

section Trivial

/-- Every element lies in every subgroup of the trivial group. -/
theorem mem_of_unit (K : Subgroup Unit) (x : Unit) : x ∈ K := by
  rw [Subsingleton.elim x 1]
  exact K.one_mem

/-- The trivial group has a Jennings generating set with no elements (`|G| = 2⁰`), and none
with one element.
Catalogue: rt-con-jennings-basis. -/
theorem jenningsGenerators_unit :
    Nonempty (JenningsGenerators Unit 2 0) ∧ IsEmpty (JenningsGenerators Unit 2 1) := by
  refine ⟨⟨⟨finZeroElim, finZeroElim, fun j => j.elim0, fun j => j.elim0, fun r _ g _ =>
    ⟨finZeroElim, ⟨fun j => j.elim0, mem_of_unit _ _⟩, fun b _ => funext fun j => j.elim0⟩⟩⟩,
    ⟨fun X => ?_⟩⟩
  obtain ⟨a, -, huniq⟩ := X.existsUnique (X.layer 0) (X.one_le_layer 0) 1 (mem_of_unit _ _)
  have e : ∀ b : Fin 1 → Fin 2, b = a := fun b =>
    huniq b ⟨fun j hj => absurd (by rw [Subsingleton.elim j 0]) hj, mem_of_unit _ _⟩
  have h := congrFun ((e ![0]).trans (e ![1]).symm) 0
  exact absurd h (by decide)

end Trivial

section C2

/-- The cyclic group of order `2`, written multiplicatively. -/
abbrev C2 : Type := Multiplicative (ZMod 2)

/-- `C₂` has order `2`. -/
theorem card_C2 : Nat.card C2 = 2 := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

/-- Every element of `C₂` squares to `1`. -/
theorem sq_eq_one_C2 (g : C2) : g ^ 2 = 1 := by
  have h := pow_card_eq_one' (x := g)
  rwa [card_C2] at h

/-- In `C₂` at `p = 2`, `κ_r = 1` for every `r ≥ 2`.
Catalogue: rt-con-jennings-series. -/
theorem jenningsSeries_C2_add_two (m : ℕ) : jenningsSeries C2 2 (m + 2) = ⊥ := by
  rw [jenningsSeries, eq_bot_iff]
  refine sup_le (Subgroup.commutator_le.2 fun a _ b _ => ?_) ((Subgroup.closure_le _).2 ?_)
  · rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm a b
  · rintro _ ⟨g, -, rfl⟩
    simp [sq_eq_one_C2]

/-- The second Jennings term of `C₂` at `p = 2` is its Frattini subgroup (which is trivial).
Catalogue: rt-con-jennings-series. -/
theorem jenningsSeries_two_C2_eq_frattini : jenningsSeries C2 2 2 = frattini C2 := by
  have : Fact (Nat.card C2).Prime := ⟨card_C2 ▸ Nat.prime_two⟩
  have hco : IsCoatom (⊥ : Subgroup C2) :=
    ⟨bot_ne_top, fun H hH => H.eq_bot_or_eq_top_of_prime_card.resolve_left hH.ne'⟩
  rw [show jenningsSeries C2 2 2 = ⊥ from jenningsSeries_C2_add_two 0]
  exact (eq_bot_iff.2 (frattini_le_coatom hco)).symm

/-- `C₂` has no Jennings generating set with no elements: `κ₁ / κ₂ = C₂` needs a basis vector.
Catalogue: rt-con-jennings-basis. -/
theorem isEmpty_jenningsGenerators_C2_zero : IsEmpty (JenningsGenerators C2 2 0) := by
  refine ⟨fun X => ?_⟩
  have hg : (ofAdd 1 : C2) ∈ jenningsSeries C2 2 1 := by
    rw [jenningsSeries]
    exact Subgroup.mem_top _
  obtain ⟨a, ⟨-, h⟩, -⟩ := X.existsUnique 1 le_rfl _ hg
  rw [show jenningsSeries C2 2 (1 + 1) = ⊥ from jenningsSeries_C2_add_two 0,
    Subgroup.mem_bot] at h
  simp at h

/-- In `𝔽₂[C₂]` the Jennings monomial `x̄ = x - 1` of a generator squares to `0` (which is why
the exponents run over `0 ≤ α < p`).
Catalogue: rt-con-jennings-basis. -/
theorem monomial_sq_eq_zero_C2 (X : JenningsGenerators C2 2 1) :
    X.monomial (ZMod 2) ![1] ^ 2 = 0 := by
  have hm : X.monomial (ZMod 2) ![1] = MonoidAlgebra.of (ZMod 2) C2 (X.x 0) - 1 := by
    simp [JenningsGenerators.monomial, List.ofFn_succ]
  have hx : MonoidAlgebra.of (ZMod 2) C2 (X.x 0) ^ 2 = 1 := by
    rw [← map_pow, sq_eq_one_C2, map_one]
  have h2 : (2 : MonoidAlgebra (ZMod 2) C2) = 0 := by
    rw [show (2 : MonoidAlgebra (ZMod 2) C2) = ((2 : ℕ) : MonoidAlgebra (ZMod 2) C2) from
      (Nat.cast_ofNat).symm, MonoidAlgebra.natCast_def,
      show ((2 : ℕ) : ZMod 2) = 0 from rfl]
    simp
  rw [hm, sub_sq, hx, h2, zero_mul, zero_mul, sub_zero, one_pow, one_add_one_eq_two, h2]

/-- The cyclic group `C₂` of order `p = 2` has the Jennings generating set `x₁ = ofAdd 1` of
layer `1`: `κ₁ / κ₂ = C₂ / 1` has the basis `{x₁}` and the higher quotients are trivial
(`|C₂| = 2¹`).
Catalogue: rt-con-jennings-basis. -/
def jenningsGenerators_C2 : JenningsGenerators C2 2 1 where
  x := fun _ => ofAdd 1
  layer := fun _ => 1
  one_le_layer := fun _ => le_rfl
  mem := fun _ => by
    rw [jenningsSeries]
    exact Subgroup.mem_top _
  existsUnique := by
    rintro (_ | _ | r) hr g hg
    · omega
    · rw [show jenningsSeries C2 2 (0 + 1 + 1) = ⊥ from jenningsSeries_C2_add_two 0]
      simp only [Subgroup.mem_bot, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
        List.prod_nil, mul_one, inv_mul_eq_one]
      have key : ∀ (g : C2) (c : Fin 2),
          ofAdd 1 ^ (c : ℕ) = g ↔ c = if g = 1 then 0 else 1 := by
        decide
      refine ⟨fun _ => if g = 1 then 0 else 1, ⟨fun _ h => absurd rfl h, (key g _).2 rfl⟩,
        fun b hb => funext fun j => ?_⟩
      rw [Subsingleton.elim j 0]
      exact (key g _).1 hb.2
    · rw [jenningsSeries_C2_add_two, Subgroup.mem_bot] at hg
      subst hg
      refine ⟨0, ⟨fun _ _ => rfl, by simp⟩, fun b hb => funext fun j => hb.1 j (by omega)⟩

end C2

section D8

open DihedralGroup
open scoped commutatorElement

/-- The dihedral group `D₈ = ⟨x, y | x⁴ = y² = 1, yxy = x⁻¹⟩` of order `8`, with `x = r 1` and
`y = sr 0`. -/
abbrev D8 : Type := DihedralGroup 4

/-- `⟨x²⟩ = {1, x²}` in `D₈`. -/
theorem mem_zpowers_r_two {g : D8} : g ∈ Subgroup.zpowers (r 2) ↔ g = 1 ∨ g = r 2 := by
  have ho : orderOf (r 2 : D8) = 2 := by
    rw [DihedralGroup.orderOf_r]
    rfl
  rw [(isOfFinOrder_of_finite _).mem_zpowers_iff_mem_range_orderOf, ho]
  revert g
  decide

/-- Every square in `D₈` lies in `⟨x²⟩`. -/
theorem sq_mem_zpowers_r_two (g : D8) : g ^ 2 ∈ Subgroup.zpowers (r 2) := by
  rw [mem_zpowers_r_two]
  revert g
  decide

/-- Every commutator in `D₈` lies in `⟨x²⟩`. -/
theorem commutatorElement_mem_zpowers_r_two (a b : D8) :
    ⁅a, b⁆ ∈ Subgroup.zpowers (r 2) := by
  rw [mem_zpowers_r_two]
  revert a b
  decide

/-- `κ_r(D₈) ⊆ ⟨x²⟩` for `r ≥ 2`. -/
theorem jenningsSeries_D8_le (m : ℕ) :
    jenningsSeries D8 2 (m + 2) ≤ Subgroup.zpowers (r 2) := by
  rw [jenningsSeries]
  refine sup_le (Subgroup.commutator_le.2 fun a _ b _ => commutatorElement_mem_zpowers_r_two a b)
    ((Subgroup.closure_le _).2 ?_)
  rintro _ ⟨g, -, rfl⟩
  exact sq_mem_zpowers_r_two g

/-- Webb's Example 6.4.2: the second Jennings term of `D₈` at `p = 2` is `κ₂ = ⟨x²⟩`.
See more: webb-finite-group-rep-theory, Example 6.4.2.
Catalogue: rt-con-jennings-series. -/
theorem jenningsSeries_D8_two : jenningsSeries D8 2 2 = Subgroup.zpowers (r 2) := by
  refine le_antisymm (jenningsSeries_D8_le 0) (Subgroup.zpowers_le.2 ?_)
  rw [show jenningsSeries D8 2 2 = jenningsSeries D8 2 (0 + 2) from rfl, jenningsSeries]
  refine Subgroup.mem_sup_right (Subgroup.subset_closure ⟨r 1, ?_, rfl⟩)
  rw [show (0 + 2 + 2 - 1) / 2 = 1 from rfl, jenningsSeries]
  exact Subgroup.mem_top _

/-- `κ_r(D₈) = 1` for every `r ≥ 3` at `p = 2`. -/
theorem jenningsSeries_D8_add_three (m : ℕ) : jenningsSeries D8 2 (m + 3) = ⊥ := by
  rw [show m + 3 = m + 1 + 2 from rfl, jenningsSeries, eq_bot_iff]
  have hz : ∀ g ∈ Subgroup.zpowers (r 2 : D8), ∀ h : D8, ⁅g, h⁆ = 1 ∧ g ^ 2 = 1 := by
    intro g hg
    rw [mem_zpowers_r_two] at hg
    revert g
    decide
  have hc : 2 ≤ (m + 1 + 2 + 2 - 1) / 2 := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hc
  refine sup_le (Subgroup.commutator_le.2 fun a ha b _ => ?_) ((Subgroup.closure_le _).2 ?_)
  · rw [Subgroup.mem_bot]
    exact (hz a (jenningsSeries_D8_le m ha) b).1
  · rintro _ ⟨g, hg, rfl⟩
    rw [hk, add_comm] at hg
    exact Subgroup.mem_bot.2 (hz g (jenningsSeries_D8_le k hg) 1).2

/-- Webb's Example 6.4.2: the Jennings series of `D₈` at `p = 2` ends at `κ₃ = 1`.
See more: webb-finite-group-rep-theory, Example 6.4.2.
Catalogue: rt-con-jennings-series. -/
theorem jenningsSeries_D8_three : jenningsSeries D8 2 3 = ⊥ :=
  jenningsSeries_D8_add_three 0

/-- Webb's choice of Jennings generators of `D₈` at `p = 2`: `x_{1,1} = x`, `x_{1,2} = y` of
layer `1` and `x_{2,1} = x²` of layer `2`, listed in the order `x, y, x²`
(`κ₁ / κ₂ ≅ C₂ × C₂`, `κ₂ / κ₃ ≅ C₂`, `|D₈| = 2³`).
See more: webb-finite-group-rep-theory, Example 6.4.2 (pdf p. 103, printed p. 96).
Catalogue: rt-con-jennings-basis. -/
def jenningsGenerators_D8 : JenningsGenerators D8 2 3 where
  x := ![r 1, sr 0, r 2]
  layer := ![1, 1, 2]
  one_le_layer := by decide
  mem := by
    intro j
    fin_cases j
    · show r 1 ∈ jenningsSeries D8 2 1
      rw [jenningsSeries]
      exact Subgroup.mem_top _
    · show sr 0 ∈ jenningsSeries D8 2 1
      rw [jenningsSeries]
      exact Subgroup.mem_top _
    · show r 2 ∈ jenningsSeries D8 2 2
      rw [jenningsSeries_D8_two]
      exact Subgroup.mem_zpowers _
  existsUnique := by
    rintro (_ | _ | _ | m) hr g hg
    · omega
    · rw [show jenningsSeries D8 2 (0 + 1 + 1) = jenningsSeries D8 2 2 from rfl,
        jenningsSeries_D8_two]
      simp only [mem_zpowers_r_two]
      clear hg
      revert g
      unfold ExistsUnique
      decide
    · rw [show jenningsSeries D8 2 (0 + 1 + 1 + 1) = jenningsSeries D8 2 (0 + 3) from rfl,
        jenningsSeries_D8_add_three]
      simp only [Subgroup.mem_bot]
      rw [show jenningsSeries D8 2 (0 + 1 + 1) = jenningsSeries D8 2 2 from rfl,
        jenningsSeries_D8_two, mem_zpowers_r_two] at hg
      revert g
      unfold ExistsUnique
      decide
    · rw [show m + 1 + 1 + 1 = m + 3 from rfl, jenningsSeries_D8_add_three,
        Subgroup.mem_bot] at hg
      subst hg
      refine ⟨0, ⟨fun _ _ => rfl, ?_⟩, fun b hb => funext fun j => hb.1 j ?_⟩
      · simp only [Pi.zero_apply, Fin.val_zero, pow_zero, List.ofFn_const, List.prod_replicate,
          one_pow, inv_one, mul_one]
        exact Subgroup.one_mem _
      · have hl : (![1, 1, 2] : Fin 3 → ℕ) j ≤ 2 := by fin_cases j <;> decide
        omega

/-- Webb's Example 6.4.2: `D₈` has Jennings generators `x, y, x²` of layers `1, 1, 2`.
See more: webb-finite-group-rep-theory, Example 6.4.2.
Catalogue: rt-con-jennings-basis. -/
theorem exists_jenningsGenerators_D8 :
    ∃ X : JenningsGenerators D8 2 3, X.x = ![r 1, sr 0, r 2] ∧ X.layer = ![1, 1, 2] :=
  ⟨jenningsGenerators_D8, rfl, rfl⟩

/-- Webb's Example 6.4.2: the top Jennings monomial `x̄ ȳ x̄₂` of `D₈` (`α = (1, 1, 1)`) has
weight `1 + 1 + 2 = 4`.
See more: webb-finite-group-rep-theory, Example 6.4.2.
Catalogue: rt-con-jennings-basis. -/
theorem weight_top_jenningsGenerators_D8 : jenningsGenerators_D8.weight ![1, 1, 1] = 4 := by
  decide

end D8

end JenningsSanity
