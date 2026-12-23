import Canon.Published3.Braid.RelativeMarkov
import Canon.Lemmas.Braid.Stabilisation
import Canon.Lemmas.Braid.Perm
import Mathlib.Tactic

/-!
# Tests for Markov moves on braids with open strands

Moves on braids with few strands, and pairs of braids that no move relates. With no open strand
the equivalence is Markov equivalence, and an equivalence with more open strands implies the one
with fewer. The order in which the open ends are joined is not changed by any move; this tells
apart braids that are conjugate, but only by a crossing of open strands.
-/

namespace Published3.Braid.RelativeMarkovSanity

open _root_.Braid BraidGroup

/-! ### Examples of moves -/

/-- A conjugation by a crossing of closed strands is a move. -/
theorem move_conj {p n : ℕ} (i : Fin (n - 1)) (hi : p ≤ i.val) (β : BraidGroup n) :
    RelativeMarkovMove p ⟨n, β⟩ ⟨n, (σ i)⁻¹ * β * σ i⟩ :=
  Or.inl ⟨i, hi, Or.inl rfl⟩

/-- A conjugation by the inverse of a crossing of closed strands is a move. -/
theorem move_conj_inv {p n : ℕ} (i : Fin (n - 1)) (hi : p ≤ i.val) (β : BraidGroup n) :
    RelativeMarkovMove p ⟨n, β⟩ ⟨n, σ i * β * (σ i)⁻¹⟩ :=
  Or.inl ⟨i, hi, Or.inr rfl⟩

/-- A positive crossing with a new last strand may be inserted between two factors. -/
theorem move_insert {p n : ℕ} (hp : p ≤ n + 1) (α β : BraidGroup (n + 1)) :
    RelativeMarkovMove p ⟨n + 1, α * β⟩
      ⟨n + 2, inclSucc (n + 1) α * σ (n := n + 2) (Fin.last n) * inclSucc (n + 1) β⟩ :=
  Or.inr (Or.inl ⟨hp, Fin.last n, α, β, rfl, rfl, Or.inl rfl⟩)

/-- A negative crossing with a new last strand may be inserted between two factors. -/
theorem move_insert_inv {p n : ℕ} (hp : p ≤ n + 1) (α β : BraidGroup (n + 1)) :
    RelativeMarkovMove p ⟨n + 1, α * β⟩
      ⟨n + 2, inclSucc (n + 1) α * (σ (n := n + 2) (Fin.last n))⁻¹ * inclSucc (n + 1) β⟩ :=
  Or.inr (Or.inl ⟨hp, Fin.last n, α, β, rfl, rfl, Or.inr rfl⟩)

/-- Every move can be undone by a move. -/
theorem move_symm {p : ℕ} {x y : Σ n, BraidGroup n} (h : RelativeMarkovMove p x y) :
    RelativeMarkovMove p y x := by
  obtain ⟨n, β⟩ := x
  rcases h with ⟨i, hi, rfl | rfl⟩ | h | h
  · refine Or.inl ⟨i, hi, Or.inr ?_⟩
    congr 1
    simp [mul_assoc]
  · refine Or.inl ⟨i, hi, Or.inl ?_⟩
    congr 1
    simp [mul_assoc]
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

/-- On three strands with one open strand, the crossing of the closed strands conjugates. -/
theorem move_three : RelativeMarkovMove 1 ⟨3, σ 0⟩ ⟨3, (σ 1)⁻¹ * σ 0 * σ 1⟩ :=
  move_conj 1 le_rfl _

/-- An open strand may be doubled back once: with two open strands `σ 0` becomes `σ 0 * σ 1`. -/
theorem move_two_open : RelativeMarkovMove 2 ⟨2, σ 0⟩ ⟨3, σ 0 * σ 1⟩ := by
  have h := move_insert (p := 2) (n := 1) le_rfl (σ 0) 1
  rw [map_one, mul_one, mul_one, inclSucc_σ] at h
  exact h

/-- The new crossing may stand between two old ones. -/
theorem move_between : RelativeMarkovMove 2 ⟨2, σ 0 * σ 0⟩ ⟨3, σ 0 * σ 1 * σ 0⟩ := by
  have h := move_insert (p := 2) (n := 1) le_rfl (σ 0) (σ 0)
  rw [inclSucc_σ] at h
  exact h

/-! ### Pairs that no move relates -/

/-- A strand that would have to stay open cannot be added: with two open strands, the trivial
braid on one strand has no stabilisation. -/
theorem not_move_one_two : ¬ RelativeMarkovMove 2 ⟨1, 1⟩ ⟨2, σ 0⟩ := by
  rintro (⟨i, -⟩ | ⟨h, -⟩ | ⟨h, i, α, β, -, -, h' | h'⟩)
  · exact i.elim0
  · exact absurd h (by norm_num)
  · exact absurd (congrArg Sigma.fst h') (by norm_num)
  · exact absurd (congrArg Sigma.fst h') (by norm_num)

/-- With three open strands, conjugation by the crossing of the first two is not a move. -/
theorem not_move_conj_open : ¬ RelativeMarkovMove 3 ⟨3, σ 0 * σ 1⟩ ⟨3, σ 1 * σ 0⟩ := by
  rintro (⟨i, hi, -⟩ | ⟨-, i, α, β, -, -, h' | h'⟩ | ⟨-, i, α, β, -, -, h' | h'⟩)
  · have := i.isLt
    simp only at this hi
    omega
  all_goals exact absurd (congrArg Sigma.fst h') (by norm_num)

/-- Braids on fewer than `p` strands are related to nothing. -/
theorem not_move_of_lt {p : ℕ} {x y : Σ n, BraidGroup n} (hx : x.1 < p) :
    ¬ RelativeMarkovMove p x y := by
  rintro (⟨i, hi, -⟩ | ⟨h, -⟩ | ⟨h, i, α, β, -, -, h' | h'⟩)
  · have := i.isLt
    omega
  · omega
  all_goals
    rw [h'] at hx
    simp only at hx
    omega

/-! ### Comparison with Markov equivalence -/

/-- An equivalence relative to more open strands implies the one relative to fewer. -/
theorem equiv_mono {p q : ℕ} (hpq : p ≤ q) {x y : Σ n, BraidGroup n}
    (h : RelativeMarkovEquiv q x y) : RelativeMarkovEquiv p x y := by
  refine Relation.EqvGen.mono (fun a b hab => ?_) x y h
  rcases hab with ⟨i, hi, h⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl ⟨i, hpq.trans hi, h⟩
  · exact Or.inr (Or.inl ⟨hpq.trans h, h'⟩)
  · exact Or.inr (Or.inr ⟨hpq.trans h, h'⟩)

/-- A stabilisation at any level is a Markov equivalence: the lower factor is carried around the
closure and back. -/
theorem markovEquiv_of_isInsertion {p : ℕ} {x y : Σ n, BraidGroup n} (h : IsInsertion p x y) :
    MarkovEquiv x y := by
  obtain ⟨n, γ⟩ := x
  obtain ⟨-, (i : Fin n), (α : BraidGroup n), (β : BraidGroup n), hi, (rfl : γ = α * β), h⟩ := h
  have h1 : MarkovEquiv ⟨n, α * β⟩ ⟨n, β * α⟩ := .of_move (.mul_comm α β)
  rcases h with rfl | rfl
  · have h2 : MarkovEquiv ⟨n, β * α⟩ ⟨n + 1, inclSucc n (β * α) * σ (n := n + 1) i⟩ :=
      .of_move (.of_isStabilisation ⟨i, hi, Or.inl rfl⟩)
    refine (h1.trans h2).trans ?_
    rw [map_mul, mul_assoc]
    exact .of_move (.mul_comm _ _)
  · have h2 : MarkovEquiv ⟨n, β * α⟩ ⟨n + 1, inclSucc n (β * α) * (σ (n := n + 1) i)⁻¹⟩ :=
      .of_move (.of_isStabilisation ⟨i, hi, Or.inr rfl⟩)
    refine (h1.trans h2).trans ?_
    rw [map_mul, mul_assoc]
    exact .of_move (.mul_comm _ _)

/-- With no open strand the equivalence is Markov equivalence. -/
theorem equiv_zero_iff {x y : Σ n, BraidGroup n} :
    RelativeMarkovEquiv 0 x y ↔ MarkovEquiv x y := by
  constructor
  · intro h
    induction h with
    | rel a b h =>
      obtain ⟨n, γ⟩ := a
      rcases h with ⟨i, -, rfl | rfl⟩ | h | h
      · exact .conj (σ i) γ
      · exact .of_move (.conj' (σ i) γ)
      · exact markovEquiv_of_isInsertion h
      · exact (markovEquiv_of_isInsertion h).symm
    | refl a => exact .refl a
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · have conj {n : ℕ} (α : BraidGroup n) :
        ∀ γ : BraidGroup n, RelativeMarkovEquiv 0 ⟨n, γ⟩ ⟨n, α⁻¹ * γ * α⟩ := by
      have hα : α ∈ Subgroup.closure (Set.range (σ : Fin (n - 1) → BraidGroup n)) := by
        rw [closure_range_σ]; trivial
      induction hα using Subgroup.closure_induction with
      | mem a ha =>
        obtain ⟨i, rfl⟩ := ha
        exact fun γ => .rel _ _ (move_conj i (Nat.zero_le _) γ)
      | one => exact fun γ => by rw [inv_one, one_mul, mul_one]; exact .refl _
      | mul a b _ _ iha ihb =>
        intro γ
        have h := (iha γ).trans _ _ _ (ihb (a⁻¹ * γ * a))
        rwa [show b⁻¹ * (a⁻¹ * γ * a) * b = (a * b)⁻¹ * γ * (a * b) by group] at h
      | inv a _ iha =>
        intro γ
        have h := iha (a * γ * a⁻¹)
        rw [show a⁻¹ * (a * γ * a⁻¹) * a = γ by group] at h
        rw [inv_inv]
        exact h.symm
    have stab {a b : Σ n, BraidGroup n} (h : IsStabilisation a b) :
        RelativeMarkovEquiv 0 a b := by
      obtain ⟨n, γ⟩ := a
      obtain ⟨i, hi, h⟩ := h
      refine .rel _ _ (Or.inr (Or.inl ⟨Nat.zero_le _, i, γ, 1, hi, (mul_one γ).symm, ?_⟩))
      simpa using h
    intro h
    induction h with
    | rel a b h =>
      obtain ⟨n, γ⟩ := a
      rcases h with ⟨α, rfl⟩ | h | h
      · exact conj α γ
      · exact stab h
      · exact (stab h).symm
    | refl a => exact .refl a
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂

/-- Relative equivalence implies Markov equivalence, whatever strands are open. -/
theorem markovEquiv {p : ℕ} {x y : Σ n, BraidGroup n} (h : RelativeMarkovEquiv p x y) :
    MarkovEquiv x y :=
  equiv_zero_iff.1 (equiv_mono (Nat.zero_le p) h)

/-! ### The ends of the open strands -/

/-- The permutation of a braid, as a permutation of the natural numbers: `σ i` exchanges `i` and
`i + 1`. -/
def natPerm (n : ℕ) : BraidGroup n →* Equiv.Perm ℕ :=
  lift (fun i => Equiv.swap i.val (i.val + 1))
    (fun i j h => by
      refine Equiv.ext fun k => ?_
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      split_ifs <;> omega)
    (fun i j h => by
      have h1 := Equiv.swap_mul_swap_mul_swap (x := i.val + 2) (y := i.val + 1) (z := i.val)
        (by omega) (by omega)
      have h2 := Equiv.swap_mul_swap_mul_swap (x := i.val) (y := i.val + 1) (z := i.val + 2)
        (by omega) (by omega)
      rw [Equiv.swap_comm (i.val + 1) i.val, Equiv.swap_comm (i.val + 2) (i.val + 1)] at h1
      rw [← h, h1, h2, Equiv.swap_comm])

/-- The value of `natPerm` on a generator. -/
theorem natPerm_σ {n : ℕ} (i : Fin (n - 1)) :
    natPerm n (σ i) = Equiv.swap i.val (i.val + 1) :=
  lift_σ _ _ _ i

/-- Adding a strand does not change the permutation of the natural numbers. -/
theorem natPerm_inclSucc (n : ℕ) (β : BraidGroup n) :
    natPerm (n + 1) (inclSucc n β) = natPerm n β := by
  have h : (natPerm (n + 1)).comp (inclSucc n) = natPerm n := by
    refine hom_ext fun i => ?_
    rw [MonoidHom.comp_apply, inclSucc_σ, natPerm_σ, natPerm_σ]
  exact DFunLike.congr_fun h β

/-- The permutation of a braid on `n` strands fixes the numbers from `n` on. -/
theorem natPerm_of_le {n k : ℕ} (hk : n ≤ k) (β : BraidGroup n) : natPerm n β k = k := by
  have hβ : β ∈ Subgroup.closure (Set.range (σ : Fin (n - 1) → BraidGroup n)) := by
    rw [closure_range_σ]; trivial
  induction hβ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have := i.isLt
    rw [natPerm_σ, Equiv.swap_apply_of_ne_of_ne] <;> omega
  | one => rw [map_one, Equiv.Perm.one_apply]
  | mul x y _ _ hx hy => rw [map_mul, Equiv.Perm.mul_apply, hy, hx]
  | inv x _ hx => rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hx]

/-- Under the permutation `π`, with the numbers from `p` on closed up, the end `a` is joined to
the end `b < p`: the points `π a, π (π a), …` are closed ends until `b` is reached. -/
inductive Joins (p : ℕ) (π : Equiv.Perm ℕ) : ℕ → ℕ → Prop
  | arrive (a : ℕ) : π a < p → Joins p π a (π a)
  | pass (a b : ℕ) : p ≤ π a → Joins p π (π a) b → Joins p π a b

/-- An end is joined to one open end at most. -/
theorem Joins.unique {p : ℕ} {π : Equiv.Perm ℕ} {a b c : ℕ} (hb : Joins p π a b)
    (hc : Joins p π a c) : b = c := by
  induction hb with
  | arrive a h =>
    cases hc with
    | arrive _ _ => rfl
    | pass _ _ h' _ => omega
  | pass a b h _ ih =>
    cases hc with
    | arrive _ h' => omega
    | pass _ _ _ h' => exact ih h'

/-- Conjugation by a permutation of the closed ends does not change how open ends are joined. -/
theorem Joins.conj {p : ℕ} {π τ : Equiv.Perm ℕ} (hτ : ∀ k < p, τ k = k) {a b : ℕ}
    (h : Joins p π a b) : Joins p (τ * π * τ⁻¹) (τ a) b := by
  have hle {k : ℕ} (hk : p ≤ k) : p ≤ τ k := by
    by_contra! h'
    have := τ.injective (hτ _ h')
    omega
  have hπ (k : ℕ) : (τ * π * τ⁻¹) (τ k) = τ (π k) := by simp
  induction h with
  | arrive a h =>
    have h1 := Joins.arrive (p := p) (π := τ * π * τ⁻¹) (τ a) (by rw [hπ, hτ _ h]; exact h)
    rwa [hπ, hτ _ h] at h1
  | pass a b h _ ih => exact .pass _ _ (by rw [hπ]; exact hle h) (by rwa [hπ])

/-- Where the permutation `α * swap m n * β` sends a point that `β` moves to `m`, and where it
sends the new point `n`. -/
theorem insert_apply {n m : ℕ} {α β : Equiv.Perm ℕ} (hα : α n = n) (hβ : β n = n) :
    (∀ a, β a = m → (α * Equiv.swap m n * β) a = n) ∧ (α * Equiv.swap m n * β) n = α m ∧
      ∀ a, β a ≠ m → a ≠ n → (α * Equiv.swap m n * β) a = (α * β) a := by
  refine ⟨fun a h => by simp [h, hα], by simp [hβ], fun a h ha => ?_⟩
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne h fun h => ha (β.injective (h.trans hβ.symm))]

/-- Inserting a crossing with a new closed strand does not change how the old ends are joined;
the new end `n` is joined to where the strand through `m` leads. -/
theorem Joins.of_insert {p n m : ℕ} (hp : p ≤ n) {α β : Equiv.Perm ℕ} (hα : α n = n)
    (hβ : β n = n) (hm : m ≠ n) {a b : ℕ} (h : Joins p (α * Equiv.swap m n * β) a b) :
    (a ≠ n → Joins p (α * β) a b) ∧
      (a = n → α m = b ∧ b < p ∨ p ≤ α m ∧ Joins p (α * β) (α m) b) := by
  obtain ⟨h1, h2, h3⟩ := insert_apply (m := m) hα hβ
  have hm' : α m ≠ n := fun h => hm (α.injective (h.trans hα.symm))
  induction h with
  | arrive a h =>
    refine ⟨fun ha => ?_, fun ha => Or.inl ?_⟩
    · have hb : β a ≠ m := fun hb => by rw [h1 a hb] at h; omega
      rw [h3 a hb ha] at h ⊢
      exact .arrive a h
    · subst ha
      exact ⟨h2.symm, h⟩
  | pass a b h _ ih =>
    refine ⟨fun ha => ?_, fun ha => Or.inr ?_⟩
    · by_cases hb : β a = m
      · have hab : (α * β) a = α m := by rw [Equiv.Perm.mul_apply, hb]
        rcases ih.2 (h1 a hb) with ⟨rfl, h'⟩ | ⟨h', h''⟩
        · rw [← hab] at h' ⊢
          exact .arrive a h'
        · exact .pass a b (by rwa [hab]) (by rwa [hab])
      · rw [h3 a hb ha] at h ih
        refine .pass a b h (ih.1 fun h' => ha ?_)
        exact (α * β).injective (h'.trans (by simp [hα, hβ]))
    · subst ha
      rw [h2] at h ih
      exact ⟨h, ih.1 hm'⟩

/-- An open end that is joined to an open end stays joined to it when a crossing with a new
closed strand is inserted. -/
theorem Joins.insert {p n m : ℕ} (hp : p ≤ n) {α β : Equiv.Perm ℕ} (hα : α n = n)
    (hβ : β n = n) {a b : ℕ} (ha : a ≠ n) (h : Joins p (α * β) a b) :
    Joins p (α * Equiv.swap m n * β) a b := by
  obtain ⟨h1, h2, h3⟩ := insert_apply (m := m) hα hβ
  induction h with
  | arrive a h =>
    by_cases hb : β a = m
    · have hab : (α * β) a = (α * Equiv.swap m n * β) n := by rw [h2, Equiv.Perm.mul_apply, hb]
      refine .pass _ _ (by rwa [h1 a hb]) ?_
      rw [h1 a hb, hab]
      exact .arrive _ (by rwa [← hab])
    · rw [← h3 a hb ha] at h ⊢
      exact .arrive _ h
  | pass a b h _ ih =>
    have ih := ih fun h' => ha ((α * β).injective (h'.trans (by simp [hα, hβ])))
    by_cases hb : β a = m
    · have hab : (α * β) a = (α * Equiv.swap m n * β) n := by rw [h2, Equiv.Perm.mul_apply, hb]
      rw [hab] at h ih
      refine .pass _ _ (by rwa [h1 a hb]) ?_
      rw [h1 a hb]
      exact .pass _ _ h ih
    · rw [← h3 a hb ha] at h ih
      exact .pass _ _ h ih

/-- No move changes how the open ends are joined: closing up the strands from `p` on, the open
end `a` is joined to the open end `b` for `x` exactly when it is for `y`. -/
theorem joins_iff {p : ℕ} {x y : Σ n, BraidGroup n} (h : RelativeMarkovEquiv p x y) {a b : ℕ}
    (ha : a < p) : Joins p (natPerm x.1 x.2) a b ↔ Joins p (natPerm y.1 y.2) a b := by
  have conj {n : ℕ} {g : BraidGroup n} (hg : ∀ k < p, natPerm n g k = k) {β : BraidGroup n}
      (h : Joins p (natPerm n β) a b) : Joins p (natPerm n (g * β * g⁻¹)) a b := by
    have h1 := h.conj hg
    rwa [hg a ha, ← map_inv, ← map_mul, ← map_mul] at h1
  have conj_iff {n : ℕ} {g : BraidGroup n} (hg : ∀ k < p, natPerm n g k = k) (β : BraidGroup n) :
      Joins p (natPerm n β) a b ↔ Joins p (natPerm n (g * β * g⁻¹)) a b := by
    refine ⟨conj hg, fun h => ?_⟩
    have hg' (k : ℕ) (hk : k < p) : natPerm n g⁻¹ k = k := by
      rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hg k hk]
    have h1 := conj hg' h
    rwa [show g⁻¹ * (g * β * g⁻¹) * g⁻¹⁻¹ = β by group] at h1
  have fix {n : ℕ} {i : Fin (n - 1)} (hi : p ≤ i.val) (k : ℕ) (hk : k < p) :
      natPerm n (σ i) k = k := by
    rw [natPerm_σ, Equiv.swap_apply_of_ne_of_ne] <;> omega
  have insert {x y : Σ n, BraidGroup n} (h : IsInsertion p x y) :
      Joins p (natPerm x.1 x.2) a b ↔ Joins p (natPerm y.1 y.2) a b := by
    obtain ⟨n, γ⟩ := x
    obtain ⟨hp, (i : Fin n), (α : BraidGroup n), (β : BraidGroup n), hi, (rfl : γ = α * β), h⟩ := h
    have hn : natPerm (n + 1) (σ (n := n + 1) i) = Equiv.swap i.val n := by
      rw [natPerm_σ]
      exact congrArg _ hi
    have hy : natPerm y.1 y.2 = natPerm n α * Equiv.swap i.val n * natPerm n β := by
      rcases h with rfl | rfl
      · simp only [map_mul, natPerm_inclSucc, hn]
      · simp only [map_mul, map_inv, natPerm_inclSucc, hn, Equiv.swap_inv]
    have hp : p ≤ n := hp
    have hi : i.val ≠ n := i.isLt.ne
    rw [hy, map_mul]
    exact ⟨fun h => h.insert hp (natPerm_of_le le_rfl α) (natPerm_of_le le_rfl β) (by omega),
      fun h => (h.of_insert hp (natPerm_of_le le_rfl α) (natPerm_of_le le_rfl β) hi).1 (by omega)⟩
  induction h with
  | rel x y h =>
    obtain ⟨n, β⟩ := x
    rcases h with ⟨i, hi, rfl | rfl⟩ | h | h
    · have h1 := conj_iff (fix hi) ((σ i)⁻¹ * β * σ i)
      rw [show σ i * ((σ i)⁻¹ * β * σ i) * (σ i)⁻¹ = β by group] at h1
      exact h1.symm
    · exact conj_iff (fix hi) β
    · exact insert h
    · exact (insert h).symm
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- With three open strands `σ 0 * σ 1` and `σ 1 * σ 0` are not equivalent: the end `0` is joined
to the end `1` in the first and to the end `2` in the second. -/
theorem not_equiv_three : ¬ RelativeMarkovEquiv 3 ⟨3, σ 0 * σ 1⟩ ⟨3, σ 1 * σ 0⟩ := by
  intro h
  have h1 : natPerm 3 (σ 0 * σ 1) 0 = 1 := by rw [map_mul, natPerm_σ, natPerm_σ]; rfl
  have h2 : natPerm 3 (σ 1 * σ 0) 0 = 2 := by rw [map_mul, natPerm_σ, natPerm_σ]; rfl
  have h3 := Joins.arrive (p := 3) (π := natPerm 3 (σ 0 * σ 1)) 0 (by rw [h1]; norm_num)
  have h4 := Joins.arrive (p := 3) (π := natPerm 3 (σ 1 * σ 0)) 0 (by rw [h2]; norm_num)
  have h5 := ((joins_iff h (by norm_num)).1 h3).unique h4
  rw [h1, h2] at h5
  exact absurd h5 (by norm_num)

/-- The same two braids are conjugate, so with no open strand they are equivalent. -/
theorem equiv_zero_three : RelativeMarkovEquiv 0 ⟨3, σ 0 * σ 1⟩ ⟨3, σ 1 * σ 0⟩ :=
  equiv_zero_iff.2 (.of_move (.mul_comm _ _))

end Published3.Braid.RelativeMarkovSanity
