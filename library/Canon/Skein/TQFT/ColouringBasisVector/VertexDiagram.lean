import Canon.Skein.TQFT.ColouringBasisVector
import Canon.Skein.Spider.TemperleyLieb
import Mathlib.GroupTheory.Perm.Cycle.Type


namespace Spider.CrossinglessMatching

def vertexArcCounts (a b c : ℕ) : ℕ × ℕ × ℕ :=
  ((a + b - c) / 2, (a + c - b) / 2, (b + c - a) / 2)

theorem vertexArcCounts_add {a b c : ℕ} (hc : c ≤ a + b) (hb : b ≤ a + c) (ha : a ≤ b + c)
    (he : Even (a + b + c)) :
    (vertexArcCounts a b c).1 + (vertexArcCounts a b c).2.1 = a ∧
      (vertexArcCounts a b c).1 + (vertexArcCounts a b c).2.2 = b ∧
      (vertexArcCounts a b c).2.1 + (vertexArcCounts a b c).2.2 = c := by
  obtain ⟨k, hk⟩ := he
  simp only [vertexArcCounts]
  omega

def vertexPartner (a b c p : ℕ) : ℕ :=
  if p < (a + c - b) / 2 then a + b + c - 1 - p
  else if p < a + (a + b - c) / 2 then 2 * a - 1 - p
  else if p < a + b + (b + c - a) / 2 then 2 * (a + b) - 1 - p
  else a + b + c - 1 - p

section

variable {a b c : ℕ} (hc : c ≤ a + b) (hb : b ≤ a + c) (ha : a ≤ b + c)
  (he : Even (a + b + c))

include hc hb ha he

theorem vertexPartner_lt {p : ℕ} (hp : p < a + b + c) : vertexPartner a b c p < a + b + c := by
  obtain ⟨k, hk⟩ := he
  simp only [vertexPartner]
  split_ifs <;> omega

theorem vertexPartner_vertexPartner {p : ℕ} (hp : p < a + b + c) :
    vertexPartner a b c (vertexPartner a b c p) = p := by
  obtain ⟨k, hk⟩ := he
  simp only [vertexPartner]
  split_ifs <;> omega

omit ha in
theorem vertexPartner_ne {p : ℕ} (hp : p < a + b + c) : vertexPartner a b c p ≠ p := by
  obtain ⟨k, hk⟩ := he
  simp only [vertexPartner]
  split_ifs <;> omega

theorem vertexPartner_noncrossing {i j : ℕ} (hi : i < a + b + c) (hj : j < a + b + c) :
    ¬ (i < j ∧ j < vertexPartner a b c i ∧ vertexPartner a b c i < vertexPartner a b c j) := by
  obtain ⟨k, hk⟩ := he
  simp only [vertexPartner]
  split_ifs <;> omega

end

theorem sum_three (a b c : ℕ) : ([a, b, c] : List ℕ).sum = a + b + c := by
  simp only [List.sum_cons, List.sum_nil]
  omega

def vertexMatching (a b c : ℕ) (hc : c ≤ a + b) (hb : b ≤ a + c) (ha : a ≤ b + c)
    (he : Even (a + b + c)) : CrossinglessMatching ([a, b, c] : List ℕ).sum where
  partner i := ⟨vertexPartner a b c i,
    lt_of_lt_of_eq (vertexPartner_lt hc hb ha he (lt_of_lt_of_eq i.2 (sum_three a b c)))
      (sum_three a b c).symm⟩
  involutive i :=
    Fin.ext (vertexPartner_vertexPartner hc hb ha he (lt_of_lt_of_eq i.2 (sum_three a b c)))
  ne_self i h :=
    vertexPartner_ne hc hb he (lt_of_lt_of_eq i.2 (sum_three a b c)) (congrArg Fin.val h)
  noncrossing i j h := by
    have hi := lt_of_lt_of_eq i.2 (sum_three a b c)
    have hj := lt_of_lt_of_eq j.2 (sum_three a b c)
    simp only [Fin.lt_def] at h
    exact vertexPartner_noncrossing hc hb ha he hi hj h

theorem vertexMatching_partner_val {a b c : ℕ} (hc : c ≤ a + b) (hb : b ≤ a + c)
    (ha : a ≤ b + c) (he : Even (a + b + c)) (i : Fin ([a, b, c] : List ℕ).sum) :
    ((vertexMatching a b c hc hb ha he).partner i : ℕ) = vertexPartner a b c i :=
  rfl

theorem vertexMatching_isClasped {a b c : ℕ} (hc : c ≤ a + b) (hb : b ≤ a + c)
    (ha : a ≤ b + c) (he : Even (a + b + c)) :
    (vertexMatching a b c hc hb ha he).IsClasped [a, b, c] := by
  rintro i ⟨l, hl, h1, h2, h3, h4⟩
  have hi := lt_of_lt_of_eq i.2 (sum_three a b c)
  rw [vertexMatching_partner_val] at h2 h4
  obtain ⟨k, hk⟩ := he
  simp only [List.length_cons, List.length_nil] at hl
  interval_cases l <;>
    simp only [List.take, List.sum_cons, List.sum_nil, add_zero] at h1 h2 h3 h4 <;>
    simp only [vertexPartner] at h2 h4 <;>
    split_ifs at h2 h4 <;> omega

theorem even_points {n : ℕ} (m : CrossinglessMatching n) : Even n := by
  classical
  let f : Function.End (Fin n) := m.partner
  have hf : f ^ 2 ^ 1 = 1 := by
    funext i
    exact m.involutive i
  have h := @Equiv.Perm.card_fixedPoints_modEq (Fin n) _ _ f 2 1 ⟨Nat.prime_two⟩ hf
  have h0 : Fintype.card (Function.fixedPoints f) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun x => m.ne_self x.1 x.2⟩
  rw [h0, Fintype.card_fin] at h
  exact Nat.even_iff.2 h

theorem triangle_of_isClasped {a b c : ℕ} (m : CrossinglessMatching ([a, b, c] : List ℕ).sum)
    (hm : m.IsClasped [a, b, c]) : a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b := by
  have hs := sum_three a b c
  have hp : ∀ i, ((m.partner i : Fin _) : ℕ) < a + b + c :=
    fun i => lt_of_lt_of_eq (m.partner i).2 hs
  have hnot : ∀ i : Fin ([a, b, c] : List ℕ).sum, ∀ l < 3,
      ¬ (([a, b, c].take l).sum ≤ i ∧ ([a, b, c].take l).sum ≤ m.partner i ∧
        i < ([a, b, c].take (l + 1)).sum ∧ m.partner i < ([a, b, c].take (l + 1)).sum) :=
    fun i l hl h => hm i ⟨l, hl, h⟩
  have hinj : ∀ i j : Fin ([a, b, c] : List ℕ).sum,
      (m.partner i : ℕ) = m.partner j → i = j := by
    intro i j h
    have := congrArg m.partner (Fin.ext h)
    rwa [m.involutive, m.involutive] at this
  refine ⟨?_, ?_, ?_⟩
  · let P : Fin a → Fin ([a, b, c] : List ℕ).sum := fun k => ⟨k, by omega⟩
    have hP : ∀ k, a ≤ (m.partner (P k) : ℕ) := by
      intro k
      have n1 := hnot (P k) 0 (by norm_num)
      have hk : ((P k : Fin _) : ℕ) < a := k.2
      simp only [List.take, List.sum_cons, List.sum_nil] at n1
      omega
    let g : Fin a → Fin (b + c) := fun k =>
      ⟨(m.partner (P k) : ℕ) - a, by
        have h1 := hp (P k)
        have h2 := hP k
        omega⟩
    have hg : Function.Injective g := by
      intro k k' h
      have e := congrArg Fin.val h
      simp only [g] at e
      have := hinj (P k) (P k') (by have := hP k; have := hP k'; omega)
      exact Fin.ext (by simpa [P] using congrArg Fin.val this)
    simpa using Fintype.card_le_of_injective g hg
  · let P : Fin b → Fin ([a, b, c] : List ℕ).sum := fun k => ⟨a + k, by omega⟩
    have hP : ∀ k, (m.partner (P k) : ℕ) < a ∨ a + b ≤ (m.partner (P k) : ℕ) := by
      intro k
      have n1 := hnot (P k) 1 (by norm_num)
      have hk : ((P k : Fin _) : ℕ) = a + k := rfl
      have hk' := k.2
      simp only [List.take, List.sum_cons, List.sum_nil] at n1
      omega
    let g : Fin b → Fin (a + c) := fun k =>
      ⟨if (m.partner (P k) : ℕ) < a then m.partner (P k) else (m.partner (P k) : ℕ) - b, by
        have h1 := hp (P k)
        have h2 := hP k
        split_ifs <;> omega⟩
    have hg : Function.Injective g := by
      intro k k' h
      have e := congrArg Fin.val h
      simp only [g] at e
      have := hinj (P k) (P k') (by
        have := hP k
        have := hP k'
        split_ifs at e <;> omega)
      exact Fin.ext (by simpa [P] using congrArg Fin.val this)
    simpa using Fintype.card_le_of_injective g hg
  · let P : Fin c → Fin ([a, b, c] : List ℕ).sum := fun k => ⟨a + b + k, by omega⟩
    have hP : ∀ k, (m.partner (P k) : ℕ) < a + b := by
      intro k
      have n1 := hnot (P k) 2 (by norm_num)
      have hk : ((P k : Fin _) : ℕ) = a + b + k := rfl
      have hk' := k.2
      have h1 := hp (P k)
      simp only [List.take, List.sum_cons, List.sum_nil] at n1
      omega
    let g : Fin c → Fin (a + b) := fun k => ⟨m.partner (P k), hP k⟩
    have hg : Function.Injective g := by
      intro k k' h
      have e : (g k : ℕ) = g k' := congrArg Fin.val h
      have := hinj (P k) (P k') e
      exact Fin.ext (by simpa [P] using congrArg Fin.val this)
    simpa using Fintype.card_le_of_injective g hg

theorem exists_isClasped_iff (a b c : ℕ) :
    (∃ m : CrossinglessMatching ([a, b, c] : List ℕ).sum, m.IsClasped [a, b, c]) ↔
      c ≤ a + b ∧ b ≤ a + c ∧ a ≤ b + c ∧ Even (a + b + c) := by
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨ha, hb, hc⟩ := triangle_of_isClasped m hm
    exact ⟨hc, hb, ha, sum_three a b c ▸ even_points m⟩
  · rintro ⟨hc, hb, ha, he⟩
    exact ⟨vertexMatching a b c hc hb ha he, vertexMatching_isClasped hc hb ha he⟩

end Spider.CrossinglessMatching
