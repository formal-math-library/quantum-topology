/-
Cyclically reduced products for a group split along two subgroups, under an abstract degree.
-/
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRigidity.Bending

/-!
# Reduced products and degrees

For two subgroups generating a group, a degree is a relation invariant under conjugation for which
a product of `l` pairs outside the intersection has degree at least `l`.  An element of degree zero
is conjugate into a subgroup, and a conjugator between elements with a product of degree at most
one is a product of elements of their subgroups.

## Main results

* `LowDimensionalTopology.SUn.IsDegreeBound.exists_conj_mem`
* `LowDimensionalTopology.SUn.IsDegreeBound.exists_eq_mul`
-/

open Canon.CharacterVariety.CharacterRigidity

namespace LowDimensionalTopology.SUn

variable {G : Type*} [Group G] {B : Bending G} {D : G → ℕ → Prop}

/-- A conjugation invariant relation that bounds the number of pairs in a product. -/
structure IsDegreeBound (B : Bending G) (D : G → ℕ → Prop) : Prop where
  conj : ∀ g v d, D g d → D (v * g * v⁻¹) d
  length_le : ∀ (l : List (G × G)) d,
    (∀ p ∈ l, (p.1 ∈ B.side false ∧ p.1 ∉ B.core) ∧ p.2 ∈ B.side true ∧ p.2 ∉ B.core) →
      D (l.map fun p => p.1 * p.2).prod d → l.length ≤ d

/-- An alternating list from the first side to the second is a list of pairs. -/
private theorem exists_pairs : ∀ {l : List (Bool × G)} (hne : l ≠ []), B.IsAlternating l →
    (l.head hne).1 = false → (l.getLast hne).1 = true →
    ∃ m : List (G × G),
      (∀ p ∈ m, (p.1 ∈ B.side false ∧ p.1 ∉ B.core) ∧ p.2 ∈ B.side true ∧ p.2 ∉ B.core) ∧
        (m.map fun p => p.1 * p.2).prod = (l.map Prod.snd).prod ∧ 2 * m.length = l.length
  | [], hne, _, _, _ => absurd rfl hne
  | [p], _, _, h, h' => by simp_all
  | (e, a) :: (e', b) :: l, _, hl, h, h' => by
    obtain rfl : e = false := h
    obtain rfl : e' = true := by
      have := (List.isChain_cons_cons.1 hl.2).1
      cases e' <;> simp_all
    have hab : (a ∈ B.side false ∧ a ∉ B.core) ∧ b ∈ B.side true ∧ b ∉ B.core :=
      ⟨hl.1 (false, a) (by simp), hl.1 (true, b) (by simp)⟩
    cases l with
    | nil => exact ⟨[(a, b)], List.forall_mem_singleton.2 hab, by simp, by simp⟩
    | cons r l =>
      obtain ⟨m, hm, hprod, hlen⟩ := exists_pairs (l := r :: l) (by simp) hl.tail.tail (by
        have := (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 hl.2).2).1
        cases hr : r.1 <;> simp_all) (by simpa using h')
      refine ⟨(a, b) :: m, ?_, by simp [hprod, mul_assoc], by simp at hlen ⊢; omega⟩
      exact List.forall_mem_cons.2 ⟨hab, hm⟩

namespace IsDegreeBound

variable (hD : IsDegreeBound B D)
include hD

/-- A list that alternates cyclically has length at most twice the degree. -/
theorem length_le_two_mul {l : List (Bool × G)} (hne : l ≠ []) (hl : B.IsAlternating l)
    (he : (l.head hne).1 ≠ (l.getLast hne).1) {d : ℕ} (h : D (l.map Prod.snd).prod d) :
    l.length ≤ 2 * d := by
  suffices H : ∀ {l : List (Bool × G)} (hne : l ≠ []), B.IsAlternating l →
      (l.head hne).1 = false → (l.getLast hne).1 = true → D (l.map Prod.snd).prod d →
      l.length ≤ 2 * d by
    cases hh : (l.head hne).1 with
    | false => exact H hne hl hh (by simpa [hh] using he.symm) h
    | true =>
      obtain ⟨⟨e, a⟩, l, rfl⟩ := List.exists_cons_of_ne_nil hne
      obtain rfl : e = true := hh
      have hl0 : l ≠ [] := fun h0 => by simp [h0] at he
      have hlast : (l.getLast hl0).1 = false := by
        rw [List.getLast_cons hl0] at he
        simpa using he.symm
      have hfirst : (l.head hl0).1 = false := by
        obtain ⟨r, m, rfl⟩ := List.exists_cons_of_ne_nil hl0
        simpa using (List.isChain_cons_cons.1 hl.2).1.symm
      have halt : B.IsAlternating (l ++ [(true, a)]) := by
        refine ⟨fun q hq => hl.1 q (by simpa [or_comm] using hq),
          List.isChain_append.2 ⟨hl.2.tail, by simp, fun x hx y hy => ?_⟩⟩
        obtain rfl : (true, a) = y := by simpa using hy
        obtain ⟨_, rfl⟩ := List.mem_getLast?_eq_getLast hx
        simp [hlast]
      simpa using H (l := l ++ [(true, a)]) (by simp) halt
        (by rwa [List.head_append_of_ne_nil hl0]) (by simp)
        (by simpa [mul_assoc] using hD.conj _ a⁻¹ d h)
  intro l hne hl h0 h1 h
  obtain ⟨m, hm, hprod, hlen⟩ := exists_pairs hne hl h0 h1
  have := hD.length_le m d hm (hprod ▸ h)
  omega

/-- An element of degree zero is conjugate into one of the sides. -/
theorem exists_conj_mem {g : G} (h : D g 0) :
    ∃ (v : G) (e : Bool) (a : G), a ∈ B.side e ∧ g = v * a * v⁻¹ := by
  classical
  rcases B.exists_isAlternating g with hg | ⟨l, -, hl, hlg⟩
  · exact ⟨1, false, g, B.core_le _ hg, by simp⟩
  have hex : ∃ k, ∃ (l : List (Bool × G)) (v : G), B.IsAlternating l ∧ l.length = k ∧
      g = v * (l.map Prod.snd).prod * v⁻¹ := ⟨_, l, 1, hl, rfl, by simp [hlg]⟩
  obtain ⟨l, v, hl, hlen, rfl⟩ := Nat.find_spec hex
  have hmin : ∀ (m : List (Bool × G)) (w : G), B.IsAlternating m → m.length < l.length →
      v * (l.map Prod.snd).prod * v⁻¹ ≠ w * (m.map Prod.snd).prod * w⁻¹ := fun m w hm hlt he =>
    Nat.find_min hex (hlen ▸ hlt) ⟨m, w, hm, rfl, he⟩
  rcases l with _ | ⟨⟨e, a⟩, l⟩
  · exact ⟨v, false, 1, one_mem _, by simp⟩
  obtain rfl | ⟨m, ⟨e', b⟩, rfl⟩ := List.eq_nil_or_concat' l
  · exact ⟨v, e, a, (hl.1 (e, a) (by simp)).1, by simp⟩
  exfalso
  rcases eq_or_ne e e' with rfl | hne
  swap
  · have := hD.length_le_two_mul (List.cons_ne_nil _ _) hl (by simpa using hne)
      (by simpa [mul_assoc] using hD.conj _ v⁻¹ 0 h)
    simp at this
  obtain ⟨ha, -⟩ := hl.1 (e, a) (by simp)
  obtain ⟨hb, -⟩ := hl.1 (e, b) (by simp)
  have hl' : B.IsAlternating ((e, a) :: m) :=
    Bending.IsAlternating.of_append_left (l' := [(e, b)]) hl
  by_cases hba : b * a ∈ B.core
  · rcases m with _ | ⟨⟨e₁, c⟩, m⟩
    · simpa using hl.2
    obtain ⟨hc, hc'⟩ := hl'.1 (e₁, c) (by simp)
    refine hmin ((e₁, b * a * c) :: m) (v * b⁻¹) (hl'.tail.replace_head
      (mul_mem (B.core_le _ hba) hc) fun h => hc' (by
        simpa [mul_assoc] using mul_mem (inv_mem hba) h)) (by simp) (by simp [mul_assoc])
  · exact hmin ((e, b * a) :: m) (v * b⁻¹) (hl'.replace_head (mul_mem hb ha) hba) (by simp)
      (by simp [mul_assoc])

/-- If `x` and a conjugate of `y` have a product of degree at most one, the conjugator is a
product of elements of their sides. -/
theorem exists_eq_mul {e e' : Bool} {x y v : G} (hx : B.AvoidsCore e x) (hy : B.AvoidsCore e' y)
    (h : D (x * (v * y * v⁻¹)) 1) : ∃ a ∈ B.side e, ∃ b ∈ B.side e', v = a * b := by
  classical
  rcases B.exists_isAlternating v with hv | ⟨l, -, hl, hlv⟩
  · exact ⟨v, B.core_le e hv, 1, one_mem _, (mul_one _).symm⟩
  have hex : ∃ k, ∃ (l : List (Bool × G)), B.IsAlternating l ∧ l.length = k ∧
      ∃ a ∈ B.side e, ∃ b ∈ B.side e', v = a * (l.map Prod.snd).prod * b :=
    ⟨_, l, hl, rfl, 1, one_mem _, 1, one_mem _, by simp [hlv]⟩
  obtain ⟨l, hl, hlen, a, ha, b, hb, rfl⟩ := Nat.find_spec hex
  rcases eq_or_ne l [] with rfl | hne
  · exact ⟨a, ha, b, hb, by simp⟩
  exfalso
  have hhead : (l.head hne).1 ≠ e := by
    rintro rfl
    obtain ⟨⟨e, c⟩, m, rfl⟩ := List.exists_cons_of_ne_nil hne
    exact Nat.find_min hex (hlen ▸ (by simp : m.length < ((e, c) :: m).length))
      ⟨m, hl.tail, rfl, a * c, mul_mem ha (hl.1 (e, c) (by simp)).1, b, hb, by simp [mul_assoc]⟩
  have hlast : (l.getLast hne).1 ≠ e' := by
    rintro rfl
    obtain ⟨m, ⟨e', c⟩, rfl⟩ := (List.eq_nil_or_concat' l).resolve_left hne
    have hc : c ∈ B.side e' := (hl.1 (e', c) (by simp)).1
    exact Nat.find_min hex (hlen ▸ (by simp : m.length < (m ++ [(e', c)]).length))
      ⟨m, hl.of_append_left, rfl, a, ha, c * b, mul_mem (by simpa using hc) hb,
        by simp [mul_assoc]⟩
  have hx' := hx.conj (inv_mem ha)
  have hy' := hy.conj hb
  set r := l.reverse.map fun p => (p.1, p.2⁻¹) with hr
  have hrne : r ≠ [] := by simp [hr, hne]
  have hrprod : (r.map Prod.snd).prod = (l.map Prod.snd).prod⁻¹ := by
    rw [List.prod_inv_reverse]
    simp [hr, List.map_reverse, Function.comp_def]
  have halt : B.IsAlternating ((e, a⁻¹ * x * a⁻¹⁻¹) :: (l ++ (e', b * y * b⁻¹) :: r)) := by
    refine ⟨fun q hq => ?_, ?_⟩
    · simp only [List.mem_cons, List.mem_append, hr, List.mem_map, List.mem_reverse] at hq
      rcases hq with rfl | hq | rfl | ⟨c, hc, rfl⟩
      exacts [⟨hx'.1, hx'.notMem⟩, hl.1 q hq, ⟨hy'.1, hy'.notMem⟩,
        ⟨inv_mem (hl.1 c hc).1, fun h => (hl.1 c hc).2 (inv_mem_iff.1 h)⟩]
    · rw [List.isChain_cons, List.isChain_append, List.isChain_cons, hr, List.isChain_map,
        List.isChain_reverse]
      refine ⟨fun q hq => ?_, hl.2, ⟨fun q hq => ?_, hl.2.imp fun _ _ h => h.symm⟩,
        fun q hq q' hq' => ?_⟩
      · rw [List.head?_append_of_ne_nil _ hne, List.head?_eq_some_head hne] at hq
        obtain rfl : l.head hne = q := by simpa using hq
        exact hhead.symm
      · rw [List.head?_map, List.head?_reverse, List.getLast?_eq_getLast_of_ne_nil hne] at hq
        obtain rfl : (((l.getLast hne).1, (l.getLast hne).2⁻¹) : Bool × G) = q := by
          simpa using hq
        exact hlast.symm
      · obtain rfl : (e', b * y * b⁻¹) = q' := by simpa using hq'
        rw [List.getLast?_eq_getLast_of_ne_nil hne] at hq
        obtain rfl : l.getLast hne = q := by simpa using hq
        exact hlast
  have hlen' := hD.length_le_two_mul (List.cons_ne_nil _ _) halt (d := 1) (by
    simp [List.getLast_cons, List.getLast_append_of_ne_nil, hr, hne, List.getLast_reverse,
      List.head_map]
    exact hhead.symm) (by
    simpa [hrprod, mul_assoc] using hD.conj _ a⁻¹ 1 h)
  have := List.length_pos_iff.2 hne
  simp [hr] at hlen'
  omega

end IsDegreeBound

end LowDimensionalTopology.SUn
