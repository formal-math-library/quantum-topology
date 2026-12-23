import Canon.Other.Proofs.LinkHomology.BarNatan.Gluing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-!
# The state sum of a closed dotted surface

For surfaces without vertical boundary, Khovanov's theory gives a component of genus `g` with
`d` dots a number that only depends on `g` and on how much of the boundary is weighted: it is
`2 ^ g` if the dots, the genus and the weights add up to `1`, and `0` otherwise. Here the
weight of a circle records whether its label costs a dot. Gluing two circles of complementary
weight multiplies the state sums, which is the functoriality of the theory.
-/

namespace Canon.BarNatan

open ComponentData

variable {A : Type*} [DecidableEq A]

namespace ComponentData

/-- The genus of a closed-boundary surface of Euler characteristic the degree: half of
`2 - χ - b`, with `b` boundary circles. -/
def genus (p : ComponentData A) : ℕ :=
  ((2 - p.degree - p.boundary.card) / 2).toNat

/-- The degree is that of a surface whose boundary circles are the atoms. -/
def HasGenus (p : ComponentData A) : Prop :=
  ∃ g : ℕ, p.degree = 2 - 2 * (g : ℤ) - p.boundary.card

omit [DecidableEq A] in
lemma genus_eq {p : ComponentData A} {g : ℕ} (h : p.degree = 2 - 2 * (g : ℤ) - p.boundary.card) :
    p.genus = g := by
  rw [genus]; omega

omit [DecidableEq A] in
lemma HasGenus.degree_eq {p : ComponentData A} (h : p.HasGenus) :
    p.degree = 2 - 2 * (p.genus : ℤ) - p.boundary.card := by
  obtain ⟨g, hg⟩ := h
  rwa [genus_eq hg]

/-- Take atoms off the boundary. -/
def erase (s : Finset A) (p : ComponentData A) : ComponentData A :=
  ⟨p.boundary \ s, p.degree, p.dots⟩

@[simp] lemma erase_boundary (s : Finset A) (p : ComponentData A) :
    (p.erase s).boundary = p.boundary \ s := rfl

@[simp] lemma erase_degree (s : Finset A) (p : ComponentData A) : (p.erase s).degree = p.degree := rfl

@[simp] lemma erase_dots (s : Finset A) (p : ComponentData A) : (p.erase s).dots = p.dots := rfl

lemma erase_add (s : Finset A) (p q : ComponentData A) : (p + q).erase s = p.erase s + q.erase s := by
  ext1
  · ext a; simp [or_and_right]
  all_goals simp

lemma erase_sum (s : Finset A) (F : Multiset (ComponentData A)) :
    F.sum.erase s = (F.map (erase s)).sum := by
  induction F using Multiset.induction with
  | empty => ext1 <;> simp
  | cons q F ih => simp [erase_add, ih]

lemma erase_erase (s t : Finset A) (p : ComponentData A) :
    (p.erase s).erase t = p.erase (s ∪ t) := by
  ext1
  · ext a; simp [and_assoc]
  all_goals simp

end ComponentData

variable (k : Type*) [CommRing k]

/-- The value of one component, given the weights of its boundary circles. -/
def componentValue (w : A → ℕ) (p : ComponentData A) : k :=
  if p.dots + p.genus + ∑ a ∈ p.boundary, w a = 1 then 2 ^ p.genus else 0

/-- The product of the values of the components. -/
def stateValue (w : A → ℕ) (F : Multiset (ComponentData A)) : k :=
  (F.map (componentValue k w)).prod

variable {k}

omit [DecidableEq A] in
lemma componentValue_congr {w w' : A → ℕ} {p : ComponentData A}
    (h : ∀ a ∈ p.boundary, w a = w' a) : componentValue k w p = componentValue k w' p := by
  rw [componentValue, componentValue, Finset.sum_congr rfl h]

omit [DecidableEq A] in
lemma stateValue_congr {w w' : A → ℕ} {F : Multiset (ComponentData A)}
    (h : ∀ p ∈ F, ∀ a ∈ p.boundary, w a = w' a) : stateValue k w F = stateValue k w' F := by
  rw [stateValue, stateValue, Multiset.map_congr rfl fun p hp => componentValue_congr (h p hp)]

omit [DecidableEq A] in
@[simp] lemma stateValue_add (w : A → ℕ) (F G : Multiset (ComponentData A)) :
    stateValue k w (F + G) = stateValue k w F * stateValue k w G := by
  simp [stateValue]

omit [DecidableEq A] in
@[simp] lemma stateValue_zero (w : A → ℕ) : stateValue k w (0 : Multiset (ComponentData A)) = 1 := by
  simp [stateValue]

omit [DecidableEq A] in
@[simp] lemma stateValue_cons (w : A → ℕ) (p : ComponentData A) (F : Multiset (ComponentData A)) :
    stateValue k w (p ::ₘ F) = componentValue k w p * stateValue k w F := by
  simp [stateValue]

omit [DecidableEq A] in
lemma componentValue_map {B : Type*} [DecidableEq B] {f : A → B} (hf : Function.Injective f)
    (w : B → ℕ) (p : ComponentData A) :
    componentValue k w (p.map f) = componentValue k (w ∘ f) p := by
  have hg : (p.map f).genus = p.genus := by
    rw [genus, genus, map_boundary, Finset.card_image_of_injective _ hf, map_degree]
  rw [componentValue, componentValue, hg, map_dots, map_boundary, Finset.sum_image hf.injOn]
  rfl

omit [DecidableEq A] in
lemma stateValue_map {B : Type*} [DecidableEq B] {f : A → B} (hf : Function.Injective f)
    (w : B → ℕ) (F : Multiset (ComponentData A)) :
    stateValue k w (F.map (ComponentData.map f)) = stateValue k (w ∘ f) F := by
  simp [stateValue, Multiset.map_map, Function.comp_def, componentValue_map hf]

/-- Each atom outside `s` lies on one component, none in `s` does, and all components are
surfaces. -/
structure IsClosedFamily (s : Finset A) (F : Multiset (ComponentData A)) : Prop where
  countP_eq : ∀ a, F.countP (fun p => a ∈ p.boundary) = if a ∈ s then 0 else 1
  hasGenus : ∀ p ∈ F, p.HasGenus

/-- Glue the circle `a` to the circle `b`. -/
def gluePair (a b : A) (F : Multiset (ComponentData A)) : Multiset (ComponentData A) :=
  (insertComponent ⟨{a, b}, 0, 0⟩ F).map (ComponentData.erase {a, b})

lemma IsClosedFamily.exists_eq_cons {s : Finset A} {F : Multiset (ComponentData A)}
    (h : IsClosedFamily s F) {a : A} (ha : a ∉ s) :
    ∃ p F', F = p ::ₘ F' ∧ a ∈ p.boundary ∧ ∀ q ∈ F', a ∉ q.boundary := by
  have hc := h.countP_eq a
  rw [if_neg ha] at hc
  obtain ⟨p, hp, hap⟩ := Multiset.countP_pos.1 (by rw [hc]; exact Nat.one_pos)
  obtain ⟨F', rfl⟩ := Multiset.exists_cons_of_mem hp
  rw [Multiset.countP_cons, if_pos hap, Nat.succ_inj, Multiset.countP_eq_zero] at hc
  exact ⟨p, F', rfl, hap, hc⟩

/-- The components after gluing one pair of circles. -/
lemma IsClosedFamily.gluePair_eq {s : Finset A} {F : Multiset (ComponentData A)}
    (h : IsClosedFamily s F) {a b : A} (ha : a ∉ s) (hb : b ∉ s) :
    (∃ p F', F = p ::ₘ F' ∧ a ∈ p.boundary ∧ b ∈ p.boundary ∧
      (∀ q ∈ F', a ∉ q.boundary ∧ b ∉ q.boundary) ∧
      gluePair a b F = p.erase {a, b} ::ₘ F') ∨
    (∃ p q F', F = p ::ₘ q ::ₘ F' ∧ a ∈ p.boundary ∧ b ∉ p.boundary ∧ b ∈ q.boundary ∧
      a ∉ q.boundary ∧ (∀ r ∈ F', a ∉ r.boundary ∧ b ∉ r.boundary) ∧
      Disjoint p.boundary q.boundary ∧
      gluePair a b F = (p + q).erase {a, b} ::ₘ F') := by
  have meets : ∀ r : ComponentData A,
      Meets (⟨{a, b}, 0, 0⟩ : ComponentData A) r ↔ a ∈ r.boundary ∨ b ∈ r.boundary := fun r => by
    simp [meets_iff]
  have absorb : ∀ x : ComponentData A, a ∈ x.boundary → b ∈ x.boundary →
      (⟨{a, b}, 0, 0⟩ + x : ComponentData A) = x := by
    intro x hx hy
    ext1
    · simp [hx, hy]
    all_goals simp
  have untouched : ∀ G : Multiset (ComponentData A),
      (∀ r ∈ G, a ∉ r.boundary ∧ b ∉ r.boundary) → G.map (ComponentData.erase {a, b}) = G := by
    intro G hG
    conv_rhs => rw [← Multiset.map_id' G]
    refine Multiset.map_congr rfl fun r hr => ?_
    ext1
    · exact Finset.sdiff_eq_self_of_disjoint (by simp [hG r hr])
    all_goals simp
  obtain ⟨p, F', rfl, hap, hF'⟩ := h.exists_eq_cons ha
  by_cases hbp : b ∈ p.boundary
  · left
    have hbF : ∀ q ∈ F', b ∉ q.boundary := by
      intro q hq hbq
      have hc := h.countP_eq b
      rw [if_neg hb, Multiset.countP_cons, if_pos hbp] at hc
      have := Multiset.countP_pos_of_mem (p := fun q => b ∈ q.boundary) hq hbq
      omega
    have hall : ∀ q ∈ F', a ∉ q.boundary ∧ b ∉ q.boundary := fun q hq => ⟨hF' q hq, hbF q hq⟩
    refine ⟨p, F', rfl, hap, hbp, hall, ?_⟩
    have hno : ∀ q ∈ F', ¬Meets (⟨{a, b}, 0, 0⟩ : ComponentData A) q := fun q hq => by
      simp [meets, hall q hq]
    rw [gluePair, insertComponent_cons, if_pos ((meets p).2 (.inl hap)),
      Multiset.filter_eq_nil.2 hno, Multiset.filter_eq_self.2 hno, Multiset.sum_zero, add_zero,
      absorb p hap hbp, Multiset.map_cons, untouched F' hall]
  · right
    have hc := h.countP_eq b
    rw [if_neg hb, Multiset.countP_cons, if_neg hbp, add_zero] at hc
    obtain ⟨q, hq, hbq⟩ := Multiset.countP_pos.1 (by rw [hc]; exact Nat.one_pos)
    obtain ⟨F'', rfl⟩ := Multiset.exists_cons_of_mem hq
    rw [Multiset.countP_cons, if_pos hbq, Nat.succ_inj, Multiset.countP_eq_zero] at hc
    have hall : ∀ r ∈ F'', a ∉ r.boundary ∧ b ∉ r.boundary :=
      fun r hr => ⟨hF' r (Multiset.mem_cons_of_mem hr), hc r hr⟩
    have hdis : Disjoint p.boundary q.boundary := by
      rw [Finset.disjoint_left]
      intro x hx hy
      have hx' := h.countP_eq x
      rw [Multiset.countP_cons, Multiset.countP_cons, if_pos hx, if_pos hy] at hx'
      split_ifs at hx'
      omega
    refine ⟨p, q, F'', rfl, hap, hbp, hbq, hF' q (Multiset.mem_cons_self _ _), hall, hdis, ?_⟩
    have hno : ∀ r ∈ F'', ¬Meets (⟨{a, b}, 0, 0⟩ : ComponentData A) r := fun r hr => by
      simp [meets, hall r hr]
    rw [gluePair, insertComponent_cons, if_pos ((meets p).2 (.inl hap)), Multiset.filter_cons,
      if_pos ((meets q).2 (.inr hbq)), Multiset.filter_cons, if_neg (by simp [meets, hbq]),
      Multiset.filter_eq_nil.2 hno, Multiset.filter_eq_self.2 hno, add_zero, zero_add,
      Multiset.sum_singleton, add_assoc, absorb (p + q) (by simp [hap]) (by simp [hbq]),
      Multiset.map_cons, untouched F'' hall]

/-- Gluing one pair keeps the components surfaces. -/
lemma IsClosedFamily.gluePair {s : Finset A} {F : Multiset (ComponentData A)}
    (h : IsClosedFamily s F) {a b : A} (hab : a ≠ b) (ha : a ∉ s) (hb : b ∉ s) :
    IsClosedFamily (s ∪ {a, b}) (gluePair a b F) := by
  rcases h.gluePair_eq ha hb with
    ⟨p, F', rfl, hap, hbp, hall, he⟩ | ⟨p, q, F', rfl, hap, hbp, hbq, haq, hall, hdis, he⟩
  · rw [he]
    refine ⟨fun x => ?_, fun r hr => ?_⟩
    · have := h.countP_eq x
      by_cases hx : x = a ∨ x = b
      · rw [if_pos (by rcases hx with rfl | rfl <;> simp)]
        simp only [Multiset.countP_eq_zero, Multiset.mem_cons]
        rintro r (rfl | hr) hxr
        · rcases hx with rfl | rfl <;> simp at hxr
        · rcases hx with rfl | rfl <;> simp [hall r hr] at hxr
      · rw [Multiset.countP_cons] at this ⊢
        simp only [not_or] at hx
        simpa [hx.1, hx.2] using this
    · rw [Multiset.mem_cons] at hr
      rcases hr with rfl | hr
      · obtain ⟨g, hg⟩ := h.hasGenus p (Multiset.mem_cons_self _ _)
        refine ⟨g + 1, ?_⟩
        rw [erase_degree, erase_boundary,
          Finset.card_sdiff_of_subset (by simp [Finset.insert_subset_iff, hap, hbp]),
          Finset.card_pair hab]
        have : 2 ≤ p.boundary.card := by
          rw [← Finset.card_pair hab]
          exact Finset.card_le_card (by simp [Finset.insert_subset_iff, hap, hbp])
        omega
      · exact h.hasGenus r (Multiset.mem_cons_of_mem hr)
  · rw [he]
    refine ⟨fun x => ?_, fun r hr => ?_⟩
    · have := h.countP_eq x
      by_cases hx : x = a ∨ x = b
      · rw [if_pos (by rcases hx with rfl | rfl <;> simp)]
        simp only [Multiset.countP_eq_zero, Multiset.mem_cons]
        rintro r (rfl | hr) hxr
        · rcases hx with rfl | rfl <;> simp at hxr
        · rcases hx with rfl | rfl <;> simp [hall r hr] at hxr
      · simp only [Multiset.countP_cons] at this ⊢
        simp only [not_or] at hx
        simp only [erase_boundary, Finset.mem_sdiff, add_boundary, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton, hx, or_self, not_false_eq_true, and_true,
          or_false]
        by_cases h₁ : x ∈ p.boundary
        · have h₂ : x ∉ q.boundary := Finset.disjoint_left.1 hdis h₁
          simp [h₁, h₂] at this ⊢
          omega
        · simpa [h₁] using this
    · rw [Multiset.mem_cons] at hr
      rcases hr with rfl | hr
      · obtain ⟨g, hg⟩ := h.hasGenus p (Multiset.mem_cons_self _ _)
        obtain ⟨g', hg'⟩ := h.hasGenus q (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
        refine ⟨g + g', ?_⟩
        rw [erase_degree, add_degree, erase_boundary, add_boundary,
          Finset.card_sdiff_of_subset (by simp [Finset.insert_subset_iff, hap, hbq]),
          Finset.card_pair hab, Finset.card_union_of_disjoint hdis]
        have : 1 ≤ p.boundary.card := Finset.card_pos.2 ⟨a, hap⟩
        have : 1 ≤ q.boundary.card := Finset.card_pos.2 ⟨b, hbq⟩
        omega
      · exact h.hasGenus r (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr))

/-- Summing over complementary weights on two circles is gluing them. -/
lemma IsClosedFamily.stateValue_gluePair {s : Finset A} {F : Multiset (ComponentData A)}
    (h : IsClosedFamily s F) {a b : A} (hab : a ≠ b) (ha : a ∉ s) (hb : b ∉ s) (w : A → ℕ) :
    stateValue k (Function.update (Function.update w a 1) b 0) F +
      stateValue k (Function.update (Function.update w a 0) b 1) F =
    stateValue k w (Canon.BarNatan.gluePair a b F) := by
  rcases h.gluePair_eq ha hb with
    ⟨p, F', rfl, hap, hbp, hall, he⟩ | ⟨p, q, F', rfl, hap, hbp, hbq, haq, hall, hdis, he⟩
  · have hrest : ∀ u v, stateValue k (Function.update (Function.update w a u) b v) F' =
        stateValue k w F' := fun u v => stateValue_congr fun r hr x hx => by
      have h₁ : x ≠ a := fun e => (hall r hr).1 (e ▸ hx)
      have h₂ : x ≠ b := fun e => (hall r hr).2 (e ▸ hx)
      simp [h₁, h₂]
    rw [he, stateValue_cons, stateValue_cons, stateValue_cons, hrest, hrest, ← add_mul]
    congr 1
    obtain ⟨g, hg⟩ := h.hasGenus p (Multiset.mem_cons_self _ _)
    have hsub : ({a, b} : Finset A) ⊆ p.boundary := by
      simp [Finset.insert_subset_iff, hap, hbp]
    have hge : (p.erase {a, b}).genus = p.genus + 1 := by
      rw [genus_eq hg]
      refine genus_eq ?_
      rw [erase_degree, erase_boundary, Finset.card_sdiff_of_subset hsub, Finset.card_pair hab]
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hab] at this
      omega
    have hsum : ∀ u v, ∑ x ∈ p.boundary, Function.update (Function.update w a u) b v x =
        u + v + ∑ x ∈ p.boundary \ {a, b}, w x := by
      intro u v
      rw [← Finset.sum_sdiff hsub, Finset.sum_pair hab, add_comm]
      congr 1
      · simp [hab]
      · refine Finset.sum_congr rfl fun x hx => ?_
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [hx.2.1, hx.2.2]
    simp only [componentValue, hge, hsum, erase_boundary, erase_dots, pow_succ]
    split_ifs <;> first | omega | ring
  · have hrest : ∀ u v, stateValue k (Function.update (Function.update w a u) b v) F' =
        stateValue k w F' := fun u v => stateValue_congr fun r hr x hx => by
      have h₁ : x ≠ a := fun e => (hall r hr).1 (e ▸ hx)
      have h₂ : x ≠ b := fun e => (hall r hr).2 (e ▸ hx)
      simp [h₁, h₂]
    simp only [he, stateValue_cons, hrest, ← mul_assoc, ← add_mul]
    congr 1
    obtain ⟨g, hg⟩ := h.hasGenus p (Multiset.mem_cons_self _ _)
    obtain ⟨g', hg'⟩ := h.hasGenus q (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    have hge : ((p + q).erase {a, b}).genus = p.genus + q.genus := by
      rw [genus_eq hg, genus_eq hg']
      refine genus_eq ?_
      rw [erase_degree, add_degree, erase_boundary, add_boundary,
        Finset.card_sdiff_of_subset (by simp [Finset.insert_subset_iff, hap, hbq]),
        Finset.card_pair hab, Finset.card_union_of_disjoint hdis]
      have : 1 ≤ p.boundary.card := Finset.card_pos.2 ⟨a, hap⟩
      have : 1 ≤ q.boundary.card := Finset.card_pos.2 ⟨b, hbq⟩
      omega
    have hsp : ∀ u v, ∑ x ∈ p.boundary, Function.update (Function.update w a u) b v x =
        u + ∑ x ∈ p.boundary \ {a}, w x := fun u v => by
      have hne : ∀ x ∈ p.boundary, Function.update (Function.update w a u) b v x =
          Function.update w a u x := fun x hx =>
        Function.update_of_ne (fun e => hbp (by rw [← e]; exact hx)) _ _
      rw [Finset.sum_congr rfl hne, Finset.sum_update_of_mem hap]
    have hsq : ∀ u v, ∑ x ∈ q.boundary, Function.update (Function.update w a u) b v x =
        v + ∑ x ∈ q.boundary \ {b}, w x := fun u v => by
      rw [Finset.sum_update_of_mem hbq]
      congr 1
      exact Finset.sum_congr rfl fun x hx =>
        Function.update_of_ne (fun e => haq (by rw [← e]; exact (Finset.mem_sdiff.1 hx).1)) _ _
    have hsplit : (p.boundary ∪ q.boundary) \ {a, b} =
        (p.boundary \ {a}) ∪ (q.boundary \ {b}) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h₁ | h₁, h₂⟩
        exacts [.inl ⟨h₁, fun e => h₂ (.inl e)⟩, .inr ⟨h₁, fun e => h₂ (.inr e)⟩]
      · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
        · exact ⟨.inl h₁, by rintro (e | rfl); exacts [h₂ e, hbp h₁]⟩
        · exact ⟨.inr h₁, by rintro (rfl | e); exacts [haq h₁, h₂ e]⟩
    have hsum : ∑ x ∈ (p.boundary ∪ q.boundary) \ {a, b}, w x =
        ∑ x ∈ p.boundary \ {a}, w x + ∑ x ∈ q.boundary \ {b}, w x := by
      rw [hsplit, Finset.sum_union (hdis.mono Finset.sdiff_subset Finset.sdiff_subset)]
    simp only [componentValue, hge, hsp, hsq, erase_boundary, add_boundary, erase_dots, add_dots,
      hsum, pow_add]
    split_ifs <;> first | omega | ring

end Canon.BarNatan
