import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Multiset.Bind
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.OpClass
import Mathlib.Tactic.Ring

/-!
# Gluing abstract surfaces along their boundary

An abstract surface with labelled boundary is recorded by the multiset of its connected components:
for each component we remember the finite set of boundary labels (*atoms*) that it contains, an
additive integer degree and its number of dots. Gluing is `amalgamate`: components sharing an atom
become one component, whose data are the sums. Forgetting atoms is `ComponentData.comap`.

The point of this file is that amalgamation does not depend on the order in which pieces are glued,
from which the associativity and unit laws of every kind of gluing follow.
-/

namespace Canon.BarNatan

/-- An auxiliary record for gluing: a finite set of labels with an integer weight, the degree,
and a natural number weight, the dots, both additive under gluing. Any values are allowed. A
component of a dotted surface is recorded by one, and `Cobordism` asks which records are those
of surfaces.



-/
@[ext]
structure ComponentData (A : Type*) where
  boundary : Finset A
  degree : ℤ
  dots : ℕ

namespace ComponentData

variable {A A' A'' : Type*} [DecidableEq A] [DecidableEq A'] [DecidableEq A'']

/-- Components are added by taking the union of the boundaries and adding degrees and dots. -/
instance : Zero (ComponentData A) :=
  ⟨⟨∅, 0, 0⟩⟩

/-- Components are added by taking the union of the boundaries and adding degrees and dots. -/
instance : Add (ComponentData A) :=
  ⟨fun p q => ⟨p.boundary ∪ q.boundary, p.degree + q.degree, p.dots + q.dots⟩⟩

omit [DecidableEq A] in
@[simp] lemma zero_boundary : (0 : ComponentData A).boundary = ∅ := rfl

omit [DecidableEq A] in
@[simp] lemma zero_degree : (0 : ComponentData A).degree = 0 := rfl

omit [DecidableEq A] in
@[simp] lemma zero_dots : (0 : ComponentData A).dots = 0 := rfl

@[simp] lemma add_boundary (p q : ComponentData A) :
    (p + q).boundary = p.boundary ∪ q.boundary := rfl

@[simp] lemma add_degree (p q : ComponentData A) : (p + q).degree = p.degree + q.degree := rfl

@[simp] lemma add_dots (p q : ComponentData A) : (p + q).dots = p.dots + q.dots := rfl

/-- The additive monoid of components. -/
instance : AddCommMonoid (ComponentData A) where
  add_assoc p q r := by ext1 <;> simp [add_assoc]
  zero_add p := by ext1 <;> simp
  add_zero p := by ext1 <;> simp
  add_comm p q := by ext1 <;> simp [add_comm, Finset.union_comm]
  nsmul := nsmulRec

/-- Two components meet if some atom lies on both. -/
def Meets (p q : ComponentData A) : Prop :=
  ¬Disjoint p.boundary q.boundary

instance (p q : ComponentData A) : Decidable (Meets p q) :=
  inferInstanceAs (Decidable (¬Disjoint p.boundary q.boundary))

omit [DecidableEq A] in
lemma meets_iff {p q : ComponentData A} : Meets p q ↔ ∃ a ∈ p.boundary, a ∈ q.boundary :=
  Finset.not_disjoint_iff

omit [DecidableEq A] in
lemma meets_comm {p q : ComponentData A} : Meets p q ↔ Meets q p := by
  simp only [meets_iff, and_comm]

@[simp] lemma meets_add_right {p q r : ComponentData A} :
    Meets p (q + r) ↔ Meets p q ∨ Meets p r := by
  simp [Meets, imp_iff_not_or]

omit [DecidableEq A] in
@[simp] lemma not_meets_zero {p : ComponentData A} : ¬Meets p 0 := by
  simp [Meets]

lemma mem_boundary_sum {F : Multiset (ComponentData A)} {a : A} :
    a ∈ F.sum.boundary ↔ ∃ q ∈ F, a ∈ q.boundary := by
  induction F using Multiset.induction with
  | empty => simp
  | cons q F ih => simp [ih]

lemma meets_sum {p : ComponentData A} {F : Multiset (ComponentData A)} :
    Meets p F.sum ↔ ∃ q ∈ F, Meets p q := by
  induction F using Multiset.induction with
  | empty => simp
  | cons q F ih => simp [ih]

/-- Push the boundary forward along a map of atoms. -/
def map (f : A → A') (p : ComponentData A) : ComponentData A' :=
  ⟨p.boundary.image f, p.degree, p.dots⟩

omit [DecidableEq A] in
@[simp] lemma map_boundary (f : A → A') (p : ComponentData A) :
    (p.map f).boundary = p.boundary.image f := rfl

omit [DecidableEq A] in
@[simp] lemma map_degree (f : A → A') (p : ComponentData A) : (p.map f).degree = p.degree := rfl

omit [DecidableEq A] in
@[simp] lemma map_dots (f : A → A') (p : ComponentData A) : (p.map f).dots = p.dots := rfl

lemma map_add (f : A → A') (p q : ComponentData A) : (p + q).map f = p.map f + q.map f := by
  ext1 <;> simp [Finset.image_union]

omit [DecidableEq A] in
lemma map_map (f : A → A') (g : A' → A'') (p : ComponentData A) :
    (p.map f).map g = p.map (g ∘ f) := by
  ext1 <;> simp [Finset.image_image]

lemma map_id (p : ComponentData A) : p.map id = p := by
  ext1 <;> simp

/-- Keep only the atoms named by `f`: pull the boundary back along `f`. -/
def comap [Fintype A'] (f : A' → A) (p : ComponentData A) : ComponentData A' :=
  ⟨{a | f a ∈ p.boundary}, p.degree, p.dots⟩

section comap

variable [Fintype A'] (f : A' → A)

omit [DecidableEq A'] in
@[simp] lemma mem_comap_boundary {p : ComponentData A} {a : A'} :
    a ∈ (p.comap f).boundary ↔ f a ∈ p.boundary := by
  simp [comap]

omit [DecidableEq A'] in
@[simp] lemma comap_degree (p : ComponentData A) : (p.comap f).degree = p.degree := rfl

omit [DecidableEq A'] in
@[simp] lemma comap_dots (p : ComponentData A) : (p.comap f).dots = p.dots := rfl

lemma comap_add (p q : ComponentData A) : (p + q).comap f = p.comap f + q.comap f := by
  ext1
  · ext a; simp
  all_goals simp

lemma comap_sum (F : Multiset (ComponentData A)) : F.sum.comap f = (F.map (comap f)).sum := by
  induction F using Multiset.induction with
  | empty => ext1 <;> [ext a; skip; skip] <;> simp
  | cons q F ih => simp [comap_add, ih]

omit [DecidableEq A'] in
lemma meets_comap {p q : ComponentData A} (hp : ∀ a ∈ p.boundary, a ∈ Set.range f) :
    Meets (p.comap f) (q.comap f) ↔ Meets p q := by
  simp only [meets_iff, mem_comap_boundary]
  constructor
  · rintro ⟨a, ha, hb⟩
    exact ⟨f a, ha, hb⟩
  · rintro ⟨a, ha, hb⟩
    obtain ⟨c, rfl⟩ := hp a ha
    exact ⟨c, ha, hb⟩

omit [DecidableEq A'] in
lemma comap_map {p : ComponentData A'} (hf : Function.Injective f) : (p.map f).comap f = p := by
  ext1
  · ext a; simp [hf.eq_iff]
  all_goals simp

lemma comap_comap {A'' : Type*} [Fintype A''] (g : A'' → A') (p : ComponentData A) :
    (p.comap f).comap g = p.comap (f ∘ g) := by
  ext1
  · ext a; simp
  all_goals simp

omit [DecidableEq A'] in
/-- Pushing forward commutes with pulling back along a pullback square. -/
lemma map_comap_of_pullback {B B' : Type*} [DecidableEq B] [DecidableEq B'] [Fintype B']
    {g : A' → B'} {h : A → B} {f' : B' → B} (comm : ∀ x, h (f x) = f' (g x))
    (pullback : ∀ c b, h c = f' b → ∃ x, f x = c ∧ g x = b) (p : ComponentData A) :
    (p.comap f).map g = (p.map h).comap f' := by
  ext1
  · ext b
    simp only [map_boundary, Finset.mem_image, mem_comap_boundary]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f x, hx, comm x⟩
    · rintro ⟨c, hc, e⟩
      obtain ⟨x, rfl, rfl⟩ := pullback c b e
      exact ⟨x, hc, rfl⟩
  all_goals simp

end comap

omit [DecidableEq A] in
lemma meets_map {f : A → A'} (hf : Function.Injective f) {p q : ComponentData A} :
    Meets (p.map f) (q.map f) ↔ Meets p q := by
  simp [Meets, Finset.disjoint_image hf]

end ComponentData

open ComponentData

variable {A A' : Type*} [DecidableEq A] [DecidableEq A']

/-- Glue one piece into a surface: it absorbs every component that it meets. -/
def insertComponent (p : ComponentData A) (F : Multiset (ComponentData A)) : Multiset (ComponentData A) :=
  (p + (F.filter (Meets p)).sum) ::ₘ F.filter fun q => ¬Meets p q

/-- Joining with a component that is placed in front. -/
lemma insertComponent_cons (p q : ComponentData A) (F : Multiset (ComponentData A)) :
    insertComponent p (q ::ₘ F) =
      if Meets p q then (p + q + (F.filter (Meets p)).sum) ::ₘ F.filter fun r => ¬Meets p r
      else q ::ₘ insertComponent p F := by
  by_cases h : Meets p q
  · simp [insertComponent, h, add_assoc]
  · simp [insertComponent, h, Multiset.cons_swap q]

open scoped Classical in
private lemma insert_insert (p q : ComponentData A) (F : Multiset (ComponentData A)) :
    insertComponent p (insertComponent q F) =
      if Meets p q ∨ ∃ r ∈ F, Meets p r ∧ Meets q r then
        (p + q + (F.filter fun r => Meets p r ∨ Meets q r).sum) ::ₘ
          F.filter fun r => ¬Meets p r ∧ ¬Meets q r
      else
        (p + (F.filter (Meets p)).sum) ::ₘ (q + (F.filter (Meets q)).sum) ::ₘ
          F.filter fun r => ¬Meets p r ∧ ¬Meets q r := by
  have key : Meets p (q + (F.filter (Meets q)).sum) ↔
      Meets p q ∨ ∃ r ∈ F, Meets p r ∧ Meets q r := by
    simp only [meets_add_right, meets_sum, Multiset.mem_filter]
    tauto
  nth_rw 2 [insertComponent]
  rw [insertComponent_cons]
  simp only [key, Multiset.filter_filter]
  split_ifs with h
  · congr 1
    conv_rhs => rw [← Multiset.filter_add_not (Meets q) (F.filter fun r => Meets p r ∨ Meets q r)]
    simp only [Multiset.sum_add, Multiset.filter_filter, add_assoc]
    congr 3 <;> congr 1 <;> exact Multiset.filter_congr fun r _ => by tauto
  · simp only [not_or, not_exists, not_and] at h
    rw [insertComponent, Multiset.filter_filter, Multiset.filter_filter, Multiset.cons_swap]
    have e : (F.filter fun r => Meets p r ∧ ¬Meets q r) = F.filter (Meets p) :=
      Multiset.filter_congr fun r hr => ⟨And.left, fun hp => ⟨hp, h.2 r hr hp⟩⟩
    rw [e]

instance : LeftCommutative (insertComponent (A := A)) where
  left_comm p q F := by
    classical
    have hC : (Meets q p ∨ ∃ r ∈ F, Meets q r ∧ Meets p r) ↔
        (Meets p q ∨ ∃ r ∈ F, Meets p r ∧ Meets q r) := by
      simp only [meets_comm (p := q) (q := p), and_comm]
    have hS : (F.filter fun r => Meets q r ∨ Meets p r) =
        F.filter fun r => Meets p r ∨ Meets q r := Multiset.filter_congr fun _ _ => or_comm
    have hN : (F.filter fun r => ¬Meets q r ∧ ¬Meets p r) =
        F.filter fun r => ¬Meets p r ∧ ¬Meets q r := Multiset.filter_congr fun _ _ => and_comm
    rw [insert_insert, insert_insert, hS, hN, add_comm q p]
    by_cases h : Meets p q ∨ ∃ r ∈ F, Meets p r ∧ Meets q r
    · rw [if_pos h, if_pos (hC.2 h)]
    · rw [if_neg h, if_neg (mt hC.1 h)]
      exact Multiset.cons_swap _ _ _

/-- The surface obtained by gluing all given pieces along the atoms that they share. -/
def amalgamate (X : Multiset (ComponentData A)) : Multiset (ComponentData A) :=
  X.foldr insertComponent 0

/-- Each atom lies on at most one member. -/
def IsSeparated (F : Multiset (ComponentData A)) : Prop :=
  ∀ a, F.countP (fun p => a ∈ p.boundary) ≤ 1

lemma IsSeparated.mono {F G : Multiset (ComponentData A)} (h : IsSeparated G) (hle : F ≤ G) :
    IsSeparated F :=
  fun a => (Multiset.countP_le_of_le _ hle).trans (h a)

lemma isSeparated_insertComponent {F : Multiset (ComponentData A)} (hF : IsSeparated F)
    (p : ComponentData A) : IsSeparated (insertComponent p F) := by
  intro a
  have h := hF a
  rw [← Multiset.filter_add_not (Meets p) F, Multiset.countP_add] at h
  rw [insertComponent, Multiset.countP_cons]
  split_ifs with ha
  · suffices (F.filter fun q => ¬Meets p q).countP (fun q => a ∈ q.boundary) = 0 by omega
    rw [add_boundary, Finset.mem_union] at ha
    rcases ha with ha | ha
    · simp only [Multiset.countP_eq_zero, Multiset.mem_filter]
      exact fun q hq haq => hq.2 (meets_iff.2 ⟨a, ha, haq⟩)
    · obtain ⟨q, hq, haq⟩ := mem_boundary_sum.1 ha
      have := Multiset.countP_pos_of_mem (p := fun q => a ∈ q.boundary) hq haq
      omega
  · omega

lemma isSeparated_foldr {F : Multiset (ComponentData A)} (hF : IsSeparated F)
    (X : Multiset (ComponentData A)) : IsSeparated (X.foldr insertComponent F) := by
  induction X using Multiset.induction with
  | empty => simpa
  | cons p X ih => simpa using isSeparated_insertComponent ih p

lemma isSeparated_amalgamate (X : Multiset (ComponentData A)) : IsSeparated (amalgamate X) :=
  isSeparated_foldr (by intro a; simp) X

lemma IsSeparated.amalgamate_eq {F : Multiset (ComponentData A)} (hF : IsSeparated F) :
    amalgamate F = F := by
  induction F using Multiset.induction with
  | empty => rfl
  | cons p F ih =>
    have hp : ∀ q ∈ F, ¬Meets p q := by
      intro q hq hpq
      obtain ⟨a, ha, haq⟩ := meets_iff.1 hpq
      have := hF a
      rw [Multiset.countP_cons, if_pos ha] at this
      have := Multiset.countP_pos_of_mem (p := fun q => a ∈ q.boundary) hq haq
      omega
    rw [amalgamate, Multiset.foldr_cons, ← amalgamate, ih (hF.mono (Multiset.le_cons_self _ _)),
      insertComponent, Multiset.filter_eq_nil.2 hp, Multiset.filter_eq_self.2 hp]
    simp

lemma amalgamate_add (X Y : Multiset (ComponentData A)) :
    amalgamate (X + Y) = Y.foldr insertComponent (amalgamate X) := by
  rw [amalgamate, add_comm, Multiset.foldr_add]; rfl

/-- Gluing may be done in stages. -/
lemma amalgamate_amalgamate_add (X Y : Multiset (ComponentData A)) :
    amalgamate (amalgamate X + Y) = amalgamate (X + Y) := by
  rw [amalgamate_add, amalgamate_add, (isSeparated_amalgamate X).amalgamate_eq]

lemma amalgamate_map {f : A → A'} (hf : Function.Injective f) (X : Multiset (ComponentData A)) :
    amalgamate (X.map (ComponentData.map f)) = (amalgamate X).map (ComponentData.map f) := by
  have hsum : ∀ F : Multiset (ComponentData A),
      (F.map (ComponentData.map f)).sum = F.sum.map f := fun F => by
    induction F using Multiset.induction with
    | empty => rfl
    | cons q F ih => simp [ih, ComponentData.map_add]
  induction X using Multiset.induction with
  | empty => rfl
  | cons p X ih =>
    simp only [amalgamate] at ih
    simp only [amalgamate, Multiset.map_cons, Multiset.foldr_cons, ih, insertComponent,
      Multiset.filter_map, Function.comp_def, meets_map hf, hsum, ComponentData.map_add]

section comap

variable [Fintype A'] (f : A' → A)

lemma map_comap_insertComponent {p : ComponentData A} (hp : ∀ a ∈ p.boundary, a ∈ Set.range f)
    (F : Multiset (ComponentData A)) :
    (insertComponent p F).map (comap f) = insertComponent (p.comap f) (F.map (comap f)) := by
  simp only [insertComponent, Multiset.map_cons, comap_add, comap_sum, Multiset.filter_map,
    Function.comp_def, meets_comap f hp]

lemma IsSeparated.map_comap {F : Multiset (ComponentData A)} (hF : IsSeparated F) :
    IsSeparated (F.map (comap f)) := fun a => by
  rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
  simpa using hF (f a)

/-- Forgetting atoms commutes with further gluing that does not use them. -/
lemma amalgamate_map_comap_add (X : Multiset (ComponentData A)) {Y : Multiset (ComponentData A)}
    (hY : ∀ p ∈ Y, ∀ a ∈ p.boundary, a ∈ Set.range f) :
    amalgamate ((amalgamate X).map (comap f) + Y.map (comap f)) =
      (amalgamate (X + Y)).map (comap f) := by
  rw [amalgamate_add, amalgamate_add, ((isSeparated_amalgamate X).map_comap f).amalgamate_eq]
  induction Y using Multiset.induction with
  | empty => simp
  | cons p Y ih =>
    simp only [Multiset.map_cons, Multiset.foldr_cons]
    rw [ih fun q hq => hY q (Multiset.mem_cons_of_mem hq),
      map_comap_insertComponent f (hY p (Multiset.mem_cons_self _ _))]

end comap

/-- A piece that meets a single component is added to that component. -/
lemma insertComponent_eq_map {p : ComponentData A} {F : Multiset (ComponentData A)}
    (h : F.countP (Meets p) = 1) :
    insertComponent p F = F.map fun r => if Meets p r then p + r else r := by
  rw [Multiset.countP_eq_card_filter, Multiset.card_eq_one] at h
  obtain ⟨q, hq⟩ := h
  conv_rhs => rw [← Multiset.filter_add_not (Meets p) F]
  rw [insertComponent, Multiset.map_add, hq]
  have hm : Meets p q := (Multiset.mem_filter.1 (hq ▸ Multiset.mem_singleton_self q)).2
  rw [Multiset.map_singleton, if_pos hm, Multiset.sum_singleton, Multiset.singleton_add]
  congr 1
  conv_lhs => rw [← Multiset.map_id' (F.filter fun r => ¬Meets p r)]
  exact Multiset.map_congr rfl fun r hr => (if_neg (Multiset.mem_filter.1 hr).2).symm

/-- Pieces that do not meet one another and each meet a single component are added to those
components. -/
lemma foldr_insertComponent_eq_map {P F : Multiset (ComponentData A)}
    (hP : IsSeparated P) (hne : ∀ p ∈ P, F.countP (Meets p) = 1) :
    P.foldr insertComponent F = F.map fun r => r + (P.filter fun p => Meets p r).sum := by
  induction P using Multiset.induction with
  | empty => simp
  | cons p P ih =>
    have hdis : ∀ q ∈ P, ¬Meets p q := by
      intro q hq hpq
      obtain ⟨a, ha, haq⟩ := meets_iff.1 hpq
      have := hP a
      rw [Multiset.countP_cons, if_pos ha] at this
      have := Multiset.countP_pos_of_mem (p := fun q => a ∈ q.boundary) hq haq
      omega
    rw [Multiset.foldr_cons, ih (hP.mono (Multiset.le_cons_self _ _))
      fun q hq => hne q (Multiset.mem_cons_of_mem hq)]
    have key : ∀ r, Meets p (r + (P.filter fun q => Meets q r).sum) ↔ Meets p r := by
      intro r
      simp only [meets_add_right, meets_sum, Multiset.mem_filter, or_iff_left_iff_imp]
      rintro ⟨q, ⟨hq, -⟩, hpq⟩
      exact absurd hpq (hdis q hq)
    rw [insertComponent_eq_map]
    · rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun r _ => ?_
      simp only [Function.comp_apply, key, Multiset.filter_cons]
      split_ifs with h
      · simp [add_left_comm]
      · simp
    · rw [Multiset.countP_map]
      simp only [key, ← Multiset.countP_eq_card_filter]
      exact hne p (Multiset.mem_cons_self _ _)

/-- Gluing neither loses nor invents atoms. -/
lemma exists_mem_amalgamate_iff {X : Multiset (ComponentData A)} {a : A} :
    (∃ q ∈ amalgamate X, a ∈ q.boundary) ↔ ∃ p ∈ X, a ∈ p.boundary := by
  induction X using Multiset.induction with
  | empty => simp [amalgamate]
  | cons p X ih =>
    simp only [Multiset.mem_cons, or_and_right, exists_or, exists_eq_left, amalgamate,
      Multiset.foldr_cons] at ih ⊢
    rw [← ih, insertComponent]
    simp only [Multiset.mem_cons, or_and_right, exists_or, exists_eq_left]
    simp only [add_boundary, Finset.mem_union, mem_boundary_sum, Multiset.mem_filter]
    constructor
    · rintro ((h | ⟨q, hq, ha⟩) | ⟨q, hq, ha⟩)
      exacts [.inl h, .inr ⟨q, hq.1, ha⟩, .inr ⟨q, hq.1, ha⟩]
    · rintro (h | ⟨q, hq, ha⟩)
      · exact .inl (.inl h)
      · by_cases hm : Meets p q
        exacts [.inl (.inr ⟨q, ⟨hq, hm⟩, ha⟩), .inr ⟨q, ⟨hq, hm⟩, ha⟩]

/-- An atom that lies on some piece lies on exactly one glued component. -/
lemma countP_amalgamate {X : Multiset (ComponentData A)} {a : A} (h : ∃ p ∈ X, a ∈ p.boundary) :
    (amalgamate X).countP (fun q => a ∈ q.boundary) = 1 :=
  le_antisymm (isSeparated_amalgamate X a) (Multiset.countP_pos.2 (exists_mem_amalgamate_iff.2 h))

/-- Surfaces without common atoms are glued separately. -/
lemma amalgamate_add_of_not_meets {X Y : Multiset (ComponentData A)}
    (h : ∀ p ∈ X, ∀ q ∈ Y, ¬Meets p q) :
    amalgamate (X + Y) = amalgamate X + amalgamate Y := by
  induction X using Multiset.induction with
  | empty => simp [amalgamate]
  | cons p X ih =>
    simp only [amalgamate, Multiset.cons_add, Multiset.foldr_cons] at ih ⊢
    rw [ih fun r hr => h r (Multiset.mem_cons_of_mem hr)]
    have hp : ∀ q ∈ Y.foldr insertComponent 0, ¬Meets p q := by
      intro q hq hpq
      obtain ⟨a, ha, haq⟩ := meets_iff.1 hpq
      obtain ⟨r, hr, har⟩ := exists_mem_amalgamate_iff.1 ⟨q, hq, haq⟩
      exact h p (Multiset.mem_cons_self _ _) r hr (meets_iff.2 ⟨a, ha, har⟩)
    rw [insertComponent, insertComponent, Multiset.filter_add, Multiset.filter_add,
      Multiset.filter_eq_nil.2 hp, Multiset.filter_eq_self.2 hp]
    simp

/-- The glued components correspond to groups of pieces; each group is connected, so under any
map `ν` of atoms it has at most one node more than the sum of the numbers of nodes of its pieces,
less the number of pieces. -/
lemma exists_grouping (X : Multiset (ComponentData A)) :
    ∃ D : Multiset (Multiset (ComponentData A)), D.join = X ∧
      amalgamate X = D.map Multiset.sum ∧
      ∀ P ∈ D, ∀ {N : Type} [DecidableEq N] (ν : A → N),
        (P.sum.boundary.image ν).card + Multiset.card P ≤
          (P.map fun p => (p.boundary.image ν).card).sum + 1 := by
  induction X using Multiset.induction with
  | empty => exact ⟨0, by simp [amalgamate]⟩
  | cons p X ih =>
    obtain ⟨D, hjoin, hsum, hconn⟩ := ih
    refine ⟨(p ::ₘ (D.filter fun P => Meets p P.sum).join) ::ₘ
      D.filter (fun P => ¬Meets p P.sum), ?_, ?_, ?_⟩
    · rw [Multiset.join_cons, Multiset.cons_add, ← Multiset.join_add, Multiset.filter_add_not,
        hjoin]
    · simp only [amalgamate] at hsum ⊢
      rw [Multiset.foldr_cons, hsum, insertComponent, Multiset.map_cons, Multiset.sum_cons,
        Multiset.sum_join, Multiset.filter_map, Multiset.filter_map]
      simp only [Function.comp_def]
    · intro P hP N _ ν
      rw [Multiset.mem_cons] at hP
      rcases hP with rfl | hP
      swap
      · exact hconn P (Multiset.mem_of_mem_filter hP) ν
      suffices ∀ E : Multiset (Multiset (ComponentData A)),
          (∀ Q ∈ E, Q ∈ D ∧ Meets p Q.sum) →
          ((p + E.join.sum).boundary.image ν).card + Multiset.card E.join ≤
            (p.boundary.image ν).card + (E.join.map fun q => (q.boundary.image ν).card).sum by
        have := this _ fun Q hQ => Multiset.mem_filter.1 hQ
        simp only [Multiset.sum_cons, Multiset.card_cons, Multiset.map_cons]
        omega
      intro E hE
      induction E using Multiset.induction with
      | empty => simp
      | cons Q E ih =>
        obtain ⟨hQD, hQ⟩ := hE Q (Multiset.mem_cons_self _ _)
        obtain ⟨a, ha, haQ⟩ := meets_iff.1 hQ
        have h₁ := ih fun R hR => hE R (Multiset.mem_cons_of_mem hR)
        have h₂ := hconn Q hQD ν
        have h₃ := Finset.card_union_add_card_inter ((p + E.join.sum).boundary.image ν)
          (Q.sum.boundary.image ν)
        have h₄ : 0 < ((p + E.join.sum).boundary.image ν ∩ Q.sum.boundary.image ν).card :=
          Finset.card_pos.2 ⟨ν a, Finset.mem_inter.2
            ⟨Finset.mem_image_of_mem ν (Finset.mem_union_left _ ha),
              Finset.mem_image_of_mem ν haQ⟩⟩
        have h₅ : (p + (Multiset.join (Q ::ₘ E)).sum).boundary.image ν =
            (p + E.join.sum).boundary.image ν ∪ Q.sum.boundary.image ν := by
          rw [← Finset.image_union, Multiset.join_cons, Multiset.sum_add,
            add_comm Q.sum, ← add_assoc, add_boundary]
        rw [h₅]
        simp only [Multiset.join_cons, Multiset.card_add, Multiset.map_add, Multiset.sum_add]
        omega

/-- The pieces of one glued component. -/
lemma exists_pieces_of_mem_amalgamate {X : Multiset (ComponentData A)} {Q : ComponentData A}
    (hQ : Q ∈ amalgamate X) :
    ∃ P ≤ X, P.sum = Q ∧
      (∀ a ∈ Q.boundary, P.countP (fun p => a ∈ p.boundary) =
        X.countP fun p => a ∈ p.boundary) ∧
      ∀ {N : Type} [DecidableEq N] (ν : A → N),
        (Q.boundary.image ν).card + Multiset.card P ≤
          (P.map fun p => (p.boundary.image ν).card).sum + 1 := by
  obtain ⟨D, hjoin, hsum, hconn⟩ := exists_grouping X
  obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.1 (hsum ▸ hQ)
  obtain ⟨D', rfl⟩ := Multiset.exists_cons_of_mem hP
  rw [Multiset.join_cons] at hjoin
  refine ⟨P, hjoin ▸ Multiset.le_add_right _ _, rfl, fun a ha => ?_, fun ν => hconn P hP ν⟩
  rw [← hjoin, Multiset.countP_add, left_eq_add, Multiset.countP_eq_zero]
  intro q hq haq
  obtain ⟨R, hR, hqR⟩ := Multiset.mem_join.1 hq
  have h := isSeparated_amalgamate X a
  rw [hsum, Multiset.map_cons, Multiset.countP_cons, if_pos ha] at h
  have := Multiset.countP_pos_of_mem (p := fun r => a ∈ r.boundary)
    (Multiset.mem_map_of_mem Multiset.sum hR) (mem_boundary_sum.2 ⟨q, hqR, haq⟩)
  omega

/-- In a family in which every element of `W` occurs once and no other element occurs, the
cardinalities add up to that of `W`. -/
lemma sum_card_eq_card {α β : Type*} [DecidableEq β] (F : Multiset α) (φ : α → Finset β)
    (W : Finset β) (hmem : ∀ x ∈ F, φ x ⊆ W)
    (hone : ∀ b ∈ W, F.countP (fun x => b ∈ φ x) = 1) :
    (F.map fun x => (φ x).card).sum = W.card := by
  have key : ∀ G : Multiset α, (∀ x ∈ G, φ x ⊆ W) →
      (G.map fun x => (φ x).card).sum = ∑ b ∈ W, G.countP fun x => b ∈ φ x := by
    intro G hG
    induction G using Multiset.induction with
    | empty => simp
    | cons x G ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih fun y hy => hG y (Multiset.mem_cons_of_mem hy)]
      simp only [Multiset.countP_cons, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hG x (Multiset.mem_cons_self _ _))]
      ring
  rw [key F hmem, Finset.sum_congr rfl hone]
  simp

end Canon.BarNatan
