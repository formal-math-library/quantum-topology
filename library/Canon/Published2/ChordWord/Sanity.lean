/-
Tests for `Canon.Published2.ChordWord`: words of chord diagrams and the four-term relation.
-/
import Canon.Published2.ChordWord
import Canon.ChordDiagram.Space
import Canon.Lemmas.ChordDiagram.Code
import Mathlib.Data.Fintype.Fin

namespace Published2

namespace ChordWord.Sanity

open ChordDiagram

section General

variable {L C α : Type*} [Fintype L] [Fintype C] [DecidableEq α]

/-- Belonging to the same chord diagram is an equivalence relation on the families of words. -/
theorem equivalence_equivalent : Equivalence (Equivalent (L := L) (C := C) (α := α)) where
  refl w := ⟨1, fun l => by simp, fun c => by simp [List.IsRotated.refl]⟩
  symm := by
    rintro w v ⟨σ, hl, hc⟩
    refine ⟨σ⁻¹, fun l => ?_, fun c => ?_⟩
    · rw [← hl l, List.map_map]
      simp
    · have h := (hc c).symm.map (σ⁻¹ : Equiv.Perm α)
      rw [List.map_map] at h
      simpa using h
  trans := by
    rintro u v w ⟨σ, hl, hc⟩ ⟨τ, hl', hc'⟩
    refine ⟨τ * σ, fun l => ?_, fun c => ?_⟩
    · rw [← hl' l, ← hl l, List.map_map]
      rfl
    · have h := ((hc c).map τ).trans (hc' c)
      rw [List.map_map] at h
      exact h

/-- The words of a diagram with `n` chords have `2 n` letters in all. -/
theorem sum_length [Fintype α] (w : ChordWord L C α) :
    ∑ c, (w.word c).length = 2 * Fintype.card α := by
  have h : ∀ c, (w.word c).length = ∑ a, (w.word c).count a := fun c => by
    simpa using (Multiset.sum_count_eq_card (s := Finset.univ) (m := (w.word c : Multiset α))
      fun a _ => Finset.mem_univ a).symm
  rw [Finset.sum_congr rfl fun c _ => h c, Finset.sum_comm,
    Finset.sum_congr rfl fun a _ => w.count_eq_two a, Finset.sum_const, smul_eq_mul, mul_comm,
    Finset.card_univ]

end General

/-! ### Circles -/

section Circles

variable {k : ℕ} {α : Type*} [DecidableEq α]

/-- The Gauss code of a family of words on circles, for numbers given to the letters. -/
def code (f : α ↪ ℕ) (w : Fin 0 ⊕ Fin k → List α) : Fin k → List ℕ := fun c => (w (.inr c)).map f

theorem count_flat_code (f : α ↪ ℕ) (w : Fin 0 ⊕ Fin k → List α) (a : α) :
    (flat (code f w)).count (f a) = ∑ c, (w c).count a := by
  rw [count_flat, Fintype.sum_sum_type, Fin.sum_univ_zero, zero_add]
  exact Finset.sum_congr rfl fun c _ => List.count_map_of_injective _ _ f.injective a

omit [DecidableEq α] in
theorem mem_flat_code {f : α ↪ ℕ} {w : Fin 0 ⊕ Fin k → List α} {b : ℕ}
    (h : b ∈ flat (code f w)) : ∃ a, f a = b := by
  obtain ⟨c, hc⟩ := mem_flat.1 h
  obtain ⟨a, -, ha⟩ := List.mem_map.1 hc
  exact ⟨a, ha⟩

/-- The words of a chord diagram on circles are a Gauss code. -/
theorem isCode (f : α ↪ ℕ) (w : ChordWord (Fin 0) (Fin k) α) : IsCode (code f w.word) := by
  rw [isCode_iff_flat]
  intro b hb
  obtain ⟨a, rfl⟩ := mem_flat_code hb
  rw [count_flat_code, w.count_eq_two]

/-- The chord diagram on circles with given words. -/
def diagram (f : α ↪ ℕ) (w : ChordWord (Fin 0) (Fin k) α) : OnCircles k :=
  OnCircles.mk (code f w.word) (isCode f w)

/-- Two families of words on circles belong to the same chord diagram exactly when the chord
diagrams with these words are equal. -/
theorem equivalent_iff_diagram_eq [Finite α] (f : α ↪ ℕ) (w v : ChordWord (Fin 0) (Fin k) α) :
    w.Equivalent v ↔ diagram f w = diagram f v := by
  rw [eq_comm]
  refine Iff.trans ?_ (OnCircles.mk_eq_mk_iff (isCode f w) (isCode f v)).symm
  constructor
  · rintro ⟨σ, -, h⟩
    choose r hr using h
    have hg : ∀ a, Function.extend f (f ∘ σ) id (f a) = f (σ a) := fun a =>
      f.injective.extend_apply _ _ a
    refine ⟨r, Function.extend f (f ∘ σ) id, fun b hb b' hb' h => ?_, fun c => ?_⟩
    · obtain ⟨a, rfl⟩ := mem_flat_code hb
      obtain ⟨a', rfl⟩ := mem_flat_code hb'
      rw [hg, hg] at h
      rw [σ.injective (f.injective h)]
    · rw [code, code, ← hr c, List.map_rotate, List.map_rotate, List.map_map, List.map_map]
      exact congrArg (fun l => List.rotate l (r c)) (List.map_congr_left fun a _ => (hg a).symm)
  · rintro ⟨r, g, hg, h⟩
    have hmem : ∀ a, f a ∈ flat (code f w.word) := fun a => List.count_pos_iff.1 (by
      rw [count_flat_code, w.count_eq_two]
      exact two_pos)
    have hs : ∀ a, ∃ a', f a' = g (f a) := fun a => by
      obtain ⟨c, hc⟩ := mem_flat.1 (hmem a)
      refine mem_flat_code (w := v.word) (mem_flat.2 ⟨c, ?_⟩)
      rw [h c]
      exact List.mem_map_of_mem (List.mem_rotate.2 hc)
    choose s hs using hs
    have hinj : Function.Injective s := fun a a' haa => f.injective <|
      hg _ (hmem a) _ (hmem a') (by rw [← hs a, ← hs a', haa])
    refine ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.1 hinj), fun l => l.elim0,
      fun c => ⟨r c, List.map_injective_iff.2 f.injective ?_⟩⟩
    refine Eq.trans ?_ (h c).symm
    rw [code, List.map_rotate, List.map_rotate, List.map_map, List.map_map]
    exact congrArg (fun l => List.rotate l (r c)) (List.map_congr_left fun a _ => hs a)

end Circles

/-! ### Two chords -/

/-- On a line the diagram of two nested chords is not the diagram of two chords side by side. -/
theorem not_equivalent_line (w v : ChordWord (Fin 1) (Fin 0) (Fin 2))
    (hw : w.word (.inl 0) = [0, 1, 1, 0]) (hv : v.word (.inl 0) = [0, 0, 1, 1]) :
    ¬ w.Equivalent v := by
  rintro ⟨σ, h, -⟩
  have h0 := h 0
  rw [hw, hv] at h0
  clear h
  revert σ
  decide

/-- On a circle these two diagrams are the same. -/
theorem equivalent_circle (w v : ChordWord (Fin 0) (Fin 1) (Fin 2))
    (hw : w.word (.inr 0) = [0, 1, 1, 0]) (hv : v.word (.inr 0) = [0, 0, 1, 1]) :
    w.Equivalent v := by
  refine ⟨1, fun l => l.elim0, fun c => ⟨3, ?_⟩⟩
  obtain rfl : c = 0 := Subsingleton.elim _ _
  rw [hw, hv]
  decide

/-- A diagram with two chords on a line has a word of four letters. -/
theorem length_line (w : ChordWord (Fin 1) (Fin 0) (Fin 2)) : (w.word (.inl 0)).length = 4 := by
  have h := sum_length w
  simpa using h

end ChordWord.Sanity

namespace FourTermData.Sanity

open ChordDiagram ChordWord.Sanity

section General

variable {L C α : Type*} [Fintype L] [Fintype C] [DecidableEq α] [DecidableEq L] [DecidableEq C]
  (R : Type*) [CommRing R]

omit [Fintype L] [Fintype C] [DecidableEq L] [DecidableEq C] in
/-- The number of the places of a letter in a family of words is its number of occurrences. -/
theorem card_places {ι : Type*} [Fintype ι] (w : ι → List α) (a : α) :
    (Finset.univ.filter fun x : Σ c, Fin (w c).length => (w x.1)[x.2] = a).card =
      ∑ c, (w c).count a := by
  rw [Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.card_filter]
  exact Fin.card_filter_univ_eq_vector_get_eq_count a ⟨w c, rfl⟩

omit [DecidableEq L] [DecidableEq C] in
/-- The fixed chord has two ends. -/
theorem card_ends (D : FourTermData L C α) :
    (Finset.univ.filter fun x : Σ c, Fin (D.word c).length =>
      (D.word x.1)[x.2] = D.fixed).card = 2 := by
  rw [card_places, D.count_eq_two D.fixed D.fixed_ne_moving]

/-- The four terms of the relation, when the two ends of the fixed chord are given: the missing end
of the moving chord is put just before the first end, just after it, just before the second end and
just after it, with alternating signs. -/
theorem relator_eq (D : FourTermData L C α) {c₁ c₂ : L ⊕ C} {i₁ : Fin (D.word c₁).length}
    {i₂ : Fin (D.word c₂).length} (h₁ : (D.word c₁)[i₁] = D.fixed) (h₂ : (D.word c₂)[i₂] = D.fixed)
    (hne : (⟨c₁, i₁⟩ : Σ c, Fin (D.word c).length) ≠ ⟨c₂, i₂⟩) :
    D.relator R = .single (D.insert c₁ i₁.castSucc) 1 - .single (D.insert c₁ i₁.succ) 1 +
      (.single (D.insert c₂ i₂.castSucc) 1 - .single (D.insert c₂ i₂.succ) 1) := by
  have hset : (Finset.univ.filter fun x : Σ c, Fin (D.word c).length =>
      (D.word x.1)[x.2] = D.fixed) = {⟨c₁, i₁⟩, ⟨c₂, i₂⟩} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h₁⟩
      · rw [Finset.mem_singleton.1 hx]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h₂⟩
    · rw [card_ends D, Finset.card_pair hne]
  let F : (Σ c, Fin (D.word c).length) → (ChordWord L C α →₀ R) := fun x =>
    if (D.word x.1)[x.2] = D.fixed then
      .single (D.insert x.1 x.2.castSucc) 1 - .single (D.insert x.1 x.2.succ) 1 else 0
  have hsum : D.relator R = ∑ x, F x := (Fintype.sum_sigma F).symm
  rw [hsum, ← Finset.sum_filter, hset, Finset.sum_pair hne]

end General

section Circles

variable {k : ℕ} {α : Type*} [DecidableEq α] (R : Type*) [CommRing R]

theorem code_insert (f : α ↪ ℕ) (D : FourTermData (Fin 0) (Fin k) α) (c : Fin k)
    (i : Fin ((D.word (.inr c)).length + 1)) :
    code f (D.insert (.inr c) i).word = insertAt (code f D.word) c i (f D.moving) := by
  funext c'
  by_cases hc : c' = c
  · subst hc
    simp [code, insertAt, FourTermData.insert, List.map_insertIdx]
  · simp [code, insertAt, FourTermData.insert, hc]

theorem diagram_insert (f : α ↪ ℕ) (D : FourTermData (Fin 0) (Fin k) α) (c : Fin k)
    (i : Fin ((D.word (.inr c)).length + 1))
    (h : IsCode (insertAt (code f D.word) c i (f D.moving))) :
    diagram f (D.insert (.inr c) i) = OnCircles.mk _ h := by
  simp only [diagram, code_insert]

/-- The relation of a configuration on circles in the free module on the chord diagrams. -/
theorem mapDomain_relator (f : α ↪ ℕ) (D : FourTermData (Fin 0) (Fin k) α) {c₁ c₂ : Fin k}
    {i₁ : Fin (D.word (.inr c₁)).length} {i₂ : Fin (D.word (.inr c₂)).length}
    (h₁ : (D.word (.inr c₁))[i₁] = D.fixed) (h₂ : (D.word (.inr c₂))[i₂] = D.fixed)
    (hne : (⟨.inr c₁, i₁⟩ : Σ c, Fin (D.word c).length) ≠ ⟨.inr c₂, i₂⟩)
    (H₁ : IsCode (insertAt (code f D.word) c₁ i₁ (f D.moving)))
    (H₂ : IsCode (insertAfter (code f D.word) c₁ i₁ (f D.moving)))
    (H₃ : IsCode (insertAt (code f D.word) c₂ i₂ (f D.moving)))
    (H₄ : IsCode (insertAfter (code f D.word) c₂ i₂ (f D.moving))) :
    (D.relator R).mapDomain (diagram f) =
      .single (OnCircles.mk _ H₁) 1 - .single (OnCircles.mk _ H₂) 1 +
        .single (OnCircles.mk _ H₃) 1 - .single (OnCircles.mk _ H₄) 1 := by
  rw [relator_eq R D h₁ h₂ hne, ← Finsupp.lmapDomain_apply R R, map_add, map_sub, map_sub]
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [diagram_insert f D c₁ _ H₁, diagram_insert f D c₁ _ H₂, diagram_insert f D c₂ _ H₃,
    diagram_insert f D c₂ _ H₄, add_sub_assoc]
  rfl

/-- The four-term relations among the chord diagrams on `k` circles are the relations of all the
configurations. -/
theorem span_relator_eq_fourTerm (k : ℕ) :
    Submodule.span R {x | ∃ (S : Finset ℕ) (D : FourTermData (Fin 0) (Fin k) S),
      x = (D.relator R).mapDomain (diagram (Function.Embedding.subtype _))} = fourTerm R k := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨S, D, rfl⟩
    refine Submodule.subset_span ?_
    obtain ⟨⟨l | c₁, i₁⟩, ⟨l' | c₂, i₂⟩, hne, h⟩ := Finset.card_eq_two.1 (card_ends D)
    · exact l.elim0
    · exact l.elim0
    · exact l'.elim0
    have h₁ : (D.word (.inr c₁))[i₁] = D.fixed := by
      have := Finset.mem_insert_self (⟨.inr c₁, i₁⟩ : Σ c, Fin (D.word c).length) {⟨.inr c₂, i₂⟩}
      rw [← h] at this
      exact (Finset.mem_filter.1 this).2
    have h₂ : (D.word (.inr c₂))[i₂] = D.fixed := by
      have := Finset.mem_insert_of_mem (Finset.mem_singleton_self
        (⟨.inr c₂, i₂⟩ : Σ c, Fin (D.word c).length)) (b := ⟨.inr c₁, i₁⟩)
      rw [← h] at this
      exact (Finset.mem_filter.1 this).2
    let f : S ↪ ℕ := Function.Embedding.subtype _
    have hc : ∀ (c : Fin k) (i : Fin ((D.word (.inr c)).length + 1)),
        IsCode (insertAt (code f D.word) c i (f D.moving)) := fun c i => by
      rw [← code_insert]
      exact isCode f _
    refine ⟨code f D.word, f D.fixed, f D.moving, c₁, c₂, i₁, i₂, hc c₁ i₁.castSucc, hc c₁ i₁.succ,
      hc c₂ i₂.castSucc, hc c₂ i₂.succ, ?_, ?_, ?_, mapDomain_relator R f D h₁ h₂ hne _ _ _ _⟩
    · rw [← h₁, code, List.getElem?_map, List.getElem?_eq_getElem i₁.2]
      rfl
    · rw [← h₂, code, List.getElem?_map, List.getElem?_eq_getElem i₂.2]
      rfl
    · rintro h
      obtain ⟨rfl, h⟩ := Prod.mk.inj h
      exact hne (by rw [Fin.ext h])
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha, ha', hne, rfl⟩
    refine Submodule.subset_span ?_
    have hi₁ : i₁ < (w c₁).length := (List.getElem?_eq_some_iff.1 ha).1
    have hi₂ : i₂ < (w c₂).length := (List.getElem?_eq_some_iff.1 ha').1
    have hb : (flat w).count b = 1 := by
      have h := isCode_iff_flat.1 h₁ b ((mem_flat_insertAt w c₁ hi₁.le b b).2 (Or.inl rfl))
      rw [count_flat_insertAt w c₁ hi₁.le, if_pos rfl] at h
      exact Nat.succ_injective h
    have hx : ∀ x ∈ flat w, x ≠ b → (flat w).count x = 2 := fun x hx hxb => by
      have h := isCode_iff_flat.1 h₁ x ((mem_flat_insertAt w c₁ hi₁.le b x).2 (Or.inr hx))
      rwa [count_flat_insertAt w c₁ hi₁.le, if_neg hxb, add_zero] at h
    have hab : a ≠ b := by
      rintro rfl
      have h := card_places w a
      rw [← count_flat, hb] at h
      have h' := Finset.card_le_one.1 h.le ⟨c₁, i₁, hi₁⟩
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, (List.getElem?_eq_some_iff.1 ha).2⟩) ⟨c₂, i₂, hi₂⟩
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, (List.getElem?_eq_some_iff.1 ha').2⟩)
      obtain ⟨rfl, h'⟩ := Sigma.mk.inj h'
      exact hne (by rw [Fin.mk.inj (eq_of_heq h')])
    let S := (flat w).toFinset
    have hS : ∀ c, ∀ x ∈ w c, x ∈ S := fun c x hx => List.mem_toFinset.2 (mem_flat.2 ⟨c, hx⟩)
    let f : S ↪ ℕ := Function.Embedding.subtype _
    let v : Fin 0 ⊕ Fin k → List S :=
      Sum.elim (fun l => l.elim0) fun c => (w c).attachWith (· ∈ S) (hS c)
    have hv : code f v = w := funext fun c => List.attachWith_map_subtype_val _
    have hcount := fun x : S => (count_flat_code f v x).symm.trans
      (congrArg (fun u => (flat u).count (f x)) hv)
    let D : FourTermData (Fin 0) (Fin k) S :=
      { word := v
        moving := ⟨b, List.mem_toFinset.2 (List.count_pos_iff.1 (hb ▸ one_pos))⟩
        fixed := ⟨a, hS c₁ a (List.mem_of_getElem? ha)⟩
        fixed_ne_moving := fun h => hab (congrArg Subtype.val h)
        count_moving := (hcount _).trans hb
        count_eq_two := fun x hxb => (hcount x).trans
          (hx x.1 (List.mem_toFinset.1 x.2) fun h => hxb (Subtype.ext h)) }
    have hlen : ∀ c, (w c).length ≤ (D.word (.inr c)).length := fun c =>
      (List.length_attachWith (p := (· ∈ S)) (H := hS c)).ge
    have hc : ∀ (c : Fin k) (i : ℕ), i ≤ (w c).length →
        IsCode (insertAt (code f D.word) c i (f D.moving)) := fun c i hi => by
      rw [← code_insert f D c ⟨i, Nat.lt_succ_of_le (hi.trans (hlen c))⟩]
      exact isCode f _
    have e : ∀ (c : Fin k) (i : ℕ) (H : IsCode (insertAt (code f D.word) c i (f D.moving)))
        (h : IsCode (insertAt w c i b)), OnCircles.mk _ h = OnCircles.mk _ H := fun c i H h =>
      Subtype.ext (congrArg (fun u => codes (insertAt u c i b)) hv.symm)
    have hget : ∀ (c : Fin k) (i : ℕ) (hi : i < (w c).length), (w c)[i]? = some a →
        (D.word (.inr c))[i]'(hi.trans_le (hlen c)) = D.fixed := fun c i hi h => Subtype.ext <|
      (List.getElem_attachWith (P := (· ∈ S)) (H := hS c) _ ▸ (List.getElem?_eq_some_iff.1 h).2)
    refine ⟨S, D, ?_⟩
    rw [e c₁ i₁ (hc c₁ i₁ hi₁.le) h₁, e c₁ (i₁ + 1) (hc c₁ (i₁ + 1) hi₁) h₂,
      e c₂ i₂ (hc c₂ i₂ hi₂.le) h₃, e c₂ (i₂ + 1) (hc c₂ (i₂ + 1) hi₂) h₄]
    refine (mapDomain_relator R f D (i₁ := ⟨i₁, hi₁.trans_le (hlen c₁)⟩)
      (i₂ := ⟨i₂, hi₂.trans_le (hlen c₂)⟩) (hget c₁ i₁ hi₁ ha) (hget c₂ i₂ hi₂ ha') ?_ _ _ _ _).symm
    intro h
    obtain ⟨h, h'⟩ := Sigma.mk.inj h
    obtain rfl := Sum.inr_injective h
    exact hne (by rw [Fin.mk.inj (eq_of_heq h')])

end Circles

/-! ### Two chords on a line -/

/-- The fixed chord has two ends. -/
theorem count_fixed_line (D : FourTermData (Fin 1) (Fin 0) (Fin 2)) :
    (D.word (.inl 0)).count D.fixed = 2 := by
  simpa using D.count_eq_two D.fixed D.fixed_ne_moving

/-- If the moving chord ends behind the fixed chord on a line then two of the four terms cancel, and
the relation says that two nested chords are equal to two chords side by side. -/
theorem relator_line (D : FourTermData (Fin 1) (Fin 0) (Fin 2))
    (w v : ChordWord (Fin 1) (Fin 0) (Fin 2)) (hD : D.word (.inl 0) = [0, 0, 1])
    (hw : w.word (.inl 0) = [1, 0, 0, 1]) (hv : v.word (.inl 0) = [0, 0, 1, 1]) :
    D.relator ℤ = .single w 1 - .single v 1 := by
  have hext : ∀ u u' : ChordWord (Fin 1) (Fin 0) (Fin 2), u.word (.inl 0) = u'.word (.inl 0) →
      u = u' := by
    rintro ⟨u, hu⟩ ⟨u', hu'⟩ h
    have : u = u' := funext fun c => by
      rcases c with l | c
      · obtain rfl : l = 0 := Subsingleton.elim _ _
        exact h
      · exact c.elim0
    subst this
    rfl
  obtain ⟨word, moving, fixed, hne, h₁, h₂⟩ := D
  obtain rfl : word = fun _ => [0, 0, 1] := funext fun c => by
    rcases c with l | c
    · obtain rfl : l = 0 := Subsingleton.elim _ _
      exact hD
    · exact c.elim0
  obtain ⟨rfl, rfl⟩ : moving = 1 ∧ fixed = 0 := by
    clear hD h₂
    revert moving fixed
    decide
  let D : FourTermData (Fin 1) (Fin 0) (Fin 2) := ⟨fun _ => [0, 0, 1], 1, 0, hne, h₁, h₂⟩
  have h : D.relator ℤ = _ := relator_eq ℤ D (c₁ := .inl 0) (c₂ := .inl 0)
    (i₁ := (0 : Fin 3)) (i₂ := (1 : Fin 3)) rfl rfl (by
      intro h
      exact (by decide : ¬ (0 : Fin 3) = 1) (eq_of_heq (Sigma.mk.inj h).2))
  refine h.trans ?_
  rw [hext (D.insert (.inl 0) (Fin.castSucc (0 : Fin 3))) w (hw.symm ▸ rfl),
    hext (D.insert (.inl 0) (Fin.succ (0 : Fin 3))) (D.insert (.inl 0) (Fin.castSucc (1 : Fin 3)))
      rfl, hext (D.insert (.inl 0) (Fin.succ (1 : Fin 3))) v (hv.symm ▸ rfl), sub_add_sub_cancel]

end FourTermData.Sanity

end Published2
