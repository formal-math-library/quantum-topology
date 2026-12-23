import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Sheeted.Model

/-!
# The runs of chords in the first sheet

In a sheeted scheme in the first sheet without gates the sides between two marked sides are a run
of chords of one colour, and the partners of two chords in a row are in a row, backwards.

## Main definitions

* `Canon.PolygonScheme.Next`: a side follows another in a polygon;
* `Canon.PolygonScheme.KeySpace.mark`: the key where the colour is one, and the colour elsewhere.

## Main results

* `Canon.PolygonScheme.IsSheeted.exists_run`
* `Canon.PolygonScheme.IsSheeted.next_flipSide`
* `Canon.PolygonScheme.IsSheeted.exists_reverse_run`
* `Canon.PolygonScheme.IsModel.mark_start_injective`,
  `Canon.PolygonScheme.IsModel.mark_fin_injective`
-/

open Set

namespace Canon

variable {γ : Type*}

/-- Two chains of a functional relation from one term, each stopped at the first term with a
property, are equal. -/
theorem eq_of_isChain_of_stop {R : γ → γ → Prop} (hR : ∀ a b c, R a b → R a c → b = c)
    {Stop : γ → Prop} :
    ∀ {x : γ} {a b : List γ} {p q : γ}, (x :: a ++ [p]).IsChain R → (x :: b ++ [q]).IsChain R →
      (∀ y ∈ a, ¬ Stop y) → (∀ y ∈ b, ¬ Stop y) → Stop p → Stop q → a = b ∧ p = q
  | x, [], [], p, q, h, h', _, _, _, _ =>
    ⟨rfl, hR x p q (by simpa using h) (by simpa using h')⟩
  | x, [], c :: b, p, q, h, h', _, hb, hp, _ => by
    rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at h'
    exact absurd hp (hR x c p h'.1 (by simpa using h) ▸ hb c List.mem_cons_self)
  | x, c :: a, [], p, q, h, h', ha, _, _, hq => by
    rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at h
    exact absurd hq (hR x c q h.1 (by simpa using h') ▸ ha c List.mem_cons_self)
  | x, c :: a, d :: b, p, q, h, h', ha, hb, hp, hq => by
    rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at h h'
    obtain rfl := hR x c d h.1 h'.1
    obtain ⟨rfl, rfl⟩ := eq_of_isChain_of_stop hR h.2 h'.2
      (fun y hy => ha y (List.mem_cons_of_mem _ hy)) (fun y hy => hb y (List.mem_cons_of_mem _ hy))
      hp hq
    exact ⟨rfl, rfl⟩

/-- A list closed up is a chain when its cyclic pairs are related. -/
theorem isChain_cons_append_self {R : γ → γ → Prop} {a : γ} {l : List γ}
    (h : ∀ x ∈ (a :: l).zip ((a :: l).rotate 1), R x.1 x.2) : (a :: l ++ [a]).IsChain R := by
  rw [List.rotate_cons_succ, List.rotate_zero] at h
  suffices H : ∀ (l : List γ) (b z : γ), (∀ x ∈ (b :: l).zip (l ++ [z]), R x.1 x.2) →
      (b :: l ++ [z]).IsChain R from H l a a h
  intro l
  induction l with
  | nil => exact fun b z h => by simpa using h (b, z) (by simp)
  | cons c l ih =>
    intro b z h
    rw [List.cons_append, List.cons_append, List.isChain_cons_cons]
    exact ⟨h (b, c) (by simp), ih c z fun x hx => h x (by simp [hx])⟩

namespace PolygonScheme

variable {ι α β B G K : Type*} [Group G] {P : PolygonScheme ι α G}
  {T : PolygonScheme Unit β G} {C : KeySpace G K} {L : Set G} {D : Sheeting α B G K}
  {D' : Sheeting β B G K}

/-- The side `b` follows `a` in a polygon. -/
def Next (P : PolygonScheme ι α G) (a b : α × Bool) : Prop :=
  ∃ i, (a, b) ∈ (P.word i).zip ((P.word i).rotate 1)

open Classical in
/-- The key where the colour is one, and the colour elsewhere. -/
noncomputable def KeySpace.mark (C : KeySpace G K) (k : K) : K ⊕ G :=
  if C.col k = 1 then .inl k else .inr (C.col k)

theorem KeySpace.mark_eq_iff {k k' : K} :
    C.mark k = C.mark k' ↔ C.col k = C.col k' ∧ (C.col k = 1 → k = k') := by
  unfold mark
  split_ifs with h h' h' <;> simp_all [eq_comm]

omit [Group G] in
theorem Next.occurs {a b : α × Bool} (h : P.Next a b) : P.Occurs a ∧ P.Occurs b :=
  ⟨⟨_, (mem_of_mem_zip_rotate_one h.choose_spec).1⟩,
    ⟨_, (mem_of_mem_zip_rotate_one h.choose_spec).2⟩⟩

omit [Group G] in
theorem exists_next {a : α × Bool} (h : P.Occurs a) : ∃ b, P.Next a b :=
  (exists_mem_zip_rotate_one h.choose_spec).imp fun _ hb => ⟨_, hb⟩

omit [Group G] in
theorem exists_next' {b : α × Bool} (h : P.Occurs b) : ∃ a, P.Next a b :=
  (exists_mem_zip_rotate_one' h.choose_spec).imp fun _ ha => ⟨_, ha⟩

namespace IsSheeted

variable (hP : P.IsSheeted C L D)
include hP

theorem next_right_unique {a b c : α × Bool} (hb : P.Next a b) (hc : P.Next a c) : b = c := by
  obtain ⟨i, hi⟩ := hb
  obtain ⟨j, hj⟩ := hc
  obtain rfl := hP.eq_of_mem i j a (mem_of_mem_zip_rotate_one hi).1 (mem_of_mem_zip_rotate_one hj).1
  exact zip_rotate_one_right_unique (hP.nodup i) hi hj

theorem next_left_unique {a b c : α × Bool} (hb : P.Next b a) (hc : P.Next c a) : b = c := by
  obtain ⟨i, hi⟩ := hb
  obtain ⟨j, hj⟩ := hc
  obtain rfl := hP.eq_of_mem i j a (mem_of_mem_zip_rotate_one hi).2 (mem_of_mem_zip_rotate_one hj).2
  exact zip_rotate_one_left_unique (hP.nodup i) hi hj

theorem mem_of_next {a b : α × Bool} (h : P.Next a b) {i : ι} (ha : a ∈ P.word i) :
    b ∈ P.word i := by
  obtain ⟨j, hj⟩ := h
  rw [hP.eq_of_mem i j a ha (mem_of_mem_zip_rotate_one hj).1]
  exact (mem_of_mem_zip_rotate_one hj).2

theorem notMem_range_of_isChord {a : α × Bool} (ha : P.IsChord D a) : a ∉ range D.piece :=
  fun ⟨b, hb⟩ => hP.not_occurs_flip_piece b (hb ▸ ha.2.1)

theorem fin_flipSide {a : α × Bool} (ha : P.IsChord D a) :
    D.fin (flipSide a) = C.cross (D.start a) := by
  have h := (hP.chord _ ha.flip).2.2.2
  rw [flipSide_flipSide] at h
  rw [h, C.cross_cross]

variable (h1 : ∀ a, D.sheet a = 1) (hno : ∀ a, ¬ P.IsGate D a)
include h1

theorem fin_eq_start {a b : α × Bool} (h : P.Next a b) : D.fin a = D.start b := by
  obtain ⟨i, hi⟩ := h
  rcases hP.step i a b hi with e | e
  · exact e.2
  · exact absurd e.1 (by simpa [h1] using hP.one_notMem)

theorem weight_chord {a : α × Bool} (ha : P.IsChord D a) :
    C.col (D.start a) = P.weight a ∧ C.col (D.fin a) = P.weight a ∧ P.weight a ≠ 1 := by
  obtain ⟨hL, hs, hf, -⟩ := hP.chord a ha
  have e : P.relWeight D a = P.weight a := by simp [relWeight, h1]
  rw [e] at hL hs hf
  exact ⟨hs, hf, fun h => hP.one_notMem (h ▸ hL)⟩

include hno

omit h1 in
theorem isChord_or_mem_range {a : α × Bool} (ha : P.Occurs a) :
    P.IsChord D a ∨ a ∈ range D.piece :=
  or_iff_not_imp_right.2 fun h => (hP.isGate_or_isChord ha h).resolve_left (hno a)

/-- The partners of two chords in a row are in a row, backwards. -/
theorem next_flipSide {a b : α × Bool} (h : P.Next a b) (ha : P.IsChord D a)
    (hb : P.IsChord D b) : P.Next (flipSide b) (flipSide a) := by
  obtain ⟨z, hz⟩ := exists_next hb.2.1
  have e : D.start z = D.start (flipSide a) := by
    rw [← hP.fin_eq_start h1 hz, hP.fin_flipSide hb, (hP.chord a ha).2.2.2,
      hP.fin_eq_start h1 h]
  rcases hP.isChord_or_mem_range hno hz.occurs.2 with hc | ⟨x, rfl⟩
  · rwa [hP.start_injOn hc ha.flip e] at hz
  · refine absurd e.symm (hP.start_ne_piece x _ ?_ ha.flip)
    rw [e, (hP.weight_chord h1 ha.flip).1]
    exact (hP.weight_chord h1 ha.flip).2.2

omit hno in
/-- Along a run of chords the colour stays. -/
theorem colours_along_run : ∀ (r : List (α × Bool)) (a y : α × Bool),
    (a :: r ++ [y]).IsChain P.Next → (∀ b ∈ r, P.IsChord D b) →
    C.col (D.start y) = C.col (D.fin a) ∧ (∀ b ∈ r, P.weight b = C.col (D.fin a)) ∧
      (r = [] → D.start y = D.fin a) ∧ (r ≠ [] → C.col (D.fin a) ≠ 1)
  | [], a, y, h, _ => by
    have e := hP.fin_eq_start h1 (a := a) (b := y) (by simpa using h)
    simp [e]
  | c :: r, a, y, h, hr => by
    rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at h
    have hc := hr c List.mem_cons_self
    obtain ⟨hs, hf, hne⟩ := hP.weight_chord h1 hc
    obtain ⟨e₁, e₂, -, -⟩ :=
      colours_along_run r c y h.2 fun b hb => hr b (List.mem_cons_of_mem _ hb)
    rw [hP.fin_eq_start h1 h.1, hs]
    rw [hf] at e₁ e₂
    refine ⟨e₁, ?_, nofun, fun _ => hne⟩
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    exacts [rfl, e₂ b hb]

omit h1 in
/-- From a marked side a run of chords leads to a marked side. -/
theorem exists_run (x : B) : ∃ r y, (D.piece x :: r ++ [D.piece y]).IsChain P.Next ∧
    ∀ b ∈ r, P.IsChord D b := by
  classical
  obtain ⟨i, hi⟩ := hP.occurs_piece x
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hi
  set rest := l₂ ++ l₁
  have hw : P.word i ~r D.piece x :: rest := by
    rw [hl]; exact List.isRotated_append
  have hchain : (D.piece x :: rest ++ [D.piece x]).IsChain P.Next :=
    isChain_cons_append_self fun z hz => ⟨i, (perm_zip_rotate_one hw).mem_iff.2 hz⟩
  have hocc : ∀ b ∈ rest ++ [D.piece x], P.Occurs b := fun b hb =>
    ⟨i, hw.perm.mem_iff.2 (by simp at hb ⊢; tauto)⟩
  clear_value rest
  suffices H : ∀ (l : List (α × Bool)) (a z : α × Bool), z ∈ range D.piece →
      (a :: l ++ [z]).IsChain P.Next → (∀ b ∈ l, P.Occurs b) →
      ∃ r y, (a :: r ++ [D.piece y]).IsChain P.Next ∧ ∀ b ∈ r, P.IsChord D b from
    H rest _ _ ⟨x, rfl⟩ hchain fun b hb => hocc b (List.mem_append_left _ hb)
  intro l
  induction l with
  | nil => exact fun a z ⟨y, hy⟩ h _ => ⟨[], y, hy ▸ h, by simp⟩
  | cons c l ih =>
    intro a z hz h ho
    rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at h
    rcases hP.isChord_or_mem_range hno (ho c List.mem_cons_self) with hc | ⟨y, rfl⟩
    · obtain ⟨r, y, hr, hrc⟩ := ih c z hz h.2 fun b hb => ho b (List.mem_cons_of_mem _ hb)
      refine ⟨c :: r, y, ?_, by simpa [hc] using hrc⟩
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons]
      exact ⟨h.1, hr⟩
    · exact ⟨[], y, by simpa using h.1, by simp⟩

/-- The partners of a run, backwards, make a run. -/
theorem exists_reverse_run {x y : B} {r : List (α × Bool)}
    (h : (D.piece x :: r ++ [D.piece y]).IsChain P.Next) (hr : ∀ b ∈ r, P.IsChord D b)
    (hne : r ≠ []) : ∃ z w, (D.piece z :: r.reverse.map flipSide ++ [D.piece w]).IsChain P.Next ∧
      C.col (D.fin (D.piece z)) = (C.col (D.fin (D.piece x)))⁻¹ := by
  set a := r.head hne
  set m := r.getLast hne
  have ha : P.IsChord D a := hr _ (List.head_mem hne)
  have hm : P.IsChord D m := hr _ (List.getLast_mem hne)
  obtain ⟨hxr, hry⟩ : P.Next (D.piece x) a ∧ P.Next m (D.piece y) := by
    rw [List.cons_append] at h
    refine ⟨(List.isChain_cons.1 h).1 a ?_, (List.isChain_append.1 h.tail).2.2 m ?_ _ ?_⟩
    · simp [a, List.head?_append, List.head?_eq_some_head hne]
    · simp [m, List.getLast?_eq_some_getLast hne]
    · simp
  have hmid : (r.reverse.map flipSide).IsChain P.Next := by
    rw [List.isChain_map, List.isChain_reverse]
    rw [List.cons_append] at h
    exact (List.isChain_append.1 h.tail).1.imp_of_mem_imp fun c d hc hd hcd =>
      hP.next_flipSide h1 hno hcd (hr c hc) (hr d hd)
  obtain ⟨u, hu⟩ := exists_next' hm.2.1
  obtain ⟨v, hv⟩ := exists_next ha.2.1
  obtain ⟨z, rfl⟩ := (hP.isChord_or_mem_range hno hu.occurs.1).resolve_left fun hc => by
    have := hP.next_flipSide h1 hno hu hc hm.flip
    rw [flipSide_flipSide] at this
    exact hP.notMem_range_of_isChord hc.flip ⟨y, (hP.next_right_unique this hry).symm⟩
  obtain ⟨w, rfl⟩ := (hP.isChord_or_mem_range hno hv.occurs.2).resolve_left fun hc => by
    have := hP.next_flipSide h1 hno hv ha.flip hc
    rw [flipSide_flipSide] at this
    exact hP.notMem_range_of_isChord hc.flip ⟨x, (hP.next_left_unique this hxr).symm⟩
  refine ⟨z, w, ?_, ?_⟩
  · rw [List.cons_append, List.isChain_cons]
    refine ⟨fun b hb => ?_, ?_⟩
    · obtain rfl : b = flipSide m := by
        simpa [List.head?_append, List.getLast?_eq_some_getLast hne, m, eq_comm] using hb
      exact hu
    · refine List.isChain_append.2 ⟨hmid, List.isChain_singleton _, fun b hb c hc => ?_⟩
      obtain rfl : b = flipSide a := by
        simpa [List.head?_eq_some_head hne, a, eq_comm] using hb
      obtain rfl : c = D.piece w := by simpa [eq_comm] using hc
      exact hv
  · rw [hP.fin_eq_start h1 hu, (hP.weight_chord h1 hm.flip).1, weight_flipSide,
      (hP.colours_along_run h1 r _ _ h hr).2.1 m (List.getLast_mem hne)]

end IsSheeted

namespace IsModel

variable (hT : T.IsSheeted C L D') (hM : T.IsModel C D')
include hT hM

theorem isChord_or_mem_range {a : β × Bool} (ha : T.Occurs a) :
    T.IsChord D' a ∨ a ∈ range D'.piece :=
  hT.isChord_or_mem_range hM.not_isGate ha

theorem mem_range_of_next {a b : β × Bool} (h : T.Next a b) (ha : T.IsChord D' a) :
    b ∈ range D'.piece := by
  refine (hM.isChord_or_mem_range hT h.occurs.2).resolve_left ?_
  obtain ⟨⟨⟩, hi⟩ := h
  exact hM.separated a b hi ha

theorem mem_range_of_next' {a b : β × Bool} (h : T.Next a b) (hb : T.IsChord D' b) :
    a ∈ range D'.piece := by
  refine (hM.isChord_or_mem_range hT h.occurs.1).resolve_left fun ha => ?_
  obtain ⟨⟨⟩, hi⟩ := h
  exact hM.separated a b hi ha hb

/-- Marked sides of the model with one mark at their starts are equal. -/
theorem mark_start_injective : Function.Injective fun x => C.mark (D'.start (D'.piece x)) := by
  intro x y h
  obtain ⟨e, e₁⟩ := KeySpace.mark_eq_iff.1 h
  by_cases hc : C.col (D'.start (D'.piece x)) = 1
  · exact hM.start_piece_injective (e₁ hc)
  have key : ∀ z, C.col (D'.start (D'.piece z)) ≠ 1 → ∃ k, T.IsChord D' k ∧
      T.Next k (D'.piece z) ∧ T.weight k = C.col (D'.start (D'.piece z)) := fun z hz => by
    obtain ⟨k, hk⟩ := exists_next' (hT.occurs_piece z)
    have e := hT.fin_eq_start hM.sheet_eq_one hk
    rcases hM.isChord_or_mem_range hT hk.occurs.1 with hkc | hkp
    · exact ⟨k, hkc, hk, by rw [← e, (hT.weight_chord hM.sheet_eq_one hkc).2.1]⟩
    · refine absurd ?_ hz
      obtain ⟨⟨⟩, hi⟩ := hk
      rw [← e, hM.col_eq_one k _ hi hkp ⟨z, rfl⟩]
  obtain ⟨k, hk, hkx, ek⟩ := key x hc
  obtain ⟨k', hk', hky, ek'⟩ := key y (e ▸ hc)
  obtain rfl := hM.injOn_weight hk hk' (ek.trans (e.trans ek'.symm))
  exact hT.piece_injective (hT.next_right_unique hkx hky)

/-- Marked sides of the model with one mark at their ends are equal. -/
theorem mark_fin_injective : Function.Injective fun x => C.mark (D'.fin (D'.piece x)) := by
  intro x y h
  obtain ⟨e, e₁⟩ := KeySpace.mark_eq_iff.1 h
  obtain ⟨k, hkx⟩ := exists_next (hT.occurs_piece x)
  obtain ⟨k', hky⟩ := exists_next (hT.occurs_piece y)
  have ex := hT.fin_eq_start hM.sheet_eq_one hkx
  have ey := hT.fin_eq_start hM.sheet_eq_one hky
  refine hT.piece_injective (hT.next_left_unique hkx ?_)
  rcases hM.isChord_or_mem_range hT hkx.occurs.2 with hk | ⟨x', rfl⟩ <;>
    rcases hM.isChord_or_mem_range hT hky.occurs.2 with hk' | ⟨y', rfl⟩
  · rwa [hM.injOn_weight hk hk' (by
      rw [← (hT.weight_chord hM.sheet_eq_one hk).1, ← (hT.weight_chord hM.sheet_eq_one hk').1,
        ← ex, ← ey, e])]
  · obtain ⟨⟨⟩, hi⟩ := hky
    have h1 := hM.col_eq_one _ _ hi ⟨y, rfl⟩ ⟨y', rfl⟩
    exact absurd ((hT.weight_chord hM.sheet_eq_one hk).1.symm.trans (by rw [← ex, e, h1]))
      (hT.weight_chord hM.sheet_eq_one hk).2.2
  · obtain ⟨⟨⟩, hi⟩ := hkx
    have h1 := hM.col_eq_one _ _ hi ⟨x, rfl⟩ ⟨x', rfl⟩
    exact absurd ((hT.weight_chord hM.sheet_eq_one hk').1.symm.trans (by rw [← ey, ← e, h1]))
      (hT.weight_chord hM.sheet_eq_one hk').2.2
  · obtain ⟨⟨⟩, hi⟩ := hkx
    have h1 := hM.col_eq_one _ _ hi ⟨x, rfl⟩ ⟨x', rfl⟩
    rwa [hM.start_piece_injective (show D'.start (D'.piece x') = D'.start (D'.piece y') by
      rw [← ex, ← ey, e₁ h1])]

end IsModel

end PolygonScheme

end Canon
