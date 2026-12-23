import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Sheeted.Basic
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Split
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators

/-!
# Cutting a sheeted scheme into polygons that each lie in one sheet

On a polygon that lies in several sheets of a tree some run of sides in one sheet has both
neighbours in one other sheet. A chord cuts the run off, and there are two jumps fewer.

## Main results

* `Canon.PolygonScheme.exists_iso_monochrome`
-/

open Set

namespace Canon

universe u

namespace PolygonScheme

variable {ι α B G K : Type*} [Group G] {P : PolygonScheme ι α G} {C : KeySpace G K} {L : Set G}
  {D : Sheeting α B G K}

open Classical in
/-- The number of jumps of a list of pairs. -/
private noncomputable def jumpsIn (D : Sheeting α B G K)
    (l : List ((α × Bool) × (α × Bool))) : ℕ :=
  l.countP fun x => decide (D.sheet x.1 ≠ D.sheet x.2)

/-- A renamed old side. -/
private def oldSide {α : Type*} (a : α × Bool) : Option α × Bool :=
  (some a.1, a.2)

private theorem injective_oldSide {α : Type*} : Function.Injective (oldSide (α := α)) :=
  fun _ _ h => Prod.ext (Option.some.inj (congrArg Prod.fst h) :) (congrArg Prod.snd h :)

/-- A polygon that starts with a run `p` in one sheet, cut along a chord after it. -/
private def cutScheme [DecidableEq ι] (P : PolygonScheme ι α G) (i₀ : ι)
    (p q : List (α × Bool)) : PolygonScheme (Option ι) (Option α) G where
  word o := o.elim (p.map oldSide ++ [(none, true)]) fun i =>
    if i = i₀ then (none, false) :: q.map oldSide else (P.word i).map oldSide
  shift o := o.elim 1 P.shift

/-- The sheets and keys after the cut. -/
private def cutSheeting (D : Sheeting α B G K) (g h : G) (s t s' t' : K) :
    Sheeting (Option α) B G K where
  piece b := oldSide (D.piece b)
  sheet a := a.1.elim (if a.2 then g else h) fun y => D.sheet (y, a.2)
  start a := a.1.elim (if a.2 then s else s') fun y => D.start (y, a.2)
  fin a := a.1.elim (if a.2 then t else t') fun y => D.fin (y, a.2)

/-- One step: a polygon `i₀ = p ++ q` with `p` in one sheet and the neighbours of `p` in others. -/
private theorem exists_cut [Fintype ι] [DecidableEq ι] (N : G → ℕ) (hN : ∀ g, ∀ c ∈ L, ∀ c' ∈ L,
      N (g * c) ≤ N g → N (g * c') ≤ N g → c = c')
    (hP : P.IsSheeted C L D) (hloop : P.IsLoopFree D) {i₀ : ι} {p q : List (α × Bool)}
    (hw : P.word i₀ = p ++ q) (hp : p ≠ []) (hq : q ≠ []) (g : G) (hσ : ∀ a ∈ p, D.sheet a = g)
    (hmax : ∀ a ∈ P.word i₀, N (D.sheet a) ≤ N g) (hfst : D.sheet (q.head hq) ≠ g)
    (hlast : D.sheet (q.getLast hq) ≠ g) :
    ∃ (Q : PolygonScheme (Option ι) (Option α) G) (D' : Sheeting (Option α) B G K),
      Q.IsSheeted C L D' ∧ Q.IsLoopFree D' ∧ SameMarks D D' ∧
      ∑ i, jumpsIn D' ((Q.word i).zip ((Q.word i).rotate 1)) + 1 ≤
        ∑ i, jumpsIn D ((P.word i).zip ((P.word i).rotate 1)) ∧
      ∃ E : Iso P Q, CarriesPieces E D.piece D'.piece 1 := by
  classical
  have hσp : D.sheet (p.getLast hp) = g := hσ _ (List.getLast_mem hp)
  have hσp' : D.sheet (p.head hp) = g := hσ _ (List.head_mem hp)
  set h := D.sheet (q.getLast hq) with hdef
  have hpairs : ∀ x, x ∈ (P.word i₀).zip ((P.word i₀).rotate 1) ↔ x ∈ p.zip p.tail ∨
      x ∈ q.zip q.tail ∨ x = (p.getLast hp, q.head hq) ∨ x = (q.getLast hq, p.head hp) :=
    fun x => by rw [hw, mem_zip_rotate_one_append hp hq]
  have hout : (p.getLast hp, q.head hq) ∈ (P.word i₀).zip ((P.word i₀).rotate 1) :=
    (hpairs _).2 (Or.inr (Or.inr (Or.inl rfl)))
  have hin : (q.getLast hq, p.head hp) ∈ (P.word i₀).zip ((P.word i₀).rotate 1) :=
    (hpairs _).2 (Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨ho1, ho2, ho3⟩ := (hP.step i₀ _ _ hout).resolve_left fun e => hfst (e.1.symm.trans hσp)
  obtain ⟨hi1, hi2, hi3⟩ := (hP.step i₀ _ _ hin).resolve_left fun e => hlast (e.1.trans hσp')
  rw [hσp] at ho1 ho2
  rw [hσp', ← hdef] at hi1 hi2
  -- the two neighbours are in one sheet
  have hback : D.sheet (q.head hq) = h := by
    have hi1' : g⁻¹ * h ∈ L := by simpa using hP.inv_mem _ hi1
    have := hN g _ ho1 _ hi1'
      (by rw [mul_inv_cancel_left]; exact hmax _ (hw ▸ List.mem_append_right _ (List.head_mem hq)))
      (by rw [mul_inv_cancel_left]
          exact hmax _ (hw ▸ List.mem_append_right _ (List.getLast_mem hq)))
    exact mul_left_cancel this
  rw [hback] at ho1 ho2
  let D' := cutSheeting D g h (D.fin (p.getLast hp)) (D.start (p.head hp))
    (D.fin (q.getLast hq)) (D.start (q.head hq))
  let Q := cutScheme P i₀ p q
  have hQo : Q.word (some i₀) = (none, false) :: q.map oldSide := by simp [Q, cutScheme]
  have hQn : Q.word none = p.map oldSide ++ [(none, true)] := rfl
  have hQr : ∀ i, i ≠ i₀ → Q.word (some i) = (P.word i).map oldSide := fun i hi => by
    simp [Q, cutScheme, hi]
  have hnd : (p ++ q).Nodup := hw ▸ hP.nodup i₀
  obtain ⟨hndp, hndq, hdisj⟩ := List.nodup_append.1 hnd
  -- where sides are
  have hmem : ∀ a i, oldSide a ∈ Q.word i → ∃ j, a ∈ P.word j := by
    intro a o ha
    rcases o with _ | i
    · simp [hQn, oldSide] at ha
      exact ⟨i₀, hw ▸ List.mem_append_left _ (by simpa [injective_oldSide.eq_iff] using ha)⟩
    · rcases eq_or_ne i i₀ with rfl | hi
      · simp [hQo, oldSide] at ha
        exact ⟨i, hw ▸ List.mem_append_right _ (by simpa [injective_oldSide.eq_iff] using ha)⟩
      · rw [hQr i hi, List.mem_map_of_injective injective_oldSide] at ha
        exact ⟨i, ha⟩
  have hmem' : ∀ a i, a ∈ P.word i → ∃ o, oldSide a ∈ Q.word o := by
    intro a i ha
    rcases eq_or_ne i i₀ with hi | hi
    · rw [hi, hw, List.mem_append] at ha
      rcases ha with ha | ha
      · exact ⟨none, hQn ▸ List.mem_append_left _ (List.mem_map_of_mem ha)⟩
      · exact ⟨some i₀, hQo ▸ List.mem_cons_of_mem _ (List.mem_map_of_mem ha)⟩
    · exact ⟨some i, (hQr i hi).symm ▸ List.mem_map_of_mem ha⟩
  have hocc : ∀ a, Q.Occurs (oldSide a) ↔ P.Occurs a := fun a =>
    ⟨fun ⟨o, ho⟩ => hmem a o ho, fun ⟨i, hi⟩ => hmem' a i hi⟩
  have hflip : ∀ a : α × Bool, flipSide (oldSide a) = oldSide (flipSide a) := fun a => rfl
  have hchordocc : ∀ s : Bool, Q.Occurs (none, s) := by
    rintro (_ | _)
    · exact ⟨some i₀, hQo ▸ List.mem_cons_self⟩
    · exact ⟨none, hQn ▸ by simp⟩
  have hW : ∀ a, Q.relWeight D' (oldSide a) = P.relWeight D a := fun a => rfl
  have hWx : ∀ s : Bool, Q.relWeight D' (none, s) = if s then g⁻¹ * h else h⁻¹ * g := by
    rintro (_ | _) <;> simp [relWeight, weight, flipSide, D', cutSheeting, Q, cutScheme]
  have hLx : h⁻¹ * g ∈ L ∧ g⁻¹ * h ∈ L := ⟨hi1, ho1⟩
  have hW1 : ∀ s : Bool, Q.relWeight D' (none, s) ≠ 1 := fun s e => hP.one_notMem <| by
    rw [← e, hWx]; cases s <;> simp [hLx]
  have hgate : ∀ a, Q.IsGate D' a → ∃ a', a = oldSide a' ∧ P.IsGate D a' := by
    rintro ⟨_ | y, s⟩ ⟨h₁, h₂, h₃⟩
    · exact absurd h₃ (hW1 s)
    · exact ⟨(y, s), rfl, (hocc (y, s)).1 h₁, (hocc (y, !s)).1 h₂, h₃⟩
  have hchord : ∀ a, Q.IsChord D' a →
      (∃ s, a = (none, s)) ∨ ∃ a', a = oldSide a' ∧ P.IsChord D a' := by
    rintro ⟨_ | y, s⟩ ⟨h₁, h₂, h₃⟩
    · exact Or.inl ⟨s, rfl⟩
    · exact Or.inr ⟨(y, s), rfl, (hocc (y, s)).1 h₁, (hocc (y, !s)).1 h₂, h₃⟩
  -- the pairs of the new polygons
  have hstep : ∀ o a b, (a, b) ∈ (Q.word o).zip ((Q.word o).rotate 1) →
      (∃ i a' b', a = oldSide a' ∧ b = oldSide b' ∧
        (a', b') ∈ (P.word i).zip ((P.word i).rotate 1) ∧
        ¬ (i = i₀ ∧ (a' = p.getLast hp ∨ a' = q.getLast hq))) ∨
      (D'.sheet a = D'.sheet b ∧ D'.fin a = D'.start b) := by
    intro o a b hab
    have hmap : ∀ (l : List (α × Bool)) x, x ∈ (l.map oldSide).zip ((l.map oldSide).tail) →
        ∃ a' b', x = (oldSide a', oldSide b') ∧ (a', b') ∈ l.zip l.tail := fun l x hx => by
      rw [← List.map_tail, List.zip_map, List.mem_map] at hx
      obtain ⟨⟨a', b'⟩, h', rfl⟩ := hx
      exact ⟨a', b', rfl, h'⟩
    rcases o with _ | i
    · rw [hQn, mem_zip_rotate_one_append (by simpa using hp) (List.cons_ne_nil _ _)] at hab
      rcases hab with hab | hab | hab | hab
      · obtain ⟨a', b', e, h'⟩ := hmap p _ hab
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
        have h₂ := (hpairs _).2 (Or.inl h')
        have e' : D.sheet a' = D.sheet b' := by
          rw [hσ a' (List.of_mem_zip h').1, hσ b' (List.mem_of_mem_tail (List.of_mem_zip h').2)]
        exact Or.inr ((hP.step i₀ a' b' h₂).resolve_right fun e₂ => hP.one_notMem <| by
          simpa [e'] using e₂.1)
      · simp at hab
      · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hab
        refine Or.inr ?_
        simp [D', cutSheeting, List.getLast_map, hσp, oldSide]
      · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hab
        refine Or.inr ?_
        simp [D', cutSheeting, List.head_map, hσp', oldSide]
    · rcases eq_or_ne i i₀ with hi | hi
      · subst i
        rw [hQo, ← List.singleton_append, mem_zip_rotate_one_append (List.cons_ne_nil _ _)
          (by simpa using hq)] at hab
        rcases hab with hab | hab | hab | hab
        · simp at hab
        · obtain ⟨a', b', e, h'⟩ := hmap q _ hab
          obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
          refine Or.inl ⟨i₀, a', b', rfl, rfl, (hpairs _).2 (Or.inr (Or.inl h')), fun hh => ?_⟩
          rcases hh.2 with e₁ | e₁
          · exact hdisj _ (List.getLast_mem hp) _ (List.of_mem_zip h').1 e₁.symm
          · obtain ⟨k, hk, e₂⟩ := List.mem_iff_getElem.1 h'
            rw [List.getElem_zip, Prod.mk.injEq, e₁, List.getLast_eq_getElem] at e₂
            have := hndq.getElem_inj_iff.1 e₂.1
            simp at hk
            omega
        · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hab
          refine Or.inr ?_
          simp [D', cutSheeting, List.head_map, hback, oldSide]
        · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hab
          refine Or.inr ?_
          simp [D', cutSheeting, List.getLast_map, ← hdef, oldSide]
      · rw [hQr i hi, ← List.map_rotate, List.zip_map, List.mem_map] at hab
        obtain ⟨⟨a', b'⟩, h', e⟩ := hab
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
        exact Or.inl ⟨i, a', b', rfl, rfl, h', fun hh => hi hh.1⟩
  have hjump : ∀ a, Q.IsJump D' a → ∃ a', a = oldSide a' ∧ P.IsJump D a' ∧
      a' ≠ p.getLast hp ∧ a' ≠ q.getLast hq := by
    rintro a ⟨o, b, hab, hne⟩
    obtain ⟨i, a', b', rfl, rfl, h', hn⟩ := (hstep o a b hab).resolve_right fun e => hne e.1
    have hai : a' ∈ P.word i := (mem_of_mem_zip_rotate_one h').1
    refine ⟨a', rfl, ⟨i, b', h', hne⟩, fun e => ?_, fun e => ?_⟩
    · exact hn ⟨hP.eq_of_mem _ _ a' hai (e ▸ hw ▸ List.mem_append_left _ (List.getLast_mem hp)),
        Or.inl e⟩
    · exact hn ⟨hP.eq_of_mem _ _ a' hai (e ▸ hw ▸ List.mem_append_right _ (List.getLast_mem hq)),
        Or.inr e⟩
  have hjp : P.IsJump D (p.getLast hp) := ⟨i₀, _, hout, by rw [hσp]; exact hfst.symm⟩
  have hjq : P.IsJump D (q.getLast hq) := ⟨i₀, _, hin, by rw [hσp']; exact hlast⟩
  have hstartx : ∀ s, ∃ a, P.IsJump D a ∧ D'.start (none, s) = D.fin a ∧
      (a = p.getLast hp ∨ a = q.getLast hq) ∧ (s = true ↔ a = p.getLast hp) := by
    have hne : q.getLast hq ≠ p.getLast hp := fun e => hlast (congrArg D.sheet e |>.trans hσp)
    rintro (_ | _)
    · exact ⟨_, hjq, rfl, Or.inr rfl, by simp [hne]⟩
    · exact ⟨_, hjp, rfl, Or.inl rfl, by simp⟩
  refine ⟨Q, D', ?_, ?_, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, ?_, ?_⟩
  · exact
    { one_notMem := hP.one_notMem
      inv_mem := hP.inv_mem
      two_le := by
        rintro (_ | i)
        · have := List.length_pos_iff.2 hp; simp [hQn]; omega
        · rcases eq_or_ne i i₀ with rfl | hi
          · have := List.length_pos_iff.2 hq; simp [hQo]; omega
          · simpa [hQr i hi] using hP.two_le i
      nodup := by
        rintro (_ | i)
        · rw [hQn, List.nodup_append]
          exact ⟨hndp.map injective_oldSide, List.nodup_singleton _,
            by simp [oldSide]⟩
        · rcases eq_or_ne i i₀ with rfl | hi
          · simp [hQo, hndq.map injective_oldSide, oldSide]
          · rw [hQr i hi]; exact (hP.nodup i).map injective_oldSide
      eq_of_mem := by
        have key : ∀ o a, oldSide a ∈ Q.word o →
            (o = none ∧ a ∈ p) ∨ (o = some i₀ ∧ a ∈ q) ∨
              ∃ i, o = some i ∧ i ≠ i₀ ∧ a ∈ P.word i := by
          intro o a ha
          rcases o with _ | i
          · simp [hQn, oldSide] at ha
            exact Or.inl ⟨rfl, by simpa [injective_oldSide.eq_iff] using ha⟩
          · rcases eq_or_ne i i₀ with rfl | hi
            · simp [hQo, oldSide] at ha
              exact Or.inr (Or.inl ⟨rfl, by simpa [injective_oldSide.eq_iff] using ha⟩)
            · rw [hQr i hi, List.mem_map_of_injective injective_oldSide] at ha
              exact Or.inr (Or.inr ⟨i, rfl, hi, ha⟩)
        rintro o o' ⟨_ | y, s⟩ ha hb
        · have : ∀ o, ((none, s) : Option α × Bool) ∈ Q.word o →
              o = bif s then none else some i₀ := by
            rintro (_ | i) h'
            · cases s <;> simp [hQn, oldSide] at h' ⊢
            · rcases eq_or_ne i i₀ with rfl | hi
              · cases s <;> simp [hQo, oldSide] at h' ⊢
              · simp [hQr i hi, oldSide] at h'
          exact (this o ha).trans (this o' hb).symm
        · have hu := fun i ha' j hb' => hP.eq_of_mem i j (y, s) ha' hb'
          rcases key o (y, s) ha with ⟨rfl, h₁⟩ | ⟨rfl, h₁⟩ | ⟨i, rfl, hi, h₁⟩ <;>
            rcases key o' (y, s) hb with ⟨rfl, h₂⟩ | ⟨rfl, h₂⟩ | ⟨j, rfl, hj, h₂⟩
          · rfl
          · exact absurd rfl (hdisj _ h₁ _ h₂)
          · exact absurd (hu i₀ (hw ▸ List.mem_append_left _ h₁) j h₂).symm hj
          · exact absurd rfl (hdisj _ h₂ _ h₁)
          · rfl
          · exact absurd (hu i₀ (hw ▸ List.mem_append_right _ h₁) j h₂).symm hj
          · exact absurd (hu i h₁ i₀ (hw ▸ List.mem_append_left _ h₂)) hi
          · exact absurd (hu i h₁ i₀ (hw ▸ List.mem_append_right _ h₂)) hi
          · rw [hu i h₁ j h₂]
      piece_injective := injective_oldSide.comp hP.piece_injective
      occurs_piece := fun b => (hocc _).2 (hP.occurs_piece b)
      not_occurs_flip_piece := fun b e => hP.not_occurs_flip_piece b ((hocc _).1 e)
      occurs_flip := by
        rintro ⟨_ | y, s⟩ ha hn
        · exact hchordocc _
        · exact (hocc (y, !s)).2 (hP.occurs_flip (y, s) ((hocc _).1 ha) fun ⟨b, hb⟩ =>
            hn ⟨b, congrArg oldSide hb⟩)
      step := fun o a b hab => by
        rcases hstep o a b hab with ⟨i, a', b', rfl, rfl, h', -⟩ | h'
        · exact hP.step i a' b' h'
        · exact Or.inl h'
      gate := fun a ha => by
        obtain ⟨a', rfl, ha'⟩ := hgate a ha
        exact hP.gate a' ha'
      chord := fun a ha => by
        rcases hchord a ha with ⟨s, rfl⟩ | ⟨a', rfl, ha'⟩
        · have e₁ : C.col (D.start (p.head hp)) = g⁻¹ * h := by
            rw [hi3, C.col_cross, hi2, mul_inv_rev, inv_inv]
          have e₂ : C.col (D.start (q.head hq)) = h⁻¹ * g := by
            rw [ho3, C.col_cross, ho2, mul_inv_rev, inv_inv]
          rw [hWx]
          cases s
          · exact ⟨hLx.1, hi2, e₂, by
              simp [D', cutSheeting, flipSide, ho3, C.cross_cross]⟩
          · exact ⟨hLx.2, ho2, e₁, by
              simp [D', cutSheeting, flipSide, hi3, C.cross_cross]⟩
        · exact hP.chord a' ha'
      start_injOn := fun a ha a' ha' e => by
        rcases hchord a ha with ⟨s, rfl⟩ | ⟨a₁, rfl, h₁⟩ <;>
          rcases hchord a' ha' with ⟨s', rfl⟩ | ⟨a₂, rfl, h₂⟩
        · obtain ⟨c, hc, ec, -, hs⟩ := hstartx s
          obtain ⟨c', hc', ec', -, hs'⟩ := hstartx s'
          obtain rfl := hP.fin_injOn hc hc' (ec.symm.trans (e.trans ec'))
          exact congrArg _ (Bool.eq_iff_iff.2 (hs.trans hs'.symm))
        · obtain ⟨c, hc, ec, -, -⟩ := hstartx s
          exact absurd (e.symm.trans ec) (hP.start_ne_fin _ c h₂ hc)
        · obtain ⟨c, hc, ec, -, -⟩ := hstartx s'
          exact absurd (e.trans ec) (hP.start_ne_fin _ c h₁ hc)
        · exact congrArg oldSide (hP.start_injOn h₁ h₂ e)
      fin_injOn := fun a ha a' ha' e => by
        obtain ⟨a₁, rfl, h₁, -⟩ := hjump a ha
        obtain ⟨a₂, rfl, h₂, -⟩ := hjump a' ha'
        exact congrArg oldSide (hP.fin_injOn h₁ h₂ e)
      start_ne_fin := fun a a' ha ha' e => by
        obtain ⟨a₂, rfl, h₂, hn₁, hn₂⟩ := hjump a' ha'
        rcases hchord a ha with ⟨s, rfl⟩ | ⟨a₁, rfl, h₁⟩
        · obtain ⟨c, hc, ec, hc', -⟩ := hstartx s
          obtain rfl := hP.fin_injOn hc h₂ (ec.symm.trans e)
          exact hc'.elim hn₁ hn₂
        · exact hP.start_ne_fin a₁ a₂ h₁ h₂ e
      start_ne_piece := fun b a hb ha e => by
        rcases hchord a ha with ⟨s, rfl⟩ | ⟨a₁, rfl, h₁⟩
        · obtain ⟨c, hc, ec, -, -⟩ := hstartx s
          exact hP.fin_ne_piece b c hb hc (ec.symm.trans e)
        · exact hP.start_ne_piece b a₁ hb h₁ e
      fin_ne_piece := fun b a hb ha e => by
        obtain ⟨a₁, rfl, h₁, -⟩ := hjump a ha
        exact hP.fin_ne_piece b a₁ hb h₁ e
      connected := fun T hT hcl => by
        have hx : none ∈ T ↔ some i₀ ∈ T :=
          ⟨fun hn => hcl none (some i₀) (none, true) hn (by simp [hQn]) (by simp [hQo, flipSide]),
            fun hn => hcl (some i₀) none (none, false) hn (by simp [hQo])
              (by simp [hQn, flipSide])⟩
        have hT' : {i | some i ∈ T} = univ := hP.connected _ (by
          obtain ⟨_ | i, hi⟩ := hT
          · exact ⟨i₀, hx.1 hi⟩
          · exact ⟨i, hi⟩) fun i j a hi ha hb => by
            obtain ⟨o, ho⟩ := hmem' a i ha
            obtain ⟨o', ho'⟩ := hmem' (flipSide a) j hb
            have hlift : ∀ o a i, a ∈ P.word i → oldSide a ∈ Q.word o →
                (o ∈ T ↔ some i ∈ T) := by
              intro o a i ha ho
              rcases o with _ | o
              · simp [hQn, oldSide] at ho
                have : a ∈ p := by simpa [injective_oldSide.eq_iff] using ho
                rw [hP.eq_of_mem i i₀ a ha (hw ▸ List.mem_append_left _ this)]
                exact hx
              · rcases eq_or_ne o i₀ with rfl | ho'
                · simp [hQo, oldSide] at ho
                  have : a ∈ q := by simpa [injective_oldSide.eq_iff] using ho
                  rw [hP.eq_of_mem i o a ha (hw ▸ List.mem_append_right _ this)]
                · rw [hQr o ho', List.mem_map_of_injective injective_oldSide] at ho
                  rw [hP.eq_of_mem i o a ha ho]
            exact (hlift o' _ j hb ho').1
              (hcl o o' (oldSide a) ((hlift o a i ha ho).2 hi) ho ho')
        refine eq_univ_of_forall fun o => ?_
        rcases o with _ | i
        · exact hx.2 (hT'.ge (mem_univ i₀))
        · exact hT'.ge (mem_univ i) }
  · intro l hl hg hchain
    obtain ⟨l', rfl⟩ : ∃ l' : List (α × Bool), l = l'.map oldSide := by
      refine ⟨l.attach.map fun x => (hgate x.1 (hg x.1 x.2)).choose, ?_⟩
      rw [List.map_map]
      conv_lhs => rw [← List.attach_map_subtype_val l]
      exact List.map_congr_left fun x _ => (hgate x.1 (hg x.1 x.2)).choose_spec.1
    have hl' : l' ≠ [] := by simpa using hl
    have := hloop l' hl' (fun a ha => by
      obtain ⟨a', e, ha'⟩ := hgate _ (hg _ (List.mem_map_of_mem ha))
      exact injective_oldSide e ▸ ha') (by
      rw [List.isChain_map] at hchain
      exact hchain.imp fun a b hab => ⟨hab.1, fun e => hab.2 (congrArg oldSide e)⟩)
    rw [List.getLast_map, List.head_map]
    exact this
  · -- fewer jumps
    set J' := fun o => jumpsIn D' ((Q.word o).zip ((Q.word o).rotate 1))
    set J := fun i => jumpsIn D ((P.word i).zip ((P.word i).rotate 1))
    rw [Fintype.sum_option, ← Finset.add_sum_erase _ (fun i => J' (some i)) (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ J (Finset.mem_univ i₀)]
    have hz : ∀ l : List (α × Bool), jumpsIn D' ((l.map oldSide).zip (l.map oldSide).tail) =
        jumpsIn D (l.zip l.tail) := fun l => by
      rw [jumpsIn, jumpsIn, ← List.map_tail, List.zip_map, List.countP_map]
      rfl
    have hrest : ∑ i ∈ Finset.univ.erase i₀, J' (some i) = ∑ i ∈ Finset.univ.erase i₀, J i :=
      Finset.sum_congr rfl fun i hi => by
        simp only [J', J, jumpsIn, hQr i (Finset.ne_of_mem_erase hi)]
        rw [← List.map_rotate, List.zip_map, List.countP_map]
        rfl
    have h₁ : J' none = 0 := by
      simp only [J', jumpsIn, List.countP_eq_zero, decide_eq_true_eq, not_not]
      rintro ⟨a, b⟩ hab
      rcases hstep none a b hab with ⟨i, a', b', rfl, rfl, -, -⟩ | e
      · have := (mem_of_mem_zip_rotate_one hab)
        simp [hQn, oldSide] at this
        have hm : ∀ c, oldSide c ∈ Q.word none → D.sheet c = g := fun c hc => hσ c (by
          simpa [hQn, oldSide, injective_oldSide.eq_iff] using hc)
        exact (hm a' (mem_of_mem_zip_rotate_one hab).1).trans
          (hm b' (mem_of_mem_zip_rotate_one hab).2).symm
      · exact e.1
    have h₂ : J i₀ = jumpsIn D (p.zip p.tail) + jumpsIn D (q.zip q.tail) + 2 := by
      simp only [J, jumpsIn, hw, zip_rotate_one_append hp hq, List.countP_append,
        List.countP_cons, List.countP_nil, hσp, hσp']
      rw [if_pos (by simpa using hfst.symm), if_pos (by simpa using hlast)]
      omega
    have h₃ : J' (some i₀) = jumpsIn D (q.zip q.tail) := by
      rw [← hz q]
      simp only [J', jumpsIn]
      rw [hQo, ← List.singleton_append, zip_rotate_one_append (List.cons_ne_nil _ _)
        (by simpa using hq)]
      simp [D', cutSheeting, List.head_map, List.getLast_map, hback, ← hdef, oldSide]
    simp only [J', J] at *
    omega
  · obtain ⟨E, hE⟩ := exists_iso_split (P := P) (Q := Q) (Equiv.refl _) oldSide
      (fun _ => rfl) injective_oldSide (none, true)
      (fun a => ⟨by simp [oldSide], by simp [oldSide, flipSide]⟩) i₀ p q hp hq hw hQn hQo hQr
      (fun _ => rfl) (by simp [weight, Q, cutScheme])
    exact ⟨E, fun b i k hk => hE i k _ hk⟩

/-- A sheeted scheme is isomorphic to one whose polygons each lie in one sheet. -/
theorem exists_iso_monochrome {B G K : Type*} [Group G] {C : KeySpace G K} {L : Set G}
    (N : G → ℕ) (hN : ∀ g, ∀ c ∈ L, ∀ c' ∈ L, N (g * c) ≤ N g → N (g * c') ≤ N g → c = c')
    {ι α : Type u} [Finite ι] [Finite α] (P : PolygonScheme ι α G) (D : Sheeting α B G K)
    (hP : P.IsSheeted C L D) (hloop : P.IsLoopFree D) :
    ∃ (ι' α' : Type u) (_ : Finite ι') (_ : Finite α') (Q : PolygonScheme ι' α' G)
      (D' : Sheeting α' B G K),
      Q.IsSheeted C L D' ∧ Q.IsLoopFree D' ∧
      (∀ i a b, (a, b) ∈ (Q.word i).zip ((Q.word i).rotate 1) → D'.sheet a = D'.sheet b) ∧
      SameMarks D D' ∧ ∃ E : Iso P Q, CarriesPieces E D.piece D'.piece 1 := by
  classical
  have := Fintype.ofFinite ι
  induction hn : ∑ i, jumpsIn D ((P.word i).zip ((P.word i).rotate 1)) using Nat.strong_induction_on
    generalizing ι α P D with
  | h n ih =>
    by_cases hmono : ∀ i a b, (a, b) ∈ (P.word i).zip ((P.word i).rotate 1) →
        D.sheet a = D.sheet b
    · exact ⟨ι, α, inferInstance, inferInstance, P, D, hP, hloop, hmono,
        ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, Iso.refl P, fun b i k hk =>
          ⟨i, k, hk, fun s _ => rfl⟩⟩
    simp only [not_forall] at hmono
    obtain ⟨i₀, a, b, hab, hne⟩ := hmono
    obtain ⟨ha, hb⟩ := mem_of_mem_zip_rotate_one hab
    obtain ⟨c, hc, hmax⟩ := (P.word i₀).toFinset.exists_max_image (fun x => N (D.sheet x))
      ⟨a, List.mem_toFinset.2 ha⟩
    simp only [List.mem_toFinset] at hc hmax
    obtain ⟨d, hd, hdc⟩ : ∃ d ∈ P.word i₀, D.sheet d ≠ D.sheet c := by
      by_cases e : D.sheet a = D.sheet c
      · exact ⟨b, hb, fun e' => hne (e.trans e'.symm)⟩
      · exact ⟨a, ha, e⟩
    obtain ⟨p, q, hrot, hp, hq, hσ, hfst, hlast⟩ := exists_isRotated_run D.sheet hc hd hdc
    let P' : PolygonScheme ι α G := ⟨Function.update P.word i₀ (p ++ q), P.shift⟩
    have hw : ∀ i, P.word i ~r P'.word i := fun i => by
      rcases eq_or_ne i i₀ with rfl | hi
      · simpa [P'] using hrot
      · simp [P', hi, List.IsRotated.refl]
    obtain ⟨E₀, hE₀⟩ := exists_iso_carriesPieces_of_isRotated (P := P) (Q := P')
      (fun i => List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le two_pos (hP.two_le i))) hw rfl
      D.piece
    obtain ⟨Q, D₁, hQ, hQl, hmk, hlt, E₁, hE₁⟩ := exists_cut N hN (hP.of_isRotated hw rfl)
      (hloop.of_isRotated hw rfl) (i₀ := i₀) (by simp [P']) hp hq (D.sheet c) hσ
      (fun x hx => hmax x ((hw i₀).perm.mem_iff.2 hx)) hfst hlast
    have hsum : ∑ i, jumpsIn D ((P'.word i).zip ((P'.word i).rotate 1)) = n := by
      rw [← hn]
      exact Finset.sum_congr rfl fun i _ => ((perm_zip_rotate_one (hw i)).countP_eq _).symm
    obtain ⟨ι', α', hι, hα, R, D₂, hR, hRl, hRm, hmk', E₂, hE₂⟩ :=
      ih (∑ i, jumpsIn D₁ ((Q.word i).zip ((Q.word i).rotate 1)))
        (by omega) Q D₁ hQ hQl inferInstance rfl
    refine ⟨ι', α', hι, hα, R, D₂, hR, hRl, hRm,
      ⟨fun b => (hmk'.sheet b).trans (hmk.sheet b), fun b => (hmk'.start b).trans (hmk.start b),
        fun b => (hmk'.fin b).trans (hmk.fin b)⟩, (E₀.trans E₁).trans E₂, ?_⟩
    simpa using (hE₀.trans hE₁).trans hE₂

end PolygonScheme

end Canon
