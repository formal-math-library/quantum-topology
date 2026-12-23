import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Corners
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Sheeted.Model
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# The sheeted scheme of a lift

Sheets of the free sides of a polygon and shifts of its glued sides along which a boundary
correspondence lifts to the covering of a second polygon with free shifts cut each glued side into
parts, one for each vertex of the tree of sheets between the sheets of its two ends, the same on
both senses of the side. This is a sheeted scheme without loops, with the second polygon as its
model.

## Main results

* `Canon.eq_of_norm_mul_mk_le`: one generator or inverse brings a word nearer.
* `Canon.PolygonScheme.SideMatch.SheetLift.exists_sheeted`
-/

noncomputable section

open Set

namespace Canon

/-- At most one generator or inverse does not lengthen a word. -/
theorem eq_of_norm_mul_mk_le {J : Type*} [DecidableEq J] (g : FreeGroup J)
    {l l' : J × Bool} (h : (g * FreeGroup.mk [l]).norm ≤ g.norm)
    (h' : (g * FreeGroup.mk [l']).norm ≤ g.norm) : l = l' := by
  have key : ∀ {k : J × Bool}, (g * FreeGroup.mk [k]).norm ≤ g.norm →
      g.toWord.getLast? = some (k.1, !k.2) := fun {k} hk => by
    by_contra hne
    have hred : FreeGroup.IsReduced (g.toWord ++ [k]) := by
      refine List.IsChain.append (FreeGroup.isReduced_toWord) (List.isChain_singleton _) ?_
      intro a ha b hb
      obtain rfl : b = k := by simpa using hb.symm
      intro h1
      by_contra h2
      refine hne (ha.trans (congrArg some (Prod.ext h1 ?_)))
      exact Bool.eq_not.2 h2
    have hmul : g * FreeGroup.mk [k] = FreeGroup.mk (g.toWord ++ [k]) := by
      rw [← FreeGroup.mul_mk, FreeGroup.mk_toWord]
    rw [hmul, FreeGroup.norm, FreeGroup.toWord_mk, hred.reduce_eq] at hk
    simp [FreeGroup.norm] at hk
  have e := (key h).symm.trans (key h')
  obtain ⟨a, s⟩ := l
  obtain ⟨a', s'⟩ := l'
  simpa using e

namespace PolygonScheme

/-- A pair in a row in a concatenation lies in a part or joins them. -/
private theorem mem_zip_tail_append {γ : Type*} {q : List γ} {x : γ × γ} :
    ∀ {p : List γ}, x ∈ (p ++ q).zip (p ++ q).tail → x ∈ p.zip p.tail ∨ x ∈ q.zip q.tail ∨
      ∃ (hp : p ≠ []) (hq : q ≠ []), x = (p.getLast hp, q.head hq)
  | [], h => .inr (.inl h)
  | [a], h => by
    cases q with
    | nil => simp at h
    | cons b r =>
      rcases (List.mem_cons.1 (by simpa using h : x ∈ (a, b) :: (b :: r).zip r)) with rfl | h
      · exact .inr (.inr ⟨by simp, by simp, rfl⟩)
      · exact .inr (.inl h)
  | a :: c :: p, h => by
    rcases (List.mem_cons.1 (by simpa using h :
        x ∈ (a, c) :: (c :: (p ++ q)).zip (p ++ q))) with rfl | h
    · exact .inl (by simp)
    · rcases mem_zip_tail_append (p := c :: p) (by simpa using h) with h | h | ⟨hp, hq, rfl⟩
      · exact .inl (by simpa using .inr h)
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨by simp, hq, by simp [List.getLast_cons hp]⟩)

/-- The letters in a row when every letter is replaced by a word. -/
private theorem mem_zip_flatMap {γ δ : Type*} {F : γ → List δ} (hF : ∀ a, F a ≠ []) :
    ∀ {l : List γ}, l ≠ [] → ∃ hne : l.flatMap F ≠ [],
      (∀ hl : l ≠ [], (l.flatMap F).head hne = (F (l.head hl)).head (hF _)) ∧
      (∀ hl : l ≠ [], (l.flatMap F).getLast hne = (F (l.getLast hl)).getLast (hF _)) ∧
      ∀ x ∈ (l.flatMap F).zip (l.flatMap F).tail, (∃ a ∈ l, x ∈ (F a).zip (F a).tail) ∨
        ∃ a b, (a, b) ∈ l.zip l.tail ∧ x = ((F a).getLast (hF a), (F b).head (hF b))
  | [], h => absurd rfl h
  | [a], _ => ⟨by simp [hF a], fun _ => by simp, fun _ => by simp,
      fun x hx => .inl ⟨a, by simp, by simpa using hx⟩⟩
  | a :: b :: r, _ => by
    obtain ⟨hne, hhd, hlast, hin⟩ := mem_zip_flatMap hF (l := b :: r) (by simp)
    have hne' : F a ++ (b :: r).flatMap F ≠ [] := List.append_ne_nil_of_left_ne_nil (hF a) _
    refine ⟨by rw [List.flatMap_cons]; exact hne', fun _ => ?_, fun _ => ?_, fun x hx => ?_⟩
    · simp [List.flatMap_cons, List.head_append_of_ne_nil (hF a)]
    · rw [List.getLast_cons (List.cons_ne_nil b r), ← hlast (by simp)]
      simp only [List.flatMap_cons (x := a)]
      exact List.getLast_append_of_right_ne_nil _ _ hne
    · rw [List.flatMap_cons] at hx
      rcases mem_zip_tail_append hx with h | h | ⟨_, _, rfl⟩
      · exact .inl ⟨a, by simp, h⟩
      · rcases hin x h with ⟨c, hc, h⟩ | ⟨c, d, hcd, h⟩
        · exact .inl ⟨c, List.mem_cons_of_mem _ hc, h⟩
        · exact .inr ⟨c, d, List.mem_cons_of_mem _ hcd, h⟩
      · exact .inr ⟨a, b, List.mem_cons_self, by rw [hhd (by simp)]; rfl⟩

/-- Neighbours when every letter of a cyclic word is replaced by a word. -/
private theorem mem_zip_rotate_one_flatMap {γ δ : Type*} {F : γ → List δ} (hF : ∀ a, F a ≠ [])
    {l : List γ} (hl : 2 ≤ l.length) {x : δ × δ}
    (hx : x ∈ (l.flatMap F).zip ((l.flatMap F).rotate 1)) :
    (∃ a ∈ l, x ∈ (F a).zip (F a).tail) ∨ ∃ a b, (a, b) ∈ l.zip (l.rotate 1) ∧
      x = ((F a).getLast (hF a), (F b).head (hF b)) := by
  obtain ⟨a, b, r, rfl⟩ : ∃ a b r, l = a :: b :: r := by
    match l, hl with
    | a :: b :: r, _ => exact ⟨a, b, r, rfl⟩
  obtain ⟨hne, hhd, hlast, hin⟩ := mem_zip_flatMap hF (l := b :: r) (by simp)
  have hpair : ∀ y, y ∈ (a :: b :: r).zip ((a :: b :: r).rotate 1) ↔ y ∈ [a].zip [a].tail ∨
      y ∈ (b :: r).zip (b :: r).tail ∨ y = (a, b) ∨ y = ((b :: r).getLast (by simp), a) :=
    fun y => mem_zip_rotate_one_append (p := [a]) (by simp) (by simp)
  rw [List.flatMap_cons, mem_zip_rotate_one_append (hF a) hne] at hx
  rcases hx with h | h | h | h
  · exact .inl ⟨a, List.mem_cons_self, h⟩
  · rcases hin x h with ⟨c, hc, h⟩ | ⟨c, d, hcd, h⟩
    · exact .inl ⟨c, List.mem_cons_of_mem _ hc, h⟩
    · exact .inr ⟨c, d, (hpair _).2 (.inr (.inl hcd)), h⟩
  · exact .inr ⟨a, b, (hpair _).2 (.inr (.inr (.inl rfl))), by rw [h, hhd (by simp)]; rfl⟩
  · exact .inr ⟨_, a, (hpair _).2 (.inr (.inr (.inr rfl))), by rw [h, hlast (by simp)]⟩

namespace SideMatch

universe v₁ v₂ v₃ v₄

variable {α β B : Type} {P : PolygonScheme Unit α PUnit.{v₁ + 1}}
  {T : PolygonScheme Unit β PUnit.{v₂ + 1}}
  {b : freeRim.{0, v₁, v₃} P ≃ₜ freeRim.{0, v₂, v₄} T} (M : SideMatch P T b B)

/-- The corner of the second polygon matched with an end of a free side of the first. -/
def corner (x : B) (e : Bool) : β × Bool :=
  if e = M.turned x then M.sndSide x else T.nextSide (M.sndSide x)

theorem fstSide_mem (x : B) : M.fstSide x ∈ P.word () :=
  (M.range_fst.le (mem_range_self x)).1

theorem not_isGlued_fstSide (x : B) : ¬P.IsGlued (M.fstSide x) := fun h =>
  (M.range_fst.le (mem_range_self x)).2 (isGlued_iff.1 h).2

theorem sndSide_mem (x : B) : M.sndSide x ∈ T.word () :=
  (M.range_snd.le (mem_range_self x)).1

theorem not_isGlued_sndSide (x : B) : ¬T.IsGlued (M.sndSide x) := fun h =>
  (M.range_snd.le (mem_range_self x)).2 (isGlued_iff.1 h).2

theorem exists_fstSide {a : α × Bool} (ha : a ∈ P.word ()) (hf : ¬P.IsGlued a) :
    ∃ x, M.fstSide x = a :=
  M.range_fst.ge ⟨ha, fun h => hf (isGlued_iff.2 ⟨ha, h⟩)⟩

theorem corner_mem (x : B) (e : Bool) : M.corner x e ∈ T.word () := by
  unfold corner
  split_ifs
  exacts [M.sndSide_mem x, T.nextSide_mem_iff.2 (M.sndSide_mem x)]

/-- Only one end of a free side lies at a corner where a glued side ends. -/
theorem eq_of_corner_eq {x x' : B} {e e' : Bool}
    (hg : T.IsGlued (M.corner x e) ∨ T.IsGlued (T.nextSide.symm (M.corner x e)))
    (h : M.corner x e = M.corner x' e') : x = x' ∧ e = e' := by
  have hstart : ∀ y, ¬T.IsGlued (M.sndSide y) := M.not_isGlued_sndSide
  have key : ∀ (y : B) (d : Bool), M.corner y d = M.corner x e →
      (d = M.turned y ↔ T.IsGlued (T.nextSide.symm (M.corner x e))) ∧
        M.sndSide y = if d = M.turned y then M.corner x e
          else T.nextSide.symm (M.corner x e) := fun y d hy => by
    by_cases hd : d = M.turned y
    · have hs : M.sndSide y = M.corner x e := by rw [← hy, corner, if_pos hd]
      exact ⟨⟨fun _ => hg.resolve_left (hs ▸ hstart y), fun _ => hd⟩, by rw [if_pos hd, hs]⟩
    · have hs : M.sndSide y = T.nextSide.symm (M.corner x e) := by
        rw [← hy, corner, if_neg hd, Equiv.symm_apply_apply]
      exact ⟨⟨fun h => absurd h hd, fun h => absurd h (hs ▸ hstart y)⟩, by rw [if_neg hd, hs]⟩
  obtain ⟨i₁, s₁⟩ := key x e rfl
  obtain ⟨i₂, s₂⟩ := key x' e' h.symm
  have hiff := i₁.trans i₂.symm
  have hx : x = x' := M.snd_injective (by rw [s₁, s₂]; exact if_congr hiff rfl rfl)
  subst hx
  refine ⟨rfl, ?_⟩
  clear s₁ s₂ i₁ i₂ key
  revert hiff
  cases e <;> cases e' <;> cases M.turned x <;> simp

/-- The place matched with an end of a free side on a sheet. -/
theorem target_end (hT : T.IsSeparated) (π : B → FreeGroup T.GluedLabel)
    (g : FreeGroup T.GluedLabel) (x : B) (e : Bool) :
    M.target π g x (if e then 1 else 0) = T.freeShift.sidePt (g * π x) (M.corner x e) 0 := by
  have hone : T.freeShift.sidePt (g * π x) (M.sndSide x) 1 =
      T.freeShift.sidePt (g * π x) (T.nextSide (M.sndSide x)) 0 :=
    hT.freeShift.sidePt_one (M.sndSide_mem x) _
  unfold target corner
  cases e <;> cases M.turned x <;> simp only [Bool.false_eq_true, if_false, if_true, sub_zero,
    sub_self, Bool.true_eq_false] <;> exact hone

/-- No glued side ends at the corner matched with an end of a glued side. -/
theorem not_isGlued_corner (hP : P.IsSeparated) (hT : T.IsSeparated) {x : B} {e : Bool}
    {a : α × Bool} (ha : P.IsGlued a)
    (hxa : (e = true ∧ P.nextSide (M.fstSide x) = a) ∨ (e = false ∧ P.nextSide a = M.fstSide x)) :
    ¬(T.IsGlued (M.corner x e) ∨ T.IsGlued (T.nextSide.symm (M.corner x e))) := by
  have hPu : (PolygonScheme.unshift.{0, 0, v₁, v₃} P).IsSeparated :=
    ⟨hP.nodup, hP.two_le, hP.separated⟩
  have hTu : (PolygonScheme.unshift.{0, 0, v₂, v₄} T).IsSeparated :=
    ⟨hT.nodup, hT.two_le, hT.separated⟩
  obtain ⟨k, hk⟩ : ∃ k, P.IsSide () k (M.fstSide x) :=
    List.getElem?_of_mem (M.fstSide_mem x)
  have hnk : ¬P.GluedAt k := fun ⟨c, hc, hc'⟩ => by
    rw [Nat.mod_eq_of_lt hk.lt_length] at hc
    obtain rfl : M.fstSide x = c := Option.some_injective _ (hk.symm.trans hc)
    exact M.not_isGlued_fstSide x (isGlued_iff.2 ⟨hk.mem, hc'⟩)
  set s : ℝ := if e then 1 else 0 with hsdef
  have hs : s ∈ Icc (0 : ℝ) 1 := by rw [hsdef]; cases e <;> simp
  have hs' : (k : ℝ) + s ∈ Icc (k : ℝ) (k + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let u : freeRim.{0, v₁, v₃} P := ⟨_, k, hnk, k + s, hs', rfl⟩
  have hu : P.rimIncl u = P.unshift.sidePt 1 (M.fstSide x) s :=
    (hPu.sidePt_eq (g := (1 : PUnit.{v₃ + 1})) hk s).symm
  have hb := M.apply_side x s hs u hu
  -- the glued side starts here, in one of its senses
  obtain ⟨a', ha', hu'⟩ : ∃ a', P.IsGlued a' ∧ P.rimIncl u = P.unshift.sidePt 1 a' 0 := by
    rcases hxa with ⟨rfl, he⟩ | ⟨rfl, he⟩
    · exact ⟨a, ha, hu.trans (he ▸ hPu.sidePt_one (M.fstSide_mem x) _)⟩
    · refine ⟨flipSide a, ha.flip, hu.trans ?_⟩
      have h1 := hPu.sidePt_one (g := (1 : PUnit.{v₃ + 1})) (isGlued_iff.1 ha).1
      have h2 := hPu.sidePt_flipSide (a := a) ha (1 : PUnit.{v₃ + 1}) (s := 1) ⟨zero_le_one, le_rfl⟩
      change P.unshift.sidePt 1 (M.fstSide x) 0 = _
      rw [← he]
      refine h1.symm.trans (h2.trans ?_)
      simp only [sub_self]
  have hend : T.rimIncl (b u) = T.unshift.sidePt 1 (M.corner x e) 0 := by
    refine hb.trans ?_
    have hone : T.unshift.sidePt (1 : PUnit.{v₄ + 1}) (M.sndSide x) 1 =
        T.unshift.sidePt 1 (T.nextSide (M.sndSide x)) 0 :=
      hTu.sidePt_one (M.sndSide_mem x) _
    rw [hsdef]
    unfold corner
    cases e <;> cases M.turned x <;> simp only [Bool.false_eq_true, if_false, if_true, sub_zero,
      sub_self, Bool.true_eq_false] <;> exact hone
  intro hg
  have hne := fun c (hc : T.IsGlued c) => M.apply_end_ne a' c (isGlued_iff.1 ha').1
    (isGlued_iff.1 ha').2 (isGlued_iff.1 hc).1 (isGlued_iff.1 hc).2 u hu'
  rcases hg with hg | hg
  · exact hne _ hg hend
  · refine hne _ hg.flip (hend.trans ?_)
    have h1 := hTu.sidePt_one (g := (1 : PUnit.{v₄ + 1})) (isGlued_iff.1 hg).1
    have h2 := hTu.sidePt_flipSide (a := T.nextSide.symm (M.corner x e)) hg
      (1 : PUnit.{v₄ + 1}) (s := 1)
      ⟨zero_le_one, le_rfl⟩
    rw [show (PolygonScheme.unshift.{0, 0, v₂, v₄} T).nextSide (T.nextSide.symm (M.corner x e)) =
      M.corner x e from Equiv.apply_symm_apply _ _] at h1
    refine h1.symm.trans (h2.trans ?_)
    simp only [sub_self]

namespace SheetLift

variable {M} {Θ : BoundaryPathIso P.rimIncl T.rimIncl (b : C(P.freeRim, T.freeRim))}
  (S : M.SheetLift Θ)

/-- Ends of free sides at one point of the covering go to one corner or to the two sides of a
glued one. -/
theorem corner_eq_or_cross (hT : T.IsSeparated) {g g' : FreeGroup T.GluedLabel} {x x' : B}
    {e e' : Bool} (h : (P.withShift S.shift).sidePt g (M.fstSide x) (if e then 1 else 0) =
      (P.withShift S.shift).sidePt g' (M.fstSide x') (if e' then 1 else 0)) :
    (g * S.sheet x = g' * S.sheet x' ∧ M.corner x e = M.corner x' e') ∨
      ((T.IsGlued (M.corner x e) ∨ T.IsGlued (T.nextSide.symm (M.corner x e))) ∧
        g' * S.sheet x' = g * S.sheet x * T.freeShift.cornerColour (M.corner x e) ∧
        M.corner x' e' = T.crossCorner (M.corner x e)) := by
  have h' := S.compatible g g' x x' _ (by cases e <;> simp) _ (by cases e' <;> simp) h
  rw [M.target_end hT, M.target_end hT] at h'
  exact hT.freeShift.eq_or_cross_of_corner_eq (M.corner_mem x e) (M.corner_mem x' e') h'

/-- Across a glued side the sheets differ by its weight and the corner is kept. -/
theorem sheet_eq_weight_mul (hP : P.IsSeparated) (hT : T.IsSeparated) {a : α × Bool}
    (ha : P.IsGlued a) {x y : B} (hx : P.nextSide (M.fstSide x) = flipSide a)
    (hy : P.nextSide a = M.fstSide y) :
    S.sheet y = (P.withShift S.shift).weight a * S.sheet x ∧
      M.corner y false = M.corner x true := by
  have hP₁ : (P.withShift S.shift).IsSeparated := ⟨hP.nodup, hP.two_le, hP.separated⟩
  have h1 : (P.withShift S.shift).sidePt 1 (M.fstSide y) (if false then 1 else 0) =
      (P.withShift S.shift).sidePt ((P.withShift S.shift).weight a) (M.fstSide x)
        (if true then 1 else 0) := by
    have e1 := hP₁.sidePt_one (isGlued_iff.1 ha).1 1
    have e2 := hP₁.sidePt_flipSide (a := a) ha 1 (s := 1) ⟨zero_le_one, le_rfl⟩
    have e3 := hP₁.sidePt_one (M.fstSide_mem x) ((P.withShift S.shift).weight a)
    rw [show (P.withShift S.shift).nextSide a = M.fstSide y from hy] at e1
    rw [show (P.withShift S.shift).nextSide (M.fstSide x) = flipSide a from hx] at e3
    rw [sub_self, one_mul] at e2
    simpa using e1.symm.trans (e2.trans e3.symm)
  rcases S.corner_eq_or_cross hT h1 with ⟨h2, h3⟩ | ⟨h2, -⟩
  · exact ⟨by simpa using h2, h3⟩
  · exact absurd h2 (M.not_isGlued_corner hP hT ha (.inr ⟨rfl, hy⟩))

end SheetLift

end SideMatch

/-- The keys of the scheme of a lift: corners of the second polygon, inner points of cut glued
sides seen from either side, and one more for sides that do not occur. -/
private inductive LiftKey (γ δ : Type)
  /-- A corner. -/
  | corner (c : γ)
  /-- An inner point seen from one side. -/
  | inner (k : δ) (s : Bool)
  /-- No point. -/
  | nowhere

namespace SideMatch

universe v₁ v₂ v₃ v₄

variable {α β B : Type} {P : PolygonScheme Unit α PUnit.{v₁ + 1}}
  {T : PolygonScheme Unit β PUnit.{v₂ + 1}}
  {b : freeRim.{0, v₁, v₃} P ≃ₜ freeRim.{0, v₂, v₄} T} {M : SideMatch P T b B}

/-- The colours: the generators and their inverses. -/
private def gens (T : PolygonScheme Unit β PUnit.{v₂ + 1}) : Set (FreeGroup T.GluedLabel) :=
  range fun l : T.GluedLabel × Bool => FreeGroup.mk [l]

private theorem one_notMem_gens : (1 : FreeGroup T.GluedLabel) ∉ gens T := by
  classical
  rintro ⟨l, hl⟩
  have := congrArg FreeGroup.toWord hl
  simp [FreeGroup.toWord_mk, FreeGroup.IsReduced.singleton.reduce_eq] at this

private theorem inv_mem_gens {g : FreeGroup T.GluedLabel} (h : g ∈ gens T) : g⁻¹ ∈ gens T := by
  obtain ⟨⟨y, s⟩, rfl⟩ := h
  exact ⟨(y, !s), by simp [FreeGroup.inv_mk, FreeGroup.invRev]⟩

/-- A glued side as a label with a sense. -/
private theorem exists_label {γ : Type} {G : Type*} {R : PolygonScheme Unit γ G} {a : γ × Bool}
    (ha : R.IsGlued a) : ∃ (g : R.GluedLabel) (s : Bool), a = (g.1, s) := by
  obtain ⟨y, s⟩ := a
  obtain ⟨h1, h2⟩ := isGlued_iff.1 ha
  cases s
  exacts [⟨⟨y, h2, h1⟩, false, rfl⟩, ⟨⟨y, h1, h2⟩, true, rfl⟩]

private theorem exists_weight_eq {c : β × Bool} (hc : T.IsGlued c) :
    ∃ l, T.gluedSide l = c ∧ T.freeShift.weight c = FreeGroup.mk [l] := by
  obtain ⟨g, s, rfl⟩ := exists_label hc
  exact ⟨(g, s), rfl, T.weight_gluedSide (g, s)⟩

private theorem weight_mem_gens {c : β × Bool} (hc : T.IsGlued c) :
    T.freeShift.weight c ∈ gens T :=
  let ⟨l, _, h⟩ := exists_weight_eq hc
  ⟨l, h.symm⟩

private theorem colour_mem_gens (hT : T.IsSeparated) {c : β × Bool}
    (h : T.IsGlued c ∨ T.IsGlued (T.nextSide.symm c)) :
    T.freeShift.cornerColour c ∈ gens T := by
  classical
  rcases h with h | h
  · rw [cornerColour, if_pos (show T.freeShift.IsGlued c from h)]
    exact weight_mem_gens h
  · rw [show T.freeShift.cornerColour c = T.freeShift.weight (T.nextSide.symm c) by
      simpa [show T.freeShift.nextSide = T.nextSide from rfl] using
        hT.freeShift.cornerColour_nextSide (a := T.nextSide.symm c) h]
    exact weight_mem_gens h

section Model

variable (hT : T.IsSeparated) {δ : Type} (colour : δ → FreeGroup T.GluedLabel)

/-- The corners of the second polygon and further points with colours. -/
private def keySpace : KeySpace (FreeGroup T.GluedLabel) (LiftKey (β × Bool) δ) where
  col
    | .corner c => T.freeShift.cornerColour c
    | .inner k s => if s then colour k else (colour k)⁻¹
    | .nowhere => 1
  cross
    | .corner c => .corner (T.crossCorner c)
    | .inner k s => .inner k !s
    | .nowhere => .nowhere
  cross_cross := by rintro (c | ⟨k, s⟩ | _) <;> simp [hT.crossCorner_crossCorner]
  col_cross := by
    rintro (c | ⟨k, s⟩ | _)
    · exact hT.freeShift.cornerColour_crossCorner c
    · cases s <;> simp
    · simp

variable (M)

/-- The model: all sides in the first sheet, with the keys of their corners. -/
private def modelSheeting :
    Sheeting β B (FreeGroup T.GluedLabel) (LiftKey (β × Bool) δ) where
  piece := M.sndSide
  sheet _ := 1
  start := .corner
  fin c := .corner (T.nextSide c)

private theorem relWeight_model (c : β × Bool) :
    T.freeShift.relWeight (modelSheeting M (δ := δ)) c = T.freeShift.weight c := by
  simp [relWeight, modelSheeting]

private theorem not_isGate_model (c : β × Bool) :
    ¬T.freeShift.IsGate (modelSheeting M (δ := δ)) c := fun hc =>
  one_notMem_gens (((relWeight_model M c).symm.trans hc.2.2) ▸ weight_mem_gens ⟨hc.1, hc.2.1⟩)

private theorem isSheeted_model :
    T.freeShift.IsSheeted (keySpace hT colour) (gens T) (modelSheeting M) where
  one_notMem := one_notMem_gens
  inv_mem _ h := inv_mem_gens h
  two_le _ := hT.two_le
  nodup _ := hT.nodup
  eq_of_mem _ _ _ _ _ := rfl
  piece_injective := M.snd_injective
  occurs_piece x := ⟨(), M.sndSide_mem x⟩
  not_occurs_flip_piece x := fun ⟨_, h⟩ =>
    M.not_isGlued_sndSide x (isGlued_iff.2 ⟨M.sndSide_mem x, h⟩)
  occurs_flip c := fun ⟨_, hc⟩ hn => by
    by_contra h
    exact hn (M.range_snd.ge ⟨hc, fun h' => h ⟨(), h'⟩⟩)
  step _ c d h := .inl ⟨rfl, congrArg LiftKey.corner
    (hT.eq_nextSide_of_mem_zip
      (show (c, d) ∈ (T.word ()).zip ((T.word ()).rotate 1) from h)).2.symm⟩
  gate c hc := absurd hc (not_isGate_model M c)
  chord c hc := by
    classical
    have hg : T.IsGlued c := ⟨hc.1, hc.2.1⟩
    rw [relWeight_model]
    exact ⟨weight_mem_gens hg, if_pos hg, hT.freeShift.cornerColour_nextSide hg,
      congrArg LiftKey.corner (hT.crossCorner_nextSide hg).symm⟩
  start_injOn c _ d _ h := LiftKey.corner.inj h
  fin_injOn c hc := absurd rfl hc.choose_spec.choose_spec.2
  start_ne_fin _ c _ hc := absurd rfl hc.choose_spec.choose_spec.2
  start_ne_piece x c _ hc e := by
    obtain rfl : c = M.sndSide x := LiftKey.corner.inj e
    exact M.not_isGlued_sndSide x ⟨hc.1, hc.2.1⟩
  fin_ne_piece _ c _ hc := absurd rfl hc.choose_spec.choose_spec.2
  connected U hU _ := eq_univ_of_forall fun _ => hU.choose_spec

private theorem isModel_model :
    T.freeShift.IsModel (keySpace hT colour) (modelSheeting M) where
  sheet_eq_one _ := rfl
  not_isGate := not_isGate_model M
  injOn_weight c hc d hd h := by
    classical
    obtain ⟨l, rfl, e⟩ := exists_weight_eq (c := c) ⟨hc.1, hc.2.1⟩
    obtain ⟨l', rfl, e'⟩ := exists_weight_eq (c := d) ⟨hd.1, hd.2.1⟩
    have := congrArg FreeGroup.toWord (e.symm.trans (h.trans e'))
    simp [FreeGroup.toWord_mk, FreeGroup.IsReduced.singleton.reduce_eq] at this
    rw [this]
  start_piece_injective _ _ h := M.snd_injective (LiftKey.corner.inj h)
  col_eq_one c d h hc hd := by
    obtain ⟨x, rfl⟩ := hc
    obtain ⟨y, rfl⟩ := hd
    have hy := (hT.eq_nextSide_of_mem_zip (show (M.sndSide x, M.sndSide y) ∈ (T.word ()).zip _
      from h)).2
    have h1 : ¬T.freeShift.IsGlued (T.nextSide (M.sndSide x)) := hy ▸ M.not_isGlued_sndSide y
    have h2 : ¬T.freeShift.IsGlued
        (T.freeShift.nextSide.symm (T.nextSide (M.sndSide x))) := by
      rw [show T.freeShift.nextSide = T.nextSide from rfl, Equiv.symm_apply_apply]
      exact M.not_isGlued_sndSide x
    show T.freeShift.cornerColour (T.nextSide (M.sndSide x)) = 1
    simp [cornerColour, h1, h2]
  separated c d h hc hd := by
    obtain rfl := (hT.eq_nextSide_of_mem_zip (show (c, d) ∈ (T.word ()).zip _ from h)).2
    exact hT.not_isGlued_nextSide ⟨hc.1, hc.2.1⟩ ⟨hd.1, hd.2.1⟩

end Model

namespace SheetLift

private theorem exists_before (hP : P.IsSeparated) (M : SideMatch P T b B) (g : P.GluedLabel) :
    ∃ x, P.nextSide (M.fstSide x) = (g.1, true) := by
  obtain ⟨x, hx⟩ := M.exists_fstSide (P.nextSide_symm_mem_iff.2 g.2.1)
    (hP.not_isGlued_nextSide_symm (isGlued_iff.2 g.2))
  exact ⟨x, by rw [hx, Equiv.apply_symm_apply]⟩

private theorem exists_after (hP : P.IsSeparated) (M : SideMatch P T b B) (g : P.GluedLabel) :
    ∃ y, M.fstSide y = P.nextSide (g.1, true) :=
  M.exists_fstSide (P.nextSide_mem_iff.2 g.2.1) (hP.not_isGlued_nextSide (isGlued_iff.2 g.2))

/-- The free side before a glued one. -/
private def before (M : SideMatch P T b B) (hP : P.IsSeparated) (g : P.GluedLabel) : B :=
  (exists_before hP M g).choose

/-- The free side after a glued one. -/
private def after (M : SideMatch P T b B) (hP : P.IsSeparated) (g : P.GluedLabel) : B :=
  (exists_after hP M g).choose

variable {Θ : BoundaryPathIso P.rimIncl T.rimIncl (b : C(P.freeRim, T.freeRim))}
  (S : M.SheetLift Θ) (hP : P.IsSeparated) (hT : T.IsSeparated)

open scoped Classical in
/-- The reduced word between the sheets of the neighbours of a glued side. -/
private def cutWord (g : P.GluedLabel) : List (T.GluedLabel × Bool) :=
  ((S.sheet (before M hP g))⁻¹ * S.sheet (after M hP g)).toWord

/-- The sheet of a part. -/
private def stage (g : P.GluedLabel) (j : ℕ) : FreeGroup T.GluedLabel :=
  S.sheet (before M hP g) * FreeGroup.mk ((cutWord S hP g).take j)

/-- The colour of the point between two parts. -/
private def innerColour (k : P.GluedLabel × ℕ) : FreeGroup T.GluedLabel :=
  ((cutWord S hP k.1)[k.2]?.map fun l => FreeGroup.mk [l]).getD 1

private theorem stage_length (g : P.GluedLabel) :
    stage S hP g (cutWord S hP g).length = S.sheet (after M hP g) := by
  classical
  simp [stage, cutWord, FreeGroup.mk_toWord]

private theorem stage_injOn (g : P.GluedLabel) {j j' : ℕ} (hj : j ≤ (cutWord S hP g).length)
    (hj' : j' ≤ (cutWord S hP g).length) (h : stage S hP g j = stage S hP g j') : j = j' := by
  classical
  have h' := congrArg FreeGroup.toWord (mul_left_cancel h)
  have hred : ∀ i, FreeGroup.IsReduced ((cutWord S hP g).take i) := fun i =>
    List.IsChain.take (FreeGroup.isReduced_toWord) i
  rw [FreeGroup.toWord_mk, FreeGroup.toWord_mk, (hred j).reduce_eq, (hred j').reduce_eq] at h'
  simpa [List.length_take, hj, hj'] using congrArg List.length h'

private theorem stage_succ (g : P.GluedLabel) {j : ℕ} (hj : j < (cutWord S hP g).length) :
    stage S hP g (j + 1) = stage S hP g j * innerColour S hP (g, j) ∧
      innerColour S hP (g, j) ∈ gens T := by
  have hi : innerColour S hP (g, j) = FreeGroup.mk [(cutWord S hP g)[j]] := by
    simp [innerColour, List.getElem?_eq_getElem hj]
  exact ⟨by rw [stage, stage, hi, mul_assoc, FreeGroup.mul_mk, List.take_concat_get' _ _ hj],
    hi ▸ ⟨_, rfl⟩⟩

open scoped Classical in
/-- The number of cuts of a label. -/
private def cutCount (y : α) : ℕ :=
  if h : (y, true) ∈ P.word () ∧ (y, false) ∈ P.word () then (cutWord S hP ⟨y, h⟩).length else 0

private theorem cutCount_glued (g : P.GluedLabel) :
    cutCount S hP g.1 = (cutWord S hP g).length := by
  classical exact dif_pos g.2

private theorem cutCount_free (x : B) : cutCount S hP (M.fstSide x).1 = 0 := by
  classical
  exact dif_neg fun h => M.not_isGlued_fstSide x (isGlued_iff.2 ⟨M.fstSide_mem x, by
    rcases hx : M.fstSide x with ⟨y, _ | _⟩ <;> simp only [hx] at h <;> simp [flipSide, h]⟩)

/-- The key at the start of the part of a glued side read forwards. -/
private def partKey (g : P.GluedLabel) (j : ℕ) (e : Bool) :
    LiftKey (β × Bool) (P.GluedLabel × ℕ) :=
  if e then
    if j = (cutWord S hP g).length then .corner (M.corner (after M hP g) false)
    else .inner (g, j) true
  else if j = 0 then .corner (M.corner (before M hP g) true) else .inner (g, j - 1) false

open scoped Classical in
/-- The sheet and keys of the part in a place of a side. -/
private def partData (a : α × Bool) (j : ℕ) : FreeGroup T.GluedLabel ×
    LiftKey (β × Bool) (P.GluedLabel × ℕ) × LiftKey (β × Bool) (P.GluedLabel × ℕ) :=
  if h : (a.1, true) ∈ P.word () ∧ (a.1, false) ∈ P.word () then
    (if a.2 then stage S hP ⟨a.1, h⟩ j else (S.shift ⟨a.1, h⟩)⁻¹ * stage S hP ⟨a.1, h⟩ j,
      partKey S hP ⟨a.1, h⟩ j (!a.2), partKey S hP ⟨a.1, h⟩ j a.2)
  else if h' : ∃ x, M.fstSide x = a then
    (S.sheet h'.choose, .corner (M.corner h'.choose false), .corner (M.corner h'.choose true))
  else (1, .nowhere, .nowhere)

private theorem partData_glued (g : P.GluedLabel) (s : Bool) (j : ℕ) :
    partData S hP (g.1, s) j =
      (if s then stage S hP g j else (S.shift g)⁻¹ * stage S hP g j,
        partKey S hP g j (!s), partKey S hP g j s) := by
  classical exact dif_pos g.2

private theorem partData_free (x : B) (j : ℕ) :
    partData S hP (M.fstSide x) j =
      (S.sheet x, .corner (M.corner x false), .corner (M.corner x true)) := by
  classical
  have hx : ¬(((M.fstSide x).1, true) ∈ P.word () ∧ ((M.fstSide x).1, false) ∈ P.word ()) :=
    fun h => M.not_isGlued_fstSide x (isGlued_iff.2 ⟨M.fstSide_mem x, by
      rcases hx : M.fstSide x with ⟨y, _ | _⟩ <;> simp only [hx] at h <;> simp [flipSide, h]⟩)
  have h' : ∃ x', M.fstSide x' = M.fstSide x := ⟨x, rfl⟩
  rw [partData, dif_neg hx, dif_pos h', M.fst_injective h'.choose_spec]

/-- The parts of a side, in the order they are run through. -/
private def parts (a : α × Bool) : List ((Σ y : α, Fin (cutCount S hP y + 1)) × Bool) :=
  (List.finRange (cutCount S hP a.1 + 1)).map fun i => (⟨a.1, if a.2 then i else i.rev⟩, a.2)

/-- The first polygon with every glued side cut up. -/
private def cutUp :
    PolygonScheme Unit (Σ y : α, Fin (cutCount S hP y + 1)) (FreeGroup T.GluedLabel) :=
  ⟨fun _ => (P.word ()).flatMap (parts S hP), fun p => (P.withShift S.shift).shift p.1⟩

/-- Its sheets and keys. -/
private def cutUpSheeting : Sheeting (Σ y : α, Fin (cutCount S hP y + 1)) B
    (FreeGroup T.GluedLabel) (LiftKey (β × Bool) (P.GluedLabel × ℕ)) where
  piece x := (⟨(M.fstSide x).1, 0⟩, (M.fstSide x).2)
  sheet p := (partData S hP (p.1.1, p.2) p.1.2).1
  start p := (partData S hP (p.1.1, p.2) p.1.2).2.1
  fin p := (partData S hP (p.1.1, p.2) p.1.2).2.2

private theorem parts_ne_nil (a : α × Bool) : parts S hP a ≠ [] := by simp [parts]

private theorem mem_parts {a : α × Bool} {p : (Σ y : α, Fin (cutCount S hP y + 1)) × Bool} :
    p ∈ parts S hP a ↔ (p.1.1, p.2) = a := by
  obtain ⟨y, t⟩ := a
  obtain ⟨⟨z, j⟩, s⟩ := p
  constructor
  · intro h
    obtain ⟨i, -, e⟩ := List.mem_map.1 h
    rw [← e]
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h
    exact List.mem_map.2 ⟨if s then j else j.rev, List.mem_finRange _, by cases s <;> simp⟩

private theorem parts_flipSide (a : α × Bool) :
    parts S hP (flipSide a) = (parts S hP a).reverse.map flipSide := by
  obtain ⟨y, s⟩ := a
  simp only [parts, flipSide, ← List.map_reverse, List.finRange_reverse, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  cases s <;> simp [flipSide]

private theorem nodup_parts (a : α × Bool) : (parts S hP a).Nodup := by
  refine (List.nodup_finRange _).map fun i i' h => ?_
  obtain ⟨y, s⟩ := a
  have := i.2
  have := i'.2
  refine Fin.ext ?_
  cases s <;> simp at h <;> omega

private theorem getLast_parts (a : α × Bool) :
    (parts S hP a).getLast (parts_ne_nil S hP a) =
      (⟨a.1, if a.2 then Fin.last _ else 0⟩, a.2) := by
  obtain ⟨y, s⟩ := a
  rw [List.getLast_eq_getElem]
  cases s <;> simp [parts, Fin.ext_iff]

private theorem head_parts (a : α × Bool) :
    (parts S hP a).head (parts_ne_nil S hP a) =
      (⟨a.1, if a.2 then 0 else Fin.last _⟩, a.2) := by
  obtain ⟨y, s⟩ := a
  rw [List.head_eq_getElem]
  cases s <;> simp [parts]

private theorem occurs_iff (p : (Σ y : α, Fin (cutCount S hP y + 1)) × Bool) :
    (cutUp S hP).Occurs p ↔ (p.1.1, p.2) ∈ P.word () := by
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨a, ha, hp⟩ := List.mem_flatMap.1 h
    exact (mem_parts S hP).1 hp ▸ ha
  · exact fun h => ⟨(), List.mem_flatMap.2 ⟨_, h, (mem_parts S hP).2 rfl⟩⟩

private theorem eq_piece {p : (Σ y : α, Fin (cutCount S hP y + 1)) × Bool} {x : B}
    (h : (p.1.1, p.2) = M.fstSide x) : p = (cutUpSheeting S hP).piece x := by
  obtain ⟨⟨y, j⟩, s⟩ := p
  have hy : cutCount S hP y = 0 := by
    rw [show y = (M.fstSide x).1 from congrArg Prod.fst h]
    exact cutCount_free S hP x
  show _ = ((⟨(M.fstSide x).1, 0⟩ : Σ y : α, Fin (cutCount S hP y + 1)), (M.fstSide x).2)
  rw [← h, show j = 0 from Fin.ext (by have := j.2; simp only [Fin.val_zero]; omega)]

private theorem exists_glued_of_occurs {p : (Σ y : α, Fin (cutCount S hP y + 1)) × Bool}
    (h : (cutUp S hP).Occurs p) (h' : (cutUp S hP).Occurs (flipSide p)) :
    ∃ (g : P.GluedLabel) (j : Fin (cutCount S hP g.1 + 1)) (s : Bool), p = (⟨g.1, j⟩, s) := by
  obtain ⟨⟨y, j⟩, s⟩ := p
  obtain ⟨g, t, e⟩ :=
    exists_label (isGlued_iff.2 ⟨(occurs_iff S hP _).1 h, (occurs_iff S hP _).1 h'⟩)
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
  exact ⟨g, j, s, rfl⟩

private theorem weight_label (g : P.GluedLabel) (s : Bool) :
    (P.withShift S.shift).weight (g.1, s) = if s then S.shift g else (S.shift g)⁻¹ := by
  simp [weight, withShift, g.2]

private theorem sheet_flip (g : P.GluedLabel) (j : Fin (cutCount S hP g.1 + 1)) (s : Bool) :
    (cutUpSheeting S hP).sheet (⟨g.1, j⟩, s) =
      FreeGroup.lift S.shift (FreeGroup.mk [(g, s)]) *
        (cutUpSheeting S hP).sheet (flipSide (⟨g.1, j⟩, s)) := by
  simp only [cutUpSheeting, flipSide, partData_glued]
  cases s <;> simp

private theorem relWeight_eq_one {p : (Σ y : α, Fin (cutCount S hP y + 1)) × Bool}
    (h : (cutUp S hP).Occurs p) (h' : (cutUp S hP).Occurs (flipSide p)) :
    (cutUp S hP).relWeight (cutUpSheeting S hP) p = 1 := by
  obtain ⟨g, j, s, rfl⟩ := exists_glued_of_occurs S hP h h'
  rw [relWeight, show (cutUp S hP).weight (⟨g.1, j⟩, s) = (P.withShift S.shift).weight (g.1, s)
    from rfl, weight_label, sheet_flip]
  cases s <;> simp [mul_assoc]

private theorem not_isChord (p : (Σ y : α, Fin (cutCount S hP y + 1)) × Bool) :
    ¬(cutUp S hP).IsChord (cutUpSheeting S hP) p := fun hp =>
  hp.2.2 (relWeight_eq_one S hP hp.1 hp.2.1)

include hT in
/-- The first part of a glued side is in the sheet of the free side before it. -/
private theorem partData_first {x : B} {a : α × Bool} (ha : P.IsGlued a)
    (hx : P.nextSide (M.fstSide x) = a) :
    (partData S hP a (if a.2 then 0 else cutCount S hP a.1)).1 = S.sheet x ∧
      (partData S hP a (if a.2 then 0 else cutCount S hP a.1)).2.1 = .corner (M.corner x true) := by
  obtain ⟨g, s, rfl⟩ := exists_label ha
  have hb : P.nextSide (M.fstSide (before M hP g)) = (g.1, true) :=
    (exists_before hP M g).choose_spec
  cases s
  · obtain ⟨h1, h2⟩ := S.sheet_eq_weight_mul hP hT (isGlued_iff.2 g.2) (x := x)
      (y := after M hP g) hx (exists_after hP M g).choose_spec.symm
    rw [weight_label] at h1
    simp [partData_glued, cutCount_glued, partKey, stage_length, h1, h2]
  · obtain rfl : x = before M hP g :=
      M.fst_injective (P.nextSide.injective (hx.trans hb.symm))
    simp [partData_glued, partKey, stage, ← FreeGroup.one_eq_mk]

include hT in
/-- The last part of a glued side is in the sheet of the free side after it. -/
private theorem partData_last {y : B} {a : α × Bool} (ha : P.IsGlued a)
    (hy : P.nextSide a = M.fstSide y) :
    (partData S hP a (if a.2 then cutCount S hP a.1 else 0)).1 = S.sheet y ∧
      (partData S hP a (if a.2 then cutCount S hP a.1 else 0)).2.2 =
        .corner (M.corner y false) := by
  obtain ⟨g, s, rfl⟩ := exists_label ha
  cases s
  · obtain ⟨h1, h2⟩ := S.sheet_eq_weight_mul hP hT ha (x := before M hP g)
      (exists_before hP M g).choose_spec hy
    rw [weight_label] at h1
    simp [partData_glued, partKey, stage, h1, h2, ← FreeGroup.one_eq_mk]
  · obtain rfl : y = after M hP g :=
      M.fst_injective (hy.symm.trans (exists_after hP M g).choose_spec.symm)
    simp [partData_glued, cutCount_glued, partKey, stage_length]

/-- Parts in a row lie in one side or join two sides in a row. -/
private theorem neighbours {p q : (Σ y : α, Fin (cutCount S hP y + 1)) × Bool}
    (hpq : (p, q) ∈ ((cutUp S hP).word ()).zip (((cutUp S hP).word ()).rotate 1)) :
    (∃ (g : P.GluedLabel) (m : ℕ) (i i' : Fin (cutCount S hP g.1 + 1)),
      m < (cutWord S hP g).length ∧ (i : ℕ) = m ∧ (i' : ℕ) = m + 1 ∧
        ((p = (⟨g.1, i⟩, true) ∧ q = (⟨g.1, i'⟩, true)) ∨
          (p = (⟨g.1, i'⟩, false) ∧ q = (⟨g.1, i⟩, false)))) ∨
    ∃ a c, a ∈ P.word () ∧ P.nextSide a = c ∧ (p.1.1, p.2) = a ∧ (q.1.1, q.2) = c ∧
      (p.1.2 : ℕ) = (if a.2 then cutCount S hP a.1 else 0) ∧
      (q.1.2 : ℕ) = (if c.2 then 0 else cutCount S hP c.1) := by
  rcases mem_zip_rotate_one_flatMap (parts_ne_nil S hP) hP.two_le hpq with
    ⟨⟨y, s⟩, ha, h⟩ | ⟨a, c, hac, h⟩
  · obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 h
    simp only [parts, List.getElem_zip, List.getElem_tail, List.getElem_map,
      List.getElem_finRange, Prod.mk.injEq] at e
    simp only [parts, List.length_zip, List.length_map, List.length_tail,
      List.length_finRange] at hk
    have hy : (y, true) ∈ P.word () ∧ (y, false) ∈ P.word () := by
      by_contra hy
      have : cutCount S hP y = 0 := by classical exact dif_neg hy
      omega
    have hc := cutCount_glued S hP ⟨y, hy⟩
    simp only at hc
    refine .inl ⟨⟨y, hy⟩, if s then k else cutCount S hP y - (k + 1), ?_⟩
    cases s
    · refine ⟨⟨cutCount S hP y - (k + 1), by simp only; omega⟩,
        ⟨cutCount S hP y - k, by simp only; omega⟩, by simp; omega, rfl, by simp; omega,
        .inr ⟨?_, ?_⟩⟩
      · rw [← e.1]; simp [Fin.ext_iff, Fin.val_rev]
      · rw [← e.2]; simp [Fin.ext_iff, Fin.val_rev]
    · refine ⟨⟨k, by simp only; omega⟩, ⟨k + 1, by simp only; omega⟩, by simp; omega, rfl,
        rfl, .inl ⟨?_, ?_⟩⟩
      · rw [← e.1]; simp
      · rw [← e.2]; simp
  · obtain ⟨ha, rfl⟩ := hP.eq_nextSide_of_mem_zip hac
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h
    refine .inr ⟨a, _, ha, rfl, ?_⟩
    generalize P.nextSide a = c
    rw [getLast_parts, head_parts]
    refine ⟨rfl, rfl, ?_, ?_⟩
    · cases a.2 <;> simp
    · cases c.2 <;> simp

/-- Where a sheet changes: after a free side at a glued corner, or inside a cut side. -/
private def IsJumpPlace (p : (Σ y : α, Fin (cutCount S hP y + 1)) × Bool) : Prop :=
  (∃ x, p = (cutUpSheeting S hP).piece x ∧
    (T.IsGlued (M.corner x true) ∨ T.IsGlued (T.nextSide.symm (M.corner x true)))) ∨
  ∃ (g : P.GluedLabel) (m : ℕ) (j : Fin (cutCount S hP g.1 + 1)) (s : Bool),
    p = (⟨g.1, j⟩, s) ∧ (cutUpSheeting S hP).fin p = .inner (g, m) s ∧
      (j : ℕ) = if s then m else m + 1

/-- The law of neighbours, and the places of the jumps. -/
private theorem neighbours_law {p q : (Σ y : α, Fin (cutCount S hP y + 1)) × Bool}
    (hpq : (p, q) ∈ ((cutUp S hP).word ()).zip (((cutUp S hP).word ()).rotate 1)) :
    let D := cutUpSheeting S hP
    let C := keySpace hT (innerColour S hP)
    (D.sheet p = D.sheet q ∧ D.fin p = D.start q) ∨
      (((D.sheet p)⁻¹ * D.sheet q ∈ gens T ∧ C.col (D.fin p) = (D.sheet p)⁻¹ * D.sheet q ∧
        D.start q = C.cross (D.fin p)) ∧ IsJumpPlace S hP p) := by
  intro D C
  rcases neighbours S hP hpq with ⟨g, m, i, i', hm, hi, hi', hh⟩ |
    ⟨a, c, ha, hac, hp, hq, hpj, hqj⟩
  · obtain ⟨h1, h2⟩ := stage_succ S hP g hm
    rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine .inr ⟨?_, .inr ⟨g, m, i, true, rfl, ?_, by simp [hi]⟩⟩
      · simp [D, C, cutUpSheeting, keySpace, partData_glued, partKey, hi, hi', hm.ne, h1, h2]
      · simp [cutUpSheeting, partData_glued, partKey, hi, hm.ne]
    · refine .inr ⟨?_, .inr ⟨g, m, i', false, rfl, ?_, by simp [hi']⟩⟩
      · simp [D, C, cutUpSheeting, keySpace, partData_glued, partKey, hi, hi', hm.ne, h1,
          mul_assoc, inv_mem_gens h2]
      · simp [cutUpSheeting, partData_glued, partKey, hi']
  · have hDp : D.sheet p = (partData S hP a (if a.2 then cutCount S hP a.1 else 0)).1 ∧
        D.fin p = (partData S hP a (if a.2 then cutCount S hP a.1 else 0)).2.2 := by
      subst hp; rw [← hpj]; exact ⟨rfl, rfl⟩
    have hDq : D.sheet q = (partData S hP c (if c.2 then 0 else cutCount S hP c.1)).1 ∧
        D.start q = (partData S hP c (if c.2 then 0 else cutCount S hP c.1)).2.1 := by
      subst hq; rw [← hqj]; exact ⟨rfl, rfl⟩
    rw [hDp.1, hDp.2, hDq.1, hDq.2]
    have hc : c ∈ P.word () := hac ▸ P.nextSide_mem_iff.2 ha
    by_cases hga : P.IsGlued a
    · obtain ⟨y, rfl⟩ := M.exists_fstSide hc (hac ▸ hP.not_isGlued_nextSide hga)
      obtain ⟨h1, h2⟩ := partData_last S hP hT hga hac
      exact .inl ⟨by rw [h1, partData_free], by rw [h2, partData_free]⟩
    obtain ⟨x, rfl⟩ := M.exists_fstSide ha hga
    by_cases hgc : P.IsGlued c
    · obtain ⟨h1, h2⟩ := partData_first S hP hT hgc hac
      exact .inl ⟨by rw [h1, partData_free], by rw [h2, partData_free]⟩
    obtain ⟨y, rfl⟩ := M.exists_fstSide hc hgc
    simp only [partData_free]
    have hP₁ : (P.withShift S.shift).IsSeparated := ⟨hP.nodup, hP.two_le, hP.separated⟩
    have e := hP₁.sidePt_one (M.fstSide_mem x) 1
    rw [show (P.withShift S.shift).nextSide (M.fstSide x) = M.fstSide y from hac] at e
    rcases S.corner_eq_or_cross hT (g := 1) (g' := 1) (x := x) (x' := y) (e := true) (e' := false)
        (by simpa using e) with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact .inl ⟨by simpa using h1, congrArg LiftKey.corner h2⟩
    · simp only [one_mul] at h2
      rw [h2, inv_mul_cancel_left]
      exact .inr ⟨⟨colour_mem_gens hT h1, rfl, congrArg LiftKey.corner h3⟩,
        .inl ⟨x, eq_piece S hP hp, h1⟩⟩

include hT in
private theorem isJumpPlace_of_isJump {p : (Σ y : α, Fin (cutCount S hP y + 1)) × Bool}
    (hp : (cutUp S hP).IsJump (cutUpSheeting S hP) p) : IsJumpPlace S hP p :=
  let ⟨_, _, hpq, hne⟩ := hp
  ((neighbours_law S hP hT hpq).resolve_left fun h => hne h.1).2

private theorem fin_piece (x : B) :
    (cutUpSheeting S hP).fin ((cutUpSheeting S hP).piece x) = .corner (M.corner x true) :=
  congrArg (fun r => r.2.2) (partData_free S hP x _)

private theorem start_piece (x : B) :
    (cutUpSheeting S hP).start ((cutUpSheeting S hP).piece x) = .corner (M.corner x false) :=
  congrArg (fun r => r.2.1) (partData_free S hP x _)

include hT in
private theorem isSheeted_cutUp :
    (cutUp S hP).IsSheeted (keySpace hT (innerColour S hP)) (gens T) (cutUpSheeting S hP) where
  one_notMem := one_notMem_gens
  inv_mem _ h := inv_mem_gens h
  two_le _ := by
    refine hP.two_le.trans ?_
    show _ ≤ ((P.word ()).flatMap (parts S hP)).length
    rw [List.length_flatMap, ← List.length_map (fun a => (parts S hP a).length)]
    exact List.length_le_sum_of_one_le _ fun n hn => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hn
      exact List.length_pos_iff.2 (parts_ne_nil S hP a)
  nodup _ := List.nodup_flatMap.2 ⟨fun a _ => nodup_parts S hP a,
    hP.nodup.pairwise_of_forall_ne fun a _ c _ hne p hp hp' =>
      hne (((mem_parts S hP).1 hp).symm.trans ((mem_parts S hP).1 hp'))⟩
  eq_of_mem _ _ _ _ _ := rfl
  piece_injective x x' h := M.fst_injective
    (Prod.ext (congrArg (fun p => p.1.1) h :) (congrArg (fun p => p.2) h :))
  occurs_piece x := (occurs_iff S hP _).2 (M.fstSide_mem x)
  not_occurs_flip_piece x h := M.not_isGlued_fstSide x
    (isGlued_iff.2 ⟨M.fstSide_mem x, (occurs_iff S hP _).1 h⟩)
  occurs_flip p hp hn := by
    by_contra h
    obtain ⟨x, hx⟩ := M.exists_fstSide ((occurs_iff S hP p).1 hp) fun hg =>
      h ((occurs_iff S hP _).2 (isGlued_iff.1 hg).2)
    exact hn ⟨x, (eq_piece S hP hx.symm).symm⟩
  step _ p q h := (neighbours_law S hP hT h).imp_right And.left
  gate p hp := by
    obtain ⟨g, j, s, rfl⟩ := exists_glued_of_occurs S hP hp.1 hp.2.1
    cases s <;> simp [cutUpSheeting, flipSide, partData_glued]
  chord p hp := absurd hp (not_isChord S hP p)
  start_injOn p hp := absurd hp (not_isChord S hP p)
  fin_injOn p hp p' hp' h := by
    rcases isJumpPlace_of_isJump S hP hT hp with ⟨x, rfl, hx⟩ | ⟨g, m, j, s, rfl, hf, hj⟩ <;>
      rcases isJumpPlace_of_isJump S hP hT hp' with
        ⟨x', rfl, hx'⟩ | ⟨g', m', j', s', rfl, hf', hj'⟩
    · rw [fin_piece, fin_piece] at h
      rw [(M.eq_of_corner_eq hx (LiftKey.corner.inj h)).1]
    · rw [fin_piece, hf'] at h
      simp at h
    · rw [fin_piece, hf] at h
      simp at h
    · rw [hf, hf'] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (g = g' ∧ m = m') ∧ s = s' := by simpa using h
      rw [show j = j' from Fin.ext (hj.trans hj'.symm)]
  start_ne_fin p _ hp := absurd hp (not_isChord S hP p)
  start_ne_piece _ p _ hp := absurd hp (not_isChord S hP p)
  fin_ne_piece x p _ hp h := by
    rw [start_piece] at h
    rcases isJumpPlace_of_isJump S hP hT hp with ⟨x', rfl, hx'⟩ | ⟨g, m, j, s, rfl, hf, -⟩
    · rw [fin_piece] at h
      exact absurd (M.eq_of_corner_eq hx' (LiftKey.corner.inj h)).2 (by simp)
    · rw [hf] at h
      simp at h
  connected U hU _ := eq_univ_of_forall fun _ => hU.choose_spec

open scoped Classical in
/-- The label of a part, with its sense. -/
private def partLetter (p : (Σ y : α, Fin (cutCount S hP y + 1)) × Bool) :
    Option (P.GluedLabel × Bool) :=
  if h : (p.1.1, true) ∈ P.word () ∧ (p.1.1, false) ∈ P.word () then some (⟨p.1.1, h⟩, p.2)
  else none

private theorem isLoopFree_cutUp : (cutUp S hP).IsLoopFree (cutUpSheeting S hP) := by
  classical
  set D := cutUpSheeting S hP
  intro l hl hgates hchain heq
  have hletter : ∀ p, (cutUp S hP).IsGate D p → ∃ (g : P.GluedLabel)
      (j : Fin (cutCount S hP g.1 + 1)) (s : Bool), p = (⟨g.1, j⟩, s) ∧
        partLetter S hP p = some (g, s) := fun p hp => by
    obtain ⟨g, j, s, rfl⟩ := exists_glued_of_occurs S hP hp.1 hp.2.1
    exact ⟨g, j, s, rfl, dif_pos g.2⟩
  -- a walk spells a reduced word
  have hprod : ∀ (l : List ((Σ y : α, Fin (cutCount S hP y + 1)) × Bool)) (hl : l ≠ []),
      (∀ p ∈ l, (cutUp S hP).IsGate D p) →
      l.IsChain (fun p q => D.sheet (flipSide p) = D.sheet q ∧ q ≠ flipSide p) →
      ∃ w : List (P.GluedLabel × Bool), w ≠ [] ∧ FreeGroup.IsReduced w ∧
        partLetter S hP (l.head hl) = w.head? ∧ D.sheet (l.head hl) =
          FreeGroup.lift S.shift (FreeGroup.mk w) * D.sheet (flipSide (l.getLast hl)) := by
    intro l
    induction l with
    | nil => exact fun h => absurd rfl h
    | cons p r ih =>
      intro _ hg hc
      obtain ⟨g, i, s, rfl, hx⟩ := hletter p (hg p List.mem_cons_self)
      rcases r with _ | ⟨q, r⟩
      · exact ⟨[(g, s)], List.cons_ne_nil _ _, FreeGroup.IsReduced.singleton, by simpa using hx,
          sheet_flip S hP g i s⟩
      · obtain ⟨⟨hpq, hne⟩, hc'⟩ := List.isChain_cons_cons.1 hc
        obtain ⟨w, -, hwr, hwh, hwp⟩ := ih (List.cons_ne_nil _ _)
          (fun z hz => hg z (List.mem_cons_of_mem _ hz)) hc'
        refine ⟨(g, s) :: w, List.cons_ne_nil _ _, List.IsChain.cons hwr ?_, by simpa using hx,
          ?_⟩
        · intro z hz h1
          by_contra h2
          obtain ⟨g', i', s', rfl, hy⟩ := hletter q (hg q (by simp))
          obtain rfl : (g', s') = z := Option.some_injective _ (hy.symm.trans (hwh.trans hz))
          obtain rfl : g = g' := h1
          obtain rfl : s' = !s := Bool.eq_not.2 (Ne.symm h2)
          -- the two parts are one part, run back
          refine hne ?_
          simp only [D, cutUpSheeting, flipSide, partData_glued] at hpq
          have h4 : stage S hP g i = stage S hP g i' := by cases s <;> simpa using hpq
          rw [show i = i' from Fin.ext (stage_injOn S hP g
            (cutCount_glued S hP g ▸ Nat.lt_succ_iff.1 i.2)
            (cutCount_glued S hP g ▸ Nat.lt_succ_iff.1 i'.2) h4)]
          rfl
        · rw [List.getLast_cons (List.cons_ne_nil _ _), List.head_cons,
            show (g, s) :: w = [(g, s)] ++ w from rfl, ← FreeGroup.mul_mk, map_mul, mul_assoc,
            ← hwp]
          exact (sheet_flip S hP g i s).trans (congrArg _ hpq)
  obtain ⟨w, hw, hwr, -, hwp⟩ := hprod l hl hgates hchain
  rw [heq] at hwp
  have h1 : FreeGroup.mk w = 1 := by
    refine S.injective_lift ?_
    rw [map_one]
    exact mul_eq_right.1 hwp.symm
  have h2 := congrArg FreeGroup.toWord h1
  rw [FreeGroup.toWord_mk, hwr.reduce_eq, FreeGroup.toWord_one] at h2
  exact hw h2

include hP hT in
/-- A lift gives a sheeted scheme without loops, isomorphic to the first polygon with the shifts,
whose keys and model are those of the second polygon with free shifts. -/
theorem exists_sheeted [Finite α] :
    ∃ (α' : Type) (_ : Finite α') (Q : PolygonScheme Unit α' (FreeGroup T.GluedLabel))
      (E : Iso (P.withShift S.shift) Q) (K : Type) (C : KeySpace (FreeGroup T.GluedLabel) K)
      (L : Set (FreeGroup T.GluedLabel)) (D : Sheeting α' B (FreeGroup T.GluedLabel) K)
      (D' : Sheeting β B (FreeGroup T.GluedLabel) K) (N : FreeGroup T.GluedLabel → ℕ),
      (∀ g, ∀ c ∈ L, ∀ c' ∈ L, N (g * c) ≤ N g → N (g * c') ≤ N g → c = c') ∧
      Q.IsSheeted C L D ∧ Q.IsLoopFree D ∧ T.freeShift.IsSheeted C L D' ∧
      T.freeShift.IsModel C D' ∧ HasKeysOf D D' M.turned ∧
      CarriesPieces E M.fstSide D.piece 1 ∧ D'.piece = M.sndSide ∧
      ∀ x, D.sheet (D.piece x) = S.sheet x := by
  classical
  obtain ⟨E, hE⟩ := exists_iso_subdivide (P := P.withShift S.shift) (Q := cutUp S hP)
    (parts S hP) (parts_ne_nil S hP) (parts_flipSide S hP) (nodup_parts S hP)
    (fun a a' p h h' => ((mem_parts S hP).1 h).symm.trans ((mem_parts S hP).1 h'))
    (fun _ => List.ne_nil_of_length_pos (show 0 < (P.word ()).length by
      have := hP.two_le; omega))
    (fun _ => rfl) (fun a p hp => by
      rw [← (mem_parts S hP).1 hp]
      rfl)
  refine ⟨_, inferInstance, cutUp S hP, E, _, keySpace hT (innerColour S hP), gens T,
    cutUpSheeting S hP, modelSheeting M, fun g => FreeGroup.norm g, ?_,
    isSheeted_cutUp S hP hT, isLoopFree_cutUp S hP, isSheeted_model M hT _,
    isModel_model M hT _, ⟨fun x => ?_, fun x => ?_⟩, fun x i k hk => ?_, rfl,
    fun x => congrArg Prod.fst (partData_free S hP x _)⟩
  · rintro g _ ⟨c, rfl⟩ _ ⟨c', rfl⟩ h h'
    exact congrArg (fun c => FreeGroup.mk [c]) (eq_of_norm_mul_mk_le g h h')
  · rw [start_piece]
    unfold corner
    cases M.turned x <;> rfl
  · rw [fin_piece]
    unfold corner
    cases M.turned x <;> rfl
  · have hc := cutCount_free S hP x
    have hl : (parts S hP (M.fstSide x)).length = 1 := by simp [parts, hc]
    have hget : (parts S hP (M.fstSide x))[0]? = some ((cutUpSheeting S hP).piece x) := by
      rw [List.getElem?_eq_getElem (by omega)]
      exact congrArg some (eq_piece S hP ((mem_parts S hP).1 (List.getElem_mem _)))
    obtain ⟨k', hk', hs⟩ := hE i k _ hk 0 _ hget
    refine ⟨i, k', hk', fun s hs' => ?_⟩
    have := hs s hs'
    rw [hl, Nat.cast_zero, zero_add, Nat.cast_one, div_one] at this
    simpa using this

end SheetLift

end SideMatch

end PolygonScheme

end Canon

end
