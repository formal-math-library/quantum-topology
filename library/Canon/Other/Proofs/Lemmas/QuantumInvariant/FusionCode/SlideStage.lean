import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.SlideUpperData
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.BundleHop

/-!
# The stages of a slide of an upper circle

At each crossing of the old code stands a bundle: along the circle slid over either the two
parallel strands or one strand that replaces them, elsewhere one strand. The crossings passed so
far have one strand. An end is named by the crossing where its segment starts, if any, by a tag
for the strand and by the colour.

## Main definitions

* `Canon.CrossingCode.stageBundle`: the bundles at all crossings;
* `Canon.CrossingCode.SlideUpperData.strands`: the strands after some crossings are passed;
* `Canon.CrossingCode.SlideUpperData.prev`, `Canon.CrossingCode.SlideUpperData.source`,
  `Canon.CrossingCode.SlideUpperData.start`, `Canon.CrossingCode.SlideUpperData.slidSource`: where
  the strands come from.

## Main results

* `Canon.CrossingCode.IsSimple.nodup_stageBundle`: when the bundles repeat no end;
* `Canon.CrossingCode.SlideUpperData.source_injective`: the strands come from different places.
-/

noncomputable section

namespace Canon.CrossingCode

universe t

open TuraevViro (reverseEnds)
open StringNet (renameEnd)

variable {g g' n n₁ : ℕ} {c : CrossingCode g g' n} {ι : Type t}

/-- The bundle with the strands `sl`, leaving for `tgt` and coming from `src`. -/
def stageBundle (sl : Fin n → List (Fin 3 × ι)) (tgt : Fin n → Option (Fin n))
    (src : Fin n → Fin 3 → Option (Fin n)) (p : Fin n) (b : Bool) :
    List (TangleEnd ((Option (Fin n) × Fin 3) × ι)) :=
  bif b then (sl p).map fun x => (((tgt p, x.1), x.2), true)
  else (sl p).reverse.map fun x => (((src p x.1, x.1), x.2), false)

/-- The colours of the entering bundle are those of the leaving one reversed. -/
theorem renameEnd_stageBundle {C : Type*} (J : ι → C) (sl : Fin n → List (Fin 3 × ι))
    (tgt : Fin n → Option (Fin n)) (src : Fin n → Fin 3 → Option (Fin n)) (p : Fin n) :
    (stageBundle sl tgt src p false).map (renameEnd fun x => J x.2) =
      (reverseEnds (stageBundle sl tgt src p true)).map (renameEnd fun x => J x.2) := by
  simp [stageBundle, StringNet.reverseEnds_eq_reverse_map, List.map_reverse, Function.comp_def,
    renameEnd, TangleEnd.flip]

/-- Such bundles and further words repeat no end when strands with one tag come from and go to
different places and the further ends are fresh. -/
theorem IsSimple.nodup_stageBundle (h : c.IsSimple) (sl : Fin n → List (Fin 3 × ι))
    (tgt : Fin n → Option (Fin n)) (src : Fin n → Fin 3 → Option (Fin n))
    (hsl : ∀ p, ((sl p).map Prod.fst).Nodup) (htgt : Function.Injective tgt)
    (hsrc : ∀ p q x y, x ∈ sl p → y ∈ sl q → x.1 = y.1 → src p x.1 = src q x.1 → p = q)
    {W : List (List (TangleEnd ((Option (Fin n) × Fin 3) × ι)))} (hW : W.flatten.Nodup)
    (hfresh : ∀ a ∈ W.flatten, ∀ p b, a ∉ stageBundle sl tgt src p b) :
    (((List.finRange g').flatMap fun j => [c.bundleWord (stageBundle sl tgt src) j true,
      c.bundleWord (stageBundle sl tgt src) j false]) ++ W).flatten.Nodup := by
  rw [List.flatten_append, List.nodup_append]
  refine ⟨h.nodup_bundleWords _ (fun p b => ?_) ?_, hW, fun a ha b hb e => ?_⟩
  · cases b
    · refine (List.nodup_reverse.2 (List.Nodup.of_map Prod.fst (hsl p))).map_on
        fun x hx y hy e => ?_
      simp only [Prod.mk.injEq] at e
      exact Prod.ext e.1.1.2 e.1.2
    · refine (List.Nodup.of_map Prod.fst (hsl p)).map_on fun x hx y hy e => ?_
      simp only [Prod.mk.injEq] at e
      exact Prod.ext e.1.1.2 e.1.2
  · rintro p b p' b' a ha ha'
    cases b <;> cases b' <;> simp only [stageBundle, cond_false, cond_true, List.mem_map,
        List.mem_reverse] at ha ha' <;> obtain ⟨x, hx, rfl⟩ := ha <;> obtain ⟨y, hy, e⟩ := ha' <;>
      simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_false] at e
    · obtain ⟨⟨⟨e₁, e₂⟩, -⟩, -⟩ := e
      refine ⟨hsrc p p' x y hx hy e₂.symm ?_, rfl⟩
      rw [← e₁, e₂]
    · exact ⟨htgt e.1.1.1.symm, rfl⟩
  · subst e
    obtain ⟨p, b', hp⟩ := (h.mem_bundleWords _).1 ha
    exact hfresh a hb p b' hp

namespace SlideUpperData

variable {c₁ : CrossingCode g g' n₁} (d : SlideUpperData c c₁)

/-- The strands at a crossing when the crossings `A` of the circle slid over are passed: two of
colours `α` and that of the slid circle, or one of colour `β`. -/
def strands (h : c.IsSimple) (col : Fin g → ι) (α β : ι) (A : List (Fin n)) (p : Fin n) :
    List (Fin 3 × ι) :=
  if p ∈ c.upper d.over then if p ∈ A then [(2, β)] else [(1, α), (0, col d.slid)]
  else [(0, col (h.upperCircle p))]

/-- The crossing before one in the list of the circle slid over. -/
def prev (p : Fin n) : Option (Fin n) :=
  ((c.upper d.over).takeWhile fun q => decide (q ≠ p)).getLast?

/-- Where a segment at a crossing starts; that from the last crossing of the circle slid over to
the first has no crossing. -/
def origin (p : Fin n) : Option (Fin n) :=
  if p ∈ c.upper d.over then d.prev p else some (c.nextUpper.symm p)

variable (hl : c.upper d.over ≠ [])

/-- Where the strands at a crossing come from while they are replaced. -/
def source (p : Fin n) : Option (Fin n) :=
  if (c.upper d.slid).head? = some p then some ((c.upper d.over).getLast hl) else d.origin p

/-- Where the slid strand enters the copy. -/
def start : Fin n :=
  (c.upper d.slid).getLast?.getD ((c.upper d.over).getLast hl)

/-- Where the strands come from after the slide. -/
def slidSource (p : Fin n) (x : Fin 3) : Option (Fin n) :=
  if p = (c.upper d.over).head hl then
    some (if x = 1 then (c.upper d.over).getLast hl else d.start hl)
  else d.source hl p

/-- The tags at a crossing differ. -/
theorem nodup_strands (h : c.IsSimple) (col : Fin g → ι) (α β : ι) (A : List (Fin n))
    (p : Fin n) : ((d.strands h col α β A p).map Prod.fst).Nodup := by
  unfold strands
  split_ifs <;> simp

/-- The crossing before one, by a splitting of the list. -/
theorem prev_eq (h : c.IsSimple) {A B : List (Fin n)} {p : Fin n}
    (hp : c.upper d.over = A ++ p :: B) : d.prev p = A.getLast? := by
  have hn := hp ▸ h.nodup_upper d.over
  rw [prev, hp, List.takeWhile_append_of_pos (fun a ha => by
    simpa using fun e : a = p => (List.nodup_append.1 hn).2.2 a ha p List.mem_cons_self e)]
  simp

include hl in
/-- It is the predecessor on the circle, except for the first. -/
theorem prev_getD (h : c.IsSimple) {p : Fin n} (hp : p ∈ c.upper d.over) :
    (d.prev p).getD ((c.upper d.over).getLast hl) = c.nextUpper.symm p := by
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hp
  rw [d.prev_eq h hAB, h.nextUpper_symm_eq hAB]
  simp [hAB]

/-- It lies on the circle slid over. -/
theorem mem_of_prev_eq_some {p o : Fin n} (ho : d.prev p = some o) : o ∈ c.upper d.over :=
  List.takeWhile_subset _ (List.mem_of_getLast? ho)

/-- It is not the last crossing. -/
theorem prev_ne_last (h : c.IsSimple) {p : Fin n} (hp : p ∈ c.upper d.over) :
    d.prev p ≠ some ((c.upper d.over).getLast hl) := by
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hp
  intro e
  rw [d.prev_eq h hAB] at e
  have hn := hAB ▸ h.nodup_upper d.over
  refine (List.nodup_append.1 hn).2.2 _ (List.mem_of_getLast? e) _
    (List.getLast_mem (List.cons_ne_nil p B)) ?_
  simp [hAB]

/-- A segment and the one before it are on one circle. -/
theorem mem_over_iff (h : c.IsSimple) (p : Fin n) :
    c.nextUpper.symm p ∈ c.upper d.over ↔ p ∈ c.upper d.over := by
  obtain ⟨i, hi, hi'⟩ := h.exists_mem_upper_nextUpper (c.nextUpper.symm p)
  rw [Equiv.apply_symm_apply] at hi'
  constructor <;> intro hp
  · exact (h.existsUnique_upper _).unique hi hp ▸ hi'
  · exact (h.existsUnique_upper _).unique hi' hp ▸ hi

include hl in
/-- Different crossings have different origins. -/
theorem origin_injective (h : c.IsSimple) : Function.Injective d.origin := by
  intro p q e
  have hmix : ∀ p q, p ∈ c.upper d.over → q ∉ c.upper d.over →
      d.prev p ≠ some (c.nextUpper.symm q) := fun p q hp hq e =>
    hq ((d.mem_over_iff h q).1 (d.mem_of_prev_eq_some e))
  unfold origin at e
  split_ifs at e with hp hq hq
  · refine c.nextUpper.symm.injective ?_
    rw [← d.prev_getD hl h hp, ← d.prev_getD hl h hq, e]
  · exact absurd e (hmix p q hp hq)
  · exact absurd e.symm (hmix q p hq hp)
  · exact c.nextUpper.symm.injective (Option.some.inj e)

/-- No origin is the last crossing of the circle slid over. -/
theorem origin_ne_last (h : c.IsSimple) (p : Fin n) :
    d.origin p ≠ some ((c.upper d.over).getLast hl) := by
  unfold origin
  split_ifs with hp
  · exact d.prev_ne_last hl h hp
  · exact fun e => hp ((d.mem_over_iff h p).1 (Option.some.inj e ▸ List.getLast_mem hl))

/-- Different crossings have different sources. -/
theorem source_injective (h : c.IsSimple) : Function.Injective (d.source hl) := by
  intro p q e
  unfold source at e
  split_ifs at e with hp hq hq
  · exact Option.some.inj (hp.symm.trans hq)
  · exact absurd e.symm (d.origin_ne_last hl h q)
  · exact absurd e (d.origin_ne_last hl h p)
  · exact d.origin_injective hl h e

/-- On the circle slid over the source is the crossing before. -/
theorem source_of_mem (h : c.IsSimple) {p : Fin n} (hp : p ∈ c.upper d.over) :
    d.source hl p = d.prev p := by
  have hv : (c.upper d.slid).head? ≠ some p := fun e =>
    d.slid_ne_over ((h.existsUnique_upper p).unique (List.mem_of_mem_head? e) hp)
  simp [source, origin, hv, hp]

/-- No source is where the slid strand enters the copy. -/
theorem source_ne_start (h : c.IsSimple) (p : Fin n) :
    d.source hl p ≠ some (d.start hl) := by
  unfold source start
  rcases List.eq_nil_or_concat' (c.upper d.slid) with hv | ⟨V, b, hv⟩
  · simpa [hv] using d.origin_ne_last hl h p
  have hb : b ∉ c.upper d.over := fun hb =>
    d.slid_ne_over ((h.existsUnique_upper b).unique (by simp [hv]) hb)
  rw [show (c.upper d.slid).getLast? = some b by simp [hv], Option.getD_some]
  split_ifs with hp
  · exact fun e => hb (Option.some.inj e ▸ List.getLast_mem hl)
  · unfold origin
    split_ifs with hpj
    · exact fun e => hb (d.mem_of_prev_eq_some e)
    · intro e
      refine hp ?_
      rcases hh : c.upper d.slid with _ | ⟨x, B⟩
      · simp [hh] at hv
      · have hx := h.nextUpper_symm_eq (A := []) hh
        have : (x :: B).getLast (List.cons_ne_nil _ _) = b := by simp [← hh, hv]
        rw [List.head?_cons, c.nextUpper.symm.injective ((Option.some.inj e).trans
          (this.symm.trans hx.symm))]

/-- After the slide strands with one tag come from different places. -/
theorem slidSource_injective (h : c.IsSimple) (col : Fin g → ι) (α β : ι) {p q : Fin n}
    {x y : Fin 3 × ι} (hx : x ∈ d.strands h col α β [] p) (hy : y ∈ d.strands h col α β [] q)
    (hxy : x.1 = y.1) (e : d.slidSource hl p x.1 = d.slidSource hl q x.1) : p = q := by
  have key : ∀ q y, y ∈ d.strands h col α β [] q →
      d.source hl q ≠ some (if y.1 = 1 then (c.upper d.over).getLast hl else d.start hl) := by
    intro q y hy
    split_ifs with hy1
    · intro e
      by_cases hq : q ∈ c.upper d.over
      · exact d.prev_ne_last hl h hq (d.source_of_mem hl h hq ▸ e)
      · simp [strands, hq] at hy; simp [hy] at hy1
    · exact d.source_ne_start hl h q
  have hkey := key q y hy
  rw [← hxy] at hkey
  by_cases hp : p = (c.upper d.over).head hl <;> by_cases hq : q = (c.upper d.over).head hl
  · exact hp.trans hq.symm
  · rw [slidSource, slidSource, if_pos hp, if_neg hq] at e
    exact absurd e.symm hkey
  · rw [slidSource, slidSource, if_neg hp, if_pos hq] at e
    exact absurd e (key p x hx)
  · rw [slidSource, slidSource, if_neg hp, if_neg hq] at e
    exact d.source_injective hl h e

end SlideUpperData

end Canon.CrossingCode
