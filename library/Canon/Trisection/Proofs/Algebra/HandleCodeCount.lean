/-
Every crossing of a code in handle form and every passage of its link occurs once.
-/
import Canon.Trisection.Proofs.Algebra.HandleCode

/-!
# Crossings and passages of a code in handle form

If the `κ`-curves of data in handle form meet everything once, then every crossing with a
`κ`-curve lies once on these curves in the code, and every passage of the link is once on a
strand or a circle.

## Main results

* `HandleCalculus.HandleForm.code_curveC_once`, `HandleCalculus.HandleForm.passages_once`.
-/

namespace HandleCalculus

namespace HandleForm

variable {p q g : ℕ} (F : HandleForm p q g)

/-- A crossing with a `κ`-curve comes from exactly one meeting. -/
theorem mem_codeMeet (x : F.CrossB ⊕ F.CrossA)
    (y : ((Σ i, Fin (F.n i)) ⊕ (Σ i, Fin (F.m i))) ⊕ (Σ i, Fin (F.r i))) :
    x ∈ F.codeMeet y ↔ Sum.elim (Sum.map Sum.inr id) (Sum.map Sum.inl id) x = y := by
  rcases y with (a | b) | w <;> rcases x with (b' | w') | (a' | w') <;>
    simp only [codeMeet] <;> try split_ifs
  all_goals simp

/-- The crossings of a meeting are different. -/
theorem nodup_codeMeet (y : ((Σ i, Fin (F.n i)) ⊕ (Σ i, Fin (F.m i))) ⊕ (Σ i, Fin (F.r i))) :
    (F.codeMeet y).Nodup := by
  rcases y with (a | b) | w <;> simp only [codeMeet] <;> try split_ifs
  all_goals simp

/-- Every crossing with a `κ`-curve lies once on the `κ`-curves of the code. -/
theorem code_curveC_once
    (hF : (List.ofFn F.meets).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn F.meets).flatten) :
    (List.ofFn F.code.curveC).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn F.code.curveC).flatten := by
  have e : (List.ofFn F.code.curveC).flatten = (List.ofFn F.meets).flatten.flatMap F.codeMeet := by
    rw [List.flatMap, List.map_flatten, List.flatten_flatten, List.map_map, List.map_ofFn]
    rfl
  rw [e]
  refine ⟨List.nodup_flatMap.2 ⟨fun y _ => F.nodup_codeMeet y,
    hF.1.imp fun {y y'} hy x hx hx' => hy ?_⟩,
    fun x => List.mem_flatMap.2 ⟨_, hF.2 _, (F.mem_codeMeet x _).2 rfl⟩⟩
  exact ((F.mem_codeMeet x y).1 hx).symm.trans ((F.mem_codeMeet x y').1 hx')

/-- A list with a sign has the members of the list and none twice if the list has none twice. -/
theorem signOrder_mem_nodup {α : Type*} (s : ℤˣ) (L : List α) :
    (∀ x, x ∈ signOrder s L ↔ x ∈ L) ∧ (L.Nodup → (signOrder s L).Nodup) := by
  unfold signOrder
  split_ifs <;> simp

/-- The meeting, or the dotted handle, at a passage. -/
def passageOf : F.Crossing × Bool →
    (((Σ i, Fin (F.n i)) ⊕ (Σ i, Fin (F.m i))) ⊕ (Σ i, Fin (F.r i))) ⊕ Fin q
  | (.inl ⟨i, _, j⟩, true) => .inl (.inl (.inr ⟨i, j⟩))
  | (.inl ⟨i, t, _⟩, false) => .inl (.inl (.inl ⟨i, t⟩))
  | (.inr (w, b), o) => if b = o then .inl (.inr w) else .inr w.1

/-- A passage lies on the strand of exactly one meeting or on one circle. -/
theorem mem_passages (x : F.Crossing × Bool)
    (z : (((Σ i, Fin (F.n i)) ⊕ (Σ i, Fin (F.m i))) ⊕ (Σ i, Fin (F.r i))) ⊕ Fin q) :
    x ∈ Sum.elim F.linkMeet F.circle z ↔ F.passageOf x = z := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases z with ((⟨i, t⟩ | ⟨i, j⟩) | w) | i
    · simp only [Sum.elim_inl, linkMeet, (signOrder_mem_nodup _ _).1, List.mem_ofFn] at h
      obtain ⟨j, rfl⟩ := h
      rfl
    · simp only [Sum.elim_inl, linkMeet, (signOrder_mem_nodup _ _).1, List.mem_ofFn] at h
      obtain ⟨t, rfl⟩ := h
      rfl
    · simp only [Sum.elim_inl, linkMeet] at h
      split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
        rcases h with rfl | rfl <;> rfl
    · simp only [Sum.elim_inr, circle, List.mem_append, List.mem_reverse, List.mem_ofFn] at h
      rcases h with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> rfl
  · rintro rfl
    obtain ⟨c, o⟩ := x
    rcases c with ⟨i, t, j⟩ | ⟨⟨i, t⟩, b⟩
    · cases o <;> simp [passageOf, linkMeet, (signOrder_mem_nodup _ _).1]
    · cases o <;> cases b <;> simp [passageOf, circle, linkMeet] <;> split_ifs <;> simp

/-- The passages of a meeting or of a circle are different. -/
theorem nodup_passages
    (z : (((Σ i, Fin (F.n i)) ⊕ (Σ i, Fin (F.m i))) ⊕ (Σ i, Fin (F.r i))) ⊕ Fin q) :
    (Sum.elim F.linkMeet F.circle z).Nodup := by
  rcases z with ((⟨i, t⟩ | ⟨i, j⟩) | w) | i
  · refine (signOrder_mem_nodup _ _).2 (List.nodup_ofFn.2 fun a b h => ?_)
    simpa using h
  · refine (signOrder_mem_nodup _ _).2 (List.nodup_ofFn.2 fun a b h => ?_)
    simpa using h
  · simp only [Sum.elim_inl, linkMeet]
    split_ifs <;> simp
  · simp only [Sum.elim_inr, circle]
    refine List.nodup_append.2 ⟨List.nodup_ofFn.2 fun a b h => by simpa using h,
      List.nodup_reverse.2 (List.nodup_ofFn.2 fun a b h => by simpa using h), ?_⟩
    simp

/-- Every passage of the link lies once on a strand or a circle. -/
theorem passages_once
    (hF : (List.ofFn F.meets).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn F.meets).flatten) :
    (List.ofFn F.strand ++ List.ofFn F.circle).flatten.Nodup ∧
      ∀ x, x ∈ (List.ofFn F.strand ++ List.ofFn F.circle).flatten := by
  let all := (List.ofFn F.meets).flatten.map
    (Sum.inl : _ → _ ⊕ Fin q) ++ (List.finRange q).map Sum.inr
  have hall : all.Nodup := List.nodup_append.2 ⟨hF.1.map Sum.inl_injective,
    (List.nodup_finRange q).map Sum.inr_injective, by simp⟩
  have hmem : ∀ z, z ∈ all := by
    rintro (y | i)
    · exact List.mem_append.2 (.inl (List.mem_map.2 ⟨y, hF.2 y, rfl⟩))
    · simp [all]
  have e : (List.ofFn F.strand ++ List.ofFn F.circle).flatten =
      all.flatMap (Sum.elim F.linkMeet F.circle) := by
    rw [List.flatten_append, List.flatMap_append, List.flatMap_map, List.flatMap_map]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · rw [List.flatMap, List.map_flatten, List.flatten_flatten, List.map_map, List.map_ofFn]
      rfl
    · rw [List.ofFn_eq_map]
      rfl
  rw [e]
  exact ⟨List.nodup_flatMap.2 ⟨fun z _ => F.nodup_passages z, hall.imp fun {z z'} hz x hx hx' =>
      hz (((F.mem_passages x z).1 hx).symm.trans ((F.mem_passages x z').1 hx'))⟩,
    fun x => List.mem_flatMap.2 ⟨_, hmem _, (F.mem_passages x _).2 rfl⟩⟩

end HandleForm

end HandleCalculus
