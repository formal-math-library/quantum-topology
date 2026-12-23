import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.SlideStage

/-!
# The coloured terms before and after a slide of an upper circle

Both coloured terms are sums over dual bases on the sides of the old code with bundles at its
crossings: two strands along the circle slid over after the slide, one strand everywhere before.

## Main definitions

* `Canon.CrossingCode.SlideUpperData.slidBundle`, `Canon.CrossingCode.SlideUpperData.oldBundle`:
  the bundles after and before the slide.

## Main results

* `Canon.CrossingCode.SlideUpperData.colouredTerm_slid`: the term of the slid code;
* `Canon.CrossingCode.SlideUpperData.colouredTerm_old`: the term of the old code.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.CrossingCode.SlideUpperData

universe w v u t

open StringNet (renameEnd renameEnds pairsTerm pairsWords Contracts)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {g g' n n₁ : ℕ} {c : CrossingCode g g' n} {c₁ : CrossingCode g g' n₁} {ι : Type t}
  (d : SlideUpperData c c₁) (h : c.IsSimple) (hl : c.upper d.over ≠ []) (J : ι → C)
  (col : Fin g → ι) (α β : ι)

/-- The name of a segment of the slid code. -/
def slidName (x : Fin n₁) : (Option (Fin n) × Fin 3) × ι :=
  Sum.elim
    (fun q => if q ∈ c.upper d.over then ((some q, 1), α) else
      ((some q, 0), col (h.upperCircle q)))
    (fun q => ((some q.1, 0), col d.slid)) ((Equiv.ofBijective _ d.bijective).symm x)

/-- The bundles after the slide. -/
def slidBundle : Fin n → Bool → List (TangleEnd ((Option (Fin n) × Fin 3) × ι)) :=
  stageBundle (d.strands h col α β []) some (d.slidSource hl)

/-- The name of a segment of the old code. -/
def oldName (q : Fin n) : (Option (Fin n) × Fin 3) × ι :=
  if q = (c.upper d.over).getLast hl then ((none, 2), β)
  else if q ∈ c.upper d.over then ((some q, 2), β) else ((some q, 0), col (h.upperCircle q))

/-- The bundles before the slide. -/
def oldBundle : Fin n → Bool → List (TangleEnd ((Option (Fin n) × Fin 3) × ι)) :=
  stageBundle (d.strands h col α β (c.upper d.over))
    (Function.update some ((c.upper d.over).getLast hl) none) fun p _ => d.origin p

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The name of a segment that stays. -/
theorem slidName_old (q : Fin n) : d.slidName h col α (d.old q) =
    if q ∈ c.upper d.over then ((some q, 1), α) else ((some q, 0), col (h.upperCircle q)) := by
  have : (Equiv.ofBijective _ d.bijective).symm (d.old q) = .inl q :=
    (Equiv.ofBijective _ d.bijective).symm_apply_apply (.inl q)
  simp [slidName, this]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The name of a new segment. -/
theorem slidName_mate {q : Fin n} (hq : q ∈ c.upper d.over) :
    d.slidName h col α (d.mate q) = ((some q, 0), col d.slid) := by
  have : (Equiv.ofBijective _ d.bijective).symm (d.mate q) = .inr ⟨q, hq⟩ :=
    (Equiv.ofBijective _ d.bijective).symm_apply_apply (.inr ⟨q, hq⟩)
  simp [slidName, this]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Different segments have different names. -/
theorem slidName_injective : Function.Injective (d.slidName h col α) := by
  intro x y e
  rcases d.cases x with ⟨p, rfl⟩ | ⟨p, hp, rfl⟩ <;> rcases d.cases y with ⟨q, rfl⟩ | ⟨q, hq, rfl⟩
  · rw [slidName_old, slidName_old] at e
    split_ifs at e <;> simp_all
  · rw [slidName_old, d.slidName_mate h col α hq] at e
    split_ifs at e <;> simp_all
  · rw [d.slidName_mate h col α hp, slidName_old] at e
    split_ifs at e <;> simp_all
  · rw [d.slidName_mate h col α hp, d.slidName_mate h col α hq] at e
    simp_all

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
include h in
/-- The strands along the circle slid over come from the crossing before. -/
theorem slidSource_of_mem {p : Fin n} (hp : p ∈ c.upper d.over)
    (hp₀ : p ≠ (c.upper d.over).head hl) (x : Fin 3) :
    d.slidSource hl p x = some (c.nextUpper.symm p) := by
  rw [slidSource, if_neg hp₀, d.source_of_mem hl h hp, ← d.prev_getD hl h hp]
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hp
  rcases List.eq_nil_or_concat' A with rfl | ⟨A, a, rfl⟩
  · exact absurd (by simp [hAB]) hp₀
  · simp [d.prev_eq h hAB]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The bundle of the slid code at a crossing of the circle slid over. -/
theorem slidBundle_of_mem {p : Fin n} (hp : p ∈ c.upper d.over) (b : Bool) :
    d.slidBundle h hl col α β p b = (bif b then
        [(d.old p, true), (d.mate p, true)]
      else [(c₁.nextUpper.symm (d.mate p), false), (c₁.nextUpper.symm (d.old p), false)]).map
        (renameEnd (d.slidName h col α)) := by
  have hv : ∀ B, c.upper d.slid ≠ p :: B := fun B e =>
    d.slid_ne_over ((h.existsUnique_upper p).unique (by simp [e]) hp)
  cases b
  · have hold : d.slidName h col α (c₁.nextUpper.symm (d.old p)) =
        ((some (c.nextUpper.symm p), 1), α) := by
      rw [d.nextUpper_symm_old h hv, slidName_old, if_pos ((d.mem_over_iff h p).2 hp)]
    obtain ⟨A, B, hAB⟩ := List.append_of_mem hp
    rcases List.eq_nil_or_concat' A with rfl | ⟨A, a, rfl⟩
    · have h₁ : c.nextUpper.symm p = (c.upper d.over).getLast hl := by
        rw [h.nextUpper_symm_eq hAB]; simp [hAB]
      have h₀ : p = (c.upper d.over).head hl := by simp [hAB]
      have hm : d.slidName h col α (c₁.nextUpper.symm (d.mate p)) =
          ((some (d.start hl), 0), col d.slid) := by
        rw [d.nextUpper_symm_mate h hAB]
        rcases List.eq_nil_or_concat' (c.upper d.slid) with hs | ⟨V, b, hs⟩
        · simp only [List.getLast?_nil, Option.map_none, Option.getD_none, hs, start]
          rw [d.slidName_mate h col α (by simp [hAB])]
          simp [hAB]
        · have hb : b ∈ c.upper d.slid := by simp [hs]
          simp [start, hs, slidName_old, h.upperCircle_eq_iff.2 hb,
            show b ∉ c.upper d.over from fun hb' =>
              d.slid_ne_over ((h.existsUnique_upper b).unique hb hb')]
      simp [slidBundle, stageBundle, strands, hp, slidSource, ← h₀, renameEnd, hold, hm, h₁]
    · have h₀ : p ≠ (c.upper d.over).head hl := fun e => by
        have hn := hAB ▸ h.nodup_upper d.over
        have hh : some p = ((A ++ [a]) ++ p :: B).head? := by
          rw [← hAB, List.head?_eq_some_head hl, ← e]
        cases A <;> simp at hh <;> subst hh <;> simp at hn
      have h₁ : c.nextUpper.symm p = a := by rw [h.nextUpper_symm_eq hAB]; simp
      have hm : d.slidName h col α (c₁.nextUpper.symm (d.mate p)) =
          ((some a, 0), col d.slid) := by
        rw [d.nextUpper_symm_mate h hAB]
        have ha : a ∈ c.upper d.over := by simp [hAB]
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.map_some,
          Option.getD_some]
        exact d.slidName_mate h col α ha
      have hs := fun x => d.slidSource_of_mem h hl hp h₀ x
      simp [slidBundle, stageBundle, strands, hp, hs, renameEnd, hold, hm, h₁]
  · simp [slidBundle, stageBundle, strands, hp, renameEnd, slidName_old,
      d.slidName_mate h col α hp]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The bundle of the slid code elsewhere. -/
theorem slidBundle_of_notMem {p : Fin n} (hp : p ∉ c.upper d.over) (b : Bool) :
    d.slidBundle h hl col α β p b = (bif b then [(d.old p, true)]
      else [(c₁.nextUpper.symm (d.old p), false)]).map (renameEnd (d.slidName h col α)) := by
  have h₀ : p ≠ (c.upper d.over).head hl := fun e => hp (e ▸ List.head_mem hl)
  cases b
  · by_cases hv : ∃ B, c.upper d.slid = p :: B
    · obtain ⟨B, hB⟩ := hv
      simp [slidBundle, stageBundle, strands, hp, slidSource, h₀, source, renameEnd,
        d.nextUpper_symm_head h hl hB, d.slidName_mate h col α (List.getLast_mem hl), hB,
        h.upperCircle_eq_iff.2 (show p ∈ c.upper d.slid by simp [hB])]
    · have hh : (c.upper d.slid).head? ≠ some p := fun e => hv (by
        obtain ⟨B, hB⟩ := List.head?_eq_some_iff.1 e
        exact ⟨B, hB⟩)
      have hc : h.upperCircle (c.nextUpper.symm p) = h.upperCircle p := by
        obtain ⟨i, hi, hi'⟩ := h.exists_mem_upper_nextUpper (c.nextUpper.symm p)
        rw [Equiv.apply_symm_apply] at hi'
        rw [h.upperCircle_eq_iff.2 hi, h.upperCircle_eq_iff.2 hi']
      simp [slidBundle, stageBundle, strands, hp, slidSource, h₀, source, origin, hh, renameEnd,
        d.nextUpper_symm_old h (fun B e => hv ⟨B, e⟩), slidName_old,
        mt (d.mem_over_iff h p).1 hp, hc]
  · simp [slidBundle, stageBundle, strands, hp, renameEnd, slidName_old]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The sides with these bundles are those of the slid code. -/
theorem bundleWord_slidBundle (j : Fin g') (left : Bool) :
    c.bundleWord (d.slidBundle h hl col α β) j left =
      renameEnds (d.slidName h col α) (c₁.sideWord j left) := by
  have key : ∀ p, d.slidBundle h hl col α β p (left == c.isPositive p) =
      ((bif left then (withCopy d.old d.mate c.isPositive (c.upper d.over) false p).reverse
        else withCopy d.old d.mate c.isPositive (c.upper d.over) false p).map
          (c₁.sideEnd left)).map (renameEnd (d.slidName h col α)) := by
    intro p
    by_cases hp : p ∈ c.upper d.over
    · rw [d.slidBundle_of_mem h hl col α β hp]
      cases left <;> cases hs : c.isPositive p <;>
        simp [withCopy, hp, hs, sideEnd, d.isPositive_old, d.isPositive_mate p hp]
    · rw [d.slidBundle_of_notMem h hl col α β hp]
      cases left <;> cases hs : c.isPositive p <;>
        simp [withCopy, hp, hs, sideEnd, d.isPositive_old]
  rw [bundleWord, sideWord, renameEnds, d.lower_eq]
  simp only [key]
  cases left
  · simp [List.map_flatMap]
  · simp [List.reverse_flatMap, List.map_flatMap, Function.comp_def]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Different segments of the old code have different names. -/
theorem oldName_injective : Function.Injective (d.oldName h hl col β) := by
  intro p q e
  unfold oldName at e
  split_ifs at e <;> simp_all

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The bundles before the slide are single segments of the old code. -/
theorem oldBundle_eq (p : Fin n) (b : Bool) : d.oldBundle h hl col α β p b =
    [(d.oldName h hl col β (bif b then p else c.nextUpper.symm p), b)] := by
  by_cases hp : p ∈ c.upper d.over
  · cases b
    · by_cases he : c.nextUpper.symm p = (c.upper d.over).getLast hl
      · have h₀ : d.prev p = none := Option.eq_none_iff_forall_ne_some.2 fun o ho => by
          have hlast := d.prev_getD hl h hp
          rw [ho, Option.getD_some, he] at hlast
          exact d.prev_ne_last hl h hp (hlast ▸ ho)
        simp [oldBundle, stageBundle, strands, hp, origin, oldName, he, h₀]
      · have h₀ : d.prev p = some (c.nextUpper.symm p) := by
          have h' := d.prev_getD hl h hp
          cases hq : d.prev p with
          | none => exact absurd (by rw [hq] at h'; exact h'.symm) he
          | some o => rw [hq] at h'; exact congrArg some h'
        simp [oldBundle, stageBundle, strands, hp, origin, oldName, he, h₀,
          (d.mem_over_iff h p).2 hp]
    · by_cases he : p = (c.upper d.over).getLast hl
      · subst he
        simp [oldBundle, stageBundle, strands, oldName, List.getLast_mem]
      · simp [oldBundle, stageBundle, strands, hp, oldName, he]
  · cases b
    · have hq := mt (d.mem_over_iff h p).1 hp
      have he : c.nextUpper.symm p ≠ (c.upper d.over).getLast hl := fun e =>
        hq (e ▸ List.getLast_mem hl)
      have hc : h.upperCircle (c.nextUpper.symm p) = h.upperCircle p := by
        obtain ⟨i, hi, hi'⟩ := h.exists_mem_upper_nextUpper (c.nextUpper.symm p)
        rw [Equiv.apply_symm_apply] at hi'
        rw [h.upperCircle_eq_iff.2 hi, h.upperCircle_eq_iff.2 hi']
      simp [oldBundle, stageBundle, strands, hp, origin, oldName, he, hq, hc]
    · have he : p ≠ (c.upper d.over).getLast hl := fun e => hp (e ▸ List.getLast_mem hl)
      simp [oldBundle, stageBundle, strands, hp, oldName, he]

variable [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] (k : Type w) [Field k]
  [Linear k C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

/-- The coloured term of the slid code on the sides of the old code. -/
theorem colouredTerm_slid (h₁ : c₁.IsPlanar) :
    c₁.colouredTerm k ((d.isSimple h).segmentColour_nextUpper J (Function.update col d.over α)) =
      pairsTerm k (c.bundlePairs (d.slidBundle h hl col α β)
        (renameEnd_stageBundle J _ _ _)) [] ∧
    Contracts (fun x => J x.2) (pairsWords (c.bundlePairs (d.slidBundle h hl col α β)
        (renameEnd_stageBundle J _ _ _))) := by
  have hs := d.isSimple h
  have hcirc : ∀ x, J (d.slidName h col α x).2 =
      hs.segmentColour J (Function.update col d.over α) x := by
    intro x
    rcases d.cases x with ⟨p, rfl⟩ | ⟨p, hp, rfl⟩
    · rw [slidName_old, IsSimple.segmentColour]
      by_cases hp : p ∈ c.upper d.over
      · rw [if_pos hp, (hs.upperCircle_eq_iff (i := d.over)).2 (by
          rw [d.upper_of_ne _ d.slid_ne_over.symm]; exact List.mem_map_of_mem hp)]
        simp
      · have hmem : d.old p ∈ c₁.upper (h.upperCircle p) := by
          have := h.upperCircle_eq_iff.1 (rfl : h.upperCircle p = _)
          by_cases hi : h.upperCircle p = d.slid
          · rw [hi] at this ⊢
            rw [d.upper_slid]
            exact List.mem_append_right _ (List.mem_map_of_mem this)
          · rw [d.upper_of_ne _ hi]; exact List.mem_map_of_mem this
        rw [if_neg hp, hs.upperCircle_eq_iff.2 hmem, Function.update_of_ne]
        exact fun e => hp (h.upperCircle_eq_iff.1 e)
    · rw [d.slidName_mate h col α hp, IsSimple.segmentColour,
        (hs.upperCircle_eq_iff (i := d.slid)).2 (by simp [d.upper_slid, List.mem_map_of_mem hp]),
        Function.update_of_ne d.slid_ne_over]
  have hw := d.bundleWord_slidBundle h hl col α β
  have hF : (fun x => J x.2) ∘ d.slidName h col α =
      hs.segmentColour J (Function.update col d.over α) := funext hcirc
  have hF' : ∀ p, ((fun x => J x.2) ∘ d.slidName h col α) (c₁.nextUpper p) =
      ((fun x => J x.2) ∘ d.slidName h col α) p := by
    rw [hF]; exact hs.segmentColour_nextUpper J _
  refine ⟨?_, h₁.contracts_renamed (d.slidName_injective h col α)
    (fun j => c.bundlePair _ (renameEnd_stageBundle J _ _ _) j) (fun j => hw j false)
    fun j => hw j true⟩
  refine Eq.trans ?_ (colouredTerm_eq_pairsTerm hs h₁ (d.slidName_injective h col α) hF'
    (fun j => c.bundlePair _ (renameEnd_stageBundle J _ _ _) j) (fun j => hw j false)
    fun j => hw j true)
  congr 1
  exact hF.symm

/-- The coloured term of the old code on its sides with single segments. -/
theorem colouredTerm_old (hc : c.IsPlanar) :
    c.colouredTerm k (h.segmentColour_nextUpper J (Function.update col d.over β)) =
      pairsTerm k (c.bundlePairs (d.oldBundle h hl col α β)
        (renameEnd_stageBundle J _ _ _)) [] ∧
    Contracts (fun x => J x.2) (pairsWords (c.bundlePairs (d.oldBundle h hl col α β)
        (renameEnd_stageBundle J _ _ _))) := by
  have hcirc : ∀ p, J (d.oldName h hl col β p).2 =
      h.segmentColour J (Function.update col d.over β) p := by
    intro p
    rw [IsSimple.segmentColour]
    by_cases hp : p ∈ c.upper d.over
    · rw [h.upperCircle_eq_iff.2 hp, Function.update_self]
      unfold oldName
      split_ifs <;> rfl
    · rw [Function.update_of_ne fun e => hp (h.upperCircle_eq_iff.1 e)]
      have he : p ≠ (c.upper d.over).getLast hl := fun e => hp (e ▸ List.getLast_mem hl)
      simp [oldName, he, hp]
  have hF : (fun x => J x.2) ∘ d.oldName h hl col β =
      h.segmentColour J (Function.update col d.over β) := funext hcirc
  have hF' : ∀ p, ((fun x => J x.2) ∘ d.oldName h hl col β) (c.nextUpper p) =
      ((fun x => J x.2) ∘ d.oldName h hl col β) p := by
    rw [hF]; exact h.segmentColour_nextUpper J _
  have hw := renameEnds_sideWord (c := c) (ρ := d.oldName h hl col β)
    (d.oldBundle h hl col α β) (fun p => d.oldBundle_eq h hl col α β p true)
    fun p => d.oldBundle_eq h hl col α β p false
  refine ⟨?_, hc.contracts_renamed (d.oldName_injective h hl col β)
    (fun j => c.bundlePair _ (renameEnd_stageBundle J _ _ _) j) (fun j => hw j false)
    fun j => hw j true⟩
  refine Eq.trans ?_ (colouredTerm_eq_pairsTerm h hc (d.oldName_injective h hl col β) hF'
    (fun j => c.bundlePair _ (renameEnd_stageBundle J _ _ _) j) (fun j => hw j false)
    fun j => hw j true)
  congr 1
  exact hF.symm

end Canon.CrossingCode.SlideUpperData
