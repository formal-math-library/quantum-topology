import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.Absorption
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.LinearCoupons
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.SlideSides

/-!
# Coupons passing along a slid upper circle

The first bundle of the slid code is cut by dual bases into a coupon that joins the two strands and
one that splits them. The splitting coupon hops along the circle slid over and leaves one strand
behind.

## Main definitions

* `Canon.CrossingCode.stagePairs`: the pairs of sides of a stage;
* `Canon.CrossingCode.SlideUpperData.splitCoupon`,
  `Canon.CrossingCode.SlideUpperData.joinCoupon`: the two coupons.

## Main results

* `Canon.CrossingCode.SlideUpperData.colouredTerm_slid_split`: the cut;
* `Canon.CrossingCode.SlideUpperData.pairsTerm_passed`: the hops along the whole circle.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.CrossingCode

universe w v u t

open TuraevViro (reverseEnds)
open StringNet (SidePair pairsTerm pairsWords Contracts renameEnd Block bundleVector)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {g g' n n₁ : ℕ} {c : CrossingCode g g' n} {c₁ : CrossingCode g g' n₁} {ι : Type t}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Identities between equal objects agree. -/
theorem eqToHom_heq_of_eq {X Y X' Y' : C} (hXY : X = Y) (hXY' : X' = Y') (hX : X = X') :
    HEq (eqToHom hXY) (eqToHom hXY') := by
  subst hXY hXY' hX
  rfl

variable [PivotalCategory C]

/-- Blocks of morphisms that agree are equal. -/
theorem bundleBlock_congr {κ : Type t} {F : κ → C} {r r' s s' : List (TangleEnd κ)} (hr : r = r')
    (hs : s = s') {f : endsObject F (reverseEnds r) ⟶ endsObject F s}
    {f' : endsObject F (reverseEnds r') ⟶ endsObject F s'} (hf : HEq f f') :
    (⟨_, bundleVector F r s f⟩ : Block F) = ⟨_, bundleVector F r' s' f'⟩ := by
  subst hr hs
  rw [eq_of_heq hf]

variable (J : ι → C)

variable (c) in
/-- The pairs of sides with the bundles of a stage. -/
def stagePairs (sl : Fin n → List (Fin 3 × ι)) (tgt : Fin n → Option (Fin n))
    (src : Fin n → Fin 3 → Option (Fin n)) :
    List (SidePair fun x : (Option (Fin n) × Fin 3) × ι => J x.2) :=
  c.bundlePairs (stageBundle sl tgt src) (renameEnd_stageBundle J sl tgt src)

namespace SlideUpperData

variable (d : SlideUpperData c c₁) (h : c.IsSimple) (hl : c.upper d.over ≠ [])
  (col : Fin g → ι) (α β : ι)

/-- The word of the splitting coupon at a place. -/
def splitWord (o : Option (Fin n)) : List (TangleEnd ((Option (Fin n) × Fin 3) × ι)) :=
  [(((o, 1), α), true), (((o, 0), col d.slid), true), (((o, 2), β), false)]

/-- The word of the joining coupon. -/
def joinWord : List (TangleEnd ((Option (Fin n) × Fin 3) × ι)) :=
  [(((none, 2), β), true), (((some (d.start hl), 0), col d.slid), false),
    (((some ((c.upper d.over).getLast hl), 1), α), false)]

/-- The coupon of a splitting morphism at a place. -/
def splitCoupon (o : Option (Fin n)) {α β : ι} (f : J β ⟶ J α ⊗ J (col d.slid)) :
    Block fun x : (Option (Fin n) × Fin 3) × ι => J x.2 :=
  ⟨d.splitWord col α β o, bundleVector _ [(((o, 2), β), false)]
    [(((o, 1), α), true), (((o, 0), col d.slid), true)]
    (StringNet.splitStrands J (o, 2) (o, 1) (o, 0) f)⟩

/-- The coupon of a joining morphism. -/
def joinCoupon {α β : ι} (f : J α ⊗ J (col d.slid) ⟶ J β) :
    Block fun x : (Option (Fin n) × Fin 3) × ι => J x.2 :=
  ⟨d.joinWord hl col α β, bundleVector _
    [(((some (d.start hl), 0), col d.slid), false),
      (((some ((c.upper d.over).getLast hl), 1), α), false)] [(((none, 2), β), true)]
    (StringNet.joinStrands J (some ((c.upper d.over).getLast hl), 1) (some (d.start hl), 0)
      (none, 2) f)⟩

/-- The pairs of sides when the crossings `A` are passed. -/
def passingPairs (A : List (Fin n)) :
    List (SidePair fun x : (Option (Fin n) × Fin 3) × ι => J x.2) :=
  c.stagePairs J (d.strands h col α β A) some fun p _ => d.source hl p

/-- Strands of a colour that is not seen. -/
theorem strands_nil (β' : ι) : d.strands h col α β [] = d.strands h col α β' [] := by
  funext p
  simp [strands]

/-- Strands of a colour that is not seen when all crossings are passed. -/
theorem strands_all (α' : ι) :
    d.strands h col α β (c.upper d.over) = d.strands h col α' β (c.upper d.over) := by
  funext p
  by_cases hp : p ∈ c.upper d.over <;> simp [strands, hp]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategory C] in
/-- The bundles and coupons of a stage repeat no end. -/
theorem nodup_passing {A B : List (Fin n)} (hAB : c.upper d.over = A ++ B) :
    (pairsWords (d.passingPairs J h hl col α β A) ++
      [d.splitWord col α β A.getLast?, d.joinWord hl col α β]).flatten.Nodup := by
  rw [passingPairs, stagePairs, pairsWords_bundlePairs]
  have hnot : A.getLast? ≠ some ((c.upper d.over).getLast hl) ∨ B = [] := by
    by_contra hh
    simp only [ne_eq, not_or, not_not] at hh
    have hn := hAB ▸ h.nodup_upper d.over
    refine (List.nodup_append.1 hn).2.2 _ (List.mem_of_getLast? hh.1) _
      (List.getLast_mem hh.2) ?_
    simp [hAB, hh.2]
  refine h.nodup_stageBundle _ _ _ (d.nodup_strands h col α β A) (Option.some_injective _)
    (fun p q x y _ _ _ e => d.source_injective hl h e) ?_ ?_
  · simp [splitWord, joinWord]
  intro a ha p b hab
  have hmem : ∀ q ∈ A, q ∈ c.upper d.over := fun q hq => hAB ▸ List.mem_append_left B hq
  have hout : ∀ x, x ∈ d.strands h col α β A p → x.1 ≠ 2 → A.getLast? ≠ some p := by
    intro x hx hx2 e
    have hp := List.mem_of_getLast? e
    simp [strands, hmem p hp, hp] at hx
    simp [hx] at hx2
  have hin : ∀ x, x ∈ d.strands h col α β A p → x.1 = 2 → d.source hl p ≠ A.getLast? := by
    intro x hx hx2 e
    by_cases hp : p ∈ c.upper d.over
    · by_cases hpA : p ∈ A
      · rw [d.source_of_mem hl h hp] at e
        cases B with
        | nil =>
          rw [List.append_nil] at hAB
          exact d.prev_ne_last hl h hp
            (e.trans (by rw [← hAB, List.getLast?_eq_getLast_of_ne_nil hl]))
        | cons q B =>
          have hq : q ∈ c.upper d.over := hAB ▸ List.mem_append_right A List.mem_cons_self
          have : p = q := d.source_injective hl h (by
            rw [d.source_of_mem hl h hp, d.source_of_mem hl h hq, e, d.prev_eq h hAB])
          subst this
          exact (List.nodup_append.1 (hAB ▸ h.nodup_upper d.over)).2.2 p hpA p
            List.mem_cons_self rfl
      · simp [strands, hp, hpA] at hx
        rcases hx with rfl | rfl <;> simp at hx2
    · simp [strands, hp] at hx
      simp [hx] at hx2
  have htag1 : ∀ x, x ∈ d.strands h col α β A p → x.1 = 1 → p ∈ c.upper d.over := by
    intro x hx hx1
    by_contra hp
    simp [strands, hp] at hx
    simp [hx] at hx1
  simp only [splitWord, joinWord, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
  cases b <;> simp only [stageBundle, cond_false, cond_true, List.mem_map, List.mem_reverse] at hab
    <;> obtain ⟨x, hx, rfl⟩ := hab <;>
    simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_false, and_true, false_or,
      or_false] at ha
  · rcases ha with ha | ha | ha
    · exact hin x hx ha.1.2 ha.1.1
    · exact d.source_ne_start hl h p ha.1.1
    · exact d.prev_ne_last hl h (htag1 x hx ha.1.2)
        ((d.source_of_mem hl h (htag1 x hx ha.1.2)).symm.trans ha.1.1)
  · rcases ha with (ha | ha) | ha
    · exact hout x hx (by simp [ha.1.2]) ha.1.1.symm
    · exact hout x hx (by simp [ha.1.2]) ha.1.1.symm
    · exact Option.some_ne_none _ ha.1.1

variable [Preadditive C] [MonoidalPreadditive C] (k : Type w) [Field k] [Linear k C]
  [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

/-- One hop of the splitting coupon. -/
theorem pairsTerm_passing_step {A B : List (Fin n)} {p : Fin n}
    (hAB : c.upper d.over = A ++ p :: B) (f : J β ⟶ J α ⊗ J (col d.slid))
    (f' : J α ⊗ J (col d.slid) ⟶ J β)
    (hc : Contracts (fun x : (Option (Fin n) × Fin 3) × ι => J x.2)
      (pairsWords (d.passingPairs J h hl col α β A) ++
      [d.splitWord col α β A.getLast?, d.joinWord hl col α β])) :
    pairsTerm k (d.passingPairs J h hl col α β A)
        [d.splitCoupon J col A.getLast? f, d.joinCoupon J hl col f'] =
      pairsTerm k (d.passingPairs J h hl col α β (A ++ [p]))
        [d.splitCoupon J col (some p) f, d.joinCoupon J hl col f'] ∧
    Contracts (fun x : (Option (Fin n) × Fin 3) × ι => J x.2)
      (pairsWords (d.passingPairs J h hl col α β (A ++ [p])) ++
      [d.splitWord col α β (some p), d.joinWord hl col α β]) := by
  have hp : p ∈ c.upper d.over := by simp [hAB]
  have hpA : p ∉ A := fun hA =>
    (List.nodup_append.1 (hAB ▸ h.nodup_upper d.over)).2.2 p hA p List.mem_cons_self rfl
  have hsrc : d.source hl p = A.getLast? := by rw [d.source_of_mem hl h hp, d.prev_eq h hAB]
  let E := stageBundle (d.strands h col α β A) some fun q _ => d.source hl q
  let E' := stageBundle (d.strands h col α β (A ++ [p])) some fun q _ => d.source hl q
  let o := A.getLast?
  let r : List (TangleEnd ((Option (Fin n) × Fin 3) × ι)) := [(((some p, 2), β), false)]
  have hne : ∀ q, q ≠ p → E' q = E q := fun q hq => by
    funext b
    simp [E, E', stageBundle, strands, hq]
  have hEf : E p false = [(((o, 0), col d.slid), false), (((o, 1), α), false)] := by
    simp [E, stageBundle, strands, hp, hpA, hsrc, o]
  have hE'f : E' p false = [(((o, 2), β), false)] := by
    simp [E', stageBundle, strands, hp, hsrc, o]
  have hEt : E p true = [(((some p, 1), α), true), (((some p, 0), col d.slid), true)] := by
    simp [E, stageBundle, strands, hp, hpA]
  have hr : E' p true = reverseEnds r := by
    simp [E', stageBundle, strands, hp, r, reverseEnds, TangleEnd.flip]
  let F : (Option (Fin n) × Fin 3) × ι → C := fun x => J x.2
  let s := StringNet.splitStrands J (o, 2) (o, 1) (o, 0) f
  let s' := StringNet.splitStrands J (some p, 2) (some p, 1) (some p, 0) f
  let B₀ : endsObject F (reverseEnds (E' p false)) ⟶ endsObject F (reverseEnds (E p false)) :=
    eqToHom (by rw [hE'f]; rfl) ≫ s ≫ eqToHom (by rw [hEf]; rfl)
  let B₁ : endsObject F (reverseEnds r) ⟶ endsObject F (E p true) :=
    eqToHom (by rfl) ≫ s' ≫ eqToHom (congrArg (endsObject F) hEt.symm)
  have hB₀ : HEq B₀ s := (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)
  have hB₁ : HEq B₁ s' := (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)
  have w₀ : (⟨_, bundleVector F (E' p false) (reverseEnds (E p false)) B₀⟩ : Block F) =
      d.splitCoupon J col o f :=
    bundleBlock_congr hE'f (show reverseEnds (E p false) =
      [(((o, 1), α), true), (((o, 0), col d.slid), true)] by rw [hEf]; rfl) hB₀
  have w₁ : (⟨_, bundleVector F r (E p true) B₁⟩ : Block F) = d.splitCoupon J col (some p) f :=
    bundleBlock_congr rfl hEt hB₁
  have e₀ : reverseEnds (E p false) ++ E' p false = d.splitWord col α β o := congrArg Block.word w₀
  have e₁ : E p true ++ r = d.splitWord col α β (some p) := congrArg Block.word w₁
  have hn₀ := hc.1
  have hn : (pairsWords (d.passingPairs J h hl col α β (A ++ [p])) ++
      [d.splitWord col α β (some p), d.joinWord hl col α β]).flatten.Nodup := by
    simpa using d.nodup_passing J h hl col α β (A := A ++ [p]) (B := B) (by simp [hAB])
  have key := h.pairsTerm_bundle_hop k p (E := E) (E' := E')
    (hE := renameEnd_stageBundle J _ _ _) (hE' := renameEnd_stageBundle J _ _ _) hne hr
    (by simp [r]) (by rw [hEf]; simp) B₀ B₁ (hB₁.trans (HEq.trans HEq.rfl hB₀.symm))
    (R := [d.joinCoupon J hl col f']) (by rw [e₀]; exact hn₀) (by rw [e₁]; exact hn)
    (Or.inl (by rw [e₀]; exact hc))
  rw [w₀, w₁, e₁] at key
  exact ⟨key.1, key.2.2⟩

/-- The splitting coupon passes the whole circle. -/
theorem pairsTerm_passed (f : J β ⟶ J α ⊗ J (col d.slid)) (f' : J α ⊗ J (col d.slid) ⟶ J β)
    (hc : Contracts (fun x : (Option (Fin n) × Fin 3) × ι => J x.2)
      (pairsWords (d.passingPairs J h hl col α β []) ++
      [d.splitWord col α β none, d.joinWord hl col α β])) :
    pairsTerm k (d.passingPairs J h hl col α β [])
        [d.splitCoupon J col none f, d.joinCoupon J hl col f'] =
      pairsTerm k (d.passingPairs J h hl col α β (c.upper d.over))
        [d.splitCoupon J col (some ((c.upper d.over).getLast hl)) f,
          d.joinCoupon J hl col f'] ∧
    Contracts (fun x : (Option (Fin n) × Fin 3) × ι => J x.2)
      (pairsWords (d.passingPairs J h hl col α β (c.upper d.over)) ++
      [d.splitWord col α β (some ((c.upper d.over).getLast hl)), d.joinWord hl col α β]) := by
  suffices H : ∀ A B, c.upper d.over = A ++ B →
      pairsTerm k (d.passingPairs J h hl col α β [])
          [d.splitCoupon J col none f, d.joinCoupon J hl col f'] =
        pairsTerm k (d.passingPairs J h hl col α β A)
          [d.splitCoupon J col A.getLast? f, d.joinCoupon J hl col f'] ∧
      Contracts (fun x : (Option (Fin n) × Fin 3) × ι => J x.2)
      (pairsWords (d.passingPairs J h hl col α β A) ++
        [d.splitWord col α β A.getLast?, d.joinWord hl col α β]) by
    have := H _ [] (List.append_nil _).symm
    rwa [List.getLast?_eq_getLast_of_ne_nil hl] at this
  intro A
  induction A using List.reverseRecOn with
  | nil => exact fun B _ => ⟨rfl, hc⟩
  | append_singleton A p ih =>
    intro B hB
    have hB' : c.upper d.over = A ++ p :: B := by simpa using hB
    obtain ⟨e, hA⟩ := ih (p :: B) hB'
    obtain ⟨e', hA'⟩ := d.pairsTerm_passing_step J h hl col α β k hB' f f' hA
    rw [List.getLast?_concat]
    exact ⟨e.trans e', hA'⟩

variable [Fintype ι] [DecidableEq ι]

/-- The slid code's term with its first bundle cut by dual bases. -/
theorem colouredTerm_slid_split (hJ : IsCompleteSimpleFamily k J) (h₁ : c₁.IsPlanar) :
    (c₁.colouredTerm k ((d.isSimple h).segmentColour_nextUpper J (Function.update col d.over α)) =
      ∑ β, qdim k (J β) * ∑ i, pairsTerm k (d.passingPairs J h hl col α β [])
        [d.splitCoupon J col none
            (Module.finBasis k (J β ⟶ J α ⊗ J (col d.slid)) i),
          d.joinCoupon J hl col
            (StateSum.traceDual (Module.finBasis k (J β ⟶ J α ⊗ J (col d.slid))) i)]) ∧
    ∀ β, Contracts (fun x : (Option (Fin n) × Fin 3) × ι => J x.2)
      (pairsWords (d.passingPairs J h hl col α β []) ++
      [d.splitWord col α β none, d.joinWord hl col α β]) := by
  classical
  let p := (c.upper d.over).head hl
  have hp : p ∈ c.upper d.over := List.head_mem hl
  let F : (Option (Fin n) × Fin 3) × ι → C := fun x => J x.2
  let sl := d.strands h col α α []
  let E' := d.slidBundle h hl col α α
  let E₀ := stageBundle sl (Function.update some p none) (d.slidSource hl)
  let E := stageBundle sl some fun q _ => d.source hl q
  let r : List (TangleEnd ((Option (Fin n) × Fin 3) × ι)) :=
    [(((none, 0), col d.slid), false), (((none, 1), α), false)]
  have hne : ∀ q, q ≠ p → E' q = E₀ q := fun q hq => by
    funext b
    cases b <;> simp [E', E₀, slidBundle, stageBundle, sl, hq]
  have hne' : ∀ q, q ≠ p → E₀ q = E q := fun q hq => by
    funext b
    cases b <;> simp [E, E₀, stageBundle, slidSource, hq, p]
  have hr : E₀ p true = reverseEnds r := by
    simp [E₀, sl, stageBundle, strands, hp, r, reverseEnds, TangleEnd.flip]
  have hsrc : d.source hl p = none := by
    obtain ⟨x, B, hB⟩ := List.exists_cons_of_ne_nil hl
    rw [d.source_of_mem hl h hp, d.prev_eq h (A := []) (B := B) (p := p) (by simp [p, hB])]
    rfl
  have hEf : E p false = [(((none, 0), col d.slid), false), (((none, 1), α), false)] := by
    simp [E, sl, stageBundle, strands, hp, hsrc]
  have hE₀f : E₀ p false = [(((some (d.start hl), 0), col d.slid), false),
      (((some ((c.upper d.over).getLast hl), 1), α), false)] := by
    simp [E₀, sl, stageBundle, strands, hp, slidSource, p]
  have hEt : E p true = E' p true := by
    simp [E, E', slidBundle, sl, stageBundle]
  obtain ⟨hT, hC⟩ := d.colouredTerm_slid h hl J col α α k h₁
  let R : List (TangleEnd ((Option (Fin n) × Fin 3) × ι)) :=
    [(((some (d.start hl), 0), col d.slid), false),
      (((some ((c.upper d.over).getLast hl), 1), α), false)]
  let S : List (TangleEnd ((Option (Fin n) × Fin 3) × ι)) :=
    [(((none, 1), α), true), (((none, 0), col d.slid), true)]
  -- the new names repeat no end
  have hn₀ : (pairsWords (c.stagePairs J sl (Function.update some p none) (d.slidSource hl)) ++
      [E' p true ++ r]).flatten.Nodup := by
    rw [stagePairs, pairsWords_bundlePairs]
    refine h.nodup_stageBundle _ _ _ (d.nodup_strands h col α α []) ?_ ?_ ?_ ?_
    · intro a b e
      by_cases ha : a = p <;> by_cases hb : b = p <;> simp_all [Function.update_of_ne]
    · exact fun a b x y hx hy hxy e => d.slidSource_injective hl h col α α hx hy hxy e
    · simp [E', slidBundle, stageBundle, strands, hp, r]
    · intro a ha q b hab
      simp [E', slidBundle, stageBundle, strands, hp, r] at ha
      have hsn : ∀ x, d.slidSource hl q x ≠ none := fun x e => by
        unfold slidSource at e
        split_ifs at e with hqp
        by_cases hq : q ∈ c.upper d.over
        · obtain ⟨A, B, hAB⟩ := List.append_of_mem hq
          rw [d.source_of_mem hl h hq, d.prev_eq h hAB, List.getLast?_eq_none_iff] at e
          subst e
          exact hqp (by simp [hAB])
        · simp [source, origin, hq] at e
          split_ifs at e
      cases b <;> simp only [stageBundle, cond_false, cond_true, List.mem_map,
        List.mem_reverse] at hab <;> obtain ⟨x, hx, rfl⟩ := hab
      · simp only [Prod.mk.injEq, Bool.false_eq_true, and_false, and_true, false_or] at ha
        rcases ha with ha | ha <;> exact hsn _ ha.1.1
      · simp only [Prod.mk.injEq, Bool.true_eq_false, and_false, and_true, or_false] at ha
        by_cases hq : q = p <;> rcases ha with ha | ha <;> simp_all [Function.update_of_ne]
  have hKn : (pairsWords (d.passingPairs J h hl col α α []) ++ [S ++ R]).flatten.Nodup := by
    have := d.nodup_passing J h hl col α α (A := []) (B := c.upper d.over) rfl
    refine this.sublist ?_ |>.perm (List.Perm.refl _)
    simp [splitWord, joinWord, S, R]
  -- rename, then hop back
  have h₁' := h.pairsTerm_bundle_rename k p true (E := E₀) (E' := E')
    (hE := renameEnd_stageBundle J _ _ _) (hE' := renameEnd_stageBundle J _ _ _) hne
    (by simp [E', E₀, slidBundle, sl, stageBundle]) hr (by simp [r])
    (StringNet.endsObject_eq_of_colours (by
      simp [E', slidBundle, stageBundle, strands, hp, r, reverseEnds, TangleEnd.flip,
        renameEnd]))
    (R := []) (by rw [List.map_nil, List.append_nil]; exact hC) hn₀
  let B₀ : endsObject F (reverseEnds (E₀ p false)) ⟶ endsObject F (reverseEnds (E p false)) :=
    eqToHom (by rw [hE₀f, hEf]; rfl)
  let B₁ : endsObject F (reverseEnds r) ⟶ endsObject F (E p true) :=
    eqToHom (StringNet.endsObject_eq_of_colours (by
      simp [E, sl, F, stageBundle, strands, hp, r, reverseEnds, TangleEnd.flip, renameEnd]))
  have w₀ : (⟨_, bundleVector F (E₀ p false) (reverseEnds (E p false)) B₀⟩ : Block F) =
      ⟨S ++ R, bundleVector F R S (eqToHom rfl)⟩ :=
    bundleBlock_congr hE₀f (show reverseEnds (E p false) = S by rw [hEf]; rfl)
      (eqToHom_heq_of_eq _ _ (by rw [hE₀f]))
  have e₀ : reverseEnds (E p false) ++ E₀ p false = S ++ R := congrArg Block.word w₀
  have h₂ := h.pairsTerm_bundle_hop k p (E := E) (E' := E₀)
    (hE := renameEnd_stageBundle J _ _ _) (hE' := renameEnd_stageBundle J _ _ _) hne' hr
    (by simp [r]) (by rw [hEf]; simp) B₀ B₁ (eqToHom_heq_of_eq _ _ (by rw [hE₀f]; rfl)) (R := [])
    (by rw [e₀]; exact hKn) (by rw [hEt]; exact hn₀) (Or.inr (by rw [hEt]; exact h₁'.2))
  rw [w₀, e₀] at h₂
  have hK : c₁.colouredTerm k
      ((d.isSimple h).segmentColour_nextUpper J (Function.update col d.over α)) =
      pairsTerm k (d.passingPairs J h hl col α α [])
        [⟨S ++ R, bundleVector F R S (eqToHom rfl)⟩] := by
    refine hT.trans (h₁'.1.trans (Eq.trans ?_ h₂.1.symm))
    exact congrArg (fun x => pairsTerm k _ [x]) (bundleBlock_congr rfl hEt.symm
      (eqToHom_heq_of_eq _ _ rfl))
  have hQ : ∀ β, d.passingPairs J h hl col α β [] = d.passingPairs J h hl col α α [] := fun β => by
    rw [passingPairs, passingPairs, d.strands_nil h col α β α]
  -- the coupon of a composite splits
  have hfill : ∀ β (f : J β ⟶ J α ⊗ J (col d.slid)) (f' : J α ⊗ J (col d.slid) ⟶ J β),
      Block.Fills [d.splitCoupon J col none f, d.joinCoupon J hl col f']
        (⟨S ++ R, bundleVector F R S (StringNet.joinStrands J _ _ _ f' ≫
          StringNet.splitStrands J (none, 2) (none, 1) (none, 0) f)⟩ : Block F) := by
    intro β f f'
    have := Block.Fills.apply_bundleVector (F := F) (r := [(((none, 2), β), false)]) (by simp) S
      [] R (StringNet.splitStrands J (none, 2) (none, 1) (none, 0) f)
      (bundleVector F R [(((none, 2), β), true)] (StringNet.joinStrands J
        (some ((c.upper d.over).getLast hl), 1) (some (d.start hl), 0) (none, 2) f'))
    have e : Block.apply (F := F) [] R
        (bundleVector F R [(((none, 2), β), true)] (StringNet.joinStrands J
          (some ((c.upper d.over).getLast hl), 1) (some (d.start hl), 0) (none, 2) f'))
        (StringNet.splitStrands J (none, 2) (none, 1) (none, 0) f) =
        ⟨S ++ R, bundleVector F R S (StringNet.joinStrands J _ _ _ f' ≫
          StringNet.splitStrands J (none, 2) (none, 1) (none, 0) f)⟩ :=
      Block.ext' rfl (StringNet.bundleVector_comp_padEnds R _ _ _ _)
    exact e ▸ this
  refine ⟨?_, fun β => ?_⟩
  · rw [hK, show (eqToHom rfl : endsObject F (reverseEnds R) ⟶ endsObject F S) = _ from
      (StringNet.sum_qdim_smul_joinStrands_splitStrands J hJ α (col d.slid)
        (some ((c.upper d.over).getLast hl), 1) (some (d.start hl), 0) (none, 1) (none, 0)
        (none, 2) fun β => Module.finBasis k (J β ⟶ J α ⊗ J (col d.slid))).symm]
    erw [StringNet.bundleVector_sum_smul (F := F) R S (fun β => qdim k (J β)) _,
      StringNet.pairsTerm_sum_smul _ _ (by exact h₂.2.1.1)]
    refine Finset.sum_congr rfl fun β _ => congrArg (_ * ·) ?_
    rw [hQ β]
    have hone : ∀ (ν : Type) [Fintype ν] (x : ν → (endsObject F (reverseEnds R) ⟶ endsObject F S)),
        ∑ i, x i = ∑ i, (1 : k) • x i := fun ν _ x => by simp
    erw [hone, StringNet.bundleVector_sum_smul (F := F) R S (fun _ => (1 : k)),
      StringNet.pairsTerm_sum_smul _ _ (by exact h₂.2.1.1)]
    refine Finset.sum_congr rfl fun i _ => (one_mul _).trans
      (StringNet.pairsTerm_congr fun A hA => ?_)
    exact (StringNet.scalarValue_of_fills k (hfill β _ _)
      (h₂.2.1.perm (by rw [List.map_append]; exact (hA.append_right [S ++ R]).symm))
      ((StringNet.darts_perm_of_map_word (by
        simpa [splitCoupon, joinCoupon] using
          hA.append_right [d.splitWord col α β none, d.joinWord hl col α β])).nodup_iff.2
        (hQ β ▸ d.nodup_passing J h hl col α β (A := []) (B := c.upper d.over) rfl))).symm
  · rw [hQ β]
    exact Contracts.of_fills k h₂.2.1 (hfill β 0 0)
      (hQ β ▸ d.nodup_passing J h hl col α β (A := []) (B := c.upper d.over) rfl)

end SlideUpperData

end Canon.CrossingCode
