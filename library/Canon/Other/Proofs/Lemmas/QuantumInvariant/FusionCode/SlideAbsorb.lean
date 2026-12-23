import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.SlidePassing

/-!
# The summed colour absorbs the slid strand

When the splitting coupon has passed the circle slid over, it meets the joining coupon along the
strand of the summed colour. This colour absorbs the slid strand, and what is left are the
identities of the segments of the old code.

## Main results

* `Canon.CrossingCode.SlideUpperData.pairsTerm_join`: the two coupons joined;
* `Canon.CrossingCode.SlideUpperData.colouredTerm_old_turns`: the old code with two coupons;
* `Canon.CrossingCode.SlideUpperData.sum_qdim_mul_colouredTerm`: the sums over the colour of the
  circle slid over agree.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.CrossingCode.SlideUpperData

universe w v u t

open TuraevViro (reverseEnds)
open StringNet (SidePair pairsTerm pairsWords Contracts renameEnd Block bundleVector)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {g g' n n₁ : ℕ} {c : CrossingCode g g' n} {c₁ : CrossingCode g g' n₁}
  {ι : Type t} (J : ι → C) (d : SlideUpperData c c₁) (h : c.IsSimple)
  (hl : c.upper d.over ≠ []) (col : Fin g → ι) (α β : ι)

/-- The word of the coupons joined. -/
def joinedWord : List (TangleEnd ((Option (Fin n) × Fin 3) × ι)) :=
  [(((none, 2), β), true), (((some (d.start hl), 0), col d.slid), false),
    (((some ((c.upper d.over).getLast hl), 0), col d.slid), true),
    (((some ((c.upper d.over).getLast hl), 2), β), false)]

/-- The vector of the coupons joined along the strand of the colour `α`. -/
def joinedVector {α β : ι} (f : J β ⟶ J α ⊗ J (col d.slid))
    (f' : J α ⊗ J (col d.slid) ⟶ J β) :
    𝟙_ C ⟶ endsObject (fun x : (Option (Fin n) × Fin 3) × ι => J x.2) (d.joinedWord hl col β) :=
  let pm := (c.upper d.over).getLast hl
  let F := fun x : (Option (Fin n) × Fin 3) × ι => J x.2
  ((bundleVector F [(((some (d.start hl), 0), col d.slid), false), (((some pm, 1), α), false)]
      [(((none, 2), β), true)]
      (StringNet.joinStrands J (some pm, 1) (some (d.start hl), 0) (none, 2) f') :
    𝟙_ C ⟶ endsObject F ([(((none, 2), β), true), (((some (d.start hl), 0), col d.slid), false)] ++
      ([(((some pm, 1), α), false)] ++ []))) ≫
    padEnds F [(((none, 2), β), true), (((some (d.start hl), 0), col d.slid), false)] []
      (Block.bend (((some pm, 1), α), false)
        [(((some pm, 0), col d.slid), true), (((some pm, 2), β), false)]
        (bundleVector F [(((some pm, 2), β), false)]
          [(((some pm, 1), α), true), (((some pm, 0), col d.slid), true)]
          (StringNet.splitStrands J (some pm, 2) (some pm, 1) (some pm, 0) f))) :
    𝟙_ C ⟶ endsObject F (d.joinedWord hl col β))

/-- The pairs of sides when the whole circle is passed. -/
def donePairs : List (SidePair fun x : (Option (Fin n) × Fin 3) × ι => J x.2) :=
  d.passingPairs J h hl col β β (c.upper d.over)

/-- The word of the identity of the circle slid over at its last crossing. -/
def overTurn : List (TangleEnd ((Option (Fin n) × Fin 3) × ι)) :=
  [(((none, 2), β), true), (((some ((c.upper d.over).getLast hl), 2), β), false)]

/-- The word of the identity of the slid circle where it enters the copy. -/
def slidTurn : List (TangleEnd ((Option (Fin n) × Fin 3) × ι)) :=
  [(((some (d.start hl), 0), col d.slid), false),
    (((some ((c.upper d.over).getLast hl), 0), col d.slid), true)]

/-- The block of the identity of the circle slid over. -/
def overCoupon : Block fun x : (Option (Fin n) × Fin 3) × ι => J x.2 :=
  ⟨d.overTurn hl β, bundleVector _ [(((some ((c.upper d.over).getLast hl), 2), β), false)]
    [(((none, 2), β), true)] (eqToHom (by rfl))⟩

/-- The block of the identity of the slid circle. -/
def slidCoupon : Block fun x : (Option (Fin n) × Fin 3) × ι => J x.2 :=
  ⟨d.slidTurn hl col, bundleVector _
    [(((some ((c.upper d.over).getLast hl), 0), col d.slid), true)]
    [(((some (d.start hl), 0), col d.slid), false)] (eqToHom (by rfl))⟩

variable [Preadditive C] [MonoidalPreadditive C] (k : Type w) [Field k] [Linear k C]
  [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

/-- The coupons that met are joined. -/
theorem pairsTerm_join (f : J β ⟶ J α ⊗ J (col d.slid)) (f' : J α ⊗ J (col d.slid) ⟶ J β)
    (hc : Contracts (fun x : (Option (Fin n) × Fin 3) × ι => J x.2)
      (pairsWords (d.passingPairs J h hl col α β (c.upper d.over)) ++
        [d.splitWord col α β (some ((c.upper d.over).getLast hl)), d.joinWord hl col α β])) :
    pairsTerm k (d.passingPairs J h hl col α β (c.upper d.over))
        [d.splitCoupon J col (some ((c.upper d.over).getLast hl)) f, d.joinCoupon J hl col f'] =
      pairsTerm k (d.donePairs J h hl col β)
        [⟨d.joinedWord hl col β, d.joinedVector J hl col f f'⟩] ∧
    Contracts (fun x : (Option (Fin n) × Fin 3) × ι => J x.2)
      (pairsWords (d.donePairs J h hl col β) ++ [d.joinedWord hl col β]) := by
  classical
  have hQ : d.passingPairs J h hl col α β (c.upper d.over) = d.donePairs J h hl col β := by
    rw [donePairs, passingPairs, passingPairs, d.strands_all h col α β β]
  rw [hQ] at hc ⊢
  let pm := (c.upper d.over).getLast hl
  have hf : Block.Fills [d.joinCoupon J hl col f', d.splitCoupon J col (some pm) f]
      (⟨d.joinedWord hl col β, d.joinedVector J hl col f f'⟩ :
        Block fun x : (Option (Fin n) × Fin 3) × ι => J x.2) :=
    .of_step (.join [(((none, 2), β), true), (((some (d.start hl), 0), col d.slid), false)]
      (((some pm, 1), α), false) [(((some pm, 0), col d.slid), true), (((some pm, 2), β), false)]
      _ _ []) (.refl _)
  have hC : Contracts (fun x : (Option (Fin n) × Fin 3) × ι => J x.2)
      (pairsWords (d.donePairs J h hl col β) ++ [d.joinedWord hl col β]) := by
    refine (Contracts.join (W := pairsWords (d.donePairs J h hl col β))
      (u := [(((none, 2), β), true), (((some (d.start hl), 0), col d.slid), false)])
      (a := (((some pm, 1), α), false))
      (x := [(((some pm, 0), col d.slid), true), (((some pm, 2), β), false)]) k
      (hc.perm (List.perm_iff_count.2 fun a => ?_))).perm (List.perm_iff_count.2 fun a => ?_)
    · simp [splitWord, joinWord, List.count_cons, TangleEnd.flip, pm]
      omega
    · simp [joinedWord, List.count_cons, pm]
  refine ⟨StringNet.pairsTerm_congr fun A hA => ?_, hC⟩
  refine (StringNet.scalarValue_perm k (List.Perm.append_left A (List.Perm.swap _ _ _))).trans
    (StringNet.scalarValue_of_fills k hf (hC.perm ?_) ?_)
  · rw [List.map_append]
    exact (hA.append_right _).symm
  · refine (StringNet.darts_perm_of_map_word ?_).nodup_iff.2 hc.1
    rw [List.map_append]
    exact hA.append (List.Perm.swap _ _ _)

/-- The term of the old code with the identities of the two circles at the first crossing. -/
theorem colouredTerm_old_turns (hc : c.IsPlanar) :
    (if c.upper d.slid = [] then qdim k (J (col d.slid)) else 1) *
        c.colouredTerm k (h.segmentColour_nextUpper J (Function.update col d.over β)) =
      pairsTerm k (d.donePairs J h hl col β) [d.overCoupon J hl β, d.slidCoupon J hl col] ∧
    Contracts (fun x : (Option (Fin n) × Fin 3) × ι => J x.2)
      (pairsWords (d.donePairs J h hl col β) ++ [d.overTurn hl β, d.slidTurn hl col]) := by
  classical
  let pm := (c.upper d.over).getLast hl
  have hpm : pm ∈ c.upper d.over := List.getLast_mem hl
  let sl := d.strands h col β β (c.upper d.over)
  let tgt := Function.update some pm none
  let E := stageBundle sl some fun q _ => d.source hl q
  let E₂ := stageBundle sl tgt fun q _ => d.source hl q
  let E₃ := d.oldBundle h hl col β β
  obtain ⟨hT, hC⟩ := d.colouredTerm_old h hl J col β β k hc
  have htgt : Function.Injective tgt := by
    intro a b e
    by_cases ha : a = pm <;> by_cases hb : b = pm <;> simp_all [tgt, Function.update_of_ne]
  have htag : ∀ q x, x ∈ sl q → x.1 = 2 → q ∈ c.upper d.over := by
    intro q x hx hx2
    by_contra hq
    simp [sl, strands, hq] at hx
    simp [hx] at hx2
  have hslid : ∀ q, d.source hl q = some (d.start hl) → False := fun q e =>
    d.source_ne_start hl h q e
  have hn₂ : (pairsWords (c.stagePairs J sl tgt fun q _ => d.source hl q) ++
      [d.slidTurn hl col]).flatten.Nodup := by
    rw [stagePairs, pairsWords_bundlePairs]
    refine h.nodup_stageBundle _ _ _ (d.nodup_strands h col β β _) htgt
      (fun p q x y _ _ _ e => d.source_injective hl h e) ?_ ?_
    · simp [slidTurn]
    · intro a ha q b hab
      simp [slidTurn] at ha
      cases b <;> simp only [stageBundle, cond_false, cond_true, List.mem_map,
        List.mem_reverse] at hab <;> obtain ⟨x, hx, rfl⟩ := hab
      · simp only [Prod.mk.injEq, Bool.false_eq_true, and_false, and_true, or_false] at ha
        exact hslid q ha.1.1
      · simp only [Prod.mk.injEq, Bool.true_eq_false, and_false, and_true, false_or] at ha
        by_cases hq : q = pm
        · simp [tgt, hq] at ha
        · simp [tgt, Function.update_of_ne hq] at ha
          exact hq ha.1.1
  have hn₁ : (pairsWords (d.donePairs J h hl col β) ++
      [d.overTurn hl β, d.slidTurn hl col]).flatten.Nodup := by
    rw [donePairs, passingPairs, stagePairs, pairsWords_bundlePairs]
    refine h.nodup_stageBundle _ _ _ (d.nodup_strands h col β β _) (Option.some_injective _)
      (fun p q x y _ _ _ e => d.source_injective hl h e) ?_ ?_
    · simp [slidTurn, overTurn]
    · intro a ha q b hab
      simp [slidTurn, overTurn] at ha
      cases b <;> simp only [stageBundle, cond_false, cond_true, List.mem_map,
        List.mem_reverse] at hab <;> obtain ⟨x, hx, rfl⟩ := hab
      · simp only [Prod.mk.injEq, Bool.false_eq_true, and_false, and_true, or_false,
          false_or] at ha
        rcases ha with ha | ha
        · have hq := htag q x hx ha.1.2
          exact d.prev_ne_last hl h hq ((d.source_of_mem hl h hq).symm.trans ha.1.1)
        · exact hslid q ha.1.1
      · simp only [Prod.mk.injEq, Bool.true_eq_false, and_false, and_true, false_or] at ha
        rcases ha with ha | ha
        · exact Option.some_ne_none q ha.1.1
        · have hqe : q = pm := Option.some.inj ha.1.1
          subst hqe
          simp [strands, hpm] at hx
          simp [hx] at ha
  -- the turn of the slid circle
  have hturn : (if c.upper d.slid = [] then qdim k (J (col d.slid)) else 1) *
        c.colouredTerm k (h.segmentColour_nextUpper J (Function.update col d.over β)) =
      pairsTerm k (c.stagePairs J sl tgt fun q _ => d.source hl q) [d.slidCoupon J hl col] ∧
    Contracts (fun x : (Option (Fin n) × Fin 3) × ι => J x.2)
      (pairsWords (c.stagePairs J sl tgt fun q _ => d.source hl q) ++ [d.slidTurn hl col]) := by
    rcases hv : c.upper d.slid with _ | ⟨x, V⟩
    · -- a loop
      have hstart : d.start hl = pm := by simp [start, hv, pm]
      have hsrc : (fun q (_ : Fin 3) => d.origin q) = fun q _ => d.source hl q := by
        funext q _
        simp [source, hv]
      have hQ : c.bundlePairs E₃ (renameEnd_stageBundle J _ _ _) =
          c.stagePairs J sl tgt fun q _ => d.source hl q := by
        rw [← hsrc]; rfl
      rw [hQ] at hT hC
      let a : TangleEnd ((Option (Fin n) × Fin 3) × ι) := (((some pm, 0), col d.slid), false)
      have hw : d.slidTurn hl col = [a, a.flip] := by
        simp [slidTurn, hstart, a, TangleEnd.flip, pm]
      let τ : 𝟙_ C ⟶ endsObject (fun x : (Option (Fin n) × Fin 3) × ι => J x.2) [a, a.flip] :=
        bundleVector _ [a.flip] [a] (eqToHom (by rfl))
      have hτ : d.slidCoupon J hl col = ⟨[a, a.flip], τ⟩ :=
        bundleBlock_congr rfl (show
          [(((some (d.start hl), (0 : Fin 3)), col d.slid), false)] = [a] by
          rw [hstart]) (eqToHom_heq_of_eq _ _ rfl)
      have hcup : HEq τ (StringNet.cupEnd id
          (renameEnd (fun x : (Option (Fin n) × Fin 3) × ι => J x.2) a)) :=
        StringNet.bundleVector_single a a.flip _ rfl
      have hC₂ : Contracts (fun x : (Option (Fin n) × Fin 3) × ι => J x.2)
          (pairsWords (c.stagePairs J sl tgt fun q _ => d.source hl q) ++ [d.slidTurn hl col]) := by
        obtain ⟨-, S, z, hS, hz⟩ := hC
        refine ⟨hn₂, S ++ [⟨[a, a.flip], StringNet.cupEnd _ a⟩], _, ?_,
          hz.append (Block.evaluates_turn k a)⟩
        rw [List.map_append, hw]
        exact hS.append_right _
      refine ⟨?_, hC₂⟩
      rw [if_pos rfl, hT, hτ]
      exact (StringNet.pairsTerm_turn a τ hcup (by simpa using hC) (by simpa [hw] using hn₂)).symm
    · -- the first crossing after the copy
      have hx : x ∈ c.upper d.slid := by simp [hv]
      have hxl : x ∉ c.upper d.over := fun hxj =>
        d.slid_ne_over ((h.existsUnique_upper x).unique hx hxj)
      have hox : d.origin x = some (d.start hl) := by
        have hp := h.nextUpper_symm_eq (A := []) hv
        simp [origin, hxl, hp, start, hv, List.getLast?_eq_getLast_of_ne_nil]
      have hsx : d.source hl x = some pm := by simp [source, hv, pm]
      have hne : ∀ q, q ≠ x → E₃ q = E₂ q := fun q hq => by
        funext b
        cases b <;> simp [E₃, E₂, oldBundle, stageBundle, sl, tgt, pm, source, hv, Ne.symm hq]
      let r : List (TangleEnd ((Option (Fin n) × Fin 3) × ι)) :=
        [(((some pm, 0), col d.slid), true)]
      have hr : E₂ x false = reverseEnds r := by
        simp [E₂, stageBundle, sl, strands, hxl, hsx, r, reverseEnds, TangleEnd.flip,
          h.upperCircle_eq_iff.2 hx]
      have hE₃ : E₃ x false = [(((some (d.start hl), 0), col d.slid), false)] := by
        simp [E₃, oldBundle, stageBundle, strands, hxl, hox, h.upperCircle_eq_iff.2 hx]
      have key := h.pairsTerm_bundle_rename k x false (E := E₂) (E' := E₃)
        (hE := renameEnd_stageBundle J _ _ _) (hE' := renameEnd_stageBundle J _ _ _) hne
        (by simp [E₃, E₂, oldBundle, stageBundle, sl, tgt, pm]) hr (by simp [r])
        (StringNet.endsObject_eq_of_colours (by
          simp [hE₃, r, reverseEnds, TangleEnd.flip, renameEnd]))
        (R := []) (by rw [List.map_nil, List.append_nil]; exact hC)
        (by rw [hE₃]; exact hn₂)
      rw [bundleBlock_congr (s' := [(((some (d.start hl), 0), col d.slid), false)]) rfl hE₃
        (eqToHom_heq_of_eq _ (by rfl) rfl)] at key
      rw [if_neg (by simp), one_mul, hT]
      refine ⟨key.1, ?_⟩
      have h' := key.2
      rw [hE₃] at h'
      exact h'
  -- the turn of the circle slid over
  let r : List (TangleEnd ((Option (Fin n) × Fin 3) × ι)) := [(((some pm, 2), β), false)]
  have hne : ∀ q, q ≠ pm → E₂ q = E q := fun q hq => by
    funext b
    cases b <;> simp [E, E₂, stageBundle, tgt, hq]
  have hr : E pm true = reverseEnds r := by
    simp [E, stageBundle, sl, strands, hpm, r, reverseEnds, TangleEnd.flip]
  have hE₂ : E₂ pm true = [(((none, 2), β), true)] := by
    simp [E₂, stageBundle, sl, strands, hpm, tgt]
  have key := h.pairsTerm_bundle_rename k pm true (E := E) (E' := E₂)
    (hE := renameEnd_stageBundle J _ _ _) (hE' := renameEnd_stageBundle J _ _ _) hne
    (by simp [E, E₂, stageBundle]) hr (by simp [r])
    (StringNet.endsObject_eq_of_colours (by
      simp [hE₂, r, reverseEnds, TangleEnd.flip, renameEnd]))
    (R := [d.slidCoupon J hl col]) hturn.2 (by rw [hE₂]; exact hn₁)
  rw [bundleBlock_congr (s' := [(((none, 2), β), true)]) rfl hE₂
    (eqToHom_heq_of_eq _ (by rfl) rfl)] at key
  refine ⟨hturn.1.trans key.1, ?_⟩
  have h' := key.2
  rw [hE₂] at h'
  exact h'

variable [Fintype ι] [DecidableEq ι]

include hl in
/-- Summed over the colour of the circle slid over, the two coloured terms agree. -/
theorem sum_qdim_mul_colouredTerm (hJ : IsCompleteSimpleFamily k J) (hc : c.IsPlanar)
    (h₁ : c₁.IsPlanar) :
    ∑ α, qdim k (J α) *
        c₁.colouredTerm k
          ((d.isSimple h).segmentColour_nextUpper J (Function.update col d.over α)) =
      ∑ β, qdim k (J β) * ((if c.upper d.slid = [] then qdim k (J (col d.slid)) else 1) *
        c.colouredTerm k (h.segmentColour_nextUpper J (Function.update col d.over β))) := by
  classical
  let b := fun α β => Module.finBasis k (J β ⟶ J α ⊗ J (col d.slid))
  let term := fun α β i => pairsTerm k (d.donePairs J h hl col β)
    [⟨d.joinedWord hl col β, d.joinedVector J hl col (b α β i) (StateSum.traceDual (b α β) i)⟩]
  have hcut : ∀ α, c₁.colouredTerm k
      ((d.isSimple h).segmentColour_nextUpper J (Function.update col d.over α)) =
        ∑ β, qdim k (J β) * ∑ i, term α β i := by
    intro α
    obtain ⟨e, hC⟩ := d.colouredTerm_slid_split J h hl col α k hJ h₁
    refine e.trans (Finset.sum_congr rfl fun β _ =>
      congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_))
    obtain ⟨e₁, hC₁⟩ := d.pairsTerm_passed J h hl col α β k (b α β i)
      (StateSum.traceDual (b α β) i) (hC β)
    exact e₁.trans (d.pairsTerm_join J h hl col α β k _ _ hC₁).1
  simp only [hcut, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  obtain ⟨hold, hC⟩ := d.colouredTerm_old_turns J h hl col β k hc
  rw [hold]
  have hn : (pairsWords (d.donePairs J h hl col β) ++ [d.joinedWord hl col β]).flatten.Nodup :=
    (d.pairsTerm_join J h hl col β β k 0 0 (d.pairsTerm_passed J h hl col β β k 0 0
      ((d.colouredTerm_slid_split J h hl col β k hJ h₁).2 β)).2).2.1
  calc
    _ = qdim k (J β) * ∑ α, qdim k (J α) * ∑ i, term α β i := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => mul_left_comm ..
    _ = qdim k (J β) * pairsTerm k (d.donePairs J h hl col β) [⟨d.joinedWord hl col β,
        ∑ α, qdim k (J α) • ∑ i,
          d.joinedVector J hl col (b α β i) (StateSum.traceDual (b α β) i)⟩] := by
      rw [StringNet.pairsTerm_sum_smul _ _ hn]
      refine congrArg _ (Finset.sum_congr rfl fun α _ => congrArg _ ?_)
      have e : ∑ i, d.joinedVector J hl col (b α β i) (StateSum.traceDual (b α β) i) =
          ∑ i, (1 : k) • d.joinedVector J hl col (b α β i) (StateSum.traceDual (b α β) i) := by
        simp
      rw [e, StringNet.pairsTerm_sum_smul _ _ hn]
      simp [term]
    _ = _ := by
      refine congrArg _ (StringNet.pairsTerm_congr fun A hA => ?_)
      let pm := (c.upper d.over).getLast hl
      let F := fun x : (Option (Fin n) × Fin 3) × ι => J x.2
      have habs : ∑ α, qdim k (J α) • ∑ i,
          d.joinedVector J hl col (b α β i) (StateSum.traceDual (b α β) i) =
          ((d.overCoupon J hl β).vector : 𝟙_ C ⟶ endsObject F ([(((none, 2), β), true)] ++
            ([] ++ [(((some pm, 2), β), false)]))) ≫
            padEnds F [(((none, 2), β), true)] [(((some pm, 2), β), false)] (s := [])
              (d.slidCoupon J hl col).vector :=
        StringNet.sum_qdim_smul_absorb J hJ β (col d.slid) (some pm, 1) (some pm, 0)
          (some (d.start hl), 0) (some pm, 2) (none, 2) fun α => b α β
      have hf : Block.Fills [d.slidCoupon J hl col, d.overCoupon J hl β]
          (⟨d.joinedWord hl col β, ∑ α, qdim k (J α) • ∑ i,
            d.joinedVector J hl col (b α β i) (StateSum.traceDual (b α β) i)⟩ : Block F) := by
        rw [habs]
        exact Block.fills_apply_turn k [(((none, 2), β), true)] [(((some pm, 2), β), false)]
          (d.overCoupon J hl β).vector (d.slidCoupon J hl col).vector
      refine ((StringNet.scalarValue_perm k (List.Perm.append_left A (List.Perm.swap _ _ _))).trans
        (StringNet.scalarValue_of_fills k hf ?_ ?_)).symm
      · obtain ⟨-, hcr⟩ := d.pairsTerm_join J h hl col β β k 0 0
          (d.pairsTerm_passed J h hl col β β k 0 0
            ((d.colouredTerm_slid_split J h hl col β k hJ h₁).2 β)).2
        exact hcr.perm (by rw [List.map_append]; exact (hA.append_right _).symm)
      · refine (StringNet.darts_perm_of_map_word ?_).nodup_iff.2 hC.1
        rw [List.map_append]
        exact hA.append (List.Perm.swap _ _ _)

end Canon.CrossingCode.SlideUpperData
