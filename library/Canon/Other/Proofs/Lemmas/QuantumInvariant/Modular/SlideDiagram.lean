import Canon.Other.Proofs.Lemmas.Braid.BlockCable.Visits
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedClosure
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Block.CablePicture
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ClosedWord
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.SlideColouring

/-!
# The slide identity for diagrams of closed braids

For a labelled closed braid with a positive crossing of `i` over `j`, the component `j` doubled
and one letter of the grid of that crossing left out: over the colourings, with the dimensions as
weights, the diagram of the braid is that of the cable times the twist of the colour of `i`.

## Main results

* `Canon.BraidLine.sum_qdim_mul_eval_slide`
-/

open CategoryTheory MonoidalCategory

namespace Canon.BraidLine

open SlicedTangle BraidWord BraidGroup CableFormula

universe w v u i

section Words

variable {n : ℕ} {κ κ' : Type*}

theorem upEnds_eq_map (c : Fin n → κ) : upEnds c = (List.ofFn c).map (·, true) := by
  rw [upEnds_eq_ofFn, List.map_ofFn]
  rfl

theorem upEnd_injective : Function.Injective fun a : κ => (a, true) :=
  fun _ _ h => congrArg Prod.fst h

theorem top_ofFn_natLetters (c : Fin (n + 1) → κ) (w : BraidWord (n + 1)) :
    top (List.ofFn c) (natLetters w) = List.ofFn (topColours c w) := by
  refine List.map_injective_iff.2 upEnd_injective ?_
  rw [← top_map, ← upEnds_eq_map, ← upEnds_eq_map, top_natLetters]

theorem swapAt_ofFn (c : Fin (n + 1) → κ) (p : Fin n) :
    swapAt (List.ofFn c) p = List.ofFn (coloursAbove c p) :=
  top_ofFn_natLetters c [(p, true)]

/-- The letters of blocks of a word are the word of blocks on the line of its colours. -/
theorem blockWordLetters_eq_blockWord (B : κ → List (TangleEnd κ')) :
    ∀ (w : BraidWord (n + 1)) (c : Fin (n + 1) → κ),
      blockWordLetters B c w = blockWord B (List.ofFn c) (natLetters w)
  | [], _ => rfl
  | (p, o) :: w, c => by
    show letterGrid B c (p, o) ++ blockWordLetters B (coloursAbove c p) w =
      blockWord B (List.ofFn c) (((p : ℕ), o) :: natLetters w)
    rw [blockWord, blockWordLetters_eq_blockWord B w, swapAt_ofFn]
    refine congrArg (· ++ _) ?_
    have h₀ : ((upEnds c).take p).flatMap (fun x => B x.1) = ((List.ofFn c).take p).flatMap B := by
      rw [upEnds_eq_map, ← List.map_take, List.flatMap_map]
    have h₁ : ((List.ofFn c).map fun a => (B a).length).getD (p + 1) 0 = (B (c p.succ)).length := by
      simp [List.getD_eq_getElem?_getD, -List.ofFn_succ]
      try rfl
    have h₂ : ((List.ofFn c).map fun a => (B a).length).getD p 0 = (B (c p.castSucc)).length := by
      simp [List.getD_eq_getElem?_getD, -List.ofFn_succ,
        show (p : ℕ) < n + 1 by omega]
      try rfl
    rw [letterGrid, h₀, h₁, h₂]

/-- Where a word read from the other side carries a place, counted from there. -/
theorem posPerm_natLetters_rev : ∀ (w : BraidWord (n + 1)) (q : Fin (n + 1)),
    posPerm (natLetters (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)))
        (toPerm (ofWord w) q).rev = q.rev
  | [], q => by
    rw [show ofWord ([] : BraidWord (n + 1)) = 1 from ofWord_nil, map_one]
    rfl
  | (e, o) :: w, q => by
    rw [toPerm_ofWord_cons, Equiv.Perm.mul_apply]
    show (posPerm (natLetters (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1))) *
      Equiv.swap (e.rev : ℕ) (e.rev + 1)) _ = _
    rw [Equiv.Perm.mul_apply]
    refine Eq.trans (congrArg _ ?_) (posPerm_natLetters_rev w q)
    have := e.isLt
    simp only [Equiv.swap_apply_def, Fin.ext_iff, left, right, apply_ite Fin.rev,
      apply_ite Fin.val, Fin.val_rev]
    split_ifs <;> omega

theorem posPerm_inv_pow_rev (w : BraidWord (n + 1)) : ∀ (k : ℕ) (q : Fin (n + 1)),
    ((posPerm (natLetters (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1))))⁻¹ ^ k)
        (q.rev : ℕ) = ((toPerm (ofWord w) ^ k) q).rev
  | 0, _ => rfl
  | k + 1, q => by
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      posPerm_inv_pow_rev w k q, Equiv.Perm.inv_eq_iff_eq, posPerm_natLetters_rev]

/-- A function on a line of blocks read off as the line of blocks. -/
theorem ofFn_eq_flatMap {ι : Type*} {N : ℕ} (f : Fin n → ι) (s : Fin n → ℕ) (b : ι → List κ)
    (hs : ∀ p, (b (f p)).length = s p) (hN : ∑ p, s p = N) (g : Fin N → κ)
    (hg : ∀ (P : Fin N) p k, k < s p → (P : ℕ) = blockStart s p + k →
      (b (f p))[k]? = some (g P)) :
    List.ofFn g = (List.ofFn f).flatMap b := by
  subst hN
  refine List.ext_getElem? fun P => ?_
  rcases lt_or_ge P (∑ p, s p) with hP | hP
  swap
  · rw [List.getElem?_eq_none (by simpa using hP), List.getElem?_eq_none]
    rw [List.length_flatMap, List.map_ofFn, List.sum_ofFn]
    simpa [hs] using hP
  obtain ⟨p, k, hk, hpk⟩ : ∃ p k, k < s p ∧ P = blockStart s p + k :=
    ⟨_, _, (finSigmaFinEquiv.symm ⟨P, hP⟩).2.isLt, eq_blockStart_add s ⟨P, hP⟩⟩
  have hlen : (((List.ofFn f).take p).flatMap b).length = blockStart s p := by
    rw [List.length_flatMap, List.map_take, List.map_ofFn, List.sum_take_ofFn, blockStart]
    refine Finset.sum_congr ?_ fun q _ => hs q
    ext q
    simp
  have hsplit : (List.ofFn f).flatMap b = ((List.ofFn f).take p).flatMap b ++
      (b (f p) ++ ((List.ofFn f).drop (p + 1)).flatMap b) := by
    conv_lhs => rw [← List.take_append_drop p (List.ofFn f)]
    rw [List.flatMap_append, List.drop_eq_getElem_cons (by simp), List.flatMap_cons]
    simp
  rw [hsplit, hpk, List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [hs]; exact hk), hg ⟨P, hP⟩ p k hk hpk]
  simp [← hpk, hP]

theorem ofFn_reverse_flatMap {ι : Type*} (f : Fin n → ι) (b : ι → List κ) :
    ((List.ofFn f).flatMap b).reverse =
      (List.ofFn (f ∘ Fin.rev)).flatMap fun x => (b x).reverse := by
  rw [ofFn_comp_rev, List.reverse_flatMap]
  rfl

end Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

open StateSum
open RibbonCategory (twist)

/-- A closed word evaluates to its closed trace. -/
theorem endScalar_eval_closeUp {κ : Type} (F : κ → C) {n : ℕ} (c : Fin (n + 1) → κ)
    (w : BraidWord (n + 1)) (h : topColours c w = c)
    (h₁ : top (upEnds c) (natLetters w) = upEnds c) :
    endScalar k (X := 𝟙_ C) ((closeUp (cutClosure (Coupon := SlicedTangle.NoCoupon κ) c w h)).eval F
      (noCouponMap F)) = closedTrace k (endObject F) h₁ :=
  congrArg (fun g : 𝟙_ C ⟶ 𝟙_ C => endScalar k g) (eval_closeUp_cutClosure F c w h)

variable {ι : Type i} [Fintype ι] [DecidableEq ι] {J : ι → C}

/-- **The slide identity for diagrams.** The colour of the component `j` slid over is weighted by
its dimension, the others by any function that does not see it. -/
theorem sum_qdim_mul_eval_slide (hJ : IsCompleteSimpleFamily k J) {θ : ι → k}
    (hθ : ∀ s, (twist (J s)).hom = θ s • 𝟙 (J s)) {m n N : ℕ} (f : Fin (n + 1) → Fin m)
    (u w : BraidWord (n + 1)) (e : Fin (n + 1 - 1)) {i j : Fin m} (hij : i ≠ j)
    (W : (Fin m → ι) → k) (hW : ∀ ψ t, W (Function.update ψ j t) = W ψ)
    (h : topColours (f ∘ Fin.rev) ((u ++ (e, true) :: w : BraidWord (n + 1)).map
      (Prod.map Fin.rev _root_.id)) = f ∘ Fin.rev)
    (hcyc : ∀ p q, f p = j → f q = j →
      (toPerm (ofWord (u ++ (e, true) :: w : BraidWord (n + 1)))).SameCycle p q)
    (hl : f (toPerm (ofWord u) (left e)) = j) (hr : f (toPerm (ofWord u) (right e)) = i)
    (s : Fin (n + 1) → ℕ) (hs : ∀ p, s p = if f p = j then 2 else 1) (hN : ∑ p, s p = N + 1)
    {d : ℕ} (hd : d = 0 ∨ d = 1) (g : Fin (N + 1) → Fin m)
    (hg : ∀ (P : Fin (N + 1)) p a, a < s p → (P : ℕ) = blockStart s p + a →
      g P = if f p = j ∧ a + d = 1 then i else f p) :
    ∃ h' : topColours (g ∘ Fin.rev) ((toWord (N + 1) (blockLetters u s ++
        ((blockGrid (s ∘ toPerm (ofWord u)) (e, true)).eraseIdx d ++ blockLetters w
          (s ∘ toPerm (ofWord u) ∘ Equiv.swap (left e) (right e))))).map
            (Prod.map Fin.rev _root_.id)) = g ∘ Fin.rev,
      ∑ ψ : Fin m → ι, qdim k (J (ψ j)) * W ψ * endScalar k (X := 𝟙_ C)
          ((closeUp (cutClosure (Coupon := SlicedTangle.NoCoupon (Fin m)) (f ∘ Fin.rev) _ h)).eval
            (fun l => J (ψ l)) (noCouponMap fun l => J (ψ l))) =
        ∑ ψ : Fin m → ι, qdim k (J (ψ j)) * W ψ * θ (ψ i) * endScalar k (X := 𝟙_ C)
          ((closeUp (cutClosure (Coupon := SlicedTangle.NoCoupon (Fin m)) (g ∘ Fin.rev) _ h')).eval
            (fun l => J (ψ l)) (noCouponMap fun l => J (ψ l))) := by
  set πu := toPerm (ofWord u) with hπu
  -- the two sides of the word, read from the other side
  let c₀ : Fin (n + 1) → Fin m := f ∘ Fin.rev
  let u' : BraidWord (n + 1) := u.map (Prod.map Fin.rev _root_.id)
  let w' : BraidWord (n + 1) := w.map (Prod.map Fin.rev _root_.id)
  let c₁ := topColours c₀ u'
  have hc₁ : ∀ q, c₁ q.rev = f (πu q) := fun q => by
    show topColours c₀ u' q.rev = _
    rw [topColours_map_rev]
    simp [c₀, hπu]
  have hcl : (e.rev : Fin n).succ = (left e).rev := Fin.ext (by
    have := e.isLt
    simp [left]
    omega)
  have hcr : (e.rev : Fin n).castSucc = (right e).rev := Fin.ext (by simp [right])
  -- the lines
  let L₀ := List.ofFn c₀
  let L₁ := List.ofFn c₁
  obtain ⟨l, a₁, b₁, r, hL, hlen⟩ := exists_split L₁ (e.rev : ℕ) (by
    have := e.isLt
    simp [L₁]
    omega)
  have hget : L₁[(e.rev : ℕ)]? = some i ∧ L₁[(e.rev : ℕ) + 1]? = some j := by
    constructor
    · show (List.ofFn c₁)[((e.rev : Fin n).castSucc : ℕ)]? = _
      rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn, ← hr, ← hc₁, ← hcr]
      rfl
    · show (List.ofFn c₁)[((e.rev : Fin n).succ : ℕ)]? = _
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_ofFn, ← hl, ← hc₁, ← hcl]
      rfl
  rw [hL, ← hlen] at hget
  simp at hget
  obtain ⟨rfl, rfl⟩ := hget
  -- the components other than `b₁`
  let E : Option {x // x ≠ b₁} ≃ Fin m := Equiv.optionSubtypeNe b₁
  let a : {x // x ≠ b₁} := ⟨a₁, hij⟩
  have hEa : E.symm a₁ = some a := E.symm_apply_eq.2 rfl
  have hEb : E.symm b₁ = none := E.symm_apply_eq.2 rfl
  let dd : Bool := d == 1
  let B : Fin m → List (TangleEnd (Fin m)) := fun x => slideEnds E a dd (E.symm x)
  have hBE : (fun x => B (E x)) = slideEnds E a dd := funext fun x => by simp [B]
  have hBlen : ∀ x, (B x).length = if x = b₁ then 2 else 1 := by
    intro x
    obtain ⟨y, rfl⟩ := E.surjective x
    rcases y with _ | y
    · cases hdd : dd <;> simp [B, hdd, slideEnds, E]
    · cases hdd : dd <;> simp [B, hdd, slideEnds, E, y.2]
  let U := natLetters u'
  let V := natLetters w'
  have hU : ∀ y ∈ U, y.1 + 1 < L₀.length := fun y hy => by
    have := add_two_le_of_mem_natLetters hy
    simp [L₀]
    omega
  have hV : ∀ y ∈ V, y.1 + 1 < n + 1 := fun y hy => by
    have := add_two_le_of_mem_natLetters hy
    omega
  have htopU : top L₀ U = L₁ := top_ofFn_natLetters c₀ u'
  have hw : natLetters ((u ++ (e, true) :: w : BraidWord (n + 1)).map
      (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) = U ++ (l.length, true) :: V := by
    simp [U, V, u', w', natLetters, hlen]
  have htop₀ : top L₀ (U ++ (l.length, true) :: V) = L₀ := by
    rw [← hw, top_ofFn_natLetters, h]
  have hrot : top (l ++ b₁ :: a₁ :: r) (V ++ U) = l ++ a₁ :: b₁ :: r := by
    have h₀ := htop₀
    rw [top_append, htopU, hL, top, swapAt_split] at h₀
    rw [top_append, h₀, htopU, hL]
  have hlenL : (l ++ b₁ :: a₁ :: r).length = n + 1 := by
    have := congrArg List.length hL
    simp [L₁] at this
    simp
    omega
  -- the cable word
  set s₁ := s ∘ πu with hs₁
  set cv := blockLetters u s ++ ((blockGrid s₁ (e, true)).eraseIdx d ++
    blockLetters w (s ∘ πu ∘ Equiv.swap (left e) (right e))) with hcv
  have hsum₁ : ∑ p, s₁ p = N + 1 := (Equiv.sum_comp πu s).trans hN
  have hle : ∀ y ∈ cv, y.1 + 2 ≤ N + 1 := by
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hN ▸ add_two_le_of_mem_blockLetters hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hsum₁ ▸ add_two_le_of_mem_blockGrid (List.mem_of_mem_eraseIdx hy)
    · refine (add_two_le_of_mem_blockLetters hy).trans ?_
      exact ((sum_comp_swap s₁ e).trans hsum₁).le
  have hblocks : natLetters ((toWord (N + 1) cv).map (Prod.map Fin.rev _root_.id) :
      BraidWord (N + 1)) = blockWord B L₀ U ++ (shift (l.flatMap B).length [slideLetter dd] ++
        blockWord B (l ++ b₁ :: a₁ :: r) V) := by
    have h₁ := map_rev_natLetters (toWord (N + 1) cv)
    rw [natLetters_toWord hle] at h₁
    refine Eq.trans ?_ (h₁.trans ?_)
    · simp [natLetters, Function.comp_def]
    have hw₁ := blockLetters_map_rev B u s c₀ fun p => by simp [hBlen, hs, c₀]
    have hw₂ := blockLetters_map_rev B ([(e, true)] : BraidWord (n + 1)) s₁ c₁ fun p => by
      simp [hBlen, hs, hs₁, hc₁]
    have hw₃ := blockLetters_map_rev B w (s ∘ πu ∘ Equiv.swap (left e) (right e))
      (coloursAbove c₁ e.rev) fun p => by
        rw [coloursAbove_rev, hc₁]
        simp [hBlen, hs]
    rw [hN] at hw₁
    rw [hsum₁] at hw₂
    rw [show ∑ p, (s ∘ πu ∘ Equiv.swap (left e) (right e)) p = N + 1 from
      (sum_comp_swap s₁ e).trans hsum₁] at hw₃
    rw [blockLetters_cons, blockLetters_nil, List.append_nil] at hw₂
    rw [hcv, List.map_append, List.map_append, ← List.eraseIdx_map, hw₁, hw₂, hw₃,
      blockWordLetters_eq_blockWord, blockWordLetters_eq_blockWord,
      blockWordLetters_eq_blockWord, ← swapAt_ofFn]
    refine congrArg (fun z : List (ℕ × Bool) => blockWord B L₀ U ++ z) ?_
    show (blockWord B L₁ [((e.rev : ℕ), true)]).eraseIdx d ++
      blockWord B (swapAt L₁ (e.rev : ℕ)) V = _
    rw [hL, ← hlen, swapAt_split]
    refine congrArg (fun z : List (ℕ × Bool) => z ++ blockWord B (l ++ b₁ :: a₁ :: r) V) ?_
    have hlenA : (B a₁).length = 1 := by rw [hBlen, if_neg hij]
    have hlenB : (B b₁).length = 2 := by rw [hBlen, if_pos rfl]
    rw [blockWord, blockWord, List.append_nil, shift, shift, List.eraseIdx_map,
      List.take_left]
    refine congrArg (List.map _) ?_
    simp only [List.map_append, List.map_cons, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]
    simp [hlenA, hlenB]
    rcases hd with rfl | rfl <;> rfl
  have hends : upEnds (g ∘ Fin.rev) = L₀.flatMap B := by
    have h₁ : (List.ofFn g).map (·, true) = (List.ofFn f).flatMap fun x => (B x).reverse := by
      rw [List.map_ofFn]
      refine ofFn_eq_flatMap f s (fun x => (B x).reverse) (fun p => by simp [hBlen, hs]) hN _
        fun P p q hq hP => ?_
      rw [Function.comp_apply, hg P p q hq hP]
      rw [hs] at hq
      obtain ⟨y, hy⟩ := E.surjective (f p)
      rcases y with _ | y
      · have hf : f p = b₁ := hy.symm
        rw [if_pos hf] at hq
        rcases hd with rfl | rfl <;> interval_cases q <;>
          simp [B, hf, dd, slideEnds, E, a]
      · have hf : f p = y := hy.symm
        rw [if_neg (hf ▸ y.2)] at hq
        obtain rfl : q = 0 := by omega
        cases hdd : dd <;> simp [B, hdd, slideEnds, E, hf ▸ y.2]
    rw [upEnds_eq_map, ofFn_comp_rev, List.map_reverse, h₁, ofFn_reverse_flatMap]
    simp [L₀, c₀]
  -- the labels above the cable
  set X := shift (l.flatMap B).length [slideLetter dd] with hX
  have e₂ : top (L₁.flatMap B) X = (l ++ b₁ :: a₁ :: r).flatMap B := by
    have hBp : ∀ y ∈ [slideLetter dd], y.1 + 1 < (B a₁ ++ B b₁).length := by
      simp [hBlen, hij, slideLetter]
      cases dd <;> simp
    rw [hL, List.flatMap_append, hX, top_shift, List.flatMap_append, List.flatMap_cons,
      List.flatMap_cons, ← List.append_assoc, top_append_right _ _ _ hBp]
    simp [B, hEa, hEb, top_slideLetter]
  have hVU : ∀ y ∈ V ++ U, y.1 + 1 < (l ++ b₁ :: a₁ :: r).length := fun y hy => by
    rcases List.mem_append.1 hy with hy | hy
    · exact hlenL ▸ hV y hy
    · simpa [hlenL, L₀] using hU y hy
  have hVtop : top (l ++ b₁ :: a₁ :: r) V = L₀ := by
    have h₀ := htop₀
    rwa [top_append, htopU, hL, top, swapAt_split] at h₀
  have Fun : Fin m → C := fun _ => 𝟙_ C
  have htopc : top (L₀.flatMap B) (blockWord B L₀ U ++ (X ++
      blockWord B (l ++ b₁ :: a₁ :: r) V)) = L₀.flatMap B := by
    rw [top_append, top_blockWord Fun B hU, htopU, top_append, e₂,
      top_blockWord Fun B (fun y hy => hlenL ▸ hV y hy), hVtop]
  have h' : topColours (g ∘ Fin.rev) ((toWord (N + 1) cv).map (Prod.map Fin.rev _root_.id)) =
      g ∘ Fin.rev := by
    have h₁ := top_natLetters ((toWord (N + 1) cv).map (Prod.map Fin.rev _root_.id)) (g ∘ Fin.rev)
    rw [hblocks, hends, htopc, ← hends, upEnds_eq_map, upEnds_eq_map] at h₁
    exact List.ofFn_injective ((List.map_injective_iff.2 upEnd_injective) h₁.symm)
  refine ⟨h', ?_⟩
  -- both sides at the crossing
  let l' := l.map E.symm
  let r' := r.map E.symm
  have hlift : ∀ (x y : Fin m), (l ++ x :: y :: r).map E.symm = l' ++ E.symm x :: E.symm y :: r' :=
    fun x y => by simp [l', r']
  have htop' : top (l' ++ none :: some a :: r') (V ++ U) = l' ++ some a :: none :: r' := by
    rw [← hEa, ← hEb, ← hlift, ← hlift, top_map, hrot]
  have hback : (l' ++ some a :: none :: r').map E = L₁ := by
    rw [hL, ← hEa, ← hEb, ← hlift, List.map_map]
    simp
  have h₁ : top ((l' ++ some a :: none :: r').map E) ((l'.length, true) :: (V ++ U)) =
      (l' ++ some a :: none :: r').map E := by
    rw [hback, hL, List.length_map, top, swapAt_split, hrot]
  have hflat : ∀ L : List (Option {x // x ≠ b₁}), L.flatMap (slideEnds E a dd) =
      (L.map E).flatMap B := fun L => by rw [List.flatMap_map, hBE]
  have hbw : ∀ L (v : List (ℕ × Bool)),
      blockWord (slideEnds E a dd) L v = blockWord B (L.map E) v := fun L v => by
    rw [blockWord_map, hBE]
  have hswap : (l' ++ none :: some a :: r').map E = l ++ b₁ :: a₁ :: r := by
    rw [← hEa, ← hEb, ← hlift, List.map_map]
    simp
  have hbl : (l'.flatMap (slideEnds E a dd)).length = (l.flatMap B).length := by
    rw [hflat, show l'.map E = l by simp [l', List.map_map]]
  have h₂ : top ((l' ++ some a :: none :: r').flatMap (slideEnds E a dd))
      (shift (l'.flatMap (slideEnds E a dd)).length [slideLetter dd] ++
        blockWord (slideEnds E a dd) (l' ++ none :: some a :: r') (V ++ U)) =
      (l' ++ some a :: none :: r').flatMap (slideEnds E a dd) := by
    rw [hflat, hback, hbl, hbw, hswap, top_append, e₂, top_blockWord Fun B hVU, hrot, ← hL]
  have hslide := sum_qdim_mul_closedTrace_slide hJ hθ
    (fun φ => W fun x => (E.symm x).elim (φ a) φ) E a dd
    (l := l') (r := r') (v := V ++ U) (by
      intro y hy
      simpa [l', r'] using hVU y hy) htop' (fun q hq => by
      have hq' : L₁[q]? = some b₁ := by
        rw [← hback, List.getElem?_map, hq]
        rfl
      obtain ⟨hqn, hq''⟩ := List.getElem?_eq_some_iff.1 hq'
      rw [List.length_ofFn] at hqn
      set Q := (⟨q, hqn⟩ : Fin (n + 1)).rev with hQ
      have hfQ : f (πu Q) = b₁ := by
        rw [← hc₁, hQ, Fin.rev_rev, ← hq'', List.getElem_ofFn]
      have hσ : toPerm (ofWord ((e, true) :: (w ++ u : BraidWord (n + 1)) :
          BraidWord (n + 1))) = πu⁻¹ * toPerm (ofWord (u ++ (e, true) :: w :
            BraidWord (n + 1))) * πu := by
        rw [toPerm_ofWord_cons, ofWord_append, ofWord_append, map_mul, map_mul,
          toPerm_ofWord_cons, ← hπu]
        group
      have hsc := (hcyc _ _ hl hfQ)
      replace hsc := (Equiv.Perm.sameCycle_conj (g := πu⁻¹) (x := left e) (y := Q)).2
        (by simpa using hsc)
      rw [inv_inv, ← hσ] at hsc
      obtain ⟨t, -, ht⟩ := hsc.exists_pow_eq'
      refine ⟨t, ?_⟩
      have := posPerm_inv_pow_rev ((e, true) :: (w ++ u : BraidWord (n + 1))) t (left e)
      rw [ht, hQ, Fin.rev_rev, ← hcl] at this
      simpa [natLetters, posPerm, V, U, u', w', l', hlen, List.map_append] using this) h₁ h₂
  have hweight : ∀ ψ : Fin m → ι, qdim k (J (ψ (E none))) *
      W (fun x => (E.symm x).elim (ψ (E (some a))) fun b => ψ (E (some b))) =
        qdim k (J (ψ b₁)) * W ψ := fun ψ => by
    refine congrArg₂ (· * ·) rfl (Eq.trans (congrArg W (funext fun x => ?_)) (hW ψ (ψ a₁)))
    obtain ⟨_ | y, rfl⟩ := E.surjective x
    · simp [E, a]
    · simp [E, y.2, Function.update_of_ne y.2]
  refine Eq.trans ?_ (hslide.trans ?_)
  · refine Finset.sum_congr rfl fun ψ _ => congrArg₂ (· * ·) (hweight ψ).symm ?_
    have hup : top (upEnds c₀) (natLetters ((u ++ (e, true) :: w : BraidWord (n + 1)).map
        (Prod.map Fin.rev _root_.id) : BraidWord (n + 1))) = upEnds c₀ := by
      rw [top_natLetters, h]
    rw [endScalar_eval_closeUp _ _ _ h hup,
      closedTrace_congr rfl (upEnds_eq_map c₀) hw hup (by rw [top_map, htop₀]),
      closedTrace_map _ (·, true) htop₀ _]
    have hr₁ : top (top L₀ U) (((l.length, true) :: V) ++ U) = top L₀ U := by
      rw [htopU, hL, List.cons_append, top, swapAt_split, hrot]
    refine (closedTrace_rotate _ htop₀ hr₁).trans ?_
    exact closedTrace_congr rfl (htopU.trans hback.symm) (by simp [l']) _ _
  · refine Finset.sum_congr rfl fun ψ _ =>
      congrArg₂ (· * ·) (congrArg₂ (· * ·) (hweight ψ) rfl) ?_
    have hup : top (upEnds (g ∘ Fin.rev)) (natLetters ((toWord (N + 1) cv).map
        (Prod.map Fin.rev _root_.id) : BraidWord (N + 1))) = upEnds (g ∘ Fin.rev) := by
      rw [top_natLetters, h']
    rw [endScalar_eval_closeUp _ _ _ h' hup, closedTrace_congr rfl hends hblocks hup htopc]
    have hmid : top (top (L₀.flatMap B) (blockWord B L₀ U))
        ((X ++ blockWord B (l ++ b₁ :: a₁ :: r) V) ++ blockWord B L₀ U) =
          top (L₀.flatMap B) (blockWord B L₀ U) := by
      rw [top_append, ← top_append _ (blockWord B L₀ U), htopc]
    refine Eq.trans ?_ (closedTrace_rotate _ htopc hmid).symm
    refine closedTrace_congr rfl ?_ ?_ _ _
    · rw [hflat, hback, top_blockWord Fun B hU, htopU]
    · rw [hbl, hbw, hswap, blockWord_append, hVtop, List.append_assoc]

end Canon.BraidLine
