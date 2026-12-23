import Canon.Other.Proofs.Lemmas.Braid.Word.NatLetters
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.SurgeryPlaces
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.LineComposite
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.StateTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.SlideDiagram

/-!
# States of a closed braid as colours of its pieces

The states on a closed braid return above the word exactly when the state of each strand at the
bottom is the new state given at the tunnel where its piece begins. So a sum over the states below
the word has one term for each choice of a state at every letter.

## Main results

* `Canon.BraidSurgery.stateTop_eq_iff`: when the states return.
* `Canon.BraidSurgery.sum_dite_top_stateMoves`: the sum over the states below the word.
* `Canon.BraidSurgery.stateLine_move`: the marked lines between the letters.
-/

namespace Canon.InducedLine

open CategoryTheory

universe w

variable {ι : Type w}

/-- The states after a crossing: the strand over gets the new state, the others keep theirs. -/
theorem stateStep_apply : ∀ (i : ℕ) (o : Bool) (j : ι) (P : ℕ → ι) (q : ℕ),
    stateStep i o j P q =
      if q = bif o then i + 1 else i then j else P (Equiv.swap i (i + 1) q)
  | 0, o, j, P, 0 => by cases o <;> simp [stateStep]
  | 0, o, j, P, 1 => by cases o <;> simp [stateStep]
  | 0, o, j, P, q + 2 => by
    cases o <;>
      simp [stateStep, Equiv.swap_apply_of_ne_of_ne (show q + 2 ≠ 0 by omega)
        (show q + 2 ≠ 1 by omega)]
  | i + 1, o, j, P, 0 => by
    cases o <;>
      simp [stateStep, Equiv.swap_apply_of_ne_of_ne (show 0 ≠ i + 1 by omega)
        (show 0 ≠ i + 1 + 1 by omega)]
  | i + 1, o, j, P, q + 1 => by
    rw [stateStep, stateStep_apply i o j _ q,
      show Equiv.swap i (i + 1) q + 1 = Equiv.swap (i + 1) (i + 1 + 1) (q + 1) from
        Function.Injective.swap_apply (f := fun x => x + 1) (fun _ _ h => Nat.succ_injective h)
          i (i + 1) q |>.symm]
    cases o <;> simp

/-- States that start at `P` and change as a word says end in `stateTop`. -/
theorem stateTop_eq : ∀ (v : List (ℕ × Bool)) (P : ℕ → ι) (j : Fin v.length → ι)
    (R : ℕ → ℕ → ι), R 0 = P →
    (∀ t : Fin v.length, R (t + 1) = stateStep v[t].1 v[t].2 (j t) (R t)) →
    stateTop v P j = R v.length
  | [], _, _, _, h, _ => h.symm
  | x :: v, P, j, R, h, hR => by
    refine stateTop_eq v _ (Fin.tail j) (fun t => R (t + 1)) ?_ fun t => hR t.succ
    rw [← h]
    exact hR ⟨0, Nat.succ_pos _⟩

end Canon.InducedLine

namespace Canon.BraidSurgery

open InducedLine CableFormula

universe w

variable {n m : ℕ} {v : BraidWord (n + 1)} {ι : Type w} (hT : EveryStrandOver v)
include hT

/-- States that change only at tunnels, to the new states there, are those of the pieces. -/
theorem eq_comp_pieceAt {S : Place v → ι} {j : Fin v.length → ι}
    (hS : ∀ x, S (flow v x) = if isTunnel v x then j x.1 else S x) (x : Place v) :
    S x = j (pieceAt v x) := by
  suffices ∀ t, ∀ i ≤ pieceLength v t, S (placeAfter v t i) = j t by
    obtain ⟨i, hi, he⟩ := exists_placeAfter_eq hT x
    rw [← this _ i hi, he]
  intro t i hi
  induction i with
  | zero => rw [placeAfter, Function.iterate_one, hS, if_pos (isTunnel_iff.2 rfl)]
  | succ i ih =>
    rw [placeAfter_succ, hS, if_neg (not_isTunnel_placeAfter hi), ih (Nat.le_of_succ_le hi)]

/-- **The states return above a closed braid exactly when the state of each strand at the bottom
is that given at the tunnel where its piece begins.** -/
theorem stateTop_eq_iff (h0 : 0 < v.length) (P : ℕ → ι)
    (j : Fin (natLetters v).length → ι) :
    (∀ q < n + 1, stateTop (natLetters v) P j q = P q) ↔
      ∀ q : Fin (n + 1), P q =
        j (Fin.cast (by simp [natLetters]) (pieceAt v (⟨0, h0⟩, q))) := by
  have hlen : v.length = (natLetters v).length := by simp [natLetters]
  let R : ℕ → ℕ → ι := fun t => t.rec P fun t r =>
    if h : t < (natLetters v).length then
      stateStep (natLetters v)[t].1 (natLetters v)[t].2 (j ⟨t, h⟩) r
    else r
  have hR : ∀ t : Fin (natLetters v).length,
      R (t + 1) = stateStep (natLetters v)[t].1 (natLetters v)[t].2 (j t) (R t) :=
    fun t => dif_pos t.isLt
  rw [stateTop_eq _ P j R rfl hR,
    show R (natLetters v).length = R v.length from congrArg R hlen.symm]
  set j' : Fin v.length → ι := fun t => j (Fin.cast hlen t)
  have hstep : ∀ (t : Fin v.length) (q : Fin (n + 1)), R (t + 1) (exchange v t q : Fin (n + 1)) =
      if isTunnel v (t, q) then j' t else R t q := by
    intro t q
    refine (congrFun (hR (Fin.cast hlen t)) _).trans ?_
    rw [stateStep_apply]
    obtain ⟨⟨p, o⟩, hp⟩ : ∃ a, v.get t = a := ⟨_, rfl⟩
    have hp' : v[(t : ℕ)] = (p, o) := hp
    have hl : (natLetters v)[(Fin.cast hlen t)] = ((p : ℕ), o) := by
      exact (List.getElem_map (Prod.map Fin.val id)).trans (congrArg (Prod.map Fin.val id) hp')
    rw [hl]
    have hsw : Equiv.swap (p : ℕ) (p + 1) ((exchange v t q : Fin (n + 1)) : ℕ) = (q : ℕ) := by
      have := Fin.val_injective.swap_apply p.castSucc p.succ (exchange v t q)
      rw [Fin.val_castSucc, Fin.val_succ] at this
      rw [this, exchange, hp, Equiv.swap_apply_self]
    have hiff : ((exchange v t q : Fin (n + 1)) : ℕ) = (bif o then (p : ℕ) + 1 else p) ↔
        q = overPos v t := by
      rw [show (bif o then (p : ℕ) + 1 else (p : ℕ)) = ((bif o then p.succ else p.castSucc :
        Fin (n + 1)) : ℕ) by cases o <;> rfl, Fin.val_inj, exchange, hp, overPos, hp,
        Equiv.swap_apply_eq_iff]
      cases o <;> simp
    simp only [hsw, hiff, isTunnel_iff]
    rfl
  constructor
  · intro hret q
    refine eq_comp_pieceAt hT (S := fun x => R x.1 x.2) (j := j') (fun x => ?_) (⟨0, h0⟩, q)
    obtain ⟨t, q⟩ := x
    rw [← hstep t q]
    show R (finRotate _ t : Fin v.length) (exchange v t q : Fin (n + 1)) = _
    have := t.neZero
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    rcases lt_or_eq_of_le (show (t : ℕ) + 1 ≤ v.length from t.isLt) with ht | ht
    · rw [Nat.mod_eq_of_lt ht]
    · rw [ht, Nat.mod_self, hret _ (exchange v t q).isLt]
      rfl
  · intro hP
    have key : ∀ t (ht : t < v.length) (q : Fin (n + 1)),
        R t q = j' (pieceAt v (⟨t, ht⟩, q)) := by
      intro t
      induction t with
      | zero => exact fun _ q => hP q
      | succ t ih =>
        intro ht q
        obtain ⟨q, rfl⟩ := (exchange v ⟨t, by omega⟩).surjective q
        rw [show (⟨t + 1, ht⟩, exchange v ⟨t, by omega⟩ q) = flow v (⟨t, by omega⟩, q) from
          Prod.ext (Fin.ext ?_) rfl]
        · rw [pieceAt_flow hT, apply_ite j', ← ih (by omega) q]
          exact hstep ⟨t, by omega⟩ q
        · show t + 1 = ((finRotate _ (⟨t, _⟩ : Fin v.length) : Fin v.length) : ℕ)
          have : NeZero v.length := ⟨by omega⟩
          rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt ht]
    intro q hq
    obtain ⟨M, hM⟩ : ∃ M, v.length = M + 1 := Nat.exists_eq_succ_of_ne_zero h0.ne'
    have hMlt : M < v.length := by omega
    obtain ⟨q', hq'⟩ := (exchange v ⟨M, hMlt⟩).surjective ⟨q, hq⟩
    have h := hstep ⟨M, hMlt⟩ q'
    rw [hq', key M hMlt q', ← apply_ite j', ← pieceAt_flow hT] at h
    rw [hM]
    refine h.trans ((hP ⟨q, hq⟩).trans ?_).symm
    refine congrArg (fun x => j' (pieceAt v x)) (Prod.ext (Fin.ext ?_) hq'.symm)
    show (0 : ℕ) = ((finRotate _ (⟨M, hMlt⟩ : Fin v.length) : Fin v.length) : ℕ)
    have : NeZero v.length := ⟨by omega⟩
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod, ← hM, Nat.mod_self]

omit hT

open CategoryTheory MonoidalCategory Limits Module BraidLine

/-- The states at the bottom of a closed braid, when `j` gives the new state at each letter. -/
noncomputable def bottomStates (h0 : 0 < v.length) (c : Fin (n + 1) → Fin m)
    (j : Fin (natLetters v).length → ι) (q : Fin (List.ofFn c).length) : ι :=
  j (Fin.cast (by simp [natLetters]) (pieceAt v (⟨0, h0⟩, Fin.cast List.length_ofFn q)))

variable {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [Fintype ι] {s : ι → C} (h : IsSplittingFamily k s)
  (ψ : ∀ i, s i ≅ (((s i)ᘁ)ᘁ : C)) (δ : ι → k) (X : Fin m → C) {c : Fin (n + 1) → Fin m}
include hT

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The states return above the moves of a closed braid only from those of the pieces. -/
theorem top_stateMoves_eq_iff (hc : BraidWord.topColours c v = c) (h0 : 0 < v.length) (i₀ : ι)
    (P : Fin (List.ofFn c).length → ι) (j : Fin (natLetters v).length → ι) :
    LineMove.top (mark (List.ofFn c) (extend i₀ P)) (stateMoves h ψ δ X (natLetters v) j) =
      mark (List.ofFn c) (extend i₀ P) ↔ P = bottomStates h0 c j := by
  rw [top_mark h ψ δ X _ _ (fun y hy => by
      have := add_two_le_of_mem_natLetters hy
      simp
      omega),
    top_ofFn_natLetters, hc, mark_eq_iff]
  refine ((forall_congr' fun q => imp_congr_left (by rw [List.length_ofFn])).trans
    (stateTop_eq_iff hT h0 _ j)).trans ?_
  refine ⟨fun hP => funext fun q => ?_, fun hP q => ?_⟩
  · rw [← extend_apply i₀ P q]
    exact hP (Fin.cast List.length_ofFn q)
  · subst hP
    exact extend_apply i₀ (bottomStates h0 c j) (Fin.cast List.length_ofFn.symm q)

open Classical in
omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The sum over the states below a closed braid has one term**: that of the states of the
pieces. -/
theorem sum_dite_top_stateMoves {M : Type*} [AddCommMonoid M]
    (hc : BraidWord.topColours c v = c) (h0 : 0 < v.length) (i₀ : ι)
    (j : Fin (natLetters v).length → ι)
    (F : ∀ P : Fin (List.ofFn c).length → ι,
      LineMove.top (mark (List.ofFn c) (extend i₀ P)) (stateMoves h ψ δ X (natLetters v) j) =
        mark (List.ofFn c) (extend i₀ P) → M) :
    (∑ P : Fin (List.ofFn c).length → ι,
      if hj : LineMove.top (mark (List.ofFn c) (extend i₀ P))
          (stateMoves h ψ δ X (natLetters v) j) = mark (List.ofFn c) (extend i₀ P) then F P hj
      else 0) =
      F (bottomStates h0 c j) ((top_stateMoves_eq_iff hT h ψ δ X hc h0 i₀ _ j).2 rfl) := by
  rw [Finset.sum_eq_single (bottomStates h0 c j)]
  · exact dif_pos _
  · exact fun P _ hP => dif_neg fun hj => hP ((top_stateMoves_eq_iff hT h ψ δ X hc h0 i₀ P j).1 hj)
  · exact fun hn => absurd (Finset.mem_univ _) hn

omit hT

/-! ### The lines between the letters -/

/-- The colour and the state of the strand at a place, when `j` gives the new state at each
letter. -/
noncomputable def placeMark (c : Fin (n + 1) → Fin m) (j : Fin v.length → ι) (x : Place v) :
    Fin m × ι :=
  (colourAt v c x, j (pieceAt v x))

/-- The line below a letter, or above the last one, with the states of the pieces. -/
noncomputable def stateLine (h0 : 0 < v.length) (c : Fin (n + 1) → Fin m) (j : Fin v.length → ι)
    (u : Fin (v.length + 1)) (q : Fin (n + 1)) : Fin m × ι :=
  placeMark c j (⟨u % v.length, Nat.mod_lt _ h0⟩, q)

omit [Fintype ι] in
/-- The line below a letter gives the marks of its places. -/
theorem stateLine_castSucc (h0 : 0 < v.length) (c : Fin (n + 1) → Fin m) (j : Fin v.length → ι)
    (t : Fin v.length) (q : Fin (n + 1)) :
    stateLine h0 c j t.castSucc q = placeMark c j (t, q) :=
  congrArg (fun t' => placeMark c j (t', q)) (Fin.ext (Nat.mod_eq_of_lt t.isLt))

omit [Fintype ι] in
/-- The line above the word is that below it. -/
theorem stateLine_last (h0 : 0 < v.length) (c : Fin (n + 1) → Fin m) (j : Fin v.length → ι) :
    stateLine h0 c j (Fin.last _) = stateLine h0 c j 0 :=
  funext fun q => congrArg (fun t' => placeMark c j (t', q)) (Fin.ext (by simp))

include hT in
omit [Fintype ι] in
/-- The marks above a letter: the strand over gets the new state. -/
theorem stateLine_succ_exchange (hc : BraidWord.topColours c v = c) (h0 : 0 < v.length)
    (j : Fin v.length → ι) (t : Fin v.length) (q : Fin (n + 1)) :
    stateLine h0 c j t.succ (exchange v t q) =
      ((stateLine h0 c j t.castSucc q).1,
        if q = overPos v t then j t else (stateLine h0 c j t.castSucc q).2) := by
  have e : ((⟨t.succ % v.length, Nat.mod_lt _ h0⟩, exchange v t q) : Place v) = flow v (t, q) := by
    refine Prod.ext (Fin.ext ?_) rfl
    show _ = ((finRotate _ t : Fin v.length) : ℕ)
    have := t.neZero
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    rfl
  rw [stateLine, e, stateLine_castSucc, placeMark, placeMark, colourAt_flow hc, pieceAt_flow hT,
    apply_ite j]
  simp only [isTunnel_iff]

include hT in
omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The move at a letter exchanges the lines below and above it: outside its two places nothing
changes, at them the labels are those that the move gives. -/
theorem stateLine_move (hc : BraidWord.topColours c v = c) (h0 : 0 < v.length)
    (j : Fin v.length → ι) (t : Fin v.length) :
    (∀ q, q ≠ (v.get t).1.castSucc → q ≠ (v.get t).1.succ →
        stateLine h0 c j t.succ q = stateLine h0 c j t.castSucc q) ∧
      stateLine h0 c j t.succ (v.get t).1.castSucc =
        (stateMove h ψ δ X ((v.get t).1, (v.get t).2) (j t)).fromRight
          (stateLine h0 c j t.castSucc (v.get t).1.succ) ∧
      stateLine h0 c j t.succ (v.get t).1.succ =
        (stateMove h ψ δ X ((v.get t).1, (v.get t).2) (j t)).fromLeft
          (stateLine h0 c j t.castSucc (v.get t).1.castSucc) := by
  have hs := stateLine_succ_exchange hT hc h0 j t
  obtain ⟨⟨p, o⟩, hp⟩ : ∃ a, v.get t = a := ⟨_, rfl⟩
  have hex : exchange v t = Equiv.swap p.castSucc p.succ := by rw [exchange, hp]
  have hov : overPos v t = bif o then p.castSucc else p.succ := by rw [overPos, hp]
  have hne : p.castSucc ≠ p.succ := by simp [Fin.ext_iff]
  rw [hp]
  refine ⟨fun q h₁ h₂ => ?_, ?_, ?_⟩
  · have h' := hs q
    rw [hex, Equiv.swap_apply_of_ne_of_ne h₁ h₂, hov,
      if_neg (by cases o <;> assumption)] at h'
    exact h'
  · have h' := hs p.succ
    rw [hex, Equiv.swap_apply_right, hov] at h'
    cases o <;> simpa [stateMove, hne, hne.symm] using h'
  · have h' := hs p.castSucc
    rw [hex, Equiv.swap_apply_left, hov] at h'
    cases o <;> simpa [stateMove, hne, hne.symm] using h'

omit [Fintype ι] in
/-- The states at the bottom mark the line of colours as the first of these lines. -/
theorem mark_bottomStates (h0 : 0 < v.length) (c : Fin (n + 1) → Fin m) (i₀ : ι)
    (j : Fin (natLetters v).length → ι) :
    mark (List.ofFn c) (extend i₀ (bottomStates h0 c j)) =
      List.ofFn (stateLine h0 c (fun t => j (Fin.cast (by simp [natLetters]) t)) 0) := by
  have key : ∀ {N : ℕ} (f : Fin N → Fin m) (P : ℕ → ι),
      mark (List.ofFn f) P = List.ofFn fun q => (f q, P q) := by
    intro N
    induction N with
    | zero => exact fun f P => rfl
    | succ N ih =>
      intro f P
      rw [List.ofFn_succ, mark, ih, List.ofFn_succ]
      rfl
  rw [key]
  refine congrArg List.ofFn (funext fun q => Prod.ext ?_ ?_)
  · show c q = BraidWord.topColours c (v.take (0 % v.length)) q
    rw [Nat.zero_mod]
    rfl
  · refine (extend_apply i₀ (bottomStates h0 c j) (Fin.cast List.length_ofFn.symm q)).trans ?_
    refine congrArg (fun x => j (Fin.cast _ (pieceAt v x))) (Prod.ext (Fin.ext ?_) rfl)
    simp

end Canon.BraidSurgery
