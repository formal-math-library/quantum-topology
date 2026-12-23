/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Complexity.OracleRun
import Canon.Published3.Complexity.KarpMachine

/-!
# Tests for the oracle machine of a Karp reduction

* If the reduction turns the word `w` into the word `v` in `t` steps and the oracle answers `v` by
  `u`, then the oracle machine turns `w` into `u` in `t + 2` steps (`karpStep_stepsTo`).
* **A Karp reduction is a Turing reduction**: if the answers on the translated instances are right
  for the instances, then the machine solves the first problem in polynomial time with any oracle
  for the second one (`karp_is_turing`).
-/

namespace Published3.Complexity

namespace KarpMachineSanity

open Turing Turing.FinTM2 StateTransition

section Statement

variable {K Λ σ Δ : Type} {Γ : K → Type} [DecidableEq K]

/-- The statement of the oracle machine does on the old stacks what the old statement does, and
jumps to the query state where the old one halts. -/
theorem stepAux_thenAsk (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (T : Unit → List Δ) :
    TM2.stepAux (thenAsk Δ q) v (TM2.liftStk S T) =
      ⟨some ((TM2.stepAux q v S).l.elim (.inr false) .inl), (TM2.stepAux q v S).var,
        TM2.liftStk (TM2.stepAux q v S).stk T⟩ := by
  induction q generalizing v S with
  | push k f q ih => simp [thenAsk, TM2.stepAux, ih]
  | peek k f q ih => simp [thenAsk, TM2.stepAux, ih]
  | pop k f q ih => simp [thenAsk, TM2.stepAux, ih]
  | load a q ih => simp [thenAsk, TM2.stepAux, ih]
  | branch p q₁ q₂ ih₁ ih₂ => cases h : p v <;> simp [thenAsk, TM2.stepAux, h, ih₁, ih₂]
  | goto l => rfl
  | halt => rfl

end Statement

variable (tm : FinTM2) (Δ : Type)

/-- A configuration of the reduction as one of the oracle machine, with an empty answer stack. -/
def asKarp (c : tm.Cfg) : (karpMachine tm Δ).Cfg :=
  ⟨some (c.l.elim (.inr false) .inl), c.var, TM2.liftStk c.stk fun _ => []⟩

variable {tm Δ}

/-- The oracle machine carries out the steps of the reduction. -/
theorem karpStep_asKarp (O : List (tm.Γ tm.k₁) → Option (List Δ)) {c c' : tm.Cfg}
    (h : tm.step c = some c') : karpStep tm Δ O (asKarp tm Δ c) = some (asKarp tm Δ c') := by
  obtain ⟨_ | l, v, S⟩ := c
  · cases h
  · obtain rfl := Option.some.inj h
    refine (if_neg (show ¬ (Sum.inl l : tm.Λ ⊕ Bool) = .inr false from Sum.inl_ne_inr)).trans
      (congrArg some ?_)
    exact stepAux_thenAsk (tm.m l) v S fun _ => []

/-- The oracle machine starts where the reduction starts. -/
theorem asKarp_initList (w : List (tm.Γ tm.k₀)) :
    asKarp tm Δ (initList tm w) = initList (karpMachine tm Δ) w := by
  refine congrArg (TM2.Cfg.mk _ _) (funext fun k => ?_)
  rcases k with k | k
  · by_cases h : k = tm.k₀
    · subst h
      exact (initList_stk_k₀ tm w).trans (initList_stk_k₀ (karpMachine tm Δ) w).symm
    · exact (initList_stk_of_ne tm w h).trans
        (initList_stk_of_ne (karpMachine tm Δ) w (k := .inl k) fun h' => h (Sum.inl.inj h')).symm
  · exact (initList_stk_of_ne (karpMachine tm Δ) w (k := .inr k) Sum.inr_ne_inl).symm

/-- **The run of the machine.**  If the reduction turns `w` into `v` in `t` steps and the oracle
answers `v` by `u`, then the oracle machine halts on `w` with the output `u` after `t + 2` steps. -/
theorem karpStep_stepsTo (O : List (tm.Γ tm.k₁) → Option (List Δ)) {w : List (tm.Γ tm.k₀)}
    {v : List (tm.Γ tm.k₁)} {u : List Δ} {t : ℕ}
    (h : StepsTo tm.step t (initList tm w) (haltList tm v)) (hu : O v = some u) :
    StepsTo (karpStep tm Δ O) (t + 2) (initList (karpMachine tm Δ) w)
      (haltList (karpMachine tm Δ) u) := by
  have h1 := h.map (asKarp tm Δ) fun a b => karpStep_asKarp O
  rw [asKarp_initList] at h1
  refine h1.trans (.head (_root_.Complexity.oracleStep_of_answered (karpMachine tm Δ) (.inl tm.k₁)
    (.inr ()) (.inr false) (.inr true) O _ _ (u := u) ?_) (.single ?_))
  · exact (congrArg O (haltList_stk_k₁ tm v)).trans hu
  · refine (_root_.Complexity.oracleStep_of_ne (karpMachine tm Δ) (.inl tm.k₁) (.inr ())
      (.inr false) (.inr true) O (fun h' => Bool.noConfusion (Sum.inr.inj h')) _ _).trans
      (congrArg some (congrArg (TM2.Cfg.mk _ _) (funext fun k => ?_)))
    rcases k with k | k
    · refine Eq.trans ?_ (haltList_stk_of_ne (karpMachine tm Δ) u (k := .inl k) Sum.inl_ne_inr).symm
      refine (Function.update_of_ne Sum.inl_ne_inr _ _).trans ?_
      by_cases hk : k = tm.k₁
      · subst hk
        exact Function.update_self _ _ _
      · exact (Function.update_of_ne (fun h' => hk (Sum.inl.inj h')) _ _).trans
          (haltList_stk_of_ne tm v hk)
    · exact (Function.update_self _ _ _).trans (haltList_stk_k₁ (karpMachine tm Δ) u).symm

open Classical in
/-- **A Karp reduction is a Turing reduction.**  Let the machine `tm` compute, in the polynomial
time `p`, a translation `F` of the instances of the decision problem `A` to instances of the
decision problem `B`, with `w ∈ A` exactly when `F w ∈ B`.  With an oracle for `B` the oracle
machine decides `A` in the polynomial time `p + 2`. -/
theorem karp_is_turing (p : Polynomial ℕ) (F : List (tm.Γ tm.k₀) → List (tm.Γ tm.k₁))
    (hF : ∀ w, Nonempty (TM2OutputsInTime tm w (some (F w)) (p.eval w.length)))
    (A : Set (List (tm.Γ tm.k₀))) (B : Set (List (tm.Γ tm.k₁))) (hAB : ∀ w, w ∈ A ↔ F w ∈ B)
    (w : List (tm.Γ tm.k₀)) :
    Nonempty (EvalsToInTime (karpStep tm Bool fun v => some [decide (v ∈ B)])
      (initList (karpMachine tm Bool) w)
      (some (haltList (karpMachine tm Bool) ([decide (w ∈ A)] : List Bool)))
      ((p + 2).eval w.length)) := by
  obtain ⟨t, ht, h⟩ := nonempty_outputsInTime_iff.1 (hF w)
  refine nonempty_evalsToInTime_iff.2 ⟨t + 2, ?_, karpStep_stepsTo _ h (by simp only [hAB])⟩
  rw [Polynomial.eval_add, Polynomial.eval_ofNat]
  omega

/-- A machine on one stack that takes the first letter off the word on it and halts. -/
def tailMachine : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m _ := .pop () (fun s _ => s) .halt

/-- **An example.**  The reduction that forgets the first letter of a word, with the oracle that
tells whether a word is empty, gives a machine that recognises the words of length at most one. -/
theorem tailMachine_stepsTo (w : List Bool) :
    StepsTo (karpStep tailMachine Bool fun v : List Bool => some [v.isEmpty]) 3
      (initList (karpMachine tailMachine Bool) w)
      (haltList (karpMachine tailMachine Bool) ([decide (w.length ≤ 1)] : List Bool)) := by
  refine karpStep_stepsTo (tm := tailMachine) (t := 1) (v := w.tail) _ (.single rfl) ?_
  rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩ <;> simp

end KarpMachineSanity

end Published3.Complexity
