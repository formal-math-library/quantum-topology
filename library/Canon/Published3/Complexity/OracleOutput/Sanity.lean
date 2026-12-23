import Canon.Complexity.Oracle
import Canon.Lemmas.Links3.Complexity.AskMachine
import Canon.Published3.Complexity.OracleOutput

/-!
# Tests for the output of an oracle machine
-/

namespace Published3

open Turing Complexity Links.AskMachine

/-- A longer time is enough as well. -/
theorem OracleOutputsWithin.mono {tm : FinTM2} {kq ka : tm.K} {qs as : tm.Λ}
    {O : List (tm.Γ kq) → Option (List (tm.Γ ka))} {w : List (tm.Γ tm.k₀)} {v : List (tm.Γ tm.k₁)}
    {t t' : ℕ} (h : OracleOutputsWithin tm kq ka qs as O w v t) (ht : t ≤ t') :
    OracleOutputsWithin tm kq ka qs as O w v t' :=
  h.map fun e => ⟨e.toEvalsTo, e.steps_le_m.trans ht⟩

/-- With an oracle that never answers the machine is an ordinary machine. -/
theorem oracleOutputsWithin_none (tm : FinTM2) (kq ka : tm.K) (qs as : tm.Λ)
    (w : List (tm.Γ tm.k₀)) (v : List (tm.Γ tm.k₁)) (t : ℕ) :
    OracleOutputsWithin tm kq ka qs as (fun _ => none) w v t ↔
      Nonempty (TM2OutputsInTime tm w (some v) t) := by
  have h : oracleStep tm kq ka qs as (fun _ => none) = tm.step := by
    funext c
    obtain ⟨l, v, S⟩ := c
    cases l with
    | none => rfl
    | some l =>
      simp only [oracleStep, ite_self]
      rfl
  unfold OracleOutputsWithin
  rw [h]
  rfl

/-- The polynomial-time Turing reductions of the library in these terms. -/
theorem polyTimeTuringReducible_iff {α₁ β₁ α₂ β₂ Γ₁ Γ₁' Γ₂ Γ₂' : Type} (enc₁ : α₁ → List Γ₁)
    (out₁ : β₁ → List Γ₁') (f₁ : α₁ → β₁) (enc₂ : α₂ → List Γ₂) (out₂ : β₂ → List Γ₂')
    (f₂ : α₂ → β₂) :
    PolyTimeTuringReducible enc₁ out₁ f₁ enc₂ out₂ f₂ ↔
      ∃ (tm : FinTM2) (kq ka : tm.K) (qs as : tm.Λ) (e₀ : tm.Γ tm.k₀ ≃ Γ₁)
        (e₁ : tm.Γ tm.k₁ ≃ Γ₁') (e₂ : tm.Γ kq ≃ Γ₂) (e₃ : tm.Γ ka ≃ Γ₂') (p : Polynomial ℕ),
        (kq ≠ ka ∧ kq ≠ tm.k₀ ∧ kq ≠ tm.k₁ ∧ ka ≠ tm.k₀ ∧ ka ≠ tm.k₁ ∧ qs ≠ as) ∧ Finite Γ₂' ∧
        ∀ O : List Γ₂ → Option (List Γ₂'),
          (∀ b, ∃ b', enc₂ b' = enc₂ b ∧ O (enc₂ b) = some (out₂ (f₂ b'))) →
          ∀ a, OracleOutputsWithin tm kq ka qs as
            (fun x => (O (x.map e₂)).map (List.map e₃.symm)) ((enc₁ a).map e₀.symm)
            ((out₁ (f₁ a)).map e₁.symm) (p.eval (enc₁ a).length) :=
  Iff.rfl

/-- The asking machine computes the function of the oracle in two steps. -/
theorem askMachine_outputs {A : Type} [Fintype A] {O : List A → Option (List A)} {w u : List A}
    (h : O w = some u) : OracleOutputsWithin (askMachine A) false true false true O w u 2 :=
  ⟨⟨⟨2, askMachine_run h⟩, le_rfl⟩⟩

/-- The asking machine does not finish in one step. -/
theorem not_askMachine_outputs {A : Type} [Fintype A] {O : List A → Option (List A)} {w u : List A}
    (h : O w = some u) (v : List A) :
    ¬OracleOutputsWithin (askMachine A) false true false true O w v 1 := by
  rintro ⟨⟨⟨n, hn⟩, hle⟩⟩
  have hn1 : n = 0 ∨ n = 1 := by
    change n ≤ 1 at hle
    omega
  rcases hn1 with rfl | rfl
  · have e : some (initList (askMachine A) w) = some (haltList (askMachine A) v) := hn
    exact Option.some_ne_none _ (congrArg TM2.Cfg.l (Option.some.inj e))
  · have e : oracleStep (askMachine A) false true false true O (initList (askMachine A) w) =
      some (haltList (askMachine A) v) := hn
    rw [askMachine_step h] at e
    exact Option.some_ne_none _ (congrArg TM2.Cfg.l (Option.some.inj e))

end Published3
