/-
The computable bound of the chains from the laws of twists on every marked surface.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Connect
import Canon.Surface.ConjugacyProblem.Proofs.Model.Kit
import Canon.Surface.ConjugacyProblem.Proofs.Model.Laws

/-!
# Chains from the laws of twists

If every marked surface of every genus has the laws of twists with a number and a bound computable
in the genus, then states are joined by chains with a computable bound.

## Main results

* `NormalSurfaces.Conjugacy.exists_connectBound`: the bound of the chains.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

/-- Iterates of a computable bound, a computable number of times, are computable. -/
theorem computable_iterate {b : ℕ → ℕ → ℕ} {k : ℕ → ℕ} (hb : Computable₂ b)
    (hk : Computable k) : Computable₂ fun G => (b G)^[k G] := by
  suffices h : Computable fun p : ℕ × ℕ => (b p.1)^[k p.1] p.2 from h
  refine (Computable.nat_rec (hk.comp Computable.fst) Computable.snd
    (h := fun (p : ℕ × ℕ) (q : ℕ × ℕ) => b p.1 q.2)
    (hb.comp (Computable.fst.comp Computable.fst)
      (Computable.snd.comp Computable.snd)).to₂).of_eq fun p => ?_
  obtain ⟨G, N⟩ := p
  show Nat.rec N (fun _ IH => b G IH) (k G) = (b G)^[k G] N
  generalize k G = n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]

/-- **A computable bound of chains**, from the laws of twists on every marked surface. -/
theorem exists_connectBound {H : ℕ → ℕ} {g : ℕ → ℕ → ℕ} (hH : Computable H)
    (hg : Computable₂ g) (h3 : ∀ G, 3 * G - 3 ≤ H G)
    (hlaws : ∀ G (M : MarkedSurface G), ∃ (F₀ : Finset M.Curve)
      (d : M.Curve → M.Curve → M.Curve → ℤ),
        TwistLaws (M.curveData F₀) (H G) (boundHull (g G)) d ∧
          ∀ a c, (M.curveData F₀).weight ((M.curveData F₀).family a) c ≤
            boundHull (g G) (H G) * (M.curveData F₀).len a c) :
    ∃ Φ : ℕ → ℕ → ℕ, Computable₂ Φ ∧ ConnectBound Φ := by
  have hk : Computable fun G => 60 + 3 * H G :=
    Primrec.nat_add.to_comp.comp (Computable.const 60)
      (Primrec.nat_mul.to_comp.comp (Computable.const 3) hH)
  have hH' : Computable fun G => (H G + 1) ^ 2 + H G := by
    have h1 : Primrec fun n : ℕ => (n + 1) * (n + 1) + n :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.succ Primrec.succ) Primrec.id
    exact (h1.to_comp.comp hH).of_eq fun G => by rw [sq]
  refine ⟨_, computable_chainBound hH' (computable_iterate (computable_boundHull hg) hk),
    connectBound_chainBound fun G M => ?_⟩
  obtain ⟨F₀, d, hL, hw⟩ := hlaws G M
  exact ⟨F₀, M.exists_toolkit F₀ (h3 G) hL hw⟩

end NormalSurfaces.Conjugacy

end
