import Canon.Other.Proofs.Lemmas.StableHomotopy.EqualClasses
import Canon.Other.Proofs.Lemmas.StableHomotopy.NullClass

/-!
# Concatenation at a common stage

Any finitely many classes of stable homotopy have representatives at one stage, and the class of
the concatenation of two loops of one stage depends only on their two classes.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace Spectrum

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

variable {E : Spectrum} {k : ℤ}

/-- Every class is represented at every stage from some stage on. -/
theorem exists_rep_at (c : E.StableHomotopyGroup k) :
    ∃ N₀, ∀ N m : ℕ, ∀ h : (m : ℤ) = N + k, N₀ ≤ N →
      ∃ f : Ω^ (Fin m) (E.space N) (E.base N), StableHomotopyGroup.mk ⟨N, m, h, f⟩ = c := by
  obtain ⟨a⟩ := c
  refine ⟨a.index, fun N m h hN => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.le.dest hN
  have he : (a.suspendIter j).index = a.index + j := Representative.index_suspendIter j a
  have e := StableHomotopyGroup.mk_suspendIter j a
  generalize a.suspendIter j = b at he e
  obtain ⟨n', m', h', f⟩ := b
  obtain rfl : n' = a.index + j := he
  obtain rfl : m' = m := by omega
  exact ⟨f, e⟩

/-- Suspension takes concatenation in a coordinate to concatenation in the next one. -/
theorem suspendLoop_transAt {n m : ℕ} (i : Fin m) (f g : Ω^ (Fin m) (E.space n) (E.base n)) :
    E.suspendLoop (GenLoop.transAt i f g) =
      GenLoop.transAt i.succ (E.suspendLoop f) (E.suspendLoop g) := by
  refine GenLoop.ext _ _ fun y => ?_
  simp only [suspendLoop_apply, GenLoop.transAt, GenLoop.coe_copy]
  have e : ∀ v, (Function.update y i.succ v) 0 = y 0 := fun v =>
    Function.update_of_ne (Fin.succ_ne_zero i).symm v y
  have e' : Fin.tail y i = y i.succ := rfl
  rw [e']
  split_ifs <;> simp [suspendLoop_apply, e, Fin.tail_update_succ]

/-- The class of a concatenation does not change on suspending both loops. -/
theorem mk_transAt_suspend {n m : ℕ} (h : ((m + 1 : ℕ) : ℤ) = n + k)
    (h' : ((m + 1 + 1 : ℕ) : ℤ) = (n + 1 : ℕ) + k)
    (f g : Ω^ (Fin (m + 1)) (E.space n) (E.base n)) :
    StableHomotopyGroup.mk
        ⟨n + 1, m + 1 + 1, h', GenLoop.transAt 0 (E.suspendLoop f) (E.suspendLoop g)⟩ =
      StableHomotopyGroup.mk ⟨n, m + 1, h, GenLoop.transAt 0 f g⟩ := by
  refine Eq.trans (Quot.sound (Step.homotopic h' ?_))
    (Quot.sound (Step.suspend (⟨n, m + 1, h, GenLoop.transAt 0 f g⟩ : E.Representative k))).symm
  rw [suspendLoop_transAt]
  exact Quotient.exact (HomotopyGroup.transAt_indep _ _ _)

/-- Concatenations of homotopic loops give one class. -/
theorem mk_transAt_homotopic {n m : ℕ} (h : ((m + 1 : ℕ) : ℤ) = n + k)
    {f f' g g' : Ω^ (Fin (m + 1)) (E.space n) (E.base n)} (hf : GenLoop.Homotopic f f')
    (hg : GenLoop.Homotopic g g') :
    StableHomotopyGroup.mk ⟨n, m + 1, h, GenLoop.transAt 0 f g⟩ =
      StableHomotopyGroup.mk ⟨n, m + 1, h, GenLoop.transAt 0 f' g'⟩ := by
  refine Quot.sound (Step.homotopic h
    (Quotient.exact (s := GenLoop.Homotopic.setoid (Fin (m + 1)) (E.base n)) ?_))
  exact HomotopyGroup.mul_spec.symm.trans
    ((congrArg₂ (fun p q : HomotopyGroup.Pi (m + 1) (E.space n) (E.base n) => p * q)
      (Quotient.sound hg) (Quotient.sound hf)).trans HomotopyGroup.mul_spec)

/-- Two loops of one stage and their concatenation, suspended `j` times. -/
theorem exists_suspendIter_transAt {n m : ℕ} (h : ((m + 1 : ℕ) : ℤ) = n + k)
    (f g : Ω^ (Fin (m + 1)) (E.space n) (E.base n)) :
    ∀ j, ∃ (n' m' : ℕ) (h' : ((m' + 1 : ℕ) : ℤ) = n' + k)
      (f' g' : Ω^ (Fin (m' + 1)) (E.space n') (E.base n')),
      Representative.suspendIter j ⟨n, m + 1, h, f⟩ = ⟨n', m' + 1, h', f'⟩ ∧
      Representative.suspendIter j ⟨n, m + 1, h, g⟩ = ⟨n', m' + 1, h', g'⟩ ∧
      StableHomotopyGroup.mk ⟨n', m' + 1, h', GenLoop.transAt 0 f' g'⟩ =
        StableHomotopyGroup.mk ⟨n, m + 1, h, GenLoop.transAt 0 f g⟩
  | 0 => ⟨n, m, h, f, g, rfl, rfl, rfl⟩
  | j + 1 => by
      obtain ⟨n', m', h', f', g', hf, hg, e⟩ := exists_suspendIter_transAt h f g j
      exact ⟨n' + 1, m' + 1, by push_cast at h' ⊢; omega, _, _,
        congrArg Representative.suspend hf, congrArg Representative.suspend hg,
        (mk_transAt_suspend h' _ f' g').trans e⟩

/-- The class of a concatenation depends only on the classes of the two loops. -/
theorem mk_transAt_congr {n m n' m' : ℕ} {h : ((m + 1 : ℕ) : ℤ) = n + k}
    {h' : ((m' + 1 : ℕ) : ℤ) = n' + k} {f g : Ω^ (Fin (m + 1)) (E.space n) (E.base n)}
    {f' g' : Ω^ (Fin (m' + 1)) (E.space n') (E.base n')}
    (hf : StableHomotopyGroup.mk (⟨n, m + 1, h, f⟩ : E.Representative k) =
      StableHomotopyGroup.mk ⟨n', m' + 1, h', f'⟩)
    (hg : StableHomotopyGroup.mk (⟨n, m + 1, h, g⟩ : E.Representative k) =
      StableHomotopyGroup.mk ⟨n', m' + 1, h', g'⟩) :
    StableHomotopyGroup.mk (⟨n, m + 1, h, GenLoop.transAt 0 f g⟩ : E.Representative k) =
      StableHomotopyGroup.mk ⟨n', m' + 1, h', GenLoop.transAt 0 f' g'⟩ := by
  obtain ⟨i, j, H⟩ := exists_areHomotopic_of_mk_eq hf
  obtain ⟨i', j', H'⟩ := exists_areHomotopic_of_mk_eq hg
  have hi : n + i = n' + j := by
    obtain ⟨p, q, hq, u, v, -, ea, eb⟩ := H
    have ea' := congrArg Representative.index ea
    have eb' := congrArg Representative.index eb
    rw [Representative.index_suspendIter] at ea' eb'
    exact ea'.trans eb'.symm
  have hi' : n + i' = n' + j' := by
    obtain ⟨p, q, hq, u, v, -, ea, eb⟩ := H'
    have ea' := congrArg Representative.index ea
    have eb' := congrArg Representative.index eb
    rw [Representative.index_suspendIter] at ea' eb'
    exact ea'.trans eb'.symm
  replace H := H.suspendIter i'
  replace H' := H'.suspendIter i
  rw [← Representative.suspendIter_add, ← Representative.suspendIter_add] at H H'
  rw [Nat.add_comm i' i, show j' + i = j + i' by omega] at H'
  obtain ⟨p, q, hq, u, v, e₁, e₂, e₃⟩ := exists_suspendIter_transAt h f g (i + i')
  obtain ⟨p', q', hq', u', v', d₁, d₂, d₃⟩ := exists_suspendIter_transAt h' f' g' (j + i')
  rw [e₁, d₁] at H
  rw [e₂, d₂] at H'
  rw [← e₃, ← d₃]
  obtain ⟨r, s, hr, a, b, hab, ea, eb⟩ := H
  obtain ⟨r', s', hr', a', b', hab', ea', eb'⟩ := H'
  obtain ⟨rfl, ea⟩ := Sigma.mk.inj ea
  obtain ⟨rfl, ea⟩ := Sigma.mk.inj (eq_of_heq ea)
  obtain rfl : u = a := congrArg PSigma.snd (eq_of_heq ea)
  obtain ⟨rfl, eb⟩ := Sigma.mk.inj eb
  obtain ⟨hs, eb⟩ := Sigma.mk.inj (eq_of_heq eb)
  obtain rfl : q' = q := by omega
  obtain rfl : u' = b := congrArg PSigma.snd (eq_of_heq eb)
  obtain ⟨rfl, ea'⟩ := Sigma.mk.inj ea'
  obtain ⟨rfl, ea'⟩ := Sigma.mk.inj (eq_of_heq ea')
  obtain rfl : v = a' := congrArg PSigma.snd (eq_of_heq ea')
  obtain ⟨-, eb'⟩ := Sigma.mk.inj eb'
  obtain ⟨-, eb'⟩ := Sigma.mk.inj (eq_of_heq eb')
  obtain rfl : v' = b' := congrArg PSigma.snd (eq_of_heq eb')
  exact mk_transAt_homotopic hq hab hab'

end Spectrum

end StableHomotopy

end Canon

end
