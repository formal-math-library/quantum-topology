import Canon.Other.Proofs.Lemmas.StableHomotopy.Representative

/-!
# Equal classes in stable homotopy

Two representatives give one class exactly when they become homotopic after suspensions.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace Spectrum

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

variable {E : Spectrum} {k : ℤ}

namespace Representative

/-- Two representatives are loops of one stage that are homotopic. -/
def AreHomotopic (a b : E.Representative k) : Prop :=
  ∃ (n m : ℕ) (h : (m : ℤ) = n + k) (f g : Ω^ (Fin m) (E.space n) (E.base n)),
    GenLoop.Homotopic f g ∧ a = ⟨n, m, h, f⟩ ∧ b = ⟨n, m, h, g⟩

theorem AreHomotopic.refl (a : E.Representative k) : AreHomotopic a a :=
  ⟨a.index, a.dim, a.dim_eq, a.loop, a.loop, GenLoop.Homotopic.refl _, rfl, rfl⟩

theorem AreHomotopic.symm {a b : E.Representative k} (h : AreHomotopic a b) : AreHomotopic b a :=
  let ⟨n, m, h, f, g, H, ha, hb⟩ := h
  ⟨n, m, h, g, f, H.symm, hb, ha⟩

theorem AreHomotopic.trans {a b c : E.Representative k} (h : AreHomotopic a b)
    (h' : AreHomotopic b c) : AreHomotopic a c := by
  obtain ⟨n, m, hn, f, g, H, rfl, rfl⟩ := h
  obtain ⟨n', m', hn', f', g', H', e, rfl⟩ := h'
  obtain ⟨rfl, e⟩ := Sigma.mk.inj e
  obtain ⟨rfl, e⟩ := Sigma.mk.inj (eq_of_heq e)
  obtain rfl : g = f' := congrArg PSigma.snd (eq_of_heq e)
  exact ⟨n, m, hn, f, g', H.trans H', rfl, rfl⟩

theorem AreHomotopic.suspendIter {a b : E.Representative k} (h : AreHomotopic a b) (j : ℕ) :
    AreHomotopic (a.suspendIter j) (b.suspendIter j) := by
  obtain ⟨n, m, hn, f, g, H, rfl, rfl⟩ := h
  exact exists_suspendIter_homotopic hn H j

theorem suspendIter_add (i : ℕ) (a : E.Representative k) :
    ∀ j, a.suspendIter (i + j) = (a.suspendIter i).suspendIter j
  | 0 => rfl
  | j + 1 => congrArg Representative.suspend (suspendIter_add i a j)

end Representative

/-- Representatives of one class become homotopic after suspensions. -/
theorem exists_areHomotopic_of_mk_eq {a b : E.Representative k}
    (h : StableHomotopyGroup.mk a = StableHomotopyGroup.mk b) :
    ∃ i j, Representative.AreHomotopic (a.suspendIter i) (b.suspendIter j) := by
  replace h := Quot.eqvGen_exact h
  induction h with
  | rel a b h =>
    rcases h with h | rfl
    · exact ⟨0, 0, h⟩
    · exact ⟨1, 0, Representative.AreHomotopic.refl _⟩
  | refl a => exact ⟨0, 0, Representative.AreHomotopic.refl _⟩
  | symm a b _ ih =>
    obtain ⟨i, j, h⟩ := ih
    exact ⟨j, i, h.symm⟩
  | trans a b c _ _ ih ih' =>
    obtain ⟨i, j, h⟩ := ih
    obtain ⟨j', l, h'⟩ := ih'
    refine ⟨i + j', l + j, ?_⟩
    have h₁ := h.suspendIter j'
    have h₂ := h'.suspendIter j
    rw [← Representative.suspendIter_add, ← Representative.suspendIter_add] at h₁ h₂
    rw [Nat.add_comm j' j] at h₂
    exact h₁.trans h₂

end Spectrum

end StableHomotopy

end Canon

end
