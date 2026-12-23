import Canon.Other.Proofs.Lemmas.StableHomotopy.Representative

/-!
# Null classes in stable homotopy

The constant loops of all stages give one class; a representative is in it exactly when it
becomes null-homotopic after some suspensions.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace Spectrum

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

/-- A representative becomes null-homotopic after some suspensions. -/
def IsEventuallyNull {E : Spectrum} {k : ℤ} (a : E.Representative k) : Prop :=
  ∃ j, GenLoop.Homotopic (a.suspendIter j).loop GenLoop.const

/-- The suspension of the constant loop is constant. -/
theorem suspendLoop_const {E : Spectrum} {n m : ℕ} :
    E.suspendLoop (GenLoop.const : Ω^ (Fin m) (E.space n) (E.base n)) = GenLoop.const := by
  ext y
  exact E.structureMap_collapse n _ _ (Or.inr (Or.inr rfl))

theorem isEventuallyNull_suspend {E : Spectrum} {k : ℤ} (a : E.Representative k) :
    IsEventuallyNull a.suspend ↔ IsEventuallyNull a := by
  refine ⟨fun ⟨j, h⟩ => ⟨j + 1, ?_⟩, fun ⟨j, h⟩ => ⟨j, ?_⟩⟩
  · rw [Representative.suspendIter_suspend] at h
    exact h
  · have := homotopic_suspendLoop h
    rw [suspendLoop_const] at this
    rw [Representative.suspendIter_suspend]
    exact this

/-- Being eventually null depends only on the class. -/
def isNullClass {E : Spectrum} {k : ℤ} : E.StableHomotopyGroup k → Prop :=
  Quot.lift IsEventuallyNull <| by
    rintro a b (⟨n, m, h, f, g, H, rfl, rfl⟩ | rfl)
    · apply propext
      constructor <;> rintro ⟨j, hj⟩ <;>
        obtain ⟨n', m', h', f', g', H', hf, hg⟩ := exists_suspendIter_homotopic h H j <;>
        refine ⟨j, ?_⟩
      · rw [hg]; rw [hf] at hj; exact H'.symm.trans hj
      · rw [hf]; rw [hg] at hj; exact H'.trans hj
    · exact propext (isEventuallyNull_suspend a).symm

/-- The constant loops of two stages give the same class. -/
theorem mk_const_eq {E : Spectrum} {k : ℤ} {n m n' m' : ℕ} (h : (m : ℤ) = n + k)
    (h' : (m' : ℤ) = n' + k) :
    StableHomotopyGroup.mk (⟨n, m, h, GenLoop.const⟩ : E.Representative k) =
      StableHomotopyGroup.mk ⟨n', m', h', GenLoop.const⟩ := by
  have up : ∀ (j n m : ℕ) (h : (m : ℤ) = n + k),
      StableHomotopyGroup.mk (⟨n, m, h, GenLoop.const⟩ : E.Representative k) =
        StableHomotopyGroup.mk ⟨n + j, m + j, by push_cast at h ⊢; omega, GenLoop.const⟩ := by
    intro j
    induction j with
    | zero => intro n m h; rfl
    | succ j ih =>
      intro n m h
      refine (ih n m h).trans ((Quot.sound (Step.suspend _)).trans
        (congrArg StableHomotopyGroup.mk ?_))
      exact congrArg (fun g => (⟨n + j + 1, m + j + 1, by push_cast at h ⊢; omega, g⟩ :
        E.Representative k)) suspendLoop_const
  refine (up n' n m h).trans (Eq.trans ?_ (up n n' m' h').symm)
  have : ∀ (p q p' q' : ℕ) (hp : (q : ℤ) = p + k) (hp' : (q' : ℤ) = p' + k),
      p = p' → q = q' → (⟨p, q, hp, GenLoop.const⟩ : E.Representative k) =
        ⟨p', q', hp', GenLoop.const⟩ := by
    rintro p q p' q' hp hp' rfl rfl; rfl
  exact congrArg _ (this _ _ _ _ _ _ (by omega) (by omega))

/-- An eventually null representative gives the class of the constant loops. -/
theorem mk_eq_const {E : Spectrum} {k : ℤ} {a : E.Representative k} (ha : IsEventuallyNull a)
    {n m : ℕ} (h : (m : ℤ) = n + k) :
    StableHomotopyGroup.mk a = StableHomotopyGroup.mk ⟨n, m, h, GenLoop.const⟩ := by
  obtain ⟨j, H⟩ := ha
  rw [← StableHomotopyGroup.mk_suspendIter j a]
  generalize a.suspendIter j = b at H ⊢
  obtain ⟨p, q, hq, f⟩ := b
  exact (Quot.sound (Step.homotopic hq H)).trans (mk_const_eq hq h)

/-- Stable homotopy is trivial when all representatives are eventually null. -/
theorem subsingleton_stableHomotopyGroup {E : Spectrum} {k : ℤ}
    (h : ∀ a : E.Representative k, IsEventuallyNull a) :
    Subsingleton (E.StableHomotopyGroup k) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  exact (mk_eq_const (h a) a.dim_eq).trans (mk_eq_const (h b) a.dim_eq).symm

end Spectrum

end StableHomotopy

end Canon

end
