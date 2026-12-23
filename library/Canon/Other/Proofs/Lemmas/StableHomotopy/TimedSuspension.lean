import Canon.Other.Proofs.Lemmas.StableHomotopy.TwistEquiv

/-!
# Suspensions along a change of time

Suspending a loop along a self map of the interval that takes the two ends to the two ends gives
the class of the loop, or its negative when the ends are exchanged.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace Spectrum

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

variable {E : Spectrum} {n m : ℕ}

/-- The suspension of a loop along a change of time that takes ends to ends. -/
def timedLoop (E : Spectrum) (τ : C(I, I)) (hτ : ∀ t, t = 0 ∨ t = 1 → τ t = 0 ∨ τ t = 1)
    (g : Ω^ (Fin m) (E.space n) (E.base n)) :
    Ω^ (Fin (m + 1)) (E.space (n + 1)) (E.base (n + 1)) :=
  ⟨⟨fun y => E.structureMap n (τ (y 0), g (Fin.tail y)), by
      have : Continuous (fun y : Fin (m + 1) → I => Fin.tail y) :=
        continuous_pi fun i => continuous_apply i.succ
      exact (map_continuous _).comp
        ((τ.continuous.comp (continuous_apply 0)).prodMk (g.1.continuous.comp this))⟩,
    fun y ⟨i, hi⟩ => by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact E.structureMap_collapse n _ _ ((hτ _ hi).imp_right .inl)
      · exact E.structureMap_collapse n _ _ (.inr (.inr (g.2 _ ⟨j, hi⟩)))⟩

/-- Changes of time with the same ends give homotopic suspensions. -/
theorem homotopic_timedLoop {τ τ' : C(I, I)} (hτ : ∀ t, t = 0 ∨ t = 1 → τ t = 0 ∨ τ t = 1)
    (hτ' : ∀ t, t = 0 ∨ t = 1 → τ' t = 0 ∨ τ' t = 1) (h₀ : τ 0 = τ' 0) (h₁ : τ 1 = τ' 1)
    (g : Ω^ (Fin m) (E.space n) (E.base n)) :
    GenLoop.Homotopic (E.timedLoop τ hτ g) (E.timedLoop τ' hτ' g) := by
  let a : I × I → I := fun q =>
    Set.projIcc 0 1 zero_le_one ((1 - (q.1 : ℝ)) * τ q.2 + q.1 * τ' q.2)
  have ha : Continuous a := continuous_projIcc.comp
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp (τ.continuous.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (τ'.continuous.comp continuous_snd))))
  have ht : Continuous fun y : I × (Fin (m + 1) → I) => Fin.tail y.2 :=
    continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd
  refine ⟨⟨⟨⟨fun q => E.structureMap n (a (q.1, q.2 0), g (Fin.tail q.2)),
    (map_continuous _).comp ((ha.comp (continuous_fst.prodMk
      ((continuous_apply 0).comp continuous_snd))).prodMk (g.1.continuous.comp ht))⟩,
    fun y => ?_, fun y => ?_⟩, fun u y hy => ?_⟩⟩
  · show E.structureMap n (a (0, y 0), _) = E.structureMap n (τ (y 0), _)
    simp [a]
  · show E.structureMap n (a (1, y 0), _) = E.structureMap n (τ' (y 0), _)
    simp [a]
  · show E.structureMap n (a (u, y 0), g (Fin.tail y)) = E.timedLoop τ hτ g y
    refine Eq.trans ?_ ((E.timedLoop τ hτ g).2 y hy).symm
    obtain ⟨i, hi⟩ := hy
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · have he : a (u, y 0) = τ (y 0) := by
        have : τ' (y 0) = τ (y 0) := by
          rcases hi with e | e <;> rw [e]
          exacts [h₀.symm, h₁.symm]
        simp only [a, this, ← add_mul, sub_add_cancel, one_mul, Set.projIcc_val]
      rw [he]
      exact E.structureMap_collapse n _ _ ((hτ _ hi).imp_right .inl)
    · exact E.structureMap_collapse n _ _ (.inr (.inr (g.2 _ ⟨j, hi⟩)))

/-- A suspension along a change of time that exchanges or keeps the ends has the class of the
loop or its negative. -/
theorem mk_timedLoop_eq_or_neg {k : ℤ} (h : ((m + 1 : ℕ) : ℤ) = n + k)
    (h' : ((m + 2 : ℕ) : ℤ) = (n + 1 : ℕ) + k) (τ : C(I, I))
    (hτ : ∀ t, t = 0 ∨ t = 1 → τ t = 0 ∨ τ t = 1) (hne : τ 0 ≠ τ 1)
    (g : Ω^ (Fin (m + 1)) (E.space n) (E.base n)) :
    StableHomotopyGroup.mk (⟨n + 1, m + 2, h', E.timedLoop τ hτ g⟩ : E.Representative k) =
        StableHomotopyGroup.mk ⟨n, m + 1, h, g⟩ ∨
      StableHomotopyGroup.mk (⟨n + 1, m + 2, h', E.timedLoop τ hτ g⟩ : E.Representative k) =
        -StableHomotopyGroup.mk ⟨n, m + 1, h, g⟩ := by
  have hs : StableHomotopyGroup.mk (⟨n + 1, m + 2, h', E.suspendLoop g⟩ : E.Representative k) =
      StableHomotopyGroup.mk ⟨n, m + 1, h, g⟩ :=
    (Quot.sound (Step.suspend (⟨n, m + 1, h, g⟩ : E.Representative k))).symm
  have hσ : ∀ t : I, t = 0 ∨ t = 1 → σ t = 0 ∨ σ t = 1 := fun t ht => by
    rcases ht with rfl | rfl <;> simp
  rcases hτ 0 (.inl rfl) with h0 | h0 <;> rcases hτ 1 (.inr rfl) with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · refine .inl (Eq.trans (Quot.sound (Step.homotopic h' ?_)) hs)
    exact (homotopic_timedLoop hτ (τ' := ContinuousMap.id I) (fun _ ht => ht) h0 h1 g).trans
      (homotopic_of_eq (GenLoop.ext _ _ fun _ => rfl))
  · refine .inr (Eq.trans (Quot.sound (Step.homotopic h' ?_))
      ((mk_flipLoop h' _).trans (congrArg Neg.neg hs)))
    refine (homotopic_timedLoop hτ (τ' := ⟨σ, unitInterval.continuous_symm⟩) hσ
      (by simp [h0]) (by simp [h1]) g).trans (homotopic_of_eq (GenLoop.ext _ _ fun y => ?_))
    show E.structureMap n (σ (y 0), g (Fin.tail y)) =
      E.structureMap n (flipCoord 0 y 0, g (Fin.tail (flipCoord 0 y)))
    rw [show flipCoord 0 y = Function.update y 0 (σ (y 0)) from rfl, Function.update_self,
      Fin.tail_update_zero]
  · exact absurd (h0.trans h1.symm) hne

/-- Time reversed any number of times takes the two ends to two different ends. -/
theorem flipTime_injective : ∀ n, Function.Injective (flipTime n)
  | 0 => Function.injective_id
  | n + 1 => unitInterval.symm_bijective.injective.comp (flipTime_injective n)

end Spectrum

end StableHomotopy

end Canon

end
