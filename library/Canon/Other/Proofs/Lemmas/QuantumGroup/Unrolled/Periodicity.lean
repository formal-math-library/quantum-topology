import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Line
import Canon.Other.Proofs.QuantumGroup.Unrolled.Periodicity

/-!
# The periodicity realisation

The periodicity objects form a monoidal functor into degree `0`, with trivial twists when `4` does
not divide `r`.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo]

/-- The object `σ^0` is the unit. -/
theorem periodicity_obj_zero : Nonempty ((periodicity r).obj ⟨0⟩ ≅ 𝟙_ (UnrolledWeightModule r)) :=
  ⟨eqToIso (congrArg (lineModule r) (by split_ifs <;> rfl)) ≪≫ lineModuleZeroIso⟩

/-- The weight of a periodicity object is an even integer. -/
theorem periodicity_obj_degree (k : ℤ) : weightDegree (r := r) 0 ((periodicity r).obj ⟨k⟩) := by
  intro μ hμ
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  have h : μ = ((if Even r then k else 2 * k : ℤ) : ℂ) * r :=
    smul_left_injective ℂ hx0
      ((mem_weightSpace.1 hx).symm.trans (mem_weightSpace.1 (mem_weightSpace_lineModule _ x)))
  refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples_iff.2 ?_)
  rcases Nat.even_or_odd r with hr | hr
  · obtain ⟨m, hm⟩ := hr
    refine ⟨k * m, ?_⟩
    rw [h, if_pos ⟨m, hm⟩, hm]
    simp [zsmul_eq_mul]; ring
  · refine ⟨k * r, ?_⟩
    rw [h, if_neg (Nat.not_even_iff_odd.2 hr)]
    simp [zsmul_eq_mul]; ring

/-- The realisation is monoidal. -/
theorem periodicity_monoidal : Nonempty (periodicity r).Monoidal := by
  unfold periodicity
  by_cases hr : Even r
  · rw [show (fun k : ℤ => lineModule r (if Even r then k else 2 * k)) =
        fun k => lineModule r (AddMonoidHom.id ℤ k) from funext fun k => by simp [hr]]
    exact ⟨lineFunctorMonoidalComp r _⟩
  · rw [show (fun k : ℤ => lineModule r (if Even r then k else 2 * k)) =
        fun k => lineModule r (AddMonoidHom.mulLeft (2 : ℤ) k) from funext fun k => by simp [hr]]
    exact ⟨lineFunctorMonoidalComp r _⟩

/-- For `r` not divisible by `4` the twists are trivial. -/
theorem periodicity_twist_obj (hr : ¬ 4 ∣ r) (k : ℤ) :
    (RibbonCategory.twist ((periodicity r).obj ⟨k⟩)).hom = 𝟙 _ := by
  refine (twist_lineModule _).trans ?_
  suffices h : qPow r ((((if Even r then k else 2 * k : ℤ) : ℂ) * r) ^ 2 / 2 -
      ((r - 1 : ℕ) : ℂ) * (((if Even r then k else 2 * k : ℤ) : ℂ) * r)) = 1 by
    rw [h, one_smul]
    rfl
  refine (qPow_eq_one_iff (NeZero.ne r)).2 ?_
  have h1 : ((r - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ r from NeZero.pos r), Nat.cast_one]
  rw [h1]
  rcases Nat.even_or_odd r with ⟨m, rfl⟩ | hr'
  · obtain ⟨c, rfl⟩ : Odd m := by
      rcases Nat.even_or_odd m with ⟨e, rfl⟩ | h
      · exact absurd ⟨e, by ring⟩ hr
      · exact h
    obtain ⟨d, hd⟩ := Int.even_mul_pred_self k
    rw [if_pos ⟨2 * c + 1, rfl⟩]
    refine ⟨k * k * c - 2 * k * c + d, ?_⟩
    have hd' : (k : ℂ) * (k - 1) = 2 * d := by
      have := congrArg (fun z : ℤ => (z : ℂ)) hd
      push_cast at this; linear_combination this
    push_cast
    linear_combination ((2 * c + 1 : ℂ) + (2 * c + 1)) * hd'
  · rw [if_neg (Nat.not_even_iff_odd.2 hr')]
    exact ⟨k * k * r - k * (r - 1), by push_cast; ring⟩

end Canon.UnrolledWeightModule
