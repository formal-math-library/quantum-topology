import Canon.Skein.Cluster.FockGoncharov.HigherTeichmuller.Sanity

noncomputable section
open MulAction Matrix HigherTeichmuller HigherTeichmullerSanity
open scoped MatrixGroups

namespace StandardFareyExample

/-- The standard class is fixed by every `γ ∈ SL(2, ℤ)`: the real image of `γ⁻¹` carries the
decoration `r ↦ r` to `r ↦ γ⁻¹ r`. Hence for every subgroup `Γ ≤ SL(2, ℤ)` the class of the
standard decoration is a point of `A⁺_{SL₂, ℍ/Γ}`. -/
theorem std_mem_decorated (Γ : Subgroup SL(2, ℤ)) :
    configurationSpace.mk (fun r => PositiveSanity.flag (stdLift r)) ∈ slTwoSpace Γ := by
  refine ⟨std_mem_decoratedHigherTeichmullerSpace.1, fun γ => ?_⟩
  set δ : SL(2, ℤ) := ((γ⁻¹ : Γ) : SL(2, ℤ)) with hδ
  have hdet := δ.2
  rw [det_fin_two] at hdet
  let g : SL(2, ℝ) :=
    ⟨!![(δ.1 0 0 : ℝ), δ.1 0 1; δ.1 1 0, δ.1 1 1], by
      rw [det_fin_two_of]; exact_mod_cast hdet⟩
  refine Quotient.sound ⟨HopfAlgebra.SLTwo.pt g, funext fun r => ?_⟩
  change HopfAlgebra.SLTwo.pt g • PositiveSanity.flag (stdLift r) =
    PositiveSanity.flag (stdLift (δ • r))
  rw [PositiveSanity.smul_flag, PositiveSanity.flag_eq_flag_iff, col_stdLift]
  funext i
  rw [col_mul, col_stdLift]
  change _ = (((δ.1 *ᵥ r.1) i : ℤ) : ℝ)
  fin_cases i <;>
    simp [g, stdDecoration, mulVec, dotProduct, Fin.sum_univ_two]

/-- An instance: the standard class is a point of `A⁺_{SL₂}` of the modular surface,
`Γ = SL(2, ℤ)`. -/
theorem std_mem_decorated_top :
    configurationSpace.mk (fun r => PositiveSanity.flag (stdLift r)) ∈ slTwoSpace ⊤ :=
  std_mem_decorated ⊤

/-- The standard class is a point of `A⁺_{SL₂}` of `ℍ/Γ(3)`, `Γ(3)` the principal congruence
subgroup of level `3` (a torsion-free subgroup of finite index, FG's own regime). -/
theorem std_mem_decorated_gamma_three :
    configurationSpace.mk (fun r => PositiveSanity.flag (stdLift r))
      ∈ slTwoSpace (CongruenceSubgroup.Gamma 3) :=
  std_mem_decorated _

/-- `Γ(3)` is not the trivial group: it contains `T³ = [[1, 3], [0, 1]] ≠ 1`. -/
theorem gamma_three_ne_bot : CongruenceSubgroup.Gamma 3 ≠ ⊥ := by
  intro h
  have hm : ModularGroup.T ^ (3 : ℤ) ∈ CongruenceSubgroup.Gamma 3 := by
    rw [CongruenceSubgroup.Gamma_mem, ModularGroup.coe_T_zpow]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    decide
  rw [h, Subgroup.mem_bot] at hm
  have := congrArg (fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1) hm
  simp only [ModularGroup.coe_T_zpow, Matrix.SpecialLinearGroup.coe_one] at this
  simp at this

/-- `-1 ∉ Γ(3)`: the central involution `s = -1` of `SL(2, ℤ)` is not in `Γ(3)`. -/
theorem neg_one_not_mem_gamma_three : (-1 : SL(2, ℤ)) ∉ CongruenceSubgroup.Gamma 3 := by
  rw [CongruenceSubgroup.Gamma_mem]
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one]
  decide

/-- The group `Γ = SL(2, ℤ)` acts non-trivially on `S¹(ℚ)`: `T` moves the ray of `0` to the ray
of `1`, so invariance under `⊤` is a real condition. -/
theorem T_moves_rZero : ModularGroup.T • rZero ≠ rZero := by
  rw [T_smul_rZero]
  intro h
  have := congrArg (fun r : Farey.Ray => r.1 0) h
  simp [rOne, rZero, ray] at this

/-- The class at `Γ = SL(2, ℤ)` is not the whole configuration space: the orientation-reversed
standard class is not a point of `A⁺_{SL₂}` of the modular surface. -/
theorem swap_not_mem_decorated_top :
    configurationSpace.mk (fun r => PositiveSanity.flag (stdLift (swapRay r))) ∉ slTwoSpace ⊤ :=
  fun h => swap_not_mem_decoratedHigherTeichmullerSpace ⟨h.1, mem_fixedConfigurations_bot _⟩

/-- The `Γ`-clause truly cuts at `Γ = SL(2, ℤ)`: some point of the universal `A⁺_{SL₂}` (trivial
`Γ`) is not a point of `A⁺_{SL₂}` of the modular surface. -/
theorem exists_universal_not_mem_top :
    ∃ x, x ∈ slTwoSpace ⊥ ∧ x ∉ slTwoSpace ⊤ := by
  obtain ⟨x, hx, hT⟩ := gamma_excludes
  exact ⟨x, hx, fun h => hT ⟨h.1, fun γ => h.2 ⟨γ, Subgroup.mem_top _⟩⟩⟩

end StandardFareyExample
