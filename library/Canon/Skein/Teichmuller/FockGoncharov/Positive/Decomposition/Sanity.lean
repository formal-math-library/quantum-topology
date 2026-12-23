import Canon.Skein.Teichmuller.FockGoncharov.Positive.Decomposition

noncomputable section

open Matrix Matrix.SpecialLinearGroup MulAction
open scoped MatrixGroups

namespace FockGoncharovEdge

/-- An upper unitriangular matrix of size three. -/
abbrev up (a b c : ℚ) : SL(3, ℚ) := ⟨!![1, a, b; 0, 1, c; 0, 0, 1], by simp [det_fin_three]⟩

/-- A lower unitriangular matrix of size three. -/
abbrev lo (a b c : ℚ) : SL(3, ℚ) := ⟨!![1, 0, 0; a, 1, 0; b, c, 1], by simp [det_fin_three]⟩

/-- The lift of the longest element. -/
abbrev w₀ : SL(3, ℚ) := ((longestWord 2).map simpleReflectionLift).prod

/-- The matrix of the lift of the longest element. -/
theorem w₀_coe : (w₀ : Matrix (Fin 3) (Fin 3) ℚ) = !![0, 0, 1; 0, -1, 0; 1, 0, 0] := by
  decide +kernel

/-- A matrix with zeros below the diagonal is in the upper Borel subgroup. -/
theorem mem_upperBorel {g : SL(3, ℚ)} (h : (g : Matrix (Fin 3) (Fin 3) ℚ) 1 0 = 0 ∧
    (g : Matrix (Fin 3) (Fin 3) ℚ) 2 0 = 0 ∧ (g : Matrix (Fin 3) (Fin 3) ℚ) 2 1 = 0) :
    g ∈ upperBorel := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact h.1 | exact h.2.1 | exact h.2.2 | exact absurd hij (by decide)

/-- A matrix with zeros above the diagonal is in the lower Borel subgroup. -/
theorem mem_lowerBorel {g : SL(3, ℚ)} (h : (g : Matrix (Fin 3) (Fin 3) ℚ) 0 1 = 0 ∧
    (g : Matrix (Fin 3) (Fin 3) ℚ) 0 2 = 0 ∧ (g : Matrix (Fin 3) (Fin 3) ℚ) 1 2 = 0) :
    g ∈ lowerBorel := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact h.1 | exact h.2.1 | exact h.2.2 | exact absurd hij (by decide)

/-- The entries below the diagonal of an element of the upper Borel subgroup. -/
theorem upper_entries {g : SL(3, ℚ)} (h : g ∈ upperBorel) :
    (g : Matrix (Fin 3) (Fin 3) ℚ) 1 0 = 0 ∧ (g : Matrix (Fin 3) (Fin 3) ℚ) 2 0 = 0 ∧
      (g : Matrix (Fin 3) (Fin 3) ℚ) 2 1 = 0 :=
  ⟨@h 1 0 (by decide), @h 2 0 (by decide), @h 2 1 (by decide)⟩

/-- The entries above the diagonal of an element of the lower Borel subgroup. -/
theorem lower_entries {g : SL(3, ℚ)} (h : g ∈ lowerBorel) :
    (g : Matrix (Fin 3) (Fin 3) ℚ) 0 1 = 0 ∧ (g : Matrix (Fin 3) (Fin 3) ℚ) 0 2 = 0 ∧
      (g : Matrix (Fin 3) (Fin 3) ℚ) 1 2 = 0 :=
  ⟨@h 0 1 (by decide), @h 0 2 (by decide), @h 1 2 (by decide)⟩

/-- An element that fixes `B⁺` is upper triangular. -/
theorem upper_of_fix {g : SL(3, ℚ)} (h : g • flagPlus 2 ℚ = flagPlus 2 ℚ) : g ∈ upperBorel := by
  have h1 : (1 : SL(3, ℚ))⁻¹ * (g * 1) ∈ upperBorel := QuotientGroup.eq.1
    (show (QuotientGroup.mk 1 : FlagVariety 2 ℚ) = QuotientGroup.mk (g * 1) from h.symm)
  simpa using h1

/-- An element that fixes `B⁻` is lower triangular. -/
theorem lower_of_fix {g : SL(3, ℚ)} (h : g • flagMinus 2 ℚ = flagMinus 2 ℚ) : g ∈ lowerBorel := by
  have h1 : w₀⁻¹ * (g * w₀) ∈ upperBorel := QuotientGroup.eq.1
    (show (QuotientGroup.mk w₀ : FlagVariety 2 ℚ) = QuotientGroup.mk (g * w₀) from h.symm)
  obtain ⟨N, hN⟩ : ∃ N, N = w₀⁻¹ * (g * w₀) := ⟨_, rfl⟩
  rw [← hN] at h1
  have e : g * w₀ = w₀ * N := by rw [hN]; group
  have e' := congrArg (fun g : SL(3, ℚ) => (g : Matrix (Fin 3) (Fin 3) ℚ)) e
  simp only [coe_mul, w₀_coe] at e'
  obtain ⟨a1, a2, a3⟩ := upper_entries h1
  have b1 := congrFun (congrFun e' 0) 1
  have b2 := congrFun (congrFun e' 0) 0
  have b3 := congrFun (congrFun e' 1) 0
  simp [mul_apply, Fin.sum_univ_three] at b1 b2 b3
  exact mem_lowerBorel ⟨by linarith, by linarith, by linarith⟩

/-- The entries of a unitriangular matrix on and below the diagonal. -/
theorem unitriangular_entries {v : SL(3, ℚ)}
    (hv : v ∈ unitriangularSubgroup (id : Fin 3 → Fin 3) Function.injective_id) :
    v ∈ upperBorel ∧ ∀ i, (v : Matrix (Fin 3) (Fin 3) ℚ) i i = 1 := by
  obtain ⟨b, hb, rfl⟩ := hv
  exact ⟨b.2, fun i => congrFun (MonoidHom.mem_ker.1 hb) i⟩

/-- The entries of a lower unitriangular matrix on and above the diagonal. -/
theorem lowerUnitriangular_entries {u : SL(3, ℚ)}
    (hu : u ∈ unitriangularSubgroup (OrderDual.toDual : Fin 3 → (Fin 3)ᵒᵈ)
      OrderDual.toDual.injective) :
    u ∈ lowerBorel ∧ ∀ i, (u : Matrix (Fin 3) (Fin 3) ℚ) i i = 1 := by
  obtain ⟨b, hb, rfl⟩ := hu
  exact ⟨b.2, fun i => congrFun (MonoidHom.mem_ker.1 hb) i⟩

/-- The invariant of the oriented diagonal does not depend on the way in which the four flags are
brought into the form `(B⁻, v⁻¹B⁻, B⁺, uB⁺)`: the products of the entries of `v` and `u` next to the
diagonal agree. -/
theorem mul_entries_eq {v v' u u' : SL(3, ℚ)} (hv : v ∈ upperUnipotentStar 2 ℚ)
    (hv' : v' ∈ upperUnipotentStar 2 ℚ) (hu : u ∈ lowerUnipotentStar 2 ℚ)
    (hu' : u' ∈ lowerUnipotentStar 2 ℚ)
    (h : configurationSpace.mk (G := SL(3, ℚ)) ![flagMinus 2 ℚ, v⁻¹ • flagMinus 2 ℚ, flagPlus 2 ℚ,
        u • flagPlus 2 ℚ] =
      configurationSpace.mk ![flagMinus 2 ℚ, v'⁻¹ • flagMinus 2 ℚ, flagPlus 2 ℚ,
        u' • flagPlus 2 ℚ]) (j : Fin 2) :
    (v : Matrix (Fin 3) (Fin 3) ℚ) j.castSucc j.succ * (u : Matrix (Fin 3) (Fin 3) ℚ) j.succ
        j.castSucc =
      (v' : Matrix (Fin 3) (Fin 3) ℚ) j.castSucc j.succ * (u' : Matrix (Fin 3) (Fin 3) ℚ) j.succ
        j.castSucc := by
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact h)
  have g0 : g • flagMinus 2 ℚ = flagMinus 2 ℚ := congrFun hg 0
  have g1 : g • v'⁻¹ • flagMinus 2 ℚ = v⁻¹ • flagMinus 2 ℚ := congrFun hg 1
  have g2 : g • flagPlus 2 ℚ = flagPlus 2 ℚ := congrFun hg 2
  have g3 : g • u' • flagPlus 2 ℚ = u • flagPlus 2 ℚ := congrFun hg 3
  obtain ⟨M, hM⟩ : ∃ M, M = v * g * v'⁻¹ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = u⁻¹ * g * u' := ⟨_, rfl⟩
  have hMl : M ∈ lowerBorel := lower_of_fix (by
    rw [hM, mul_smul, mul_smul, g1, smul_inv_smul])
  have hNu : N ∈ upperBorel := upper_of_fix (by
    rw [hN, mul_smul, mul_smul, g3, inv_smul_smul])
  have eM : M * v' = v * g := by rw [hM]; group
  have eN : u * N = g * u' := by rw [hN]; group
  obtain ⟨hvb, v1⟩ := unitriangular_entries hv.1
  obtain ⟨hvb', v1'⟩ := unitriangular_entries hv'.1
  obtain ⟨hub, u1⟩ := lowerUnitriangular_entries hu.1
  obtain ⟨hub', u1'⟩ := lowerUnitriangular_entries hu'.1
  obtain ⟨a1, a2, a3⟩ := upper_entries (upper_of_fix g2)
  obtain ⟨b1, b2, b3⟩ := lower_entries (lower_of_fix g0)
  obtain ⟨m1, m2, m3⟩ := lower_entries hMl
  obtain ⟨n1, n2, n3⟩ := upper_entries hNu
  have c1 := (upper_entries hvb).1
  obtain ⟨c1', c2', c3'⟩ := upper_entries hvb'
  obtain ⟨d1, d2, d3⟩ := lower_entries hub
  have d1' := (lower_entries hub').1
  have eM' (i k) := congrFun (congrFun
    (congrArg (fun g : SL(3, ℚ) => (g : Matrix (Fin 3) (Fin 3) ℚ)) eM) i) k
  have eN' (i k) := congrFun (congrFun
    (congrArg (fun g : SL(3, ℚ) => (g : Matrix (Fin 3) (Fin 3) ℚ)) eN) i) k
  simp only [coe_mul, mul_apply, Fin.sum_univ_three] at eM' eN'
  have hd := g.2
  rw [det_fin_three, a1, a2, a3] at hd
  have k0 : (g : Matrix (Fin 3) (Fin 3) ℚ) 0 0 ≠ 0 := fun h => by simp [h] at hd
  have k1 : (g : Matrix (Fin 3) (Fin 3) ℚ) 1 1 ≠ 0 := fun h => by simp [h] at hd
  have k2 : (g : Matrix (Fin 3) (Fin 3) ℚ) 2 2 ≠ 0 := fun h => by simp [h] at hd
  have f00 := eM' 0 0
  have f01 := eM' 0 1
  have f10 := eM' 1 0
  have f11 := eM' 1 1
  have f12 := eM' 1 2
  have r00 := eN' 0 0
  have r01 := eN' 0 1
  have r10 := eN' 1 0
  have r11 := eN' 1 1
  have r21 := eN' 2 1
  simp only [a1, a2, a3, b1, b2, b3, m1, m2, m3, n1, n2, n3, c1, c1', c2', c3', d1, d2, d3,
    d1', v1, v1', u1, u1', mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
    at f00 f01 f10 f11 f12 r00 r01 r10 r11 r21
  rw [f00] at f01
  rw [f10, zero_mul, zero_add] at f11 f12
  rw [r00] at r10
  rw [r01, mul_zero, zero_add] at r11 r21
  rw [f11] at f12
  rw [r11] at r21
  fin_cases j
  · refine mul_right_cancel₀ (mul_ne_zero k0 k1) ?_
    show (v : Matrix (Fin 3) (Fin 3) ℚ) 0 1 * (u : Matrix (Fin 3) (Fin 3) ℚ) 1 0 * _ =
      (v' : Matrix (Fin 3) (Fin 3) ℚ) 0 1 * (u' : Matrix (Fin 3) (Fin 3) ℚ) 1 0 * _
    linear_combination (g : Matrix (Fin 3) (Fin 3) ℚ) 0 0 * (v' : Matrix (Fin 3) (Fin 3) ℚ) 0 1 *
      r10 - (u : Matrix (Fin 3) (Fin 3) ℚ) 1 0 * (g : Matrix (Fin 3) (Fin 3) ℚ) 0 0 * f01
  · refine mul_right_cancel₀ (mul_ne_zero k1 k2) ?_
    show (v : Matrix (Fin 3) (Fin 3) ℚ) 1 2 * (u : Matrix (Fin 3) (Fin 3) ℚ) 2 1 * _ =
      (v' : Matrix (Fin 3) (Fin 3) ℚ) 1 2 * (u' : Matrix (Fin 3) (Fin 3) ℚ) 2 1 * _
    linear_combination (g : Matrix (Fin 3) (Fin 3) ℚ) 1 1 * (v' : Matrix (Fin 3) (Fin 3) ℚ) 1 2 *
      r21 - (u : Matrix (Fin 3) (Fin 3) ℚ) 2 1 * (g : Matrix (Fin 3) (Fin 3) ℚ) 1 1 * f12

/-- The right factor of the upper matrix of the example in `B⁻w₀B⁻`. -/
abbrev lowerFactor : SL(3, ℚ) :=
  ⟨!![1, 0, 0; -3 / 2, 1 / 2, 0; 1, -1, 2], by simp [det_fin_three]⟩

/-- The upper matrix of the example is in `U_*^+`. -/
theorem up_mem : up (-1) 2 (-3) ∈ upperUnipotentStar 2 ℚ := by
  refine ⟨⟨⟨up (-1) 2 (-3), mem_upperBorel ⟨rfl, rfl, rfl⟩⟩, ?_, rfl⟩, ?_⟩
  · rw [SetLike.mem_coe, MonoidHom.mem_ker]
    funext i
    fin_cases i <;> rfl
  · have e : up (-1) 2 (-3) = lo (-3 / 2) (1 / 2) (-1) * w₀ * lowerFactor := by
      refine Subtype.ext ?_
      rw [coe_mul, coe_mul, w₀_coe]
      decide +kernel
    exact DoubleCoset.mem_doubleCoset.2 ⟨_, mem_lowerBorel ⟨rfl, rfl, rfl⟩, _,
      mem_lowerBorel ⟨rfl, rfl, rfl⟩, e⟩

/-- The lower matrix of the example is in `U_*^-`. -/
theorem lo_mem : lo (-1) 1 (-2) ∈ lowerUnipotentStar 2 ℚ := by
  refine ⟨⟨⟨lo (-1) 1 (-2), mem_lowerBorel ⟨rfl, rfl, rfl⟩⟩, ?_, rfl⟩, ?_⟩
  · rw [SetLike.mem_coe, MonoidHom.mem_ker]
    funext i
    fin_cases i <;> rfl
  · refine DoubleCoset.mem_doubleCoset.2 ⟨up (-2) 1 (-1), mem_upperBorel ⟨rfl, rfl, rfl⟩,
      up (-2) 1 (-1), mem_upperBorel ⟨rfl, rfl, rfl⟩, ?_⟩
    refine Subtype.ext ?_
    rw [coe_mul, coe_mul, w₀_coe]
    decide +kernel

/-- The invariant of the oriented diagonal combines the entries next to the diagonal from both of
its ends: for `v` with the entries `-1`, `-3` and `u` with the entries `-1`, `-2` it is `(1, 6)`. -/
theorem edgeProjection_example : ∃ h, ∀ j, ((edgeProjection (n := 2) (K := ℚ) id
    (configurationSpace.mk ![flagMinus 2 ℚ, (up (-1) 2 (-3))⁻¹ • flagMinus 2 ℚ, flagPlus 2 ℚ,
      lo (-1) 1 (-2) • flagPlus 2 ℚ])).get h j : ℚ) = ![1, 6] j := by
  refine ⟨⟨_, up_mem, _, lo_mem, rfl⟩, fun j => ?_⟩
  have h : ∃ vu : SL(3, ℚ) × SL(3, ℚ), vu.1 ∈ upperUnipotentStar 2 ℚ ∧
      vu.2 ∈ lowerUnipotentStar 2 ℚ ∧ configurationSpace.mk (G := SL(3, ℚ)) ![flagMinus 2 ℚ,
        vu.1⁻¹ • flagMinus 2 ℚ, flagPlus 2 ℚ, vu.2 • flagPlus 2 ℚ] =
      configurationSpace.comap id (configurationSpace.mk ![flagMinus 2 ℚ,
        (up (-1) 2 (-3))⁻¹ • flagMinus 2 ℚ, flagPlus 2 ℚ, lo (-1) 1 (-2) • flagPlus 2 ℚ]) :=
    ⟨(_, _), up_mem, lo_mem, rfl⟩
  have key := mul_entries_eq h.choose_spec.1 up_mem h.choose_spec.2.1 lo_mem h.choose_spec.2.2
  have hval : ∀ i : Fin 2, (up (-1) 2 (-3) : Matrix (Fin 3) (Fin 3) ℚ) i.castSucc i.succ *
      (lo (-1) 1 (-2) : Matrix (Fin 3) (Fin 3) ℚ) i.succ i.castSucc = ![1, 6] i := by
    decide +kernel
  have hne : ∀ i : Fin 2, (![1, 6] : Fin 2 → ℚ) i ≠ 0 := by decide +kernel
  show ((quadrupleEdgeInvariant 2 ℚ _ j : ℚˣ) : ℚ) = _
  rw [quadrupleEdgeInvariant, dif_pos h, diagonalEdgeInvariant, dif_pos fun i => by
    rw [key, hval]; exact hne i]
  exact (key j).trans (hval j)

end FockGoncharovEdge

end
