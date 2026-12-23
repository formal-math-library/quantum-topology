import Canon.Other.Proofs.Lemmas.Subfactor.CommutantShift

/-!
# Expectations between higher relative commutants

Push-down and the conditional expectation in the second index between the higher relative
commutants of a Jones tower, and the total weight of a basis of a step.

## Main results

* `Canon.Subfactor.JonesTower.exists_expectation`
* `Canon.Subfactor.JonesTower.sum_tr_basis`
* `Canon.Subfactor.JonesTower.finrank_map_mulRight_proj`
-/

noncomputable section

universe u

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra

namespace JonesTower

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M} (T : N.JonesTower)

/-- A basis of one step of the tower has total squared norm the index. -/
theorem sum_tr_basis (n : ℕ) {B : Finset (T.obj (n + 1))} (hB : (T.sub n).IsPimsnerPopaBasis B) :
    ∑ b ∈ B, tr (b * star b) = ((N.index.toReal⁻¹ : ℝ) : ℂ)⁻¹ := by
  have hP := T.isBasicConstruction n
  have h : ∀ b, tr (T.incl (n + 1) b * T.proj n * T.incl (n + 1) (star b)) =
      ((N.index.toReal⁻¹ : ℝ) : ℂ) * tr (b * star b) := fun b => by
    rw [tr_mul_comm, ← mul_assoc, ← map_mul, T.tr_incl_mul_proj n, tr_mul_comm (star b)]
  have h1 := congrArg tr (hP.sum_ι_mul_proj_mul_ι hB)
  rw [map_sum, tr_one, Finset.sum_congr rfl fun b _ => h b, ← Finset.mul_sum] at h1
  exact eq_inv_of_mul_eq_one_right h1

/-- The expectation onto the lower algebra, inside the relative commutants of `P_i`. -/
theorem exists_expectation {i n : ℕ} (h : i ≤ n) {X : T.obj (n + 1)}
    (hX : X ∈ T.higherRelativeCommutant (h.trans n.le_succ)) :
    ∃ Z ∈ T.higherRelativeCommutant h, T.incl n Z = ((T.sub n).condExp X : T.obj (n + 1)) ∧
      (∀ W, tr (W * Z) = tr (T.incl n W * X)) ∧
        T.proj n * T.incl (n + 1) X * T.proj n = T.incl (n + 1) (T.incl n Z) * T.proj n := by
  obtain ⟨Z, hZ⟩ : ((T.sub n).condExp X : T.obj (n + 1)) ∈ Set.range (T.incl n) :=
    T.coe_sub n ▸ ((T.sub n).condExp X).2
  have hmem : ∀ W, T.incl n W ∈ T.sub n := fun W => by
    rw [← SetLike.mem_coe, T.coe_sub]
    exact ⟨W, rfl⟩
  refine ⟨Z, ?_, hZ, fun W => ?_, by rw [(T.isBasicConstruction n).proj_mul_ι_mul_proj, hZ]⟩
  · rw [T.mem_higherRelativeCommutant_iff] at hX ⊢
    intro a
    refine injective_of_tr_eq _ (T.tr_incl n) ?_
    have ha := hX a
    rw [T.inclLE_succ h, StarAlgHom.comp_apply] at ha
    have h1 := congrArg Subtype.val ((T.sub n).condExp_mul_left ⟨_, hmem (T.inclLE h a)⟩ X)
    have h2 := congrArg Subtype.val ((T.sub n).condExp_mul_right X ⟨_, hmem (T.inclLE h a)⟩)
    simp only [MulMemClass.coe_mul] at h1 h2
    rw [map_mul, map_mul, hZ, ← h1, ← h2, ha]
  · rw [← T.tr_incl n, map_mul, hZ]
    exact (T.sub n).trace_mul_condExp ⟨_, hmem W⟩ X

/-- Push-down inside the higher relative commutants. -/
theorem exists_push_succ {i n : ℕ} (h : i ≤ n) {y : T.obj (n + 2)}
    (hy : y ∈ T.higherRelativeCommutant (h.trans (Nat.le_add_right n 2))) :
    ∃ w ∈ T.higherRelativeCommutant (h.trans n.le_succ),
      y * T.proj n = T.incl (n + 1) w * T.proj n := by
  have hP := T.isBasicConstruction n
  obtain ⟨w, hw⟩ := hP.exists_mul_proj_eq_of_hasFiniteIndex (T.hasFiniteIndex_sub n) y
  refine ⟨w, ?_, hw⟩
  rw [T.mem_higherRelativeCommutant_iff] at hy ⊢
  intro a
  refine hP.ι_mul_proj_injective ?_
  have ha := hy a
  rw [T.inclLE_succ (h.trans n.le_succ), StarAlgHom.comp_apply] at ha
  rw [T.inclLE_succ h, StarAlgHom.comp_apply] at ha ⊢
  rw [map_mul, map_mul, mul_assoc, ← hw, ← mul_assoc, ha, mul_assoc, ← T.proj_mul_incl_incl,
    ← mul_assoc, hw, mul_assoc, T.proj_mul_incl_incl, mul_assoc]

theorem map_mulRight_proj {i n : ℕ} (h : i ≤ n) :
    (T.higherRelativeCommutant (h.trans (Nat.le_add_right n 2))).toSubalgebra.toSubmodule.map
        (LinearMap.mulRight ℂ (T.proj n)) =
      LinearMap.range ((LinearMap.mulRight ℂ (T.proj n)).comp
        ((T.incl (n + 1)).toAlgHom.toLinearMap.comp
          (T.higherRelativeCommutant (h.trans n.le_succ)).toSubalgebra.val.toLinearMap)) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨w, hw, hyw⟩ := T.exists_push_succ h hy
    exact ⟨⟨w, hw⟩, hyw.symm⟩
  · rintro _ ⟨w, rfl⟩
    exact ⟨T.incl (n + 1) w.1, T.incl_mem_higherRelativeCommutant (h.trans n.le_succ) w.2, rfl⟩

theorem finrank_map_mulRight_proj {i n : ℕ} (h : i ≤ n) :
    Module.finrank ℂ
        ((T.higherRelativeCommutant (h.trans (Nat.le_add_right n 2))).toSubalgebra.toSubmodule.map
          (LinearMap.mulRight ℂ (T.proj n))) =
      Module.finrank ℂ (T.higherRelativeCommutant (h.trans n.le_succ)) := by
  rw [T.map_mulRight_proj h, LinearMap.finrank_range_of_inj fun a b hab => Subtype.ext
    ((T.isBasicConstruction n).ι_mul_proj_injective hab)]
  rfl

end JonesTower

end Canon.Subfactor

end
