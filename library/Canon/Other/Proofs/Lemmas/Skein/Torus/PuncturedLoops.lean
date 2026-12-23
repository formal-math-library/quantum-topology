import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedSymmetry
import Canon.Other.Proofs.Skein.LoopClass

/-!
# The two resolutions of the crossing in the punctured torus, as loops

With `a` and `b` the classes of the longitude and the meridian at their common point, the curve
`x₃` is represented by the path along the longitude and then the meridian, and the other
resolution by the path along the longitude and then back along the meridian.

## Main results

* `Skein.Torus.loopRepresents_resolutions`
-/

noncomputable section

open scoped unitInterval Manifold
open Real

namespace Canon.Skein.Torus

/-- The angle coordinates are continuous. -/
lemma continuous_angleMap : Continuous (angleMap 1) :=
  (contMDiff_angleMap 1).continuous

/-- Points of the angle plane whose two coordinates are not both odd multiples of `π` avoid the
puncture. -/
lemma angleMap_ne_puncture_of_forall {v : ℝ × ℝ}
    (h : ∀ m n : ℤ, v.1 = π + 2 * π * m → v.2 = π + 2 * π * n → False) :
    angleMap 1 v ≠ puncture := by
  rw [puncture_eq_angleMap]
  intro e
  obtain ⟨⟨m, hm⟩, n, hn⟩ := angleMap_one_eq_iff.1 e
  exact h m n (by rw [hm]; ring) (by rw [hn]; ring)

/-- The segment between two angle points. -/
def angleSegment (u v : ℝ × ℝ) : Path u v where
  toFun t := (1 - (t : ℝ)) • u + (t : ℝ) • v
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The path once along the longitude, then once along the meridian in the direction `τ`. -/
def cornerLift (τ : ℝ) : Path ((0, 0) : ℝ × ℝ) (2 * π, τ * (2 * π)) :=
  (angleSegment (0, 0) (2 * π, 0)).trans (angleSegment (2 * π, 0) (2 * π, τ * (2 * π)))

/-- The diagonal of direction `τ` with its tails to the corners. -/
def diagonalLift (τ : ℝ) : Path ((0, 0) : ℝ × ℝ) (2 * π, τ * (2 * π)) :=
  ((angleSegment (0, 0) (0, -(τ * π))).trans (angleSegment (0, -(τ * π)) (2 * π, τ * π))).trans
    (angleSegment (2 * π, τ * π) (2 * π, τ * (2 * π)))

/-- Between the corner and the diagonal nothing meets the puncture. -/
lemma angleMap_interpolate_ne_puncture {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (s t : I) :
    angleMap 1 ((1 - (s : ℝ)) • cornerLift τ t + (s : ℝ) • diagonalLift τ t) ≠ puncture := by
  refine angleMap_ne_puncture_of_forall fun m n hm hn => ?_
  obtain ⟨hs₀, hs₁⟩ := s.2
  obtain ⟨ht₀, ht₁⟩ := t.2
  have hπ := pi_pos
  simp only [cornerLift, diagonalLift, Path.trans_apply, angleSegment, Path.coe_mk_mk] at hm hn
  split_ifs at hm hn <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hm hn
  · -- on the first tail the point is strictly left of the puncture unless it lies on the axis
    have e : (1 - (s : ℝ)) * (4 * t) + 0 = 1 + 2 * m :=
      mul_right_cancel₀ (b := π) hπ.ne' (by linear_combination hm)
    have h1 : (2 * m + 1 : ℝ) ≤ 1 := by nlinarith
    have h0 : (0 : ℝ) ≤ 2 * m + 1 := by nlinarith
    have hm0 : m = 0 := by
      have : (-1 : ℝ) < m ∧ (m : ℝ) < 1 := ⟨by linarith, by linarith⟩
      have : -1 < m ∧ m < 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      omega
    subst hm0
    push_cast at e
    have hs : (s : ℝ) = 0 := by nlinarith
    rw [hs] at hn
    have hn' : (2 * n + 1 : ℝ) = 0 := mul_right_cancel₀ (b := π) hπ.ne' (by linear_combination -hn)
    have : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast hn'
    omega
  · have e : (1 - (s : ℝ)) * (4 * t) + s * (2 * (4 * t - 1)) = 1 + 2 * m :=
      mul_right_cancel₀ (b := π) hπ.ne' (by linear_combination hm)
    have ey : τ * (s * (8 * t - 3)) = 1 + 2 * n :=
      mul_right_cancel₀ (b := π) hπ.ne' (by linear_combination hn)
    have hm0 : m = 0 := by
      have : (-1 : ℝ) < m ∧ (m : ℝ) < 1 := ⟨by nlinarith, by nlinarith⟩
      have : -1 < m ∧ m < 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      omega
    subst hm0
    push_cast at e
    rcases hτ with rfl | rfl
    all_goals
      have hn1 : (n : ℝ) = -1 ∨ (n : ℝ) = 0 := by
        have : (-2 : ℝ) < n ∧ (n : ℝ) < 1 := ⟨by nlinarith, by nlinarith⟩
        have : -2 < n ∧ n < 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
        rcases (by omega : n = -1 ∨ n = 0) with rfl | rfl <;> simp
      rcases hn1 with h | h <;> rw [h] at ey <;> nlinarith
  · -- on the last tail the first coordinate is a multiple of `2 π`
    have h : (2 * m + 1 : ℝ) = 2 :=
      mul_right_cancel₀ (b := π) hπ.ne' (by linear_combination -hm)
    have : (2 * m + 1 : ℤ) = 2 := by exact_mod_cast h
    omega

/-- The common point of the longitude and the meridian. -/
abbrev crossingPoint : punctured := x₁ 0

lemma x₂_zero : x₂ 0 = crossingPoint :=
  Subtype.ext (by rw [coe_x₂, coe_x₁]; simp)

/-- A curve of the punctured torus closes up after one period. -/
def periodPath (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured) : Path (γ 0) (γ 0) where
  toFun t := γ t
  continuous_toFun := γ.contMDiff_toFun.continuous.comp continuous_subtype_val
  source' := rfl
  target' := by simpa using γ.periodic 0

/-- A closed curve represents its class at its starting point. -/
lemma loopRepresents_of_eq {X : Type*} [TopologicalSpace X] {γ : ℝ → X} {y : X}
    (l : Path (γ 0) (γ 0)) (h : γ 0 = y) (hl : ∀ t : I, l t = γ t) :
    LoopRepresents γ (FundamentalGroup.fromPath (.mk (l.cast h.symm h.symm))) := by
  subst h
  exact ⟨l, Path.refl _, hl, by simp [Path.refl_symm]⟩

/-- The class of the longitude at the crossing. -/
def longitudeClass : FundamentalGroup punctured crossingPoint :=
  FundamentalGroup.fromPath (.mk (periodPath x₁))

/-- The class of the meridian at the crossing. -/
def meridianClass : FundamentalGroup punctured crossingPoint :=
  FundamentalGroup.fromPath (.mk ((periodPath x₂).cast x₂_zero.symm x₂_zero.symm))

/-- The longitude represents its class. -/
lemma loopRepresents_longitudeClass : LoopRepresents x₁ longitudeClass :=
  ⟨periodPath x₁, Path.refl _, fun _ => rfl, by simp [longitudeClass, Path.refl_symm]⟩

/-- The meridian represents its class. -/
lemma loopRepresents_meridianClass : LoopRepresents x₂ meridianClass :=
  loopRepresents_of_eq (periodPath x₂) x₂_zero fun _ => rfl

open Path.Homotopic.Quotient in
/-- The resolutions of the crossing of the longitude and the meridian are represented by the
products of their classes. -/
theorem loopRepresents_resolutions :
    LoopRepresents x₃ (meridianClass * longitudeClass) ∧
      LoopRepresents otherResolution (meridianClass⁻¹ * longitudeClass) := by
  set α := periodPath x₁
  set β := (periodPath x₂).cast x₂_zero.symm x₂_zero.symm
  -- a diagonal with its tails
  have key : ∀ (τ : ℝ) (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured)
      (δ : Path crossingPoint crossingPoint), (τ = 1 ∨ τ = -1) →
      (∀ t, (γ t : Torus) = angleMap 1 (2 * π * t, -(τ * π) + τ * (2 * π * t))) →
      (∀ t : I, (δ t : Torus) = angleMap 1 (0, τ * (2 * π * t))) →
      LoopRepresents γ (FundamentalGroup.fromPath (mk (α.trans δ))) := by
    intro τ γ δ hτ hγ hδ
    have hp : ∀ t : I, angleMap 1 ((0, -(τ * π * t)) : ℝ × ℝ) ≠ puncture := fun t =>
      angleMap_ne_puncture_of_forall fun m n hm _ => by
        have h : (2 * m + 1 : ℝ) = 0 :=
          mul_right_cancel₀ (b := π) pi_ne_zero (by linear_combination -hm)
        have : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast h
        omega
    let p : Path crossingPoint (γ 0) :=
      { toFun := fun t => ⟨angleMap 1 (0, -(τ * π * t)), hp t⟩
        continuous_toFun := (continuous_angleMap.comp (by fun_prop)).subtype_mk _
        source' := Subtype.ext (by simp [coe_x₁])
        target' := Subtype.ext (by simp [hγ]) }
    refine ⟨periodPath γ, p, fun _ => rfl, congrArg FundamentalGroup.fromPath (eq.2 ?_)⟩
    refine ⟨{ toFun := fun q => ⟨angleMap 1 ((1 - (q.1 : ℝ)) • cornerLift τ q.2 +
        (q.1 : ℝ) • diagonalLift τ q.2), angleMap_interpolate_ne_puncture hτ q.1 q.2⟩
              continuous_toFun := (continuous_angleMap.comp (by fun_prop)).subtype_mk _
              map_zero_left := fun t => Subtype.ext ?_
              map_one_left := fun t => Subtype.ext ?_
              prop' := fun s t ht => Subtype.ext ?_ }⟩
    · simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      show _ = ((α.trans δ) t : Torus)
      simp only [cornerLift, Path.trans_apply, angleSegment, Path.coe_mk_mk]
      split_ifs with h
      · show _ = (x₁ _ : Torus)
        rw [coe_x₁]
        congr 1
        ext <;> simp <;> ring
      · rw [hδ]
        refine angleMap_one_eq_iff.2 ⟨⟨1, ?_⟩, 0, ?_⟩ <;> simp <;> ring
    · simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
      show _ = (((p.trans (periodPath γ)).trans p.symm) t : Torus)
      simp only [diagonalLift, Path.trans_apply, angleSegment, Path.coe_mk_mk]
      split_ifs with h h'
      · show _ = angleMap 1 _
        congr 1
        ext <;> simp <;> ring
      · show _ = (γ _ : Torus)
        rw [hγ]
        congr 1
        ext <;> simp <;> ring
      · show _ = angleMap 1 _
        refine angleMap_one_eq_iff.2 ⟨⟨1, ?_⟩, ?_⟩
        · simp; ring
        · rcases hτ with rfl | rfl
          · exact ⟨1, by simp; ring⟩
          · exact ⟨-1, by simp; ring⟩
    · have hz : ((α.trans δ) 0 : Torus) = angleMap 1 (0, 0) := by simp [coe_x₁]
      rcases ht with rfl | rfl
      · simp [cornerLift, diagonalLift, coe_x₁]
      · simp [cornerLift, diagonalLift, coe_x₁]
        rcases hτ with rfl | rfl
        · exact angleMap_one_eq_iff.2 ⟨⟨1, by simp; ring⟩, 1, by simp; ring⟩
        · exact angleMap_one_eq_iff.2 ⟨⟨1, by simp; ring⟩, -1, by simp; ring⟩
  refine ⟨key 1 x₃ β (Or.inl rfl) (fun t => ?_) (fun t => ?_),
    key (-1) otherResolution β.symm (Or.inr rfl) (fun t => ?_) (fun t => ?_)⟩
  · rw [coe_x₃]
    exact angleMap_one_eq_iff.2 ⟨⟨0, by simp⟩, 1, by simp; ring⟩
  · show (x₂ t : Torus) = _
    rw [coe_x₂, one_mul]
  · rw [coe_otherResolution]
    exact angleMap_one_eq_iff.2 ⟨⟨0, by simp⟩, 0, by simp; ring⟩
  · show (x₂ ((unitInterval.symm t : I) : ℝ) : Torus) = _
    rw [coe_x₂]
    exact angleMap_one_eq_iff.2 ⟨⟨0, by simp⟩, 1, by simp; ring⟩

end Canon.Skein.Torus

end
