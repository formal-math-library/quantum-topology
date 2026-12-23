import Canon.AlgebraicGeometry.Perverse.LocalConstant
import Canon.AlgebraicGeometry.Perverse.LocalConstant.Sanity
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

open CategoryTheory Module LocalGaloisGroup LocalConstantSanity PowerSeries

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.Perverse.LocalConstant

/-- The adjunction map `j_! ℚ → j_* ℚ`: the identity on `F_η̄`, zero on stalks (`0 → ℚ^I`). -/
def jShriekToStar : jShriekTriv ⟶ jStarTriv :=
  ⟨𝟙 _, 0, by
    rw [show jShriekTriv.sp = 0 from rfl, LinearMap.comp_zero]
    ext x
    simp⟩

/-- The terms: `j_! ℚ` in degree `0`, `j_* ℚ` in degree `1`, `0` elsewhere. -/
def coneX (i : ℤ) : (toy 1).TraitSheaf ℚ :=
  if i = 0 then jShriekTriv else if i = 1 then jStarTriv else TraitSheaf.zero toy_p_ne_zero

theorem coneX_zero : coneX 0 = jShriekTriv := if_pos rfl

theorem coneX_one : coneX 1 = jStarTriv := by simp [coneX]

/-- The differentials: the adjunction map `K^0 → K^1`, zero elsewhere. -/
def coneD (i j : ℤ) : coneX i ⟶ coneX j :=
  if h : i = 0 ∧ j = 1 then
    eqToHom (by rw [h.1, coneX_zero]) ≫ jShriekToStar ≫ eqToHom (by rw [h.2, coneX_one])
  else 0

theorem coneD_of_not {i j : ℤ} (h : ¬ (i = 0 ∧ j = 1)) : coneD i j = 0 := dif_neg h

/-- The complex `[j_! ℚ → j_* ℚ]` on `toy 1`, in degrees `0` and `1` (quasi-isomorphic to the
punctual `δ` in degree `1`).
Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
def coneComplex : (toy 1).TraitComplex ℚ where
  X := coneX
  d := coneD
  shape i j hij := coneD_of_not fun h => hij (by simp [h.1, h.2])
  d_comp_d' i j k _ _ := by
    by_cases h : i = 0 ∧ j = 1
    · rw [coneD_of_not (j := k) (by omega), Limits.comp_zero]
    · rw [coneD_of_not h, Limits.zero_comp]
  bounded := ⟨1, fun i hi => by
    have h0 : i ≠ 0 := by rintro rfl; simp at hi
    have h1 : i ≠ 1 := by rintro rfl; simp at hi
    simp only [coneX, if_neg h0, if_neg h1]
    exact ⟨finrank_fin_fun ℚ, finrank_fin_fun ℚ⟩⟩

/-- The terms of `coneComplex` are not zero: `K^0_η̄ = ℚ` and `K^1_t̄ = ℚ^I = ℚ`. -/
theorem coneComplex_ranks : (coneComplex.X 0).rank = 1 ∧ (coneComplex.X 1).rankAt = 1 := by
  refine ⟨?_, ?_⟩
  · show (coneX 0).rank = 1
    rw [coneX_zero]
    exact jShriekTriv_inv.2.1
  · show (coneX 1).rankAt = 1
    rw [coneX_one]
    exact jStarTriv_inv.2.2

/-- The triplet `(Spec 𝔽₂[[t]], j_! sign, dt)`: the wild Artin–Schreier sign character of
`toy 1` (Swan conductor `1`) extended by zero, and the form `dt`.
Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
def tripletModel : (toy 1).Triplet R₂ K₂ ℚ := ⟨.single jShriekSign 0, dt, dt_ne_zero, dt_mem⟩

/-- The tame `G = μ₂ × Gal(𝔽₉/𝔽₃)` of `𝔽₉((t^{1/2}))/𝔽₃((t))`, `p = 3`: `G^{(v)} = I = μ₂ × 1`
for `v ≤ 0` and `1` for `v > 0` (tame: `P = 1`). -/
abbrev tame : LocalGaloisGroup.{0} where
  G := C₂ × C₂
  p := 3
  prime := Nat.prime_three
  ramification v := if v ≤ 0 then (⊤ : Subgroup C₂).prod ⊥ else ⊥
  antitone v w hvw := by
    dsimp only
    split_ifs with h₁ h₂ <;>
      first | exact le_rfl | exact bot_le | exact absurd (hvw.trans h₁) h₂
  isClosed _ := isClosed_discrete _
  normal _ := Subgroup.normal_of_isMulCommutative _
  leftContinuous v hv := by
    rw [if_neg (not_le.2 hv)]
    refine (eq_bot_iff.2 (iInf_le_of_le ⟨v / 2, Set.mem_Iio.2 (by linarith)⟩ ?_)).symm
    simp [show ¬ v / 2 ≤ 0 by linarith]
  separated := eq_bot_iff.2 (iInf_le_of_le 1 (by simp))
  isProP g hg _ _ h1 := ⟨0, by
    have hP : (⨆ v : Set.Ioi (0 : ℝ), (if (v : ℝ) ≤ 0 then (⊤ : Subgroup C₂).prod ⊥ else ⊥ :
        Subgroup (C₂ × C₂))) = ⊥ :=
      iSup_eq_bot.2 fun v => if_neg (not_le.2 v.2)
    rw [hP] at hg
    have hc : ((⊥ : Subgroup (C₂ × C₂)).topologicalClosure : Set (C₂ × C₂)) = {1} := by
      rw [Subgroup.topologicalClosure_coe, Subgroup.coe_bot, closure_discrete]
    have : g = 1 := by
      have := (Set.ext_iff.1 hc g).1 hg
      exact this
    rw [this, one_pow]
    exact h1⟩

theorem mem_inertia_tame (g : tame.G) : g ∈ tame.inertia ↔ g.2 = 1 := by
  show g ∈ (if (0 : ℝ) ≤ 0 then (⊤ : Subgroup C₂).prod ⊥ else ⊥) ↔ _
  rw [if_pos le_rfl, Subgroup.mem_prod]
  simp

/-- The tame Frobenius section `σ(i, f) = (1, f)`: kills `I = μ₂ × 1`, lifts `G/I`.
Catalogue: rt-not-fibre-canonical-tame-prolongation-det. -/
def tameFrobenius : tame.FrobeniusSection where
  toHom := (MonoidHom.inr C₂ C₂).comp (MonoidHom.snd C₂ C₂)
  continuous_toHom := continuous_of_discreteTopology
  map_inertia g hg := by
    rw [mem_inertia_tame] at hg
    show ((1 : C₂), g.2) = 1
    rw [hg]
    rfl
  inv_mul_mem g := by
    rw [mem_inertia_tame]
    show g.2⁻¹ * g.2 = 1
    exact inv_mul_cancel _

/-- `tameFrobenius` is not the identity: it kills the generator `(g₀, 1)` of `I`. -/
theorem tameFrobenius_ne_id : tameFrobenius.toHom ≠ MonoidHom.id _ := fun h => by
  have := DFunLike.congr_fun h ((g₀, 1) : C₂ × C₂)
  have h2 : ((1 : C₂), (1 : C₂)) = (g₀, 1) := this
  have h3 := congrArg (fun x : C₂ × C₂ => sgn x.1) h2
  simp only [map_one, sgn_g₀] at h3
  norm_num at h3

end RT.Witnesses.AlgebraicGeometry.Perverse.LocalConstant
