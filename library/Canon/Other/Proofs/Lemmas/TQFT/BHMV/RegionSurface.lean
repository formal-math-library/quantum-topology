import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PlanarRegion
import Canon.Other.Proofs.Skein.Curves
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# A planar region is a surface of finite type

Radial reparametrisations near the rims stretch the open disc with round holes to the plane
without the centres of the holes, so it is a sphere without finitely many points.

## Main results

* `Canon.BHMVPlanar.isFiniteTypeSurface_planarRegion`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold

namespace Canon.BHMVPlanar

variable {g : ℕ}

/-- A map which changes only the distances to the centres of the holes and to the origin. -/
def radialMap (A : Fin g → ℂ → ℝ) (B : ℂ → ℝ) (z : ℂ) : ℂ :=
  z + (∑ i, A i z • (z - ((3 * ((i : ℝ) + 1) : ℝ) : ℂ)) + B z • z)

/-- Near a hole a radial map moves along the rays from its centre, elsewhere along those from the
origin, if the changes are supported there. -/
lemma radialMap_cases {A : Fin g → ℂ → ℝ} {B : ℂ → ℝ}
    (hA : ∀ (i : Fin g) (z : ℂ), 5 / 4 ≤ ‖z - ((3 * ((i : ℝ) + 1) : ℝ) : ℂ)‖ → A i z = 0)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 3 * g + 13 / 8 → B z = 0) :
    (∀ (i : Fin g) (z : ℂ), ‖z - ((3 * ((i : ℝ) + 1) : ℝ) : ℂ)‖ < 5 / 4 →
      radialMap A B z - ((3 * ((i : ℝ) + 1) : ℝ) : ℂ) =
        (1 + A i z) • (z - ((3 * ((i : ℝ) + 1) : ℝ) : ℂ)) ∧ ‖z‖ < 3 * g + 3 / 2 ∧
      ∀ j, j ≠ i → 5 / 4 < ‖z - ((3 * ((j : ℝ) + 1) : ℝ) : ℂ)‖) ∧
    ∀ z : ℂ, (∀ i : Fin g, 5 / 4 ≤ ‖z - ((3 * ((i : ℝ) + 1) : ℝ) : ℂ)‖) →
      radialMap A B z = (1 + B z) • z := by
  refine ⟨fun i z hz => ?_, fun z hz => ?_⟩
  · have hz' : ‖z‖ < 3 * g + 3 / 2 := by
      have h1 : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
      have h := norm_sub_norm_le z (((3 * ((i : ℝ) + 1) : ℝ) : ℂ))
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
      linarith
    have hfar : ∀ j, j ≠ i → 5 / 4 < ‖z - ((3 * ((j : ℝ) + 1) : ℝ) : ℂ)‖ := fun j hj => by
      have h1 : (3 : ℝ) ≤ |3 * (((i : ℕ) : ℝ) + 1) - 3 * (((j : ℕ) : ℝ) + 1)| := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with h | h
        · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
          rw [abs_of_nonneg (by linarith)]
          linarith
        · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
          rw [abs_of_nonpos (by linarith)]
          linarith
      have h := norm_sub_le_norm_sub_add_norm_sub ((3 * ((i : ℝ) + 1) : ℝ) : ℂ) z
        ((3 * ((j : ℝ) + 1) : ℝ) : ℂ)
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev _ z] at h
      linarith
    refine ⟨?_, hz', hfar⟩
    rw [radialMap, Finset.sum_eq_single i (fun j _ hj => by rw [hA j z (hfar j hj).le, zero_smul])
      (by simp), hB z (by linarith), zero_smul, add_zero, add_smul, one_smul]
    abel
  · rw [radialMap, Finset.sum_eq_zero fun i _ => by rw [hA i z (hz i), zero_smul], zero_add,
      add_smul, one_smul]

/-- An open disc with round holes is a surface of finite type. -/
theorem isFiniteTypeSurface_planarRegion (g : ℕ) :
    IsFiniteTypeSurface 𝓘(ℝ, ℝ × ℝ) (planarRegion g) := by
  set R : ℝ := 3 * g + 2 with hR
  set S : ℝ := 3 * g + 13 / 8 with hS
  have hSR : S < R := by linarith
  have hS0 : 0 < S := by positivity
  let c : Fin g → ℂ := fun i => ((3 * ((i : ℝ) + 1) : ℝ) : ℂ)
  let A : Fin g → ℂ → ℝ := fun i z => min (5 * (‖z - c i‖ - 1)) ‖z - c i‖ / ‖z - c i‖ - 1
  let A' : Fin g → ℂ → ℝ := fun i w => max (1 + ‖w - c i‖ / 5) ‖w - c i‖ / ‖w - c i‖ - 1
  let B : ℂ → ℝ := fun z => S * (R - S) / ((R - max ‖z‖ S) * max ‖z‖ S) - 1
  let B' : ℂ → ℝ := fun w => (R - S * (R - S) / max ‖w‖ S) / max ‖w‖ S - 1
  let e := Complex.equivRealProdCLM
  have hA : ∀ (i : Fin g) (z : ℂ), 5 / 4 ≤ ‖z - c i‖ → A i z = 0 := fun i z hz => by
    simp only [A]
    rw [min_eq_right (by linarith), div_self (by linarith), sub_self]
  have hA' : ∀ (i : Fin g) (z : ℂ), 5 / 4 ≤ ‖z - c i‖ → A' i z = 0 := fun i z hz => by
    simp only [A']
    rw [max_eq_right (by linarith), div_self (by linarith), sub_self]
  have hB : ∀ z : ℂ, ‖z‖ ≤ S → B z = 0 := fun z hz => by
    simp only [B]
    rw [max_eq_right hz, mul_comm S, div_self (mul_pos (sub_pos.2 hSR) hS0).ne', sub_self]
  have hB' : ∀ z : ℂ, ‖z‖ ≤ S → B' z = 0 := fun z hz => by
    simp only [B']
    rw [max_eq_right hz, mul_div_cancel_left₀ _ hS0.ne', sub_sub_cancel, div_self hS0.ne',
      sub_self]
  obtain ⟨hnear, hfar⟩ := radialMap_cases hA hB
  obtain ⟨hnear', hfar'⟩ := radialMap_cases hA' hB'
  have hcn : ∀ i, ‖c i‖ ≤ 3 * g := fun i => by
    have h1 : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
    simp only [c, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hmem : ∀ z : ℂ, e z ∈ planarRegion g ↔ ‖z‖ < R ∧ ∀ i, 1 < ‖z - c i‖ := fun z => by
    have hd : ‖z‖ < R ↔ z.re ^ 2 + z.im ^ 2 < R ^ 2 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_lt' (by positivity)]
    have hh : ∀ i : Fin g, 1 < ‖z - c i‖ ↔ 1 < (z.re - 3 * ((i : ℝ) + 1)) ^ 2 + z.im ^ 2 :=
      fun i => by
        rw [Complex.norm_eq_sqrt_sq_add_sq, Real.lt_sqrt zero_le_one]
        simp [c]
    rw [mem_planarRegion, hd, forall_congr' hh]
    simp [e, R]
  -- the stretched point and back
  have key : ∀ z, ‖z‖ < R → (∀ i, 1 < ‖z - c i‖) →
      (∀ i, radialMap A B z ≠ c i) ∧ radialMap A' B' (radialMap A B z) = z := fun z hzR hzh => by
    by_cases h : ∃ i, ‖z - c i‖ < 5 / 4
    · obtain ⟨i, hi⟩ := h
      obtain ⟨e1, -, -⟩ := hnear i z hi
      have hr := one_pos.trans (hzh i)
      have hn : ‖radialMap A B z - c i‖ = 5 * (‖z - c i‖ - 1) := by
        have ha : 1 + A i z = 5 * (‖z - c i‖ - 1) / ‖z - c i‖ := by
          simp only [A]
          rw [min_eq_left (by linarith)]
          ring
        rw [e1, norm_smul, ha, Real.norm_of_nonneg (by
          have := hzh i
          positivity), div_mul_cancel₀ _ hr.ne']
      obtain ⟨e2, -, hother⟩ := hnear' i _ (show ‖radialMap A B z - c i‖ < 5 / 4 by linarith)
      refine ⟨fun j hj => ?_, sub_left_injective (b := c i) (e2.trans ?_)⟩
      · rcases eq_or_ne j i with rfl | hne
        · rw [hj, sub_self, norm_zero] at hn
          linarith [hzh j]
        · have := hother j hne
          rw [hj, sub_self, norm_zero] at this
          linarith
      · have hs : 0 < ‖radialMap A B z - c i‖ := by linarith [hzh i]
        show (1 + A' i (radialMap A B z)) • (radialMap A B z - c i) = z - c i
        rw [e1, smul_smul]
        convert one_smul ℝ (z - c i) using 2
        simp only [A']
        rw [hn, max_eq_left (by linarith)]
        simp only [A]
        rw [min_eq_left (by linarith)]
        have : ‖z - c i‖ - 1 ≠ 0 := by linarith [hzh i]
        field_simp
        ring
    · simp only [not_exists, not_lt] at h
      have e1 := hfar z h
      rcases le_or_gt ‖z‖ S with hz | hz
      · rw [hB z hz, add_zero, one_smul] at e1
        rw [e1]
        exact ⟨fun i hi => by linarith [h i, norm_eq_zero.2 (sub_eq_zero.2 hi)],
          (hfar' z h).trans (by rw [hB' z hz, add_zero, one_smul])⟩
      have hz0 := hS0.trans hz
      have hb : 1 + B z = S * (R - S) / ((R - ‖z‖) * ‖z‖) := by
        simp only [B]
        rw [max_eq_left hz.le]
        ring
      have hpos : 0 < (R - ‖z‖) * ‖z‖ := mul_pos (by linarith) hz0
      have hn : ‖radialMap A B z‖ = S * (R - S) / (R - ‖z‖) := by
        rw [e1, norm_smul, hb, Real.norm_of_nonneg (div_nonneg (by nlinarith) hpos.le)]
        field_simp
      have hn' : S < ‖radialMap A B z‖ := by
        rw [hn, lt_div_iff₀ (by linarith)]
        nlinarith
      have hout : ∀ i, 5 / 4 ≤ ‖radialMap A B z - c i‖ := fun i => by
        have := norm_sub_norm_le (radialMap A B z) (c i)
        linarith [hcn i]
      refine ⟨fun i hi => by linarith [hout i, norm_eq_zero.2 (sub_eq_zero.2 hi)],
        (hfar' _ hout).trans ?_⟩
      have hb' : 1 + B' (radialMap A B z) =
          (R - S * (R - S) / (S * (R - S) / (R - ‖z‖))) / (S * (R - S) / (R - ‖z‖)) := by
        simp only [B']
        rw [max_eq_left hn'.le, hn]
        ring
      rw [hb', e1, smul_smul, hb]
      convert one_smul ℝ z using 2
      have : R - ‖z‖ ≠ 0 := by linarith
      have : S * (R - S) ≠ 0 := by nlinarith
      field_simp
      ring
  have key' : ∀ w, (∀ i, w ≠ c i) → (‖radialMap A' B' w‖ < R ∧
      ∀ i, 1 < ‖radialMap A' B' w - c i‖) ∧ radialMap A B (radialMap A' B' w) = w :=
    fun w hw => by
    by_cases h : ∃ i, ‖w - c i‖ < 5 / 4
    · obtain ⟨i, hi⟩ := h
      obtain ⟨e1, -, -⟩ := hnear' i w hi
      have hr : 0 < ‖w - c i‖ := norm_pos_iff.2 (sub_ne_zero.2 (hw i))
      have ha : 1 + A' i w = (1 + ‖w - c i‖ / 5) / ‖w - c i‖ := by
        simp only [A']
        rw [max_eq_left (by linarith)]
        ring
      have hn : ‖radialMap A' B' w - c i‖ = 1 + ‖w - c i‖ / 5 := by
        rw [e1, norm_smul, ha, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hr.ne']
      obtain ⟨e2, hlt, hother⟩ :=
        hnear i _ (show ‖radialMap A' B' w - c i‖ < 5 / 4 by linarith)
      refine ⟨⟨by linarith, fun j => ?_⟩, sub_left_injective (b := c i) (e2.trans ?_)⟩
      · rcases eq_or_ne j i with rfl | hne
        · linarith
        · linarith [hother j hne]
      · show (1 + A i (radialMap A' B' w)) • (radialMap A' B' w - c i) = w - c i
        rw [e1, smul_smul]
        convert one_smul ℝ (w - c i) using 2
        simp only [A]
        rw [hn, min_eq_left (by linarith), ha]
        field_simp
        ring
    · simp only [not_exists, not_lt] at h
      have e1 := hfar' w h
      rcases le_or_gt ‖w‖ S with hz | hz
      · rw [hB' w hz, add_zero, one_smul] at e1
        rw [e1]
        exact ⟨⟨hz.trans_lt hSR, fun i => by linarith [h i]⟩,
          (hfar w h).trans (by rw [hB w hz, add_zero, one_smul])⟩
      have hw0 := hS0.trans hz
      have hq : S * (R - S) / ‖w‖ < R - S := by
        rw [div_lt_iff₀ hw0]
        nlinarith
      have hb : 1 + B' w = (R - S * (R - S) / ‖w‖) / ‖w‖ := by
        simp only [B']
        rw [max_eq_left hz.le]
        ring
      have hn : ‖radialMap A' B' w‖ = R - S * (R - S) / ‖w‖ := by
        rw [e1, norm_smul, hb, Real.norm_of_nonneg (div_nonneg (by linarith) hw0.le),
          div_mul_cancel₀ _ hw0.ne']
      have hout : ∀ i, 5 / 4 ≤ ‖radialMap A' B' w - c i‖ := fun i => by
        have := norm_sub_norm_le (radialMap A' B' w) (c i)
        linarith [hcn i]
      have hq' : 0 < S * (R - S) / ‖w‖ := div_pos (mul_pos hS0 (sub_pos.2 hSR)) hw0
      refine ⟨⟨by linarith, fun i => by linarith [hout i]⟩, (hfar _ hout).trans ?_⟩
      have hb' : 1 + B (radialMap A' B' w) =
          S * (R - S) / (S * (R - S) / ‖w‖ * (R - S * (R - S) / ‖w‖)) := by
        simp only [B]
        rw [max_eq_left (show S ≤ ‖radialMap A' B' w‖ by linarith), hn, sub_sub_cancel]
        ring
      rw [hb', e1, smul_smul, hb]
      convert one_smul ℝ w using 2
      have : R - S * (R - S) / ‖w‖ ≠ 0 := by linarith
      have : S * (R - S) ≠ 0 := (mul_pos hS0 (sub_pos.2 hSR)).ne'
      have : R - S ≠ 0 := (sub_pos.2 hSR).ne'
      have : R * ‖w‖ - S * (R - S) ≠ 0 := by nlinarith
      field_simp
  have hz : ∀ q : planarRegion g, ‖e.symm q‖ < R ∧ ∀ i, 1 < ‖e.symm q - c i‖ := fun q =>
    (hmem _).1 (by simp [q.2])
  let Φ : planarRegion g ≃ₜ ((range c)ᶜ : Set ℂ) :=
    { toFun := fun q => ⟨radialMap A B (e.symm q), by
        rintro ⟨i, hi⟩
        exact (key _ (hz q).1 (hz q).2).1 i hi.symm⟩
      invFun := fun w => ⟨e (radialMap A' B' w),
        (hmem _).2 (key' w fun i h => w.2 ⟨i, h.symm⟩).1⟩
      left_inv := fun q => Subtype.ext (by
        show e (radialMap A' B' (radialMap A B (e.symm q))) = _
        rw [(key _ (hz q).1 (hz q).2).2, e.apply_symm_apply])
      right_inv := fun w => Subtype.ext (by
        show radialMap A B (e.symm (e (radialMap A' B' w))) = _
        rw [e.symm_apply_apply, (key' w fun i h => w.2 ⟨i, h.symm⟩).2])
      continuous_toFun := by
        have hp : Continuous fun q : planarRegion g => e.symm (q : ℝ × ℝ) := by fun_prop
        refine Continuous.subtype_mk (hp.add (Continuous.add (continuous_finsetSum _ fun i _ =>
          Continuous.smul (f := fun q : planarRegion g => A i (e.symm q)) ?_
            (hp.sub continuous_const))
          (Continuous.smul (f := fun q : planarRegion g => B (e.symm q)) ?_ hp))) _
        · exact ((continuous_const.mul ((hp.sub continuous_const).norm.sub continuous_const)).min
            (hp.sub continuous_const).norm).div (hp.sub continuous_const).norm
            (fun q => (one_pos.trans ((hz q).2 i)).ne') |>.sub continuous_const
        · exact (continuous_const.div ((continuous_const.sub (hp.norm.max continuous_const)).mul
            (hp.norm.max continuous_const)) fun q => (mul_pos (sub_pos.2 (max_lt (hz q).1 hSR))
              (hS0.trans_le (le_max_right _ _))).ne').sub continuous_const
      continuous_invFun := by
        have hp : Continuous fun w : ((range c)ᶜ : Set ℂ) => (w : ℂ) := continuous_subtype_val
        refine Continuous.subtype_mk (e.continuous.comp (hp.add (Continuous.add
          (continuous_finsetSum _ fun i _ => Continuous.smul
            (f := fun w : ((range c)ᶜ : Set ℂ) => A' i w) ?_ (hp.sub continuous_const))
          (Continuous.smul (f := fun w : ((range c)ᶜ : Set ℂ) => B' w) ?_ hp)))) _
        · exact ((continuous_const.add ((hp.sub continuous_const).norm.div_const 5)).max
            (hp.sub continuous_const).norm).div (hp.sub continuous_const).norm
            (fun w => (norm_pos_iff.2 (sub_ne_zero.2 fun h => w.2 ⟨i, h.symm⟩)).ne')
              |>.sub continuous_const
        · exact ((continuous_const.sub (continuous_const.div (hp.norm.max continuous_const)
            fun w => (hS0.trans_le (le_max_right _ _)).ne')).div (hp.norm.max continuous_const)
            fun w => (hS0.trans_le (le_max_right _ _)).ne').sub continuous_const }
  -- the plane is the sphere without a point
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.2 (by simp)⟩
  let φ := stereographic' 2 v
  let L : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (LinearEquiv.ofFinrankEq ℂ (EuclideanSpace ℝ (Fin 2))
      (by rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin])
      ).toContinuousLinearEquiv.toHomeomorph
  have hι : IsEmbedding fun z : ℂ => φ.symm (L z) :=
    (φ.symm.isOpenEmbedding_restrict.isEmbedding.comp
      ((Homeomorph.Set.univ _).symm.trans
        (Homeomorph.setCongr (stereographic'_target v).symm)).isEmbedding).comp L.isEmbedding
  have hrange : range (fun z : ((range c)ᶜ : Set ℂ) => φ.symm (L z)) =
      (insert v ((fun z => φ.symm (L z)) '' range c))ᶜ := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩ (h | ⟨w, hw, hwz⟩)
      · have := φ.map_target (show L z ∈ φ.target by simp [φ])
        simp only [h] at this
        simp [φ] at this
      · exact z.2 (hι.injective hwz ▸ hw)
    · intro hx
      simp only [mem_compl_iff, mem_insert_iff, not_or] at hx
      have hs : x ∈ φ.source := by simpa [φ] using hx.1
      refine ⟨⟨L.symm (φ x), fun hw => hx.2 ⟨_, hw, ?_⟩⟩, ?_⟩ <;>
        simp [φ.left_inv hs]
  refine ⟨by simp, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_, isOrientableManifold_sphere,
    (((finite_range c).image fun z => φ.symm (L z)).insert v).toFinset, ⟨?_⟩⟩
  · refine isConnected_iff_connectedSpace.1 (isConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  · exact Φ.trans ((hι.comp IsEmbedding.subtypeVal).toHomeomorph.trans
      (Homeomorph.setCongr (by rw [Finite.coe_toFinset]; exact hrange)))

end Canon.BHMVPlanar
