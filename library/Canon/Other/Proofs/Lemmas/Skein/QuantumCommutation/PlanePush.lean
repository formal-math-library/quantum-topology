import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.Angles
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.Squeeze
import Canon.Other.Proofs.Lemmas.Skein.QuantumCommutation.Pillow
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# The push of the punctured torus in angle coordinates

The push of the punctured torus away from the puncture lifts to the plane minus the points
`((2m+1)π, (2n+1)π)`, where it commutes with the translations by multiples of `2π` and with
`v ↦ -v`, and so acts on the pillowcase as well.
-/

noncomputable section

open Real Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.QuantumCommutation

open Skein Skein.Torus Skein.Plumbing

variable (P : Push)

/-- How far the push moves the angles of a point of the torus. -/
def pushShift (z : Torus) : ℝ × ℝ :=
  (angle ((P.onTorus 1 z).1 / z.1), angle ((P.onTorus 1 z).2 / z.2))

/-- The push in angle coordinates. -/
def planePush (v : ℝ × ℝ) : ℝ × ℝ := v + pushShift P (angleMap 1 v)

lemma angleMap_planePush (v : ℝ × ℝ) :
    angleMap 1 (planePush P v) = P.onTorus 1 (angleMap 1 v) := by
  generalize hy : P.onTorus 1 (angleMap 1 v) = y
  simp only [planePush, pushShift, hy]
  refine Prod.ext ?_ ?_ <;> simp [angleMap, Circle.exp_add, exp_angle]

lemma abs_two_arctan_sub_lt {k : ℝ} (hk : 0 < k) (x : ℝ) :
    |2 * arctan (k * x) - 2 * arctan x| < π := by
  rw [abs_lt]
  rcases le_total 0 x with h | h
  · constructor <;>
      linarith [arctan_lt_pi_div_two (k * x), arctan_lt_pi_div_two x,
        arctan_nonneg.2 h, arctan_nonneg.2 (mul_nonneg hk.le h)]
  · constructor <;>
      linarith [neg_pi_div_two_lt_arctan (k * x), neg_pi_div_two_lt_arctan x,
        arctan_le_zero.2 h, arctan_le_zero.2 (mul_nonpos_of_nonneg_of_nonpos hk.le h)]

lemma pushShift_squareChart (w : ℝ × ℝ) :
    pushShift P (squareChart w) =
      (2 * arctan (P.factor 1 w * w.1) - 2 * arctan w.1,
        2 * arctan (P.factor 1 w * w.2) - 2 * arctan w.2) := by
  have hk := zero_lt_one.trans_le (P.one_le_factor 1 w)
  have key : ∀ a b : ℝ, |a - b| < π → angle (Circle.exp (π + a) / Circle.exp (π + b)) = a - b :=
    fun a b h => by
      rw [div_eq_mul_inv, ← Circle.exp_neg, ← Circle.exp_add,
        show π + a + -(π + b) = a - b by ring, angle_exp h]
  rw [pushShift, P.onTorus_squareChart, squareChart_apply, squareChart_apply]
  exact Prod.ext (key _ _ (abs_two_arctan_sub_lt hk _)) (key _ _ (abs_two_arctan_sub_lt hk _))

lemma abs_pushShift_lt (z : Torus) : |(pushShift P z).1| < π ∧ |(pushShift P z).2| < π := by
  by_cases hz : z ∈ range squareChart
  · obtain ⟨w, rfl⟩ := hz
    have hk := zero_lt_one.trans_le (P.one_le_factor 1 w)
    rw [pushShift_squareChart]
    exact ⟨abs_two_arctan_sub_lt hk _, abs_two_arctan_sub_lt hk _⟩
  · simp [pushShift, P.onTorus_of_notMem hz, angle_one, pi_pos]

lemma angle_inv {x : Circle} (h : |angle x| < π) : angle x⁻¹ = -angle x := by
  conv_lhs => rw [← exp_angle x, ← Circle.exp_neg]
  exact angle_exp (by rwa [abs_neg])

lemma squareChart_neg (w : ℝ × ℝ) : squareChart (-w) = (squareChart w)⁻¹ := by
  rw [squareChart_apply, squareChart_apply, Prod.inv_mk]
  refine Prod.ext ?_ ?_ <;>
    simp only [← Circle.exp_neg, Prod.fst_neg, Prod.snd_neg, arctan_neg] <;>
    exact Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩

lemma onTorus_inv (s : ℝ) (z : Torus) : P.onTorus s z⁻¹ = (P.onTorus s z)⁻¹ := by
  by_cases hz : z ∈ range squareChart
  · obtain ⟨w, rfl⟩ := hz
    rw [← squareChart_neg, P.onTorus_squareChart, P.onTorus_squareChart, ← squareChart_neg]
    congr 1
    simp [Push.toFun, Push.factor, radiusSq]
  · have hz' : z⁻¹ ∉ range squareChart := fun ⟨w, hw⟩ =>
      hz ⟨-w, by rw [squareChart_neg, hw, inv_inv]⟩
    rw [P.onTorus_of_notMem hz, P.onTorus_of_notMem hz']

lemma pushShift_inv (z : Torus) : pushShift P z⁻¹ = -pushShift P z := by
  obtain ⟨h₁, h₂⟩ := abs_pushShift_lt P z
  have key : ∀ a b : Circle, |angle (a / b)| < π → angle (a⁻¹ / b⁻¹) = -angle (a / b) :=
    fun a b h => by rw [inv_div_inv, ← inv_div, angle_inv h]
  rw [pushShift, onTorus_inv]
  exact Prod.ext (key _ _ h₁) (key _ _ h₂)

/-- The push commutes with the symmetries of the pillowcase. -/
theorem planePush_symm {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (m n : ℤ) (v : ℝ × ℝ) :
    planePush P (σ • v + (m * (2 * π), n * (2 * π))) =
      σ • planePush P v + (m * (2 * π), n * (2 * π)) := by
  rw [planePush, angleMap_one_add, planePush]
  rcases hσ with rfl | rfl
  · simp only [one_smul]; abel
  · have : angleMap 1 ((-1 : ℝ) • v) = (angleMap 1 v)⁻¹ := by
      simp [angleMap, Circle.exp_neg]
    rw [this, pushShift_inv, smul_add, neg_one_smul ℝ (pushShift P _)]
    abel

lemma mem_pillowDomain_angleMap {v : ℝ × ℝ} :
    v ∈ pillowDomain ↔ angleMap 1 v ≠ puncture := Iff.rfl

lemma mapsTo_planePush : MapsTo (planePush P) pillowDomain pillowDomain := fun v hv => by
  rw [mem_pillowDomain_angleMap, angleMap_planePush]
  exact P.onTorus_ne_puncture 1 hv

lemma injOn_planePush : InjOn (planePush P) pillowDomain := fun v hv w hw e => by
  have h := congrArg (angleMap 1) e
  rw [angleMap_planePush, angleMap_planePush] at h
  obtain ⟨⟨m, hm⟩, n, hn⟩ := angleMap_one_eq_iff.1 (P.injOn_onTorus 1 hv hw h)
  have hv' : v = (1 : ℝ) • w + (m * (2 * π), n * (2 * π)) := by
    rw [one_smul]; exact Prod.ext hm hn
  rw [hv', planePush_symm P (.inl rfl), one_smul, add_eq_left] at e
  rw [hv', one_smul, e, add_zero]

lemma contDiffAt_planePush {v : ℝ × ℝ} (hv : v ∈ pillowDomain) :
    ContDiffAt ℝ ∞ (planePush P) v := by
  obtain ⟨h₁, h₂⟩ := abs_pushShift_lt P (angleMap 1 v)
  have hp := P.contMDiffAt_onTorus_time 1 (mem_pillowDomain_angleMap.1 hv)
  have hz : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (P.onTorus 1 ∘ angleMap 1) v :=
    hp.comp v (contMDiff_angleMap 1).contMDiffAt
  refine contDiffAt_id.add (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.prodMk_space ?_ ?_))
  · exact ContMDiffAt.comp v (g := angle) (contMDiffAt_angle (abs_lt.1 h₁).2)
      ((contMDiffAt_fst.comp v hz).div
        (contMDiffAt_fst.comp v (contMDiff_angleMap 1).contMDiffAt))
  · exact ContMDiffAt.comp v (g := angle) (contMDiffAt_angle (abs_lt.1 h₂).2)
      ((contMDiffAt_snd.comp v hz).div
        (contMDiffAt_snd.comp v (contMDiff_angleMap 1).contMDiffAt))

lemma preservesOrientationAt_onTorus {z : Torus} (hz : z ≠ puncture) :
    PreservesOrientationAt orientation orientation (P.onTorus 1) z := by
  let p : punctured := ⟨z, hz⟩
  have hval : ∀ q : punctured, PreservesOrientationAt puncturedOrientation orientation
      Subtype.val q := fun q => orientation.isOrientationPreserving_comap _ _ _ q
  have hvd : ∀ q : punctured, MDifferentiableAt ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1))
      (Subtype.val : punctured → Torus) q := fun q =>
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have h : PreservesOrientationAt puncturedOrientation orientation
      (Subtype.val ∘ P.onPunctured 1) p :=
    (hval _).comp (P.isOrientationPreserving_onPunctured 1 p) (hvd _)
      ((P.contMDiff_onPunctured_time 1).mdifferentiableAt (by simp))
  have h' : PreservesOrientationAt puncturedOrientation orientation
      (P.onTorus 1 ∘ Subtype.val) p :=
    h.congr (.of_forall fun _ => rfl)
  have hd : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) (P.onTorus 1) z :=
    (P.contMDiffAt_onTorus_time 1 hz).mdifferentiableAt (by simp)
  exact PreservesOrientationAt.of_comp_right (hval p) h' hd (hvd p)

lemma preservesOrientationAt_planePush {v : ℝ × ℝ} (hv : v ∈ pillowDomain) :
    PreservesOrientationAt planeManifoldOrientation planeManifoldOrientation (planePush P) v := by
  have hd : ∀ u, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) u := fun u =>
    (contMDiff_angleMap 1).mdifferentiableAt (by simp)
  have hz := mem_pillowDomain_angleMap.1 hv
  refine PreservesOrientationAt.of_comp_left (isOrientationPreserving_angleMap (planePush P v))
    ?_ (hd _) ((contDiffAt_planePush P hv).differentiableAt (by simp)).mdifferentiableAt
  exact ((preservesOrientationAt_onTorus P hz).comp (isOrientationPreserving_angleMap v)
    ((P.contMDiffAt_onTorus_time 1 hz).mdifferentiableAt (by simp)) (hd v)).congr
      (.of_forall (angleMap_planePush P))

/-- Some push brings the whole plane without the removed points as near as wished to the lines
`v.1 ∈ 2πℤ` and `v.2 ∈ 2πℤ`. -/
theorem exists_planePush_mem {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Push, ∀ v ∈ pillowDomain,
      1 - δ < cos (planePush P v).1 ∨ 1 - δ < cos (planePush P v).2 := by
  set U : Set punctured :=
    {p | 1 - δ < ((p : Torus).1 : ℂ).re ∨ 1 - δ < ((p : Torus).2 : ℂ).re}
  have hc : Continuous fun p : punctured => ((p : Torus).1 : ℂ).re := by fun_prop
  have hc' : Continuous fun p : punctured => ((p : Torus).2 : ℂ).re := by fun_prop
  obtain ⟨P, hP⟩ := exists_push_into (U := U)
    ((isOpen_lt continuous_const hc).union (isOpen_lt continuous_const hc')) (fun p hp => by
      rcases hp with h | h
      · exact Or.inl (by simp [h, hδ])
      · exact Or.inr (by simp [h, hδ]))
  refine ⟨P, fun v hv => ?_⟩
  have h := hP ⟨angleMap 1 v, hv⟩
  simp only [U, mem_ofPred_eq] at h
  rw [show ((P.onPunctured 1 ⟨angleMap 1 v, hv⟩ : punctured) : Torus) =
      angleMap 1 (planePush P v) from (angleMap_planePush P v).symm] at h
  simpa [angleMap, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using h

end Canon.QuantumCommutation

end
