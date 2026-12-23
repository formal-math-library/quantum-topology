import Canon.Other.Proofs.TQFT.Extended.Transport
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Round spheres as submanifolds, and submanifolds with a single sign

The image of the unit sphere of `ℝ × ℝ^d` under an affine embedding with a continuous linear
retraction is a submanifold, covered by the two stereographic charts. For a sign type with one
value every submanifold is a signed submanifold in one way.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}

/-- The sum of the squares of the coordinates. -/
def sumOfSquares (x : Fin d → ℝ) : ℝ := ∑ i, x i ^ 2

theorem sumOfSquares_nonneg (x : Fin d → ℝ) : 0 ≤ sumOfSquares x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem sumOfSquares_div (x : Fin d → ℝ) (a : ℝ) :
    sumOfSquares (fun i ↦ x i / a) = sumOfSquares x / a ^ 2 := by
  simp [sumOfSquares, div_eq_mul_inv, Finset.sum_mul, mul_pow]

theorem contDiff_sumOfSquares : ContDiff ℝ ∞ (sumOfSquares (d := d)) :=
  ContDiff.sum fun i _ ↦ (contDiff_apply ℝ ℝ i).pow 2

/-- The image of the unit sphere of `ℝ × ℝ^d` under `z ↦ c + ι z`. -/
def affineSphere (ι : ℝ × (Fin d → ℝ) →L[ℝ] V) (c : V) : Set V :=
  (fun z ↦ c + ι z) '' {z | z.1 ^ 2 + sumOfSquares z.2 = 1}

/-- An affinely embedded unit sphere is compact. -/
theorem isCompact_affineSphere (ι : ℝ × (Fin d → ℝ) →L[ℝ] V) (c : V) :
    IsCompact (affineSphere ι c) := by
  refine (Metric.isCompact_of_isClosed_isBounded ?_ ?_).image (continuous_const.add ι.continuous)
  · exact isClosed_eq ((continuous_fst.pow 2).add (contDiff_sumOfSquares.continuous.comp
      continuous_snd)) continuous_const
  · refine (Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun z hz ↦ ?_
    have h := sumOfSquares_nonneg z.2
    have hz' : z.1 ^ 2 + sumOfSquares z.2 = 1 := hz
    rw [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff, pi_norm_le_iff_of_nonneg
        zero_le_one]
    refine ⟨abs_le_one_iff_mul_self_le_one.2 (by nlinarith), fun i ↦ ?_⟩
    have hi : z.2 i ^ 2 ≤ sumOfSquares z.2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (z.2 j)) (Finset.mem_univ i)
    exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg z.1])

/-- An affinely embedded unit sphere is a submanifold. -/
theorem isSubmanifold_affineSphere (ι : ℝ × (Fin d → ℝ) →L[ℝ] V)
    (π : V →L[ℝ] ℝ × (Fin d → ℝ)) (h : ∀ z, π (ι z) = z) (c : V) :
    IsSubmanifold d (affineSphere ι c) := by
  have hn : ∀ x : Fin d → ℝ, sumOfSquares x + 1 ≠ 0 := fun x ↦
    (add_pos_of_nonneg_of_pos (sumOfSquares_nonneg x) one_pos).ne'
  have hπ : ContDiff ℝ ∞ fun q ↦ π (q - c) :=
    π.contDiff.comp (contDiff_id.sub contDiff_const)
  let chart : ∀ σ : ℝ, σ ^ 2 = 1 → SubmanifoldChart d (affineSphere ι c) := fun σ hσ ↦
    { domain := univ
      source := {q | σ * (π (q - c)).1 < 1}
      param := fun x ↦ c + ι (σ * ((sumOfSquares x - 1) / (sumOfSquares x + 1)),
        fun i ↦ 2 * x i / (sumOfSquares x + 1))
      coord := fun q i ↦ (π (q - c)).2 i / (1 - σ * (π (q - c)).1)
      isOpen_domain := isOpen_univ
      isOpen_source := isOpen_lt (continuous_const.mul hπ.fst.continuous) continuous_const
      contDiffOn_param := by
        have hs := contDiff_sumOfSquares (d := d)
        exact (contDiff_const.add (ι.contDiff.comp
          ((contDiff_const.mul ((hs.sub contDiff_const).div (hs.add contDiff_const) hn)).prodMk
            (contDiff_pi.2 fun i ↦ (contDiff_const.mul (contDiff_apply ℝ ℝ i)).div
              (hs.add contDiff_const) hn)))).contDiffOn
      contDiffOn_coord := contDiffOn_pi.2 fun i ↦
        (contDiff_pi.1 hπ.snd i).contDiffOn.div
          (contDiff_const.sub (contDiff_const.mul hπ.fst)).contDiffOn
          fun q (hq : σ * (π (q - c)).1 < 1) ↦ (sub_pos.2 hq).ne'
      param_mem := fun x _ ↦ by
        refine ⟨⟨_, ?_, rfl⟩, ?_⟩
        · have := hn x
          simp only [mem_ofPred_eq, mul_pow, hσ, sumOfSquares_div, div_pow, one_mul]
          rw [show sumOfSquares (fun i ↦ 2 * x i) = 4 * sumOfSquares x by
            simp [sumOfSquares, mul_pow, Finset.mul_sum]; norm_num]
          field_simp
          ring
        · simp only [mem_ofPred_eq, add_sub_cancel_left, h, ← mul_assoc, ← sq, hσ, one_mul]
          rw [div_lt_one (add_pos_of_nonneg_of_pos (sumOfSquares_nonneg x) one_pos)]
          linarith
      coord_mem := fun _ _ ↦ trivial
      coord_param := fun x _ ↦ funext fun i ↦ by
        have := hn x
        simp only [add_sub_cancel_left, h, ← mul_assoc, ← sq, hσ, one_mul]
        field_simp
        ring
      param_coord := by
        rintro _ ⟨⟨z, hz, rfl⟩, hq⟩
        simp only [mem_ofPred_eq, add_sub_cancel_left, h] at hq hz ⊢
        have hw : 1 - σ * z.1 ≠ 0 := (sub_pos.2 hq).ne'
        have hs : sumOfSquares (fun i ↦ z.2 i / (1 - σ * z.1)) =
            (1 + σ * z.1) / (1 - σ * z.1) := by
          rw [sumOfSquares_div, show sumOfSquares z.2 = (1 + σ * z.1) * (1 - σ * z.1) by
            linear_combination hz + z.1 ^ 2 * hσ]
          field_simp
        have h2 : (1 + σ * z.1) / (1 - σ * z.1) + 1 = 2 / (1 - σ * z.1) := by
          field_simp
          ring
        congr 2
        refine Prod.ext ?_ (funext fun i ↦ ?_) <;> simp only [hs, h2]
        · field_simp
          linear_combination 2 * z.1 * hσ
        · field_simp }
  rintro q ⟨z, hz, rfl⟩
  rcases lt_or_ge z.1 1 with h1 | h1
  · exact ⟨chart 1 (one_pow 2), by simp [chart, h, h1]⟩
  · exact ⟨chart (-1) (by norm_num), show -1 * (π (c + ι z - c)).1 < 1 by
      rw [add_sub_cancel_left, h]; linarith⟩

variable {ε : Type*} [InvolutiveNeg ε] [Unique ε]

/-- A submanifold, as a signed submanifold for a sign type with one value. -/
def SignedSubmanifold.ofUnique {S : Set V} (hS : IsSubmanifold d S) :
    SignedSubmanifold ε d V where
  carrier := S
  HasSign p v _ := IsTangentFrame S p v
  isSubmanifold := hS
  isTangentFrame h := h
  existsUnique_hasSign h := ⟨default, h, fun _ _ ↦ Subsingleton.elim _ _⟩
  hasSign_of_det_pos h hA := ⟨h.1, linearIndependent_frameComb h.2.1 hA.ne',
    fun _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (h.2.2 j)⟩
  hasSign_of_det_neg h hA := ⟨h.1, linearIndependent_frameComb h.2.1 hA.ne,
    fun _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (h.2.2 j)⟩
  eventually_hasSign _ := eventually_nhdsWithin_of_forall fun _ h ↦ h

omit [Unique ε] in
/-- For a sign type with one value, submanifolds with the same points in an open set agree
there. -/
theorem SignedSubmanifold.agreeOn_of_mem [Subsingleton ε] {M N : SignedSubmanifold ε d V}
    {U : Set V} (hU : IsOpen U) (h : ∀ q ∈ U, q ∈ M.carrier ↔ q ∈ N.carrier) :
    SignedSubmanifold.AgreeOn U M N := by
  refine agreeOn_of_hasSign hU h fun q hq hM ↦ ?_
  obtain ⟨v, a, hv⟩ := M.exists_hasSign hM
  have hev : ∀ᶠ x in 𝓝 q, x ∈ M.carrier ↔ x ∈ N.carrier := mem_of_superset (hU.mem_nhds hq) h
  obtain ⟨b, hb, -⟩ := N.existsUnique_hasSign ((isTangentFrame_congr hev).1 (M.isTangentFrame hv))
  exact ⟨v, a, hv, Subsingleton.elim b a ▸ hb⟩

end Canon
