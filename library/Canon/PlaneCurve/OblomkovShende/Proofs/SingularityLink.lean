/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.SkeinStructure.PlaneGerm.Directional
import Canon.PlaneCurve.OblomkovShende.Proofs.Branches.Link
import Canon.PlaneCurve.OblomkovShende.Proofs.Branches.Oriented
import Mathlib.Algebra.Squarefree.Basic

/-!
# The link of a reduced plane curve singularity exists

A reduced germ through the origin has, in unitary coordinates off its tangent cone, branches over
a half plane of logarithms; they give at all small radii a smooth family of positively oriented
links with the zeros as their points.  So the germ has a link, with at least one component, unique
up to equivalence.

## Main results

* `SkeinStructure.PlaneCurve.exists_regular_radius`: near the origin the derivative along a
  direction off the tangent cone has no zero on the curve but the origin.
* `SkeinStructure.PlaneCurve.exists_unique_singularityLink`: the link of the singularity.
-/

open Metric
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve

variable {f : convergentSeries}

/-- The value of a multiple of a germ is the multiple of the value. -/
theorem germFun_smul (c : ℂ) (g : convergentSeries) (p : ℂ × ℂ) :
    germFun (c • g) p = c * germFun g p := by
  show eval (c • g) p.1 p.2 = c * eval g p.1 p.2
  simp only [eval]
  rw [← tsum_mul_left]
  exact tsum_congr fun d => by simp [mul_assoc]

/-- Near the origin the derivative along a direction off the tangent cone has no zero on the
curve but the origin. -/
theorem exists_regular_radius (hf0 : MvPowerSeries.constantCoeff f.1 = 0) (hf : Squarefree f)
    {n : ℕ} (hn : IsOrder f n) {w : ℂ × ℂ} (hform : form f n w ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℂ × ℂ, p ≠ 0 → ‖p‖ < δ → germFun f p = 0 →
      germFun (partialDeriv 0 f) p * w.1 + germFun (partialDeriv 1 f) p * w.2 ≠ 0 := by
  set g : convergentSeries := w.1 • partialDeriv 0 f + w.2 • partialDeriv 1 f with hg
  obtain ⟨N, hN⟩ := PlaneGerm.exists_origin_pow_le_span_directional hf0 hf ![w.1, w.2] hn.1
    (by simpa [form, pairIndex] using hform)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← hg] at hN
  have hX : ∀ i : Fin 2, _root_.PlaneCurve.X i ^ N ∈ Ideal.span ({f, g} : Set convergentSeries) :=
    fun i => hN (Ideal.pow_mem_pow (Ideal.subset_span (by fin_cases i <;> simp)) N)
  obtain ⟨δ₀, hδ₀, h₀⟩ := exists_germFun_eq_zero_of_mem_span_pair (hX 0)
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_germFun_eq_zero_of_mem_span_pair (hX 1)
  obtain ⟨r₀, hr₀, k₀⟩ := exists_convergesOn (w.1 • partialDeriv 0 f)
  obtain ⟨r₁, hr₁, k₁⟩ := exists_convergesOn (w.2 • partialDeriv 1 f)
  have hpow : ∀ (i : Fin 2) (M : ℕ), ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℂ × ℂ, ‖p‖ < δ →
      germFun (_root_.PlaneCurve.X i ^ M) p = ![p.1, p.2] i ^ M := by
    intro i M
    induction M with
    | zero =>
      refine ⟨1, one_pos, fun p _ => ?_⟩
      rw [pow_zero, pow_zero]
      show eval 1 p.1 p.2 = 1
      rw [eval, tsum_eq_single 0]
      · simp
      · intro d hd
        classical
        simp [MvPowerSeries.coeff_one, hd]
    | succ M ih =>
      obtain ⟨δ, hδ, h⟩ := ih
      obtain ⟨a, ha, ka⟩ := exists_convergesOn (_root_.PlaneCurve.X i ^ M)
      obtain ⟨b, hb, kb⟩ := exists_convergesOn (_root_.PlaneCurve.X i)
      refine ⟨min δ (min a b), by positivity, fun p hp => ?_⟩
      rw [lt_min_iff] at hp
      rw [pow_succ, pow_succ, germFun_mul (ka.mono (min_le_left a b)) (kb.mono (min_le_right a b))
        hp.2, h p hp.1, germFun_X]
  obtain ⟨a₀, ha₀, e₀⟩ := hpow 0 N
  obtain ⟨a₁, ha₁, e₁⟩ := hpow 1 N
  refine ⟨min (min (min δ₀ δ₁) (min r₀ r₁)) (min a₀ a₁), by positivity,
    fun p hp0 hp hfp hdir => hp0 ?_⟩
  simp only [lt_min_iff] at hp
  have hgp : germFun g p = 0 := by
    rw [hg, germFun_add (k₀.mono (min_le_left r₀ r₁)) (k₁.mono (min_le_right r₀ r₁))
      (lt_min hp.1.2.1 hp.1.2.2), germFun_smul, germFun_smul]
    linear_combination hdir
  have h0 := h₀ p hp.1.1.1 hfp hgp
  have h1 := h₁ p hp.1.1.2 hfp hgp
  rw [e₀ p hp.2.1] at h0
  rw [e₁ p hp.2.2] at h1
  exact Prod.ext (eq_zero_of_pow_eq_zero h0) (eq_zero_of_pow_eq_zero h1)

/-- **The link of the singularity of a reduced germ**: it exists, has at least one component, and
is unique up to equivalence of oriented links. -/
theorem exists_unique_singularityLink
    (hf0 : MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin 2) ℂ) = 0) (hf : Squarefree f) :
    ∃ (k : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ),
      IsSingularityLink f L ∧
      (∀ (k' : ℕ) (L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k'),
        IsSingularityLink f L' → k' = k.succ) ∧
      ∀ L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ,
        IsSingularityLink f L' → L'.Equivalent L := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨n, hn⟩ := exists_isOrder hf.ne_zero
  obtain ⟨w, hw, hform⟩ := exists_unit_form_ne_zero hn
  obtain ⟨δ, hδ, hreg⟩ := exists_regular_radius hf0 hf hn hform
  obtain ⟨D⟩ := exists_rootDisc_germFun hn hf0 hw hform hδ hreg
  obtain ⟨k, L, hL, hsmooth⟩ := D.exists_linkFamily hw
  have hiso : ∀ a b : RootDisc.Branches.radii D, (L a).IsotopicB (L b) := by
    intro a b
    have hmem : ∀ u, (a : ℝ) + ((b : ℝ) - a) * Real.smoothTransition u ∈
        RootDisc.Branches.radii D := by
      intro u
      have h := (convex_Ioo (0 : ℝ) (Real.exp D.reach)).add_smul_sub_mem a.2 b.2
        ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
      rwa [smul_eq_mul, mul_comm] at h
    refine ⟨fun u => L ⟨_, hmem u⟩, fun i => ?_, ?_, ?_⟩
    · have h := hsmooth i (fun u => (a : ℝ) + ((b : ℝ) - a) * Real.smoothTransition u) hmem
        (contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff))
      exact Manifold.contMDiff_sphere_prod_of_contDiff h fun p => (L ⟨_, hmem p.1⟩ i p.2).2
    · exact congrArg L (Subtype.ext (by simp [Real.smoothTransition.zero]))
    · exact congrArg L (Subtype.ext (by simp [Real.smoothTransition.one]))
  have hpos : 0 < Real.exp D.reach := Real.exp_pos _
  let a : RootDisc.Branches.radii D := ⟨Real.exp D.reach / 2, half_pos hpos, half_lt_self hpos⟩
  refine ⟨k, L a, ⟨Real.exp D.reach, hpos, fun ε hε hε' => ⟨L ⟨ε, hε, hε'⟩, hL _,
    (hiso _ a).equivalent⟩⟩, ?_, ?_⟩
  · rintro k' L' ⟨ε₀, hε₀, h⟩
    have hε : min ε₀ (Real.exp D.reach) / 2 ∈ Set.Ioo 0 (min ε₀ (Real.exp D.reach)) :=
      ⟨half_pos (lt_min hε₀ hpos), half_lt_self (lt_min hε₀ hpos)⟩
    obtain ⟨L₁, h₁, -⟩ := h _ hε.1 (hε.2.trans_le (min_le_left _ _))
    have h₂ := hL ⟨_, hε.1, hε.2.trans_le (min_le_right _ _)⟩
    exact numComponents_eq_of_carrier_eq L₁ _ (h₁.1.trans h₂.1.symm)
  · rintro L' ⟨ε₀, hε₀, h⟩
    have hε : min ε₀ (Real.exp D.reach) / 2 ∈ Set.Ioo 0 (min ε₀ (Real.exp D.reach)) :=
      ⟨half_pos (lt_min hε₀ hpos), half_lt_self (lt_min hε₀ hpos)⟩
    obtain ⟨L₁, h₁, h₁'⟩ := h _ hε.1 (hε.2.trans_le (min_le_left _ _))
    have h₂ := hL ⟨_, hε.1, hε.2.trans_le (min_le_right _ _)⟩
    exact h₁'.symm.trans
      ((equivalent_of_isPositiveCurve L₁ _ (h₁.1.trans h₂.1.symm) h₁.2 h₂.2).trans
      (hiso _ a).equivalent)

end SkeinStructure.PlaneCurve
