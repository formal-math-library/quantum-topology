/-
Small levels of a function vanishing exactly on a family of curves.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Filled.CurveParam
import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.Circle
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveExhaustion
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.OpenBand
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Small levels about a family of curves

For finitely many simple closed curves of a closed surface a smooth non-negative function
vanishes exactly on them and is, near each point of just one of them, the square of the height in
a band times a positive function.  So a curve transverse to the family which passes none of its
common points meets each small level at most twice near each of its crossings with the family,
and nowhere else.  At a regular level the function is below the level on one side of each circle
and not below it on the other.

## Main results

* `NormalSurfaces.Conjugacy.exists_levelFunction`: the function.
* `NormalSurfaces.Conjugacy.exists_level_lt`: regular levels as small as desired, with bands.
-/

noncomputable section

open Set Function Filter Topology Canon
open scoped Manifold ContDiff Topology

namespace NormalSurfaces.Conjugacy

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- A function vanishing exactly on a curve, the square of the height near it. -/
theorem exists_curveSquare (o : ManifoldOrientation (𝓡 2) F) (γ : SimpleClosedCurve (𝓡 2) F) :
    ∃ (e : ℝ × ℝ → F) (he : IsAnnularBand (𝓡 2) e) (φ : F → ℝ), he.parallel 0 = γ ∧
      ContMDiff (𝓡 2) 𝓘(ℝ) ∞ φ ∧ (∀ z, 0 ≤ φ z) ∧ (∀ z, φ z = 0 ↔ z ∈ γ.range) ∧
      ∀ q : ℝ × ℝ, |q.2| < 1 / 2 → φ (e q) = q.2 ^ 2 := by
  classical
  obtain ⟨e, he, heγ, -⟩ := exists_annularBand_subset o isOpen_univ (subset_univ γ.range)
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  set ψ : ℝ → ℝ := fun v => v ^ 2 * b v + (1 - b v) with hψ
  have hψs : ContDiff ℝ ∞ ψ :=
    ((contDiff_id.pow 2).mul b.contDiff).add (contDiff_const.sub b.contDiff)
  have hψ0 : ∀ v, 0 ≤ ψ v ∧ (ψ v = 0 ↔ v = 0) := by
    intro v
    have h0 : 0 ≤ b v := b.nonneg
    have h1 : b v ≤ 1 := b.le_one
    refine ⟨by positivity [sub_nonneg.2 h1], fun h => ?_, fun h => ?_⟩
    · have h2 : 0 ≤ v ^ 2 * b v := by positivity
      have hb : b v = 1 := by simp only [hψ] at h; linarith
      simpa [hψ, hb] using h
    · subst h
      simp [hψ, b.one_of_mem_closedBall (show (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) (1 / 2) by simp)]
  set φ : F → ℝ := fun z => if z ∈ range e then ψ (bandHeight e z) else 1 with hφ
  have happ : ∀ q, φ (e q) = ψ q.2 := fun q => by
    simp only [hφ, mem_range_self, if_true, he.bandHeight_apply]
  refine ⟨e, he, φ, heγ, fun z => ?_, fun z => ?_, fun z => ?_, fun q hq => ?_⟩
  · by_cases hz : z ∈ range e
    · obtain ⟨q, rfl⟩ := hz
      refine (hψs.contMDiff.contMDiffAt.comp (e q)
        (he.contMDiffAt_bandHeight q)).congr_of_eventuallyEq ?_
      filter_upwards [he.isOpen_range.mem_nhds (mem_range_self q)] with w hw
      simp only [hφ, hw, if_true, comp_apply]
    · set K := e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-(3 / 4) : ℝ) (3 / 4))
      have hK : IsClosed K :=
        ((isCompact_Icc.prod isCompact_Icc).image he.contMDiff.continuous).isClosed
      refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isOpen_compl.mem_nhds fun h => hz (image_subset_range _ _ h)] with w hw
      by_cases hwe : w ∈ range e
      · obtain ⟨⟨x, s⟩, rfl⟩ := hwe
        rw [happ]
        have hs : 3 / 4 ≤ |s| := by
          by_contra! hlt
          obtain ⟨x', hx', hxx'⟩ := (he.parallel s).periodic.exists_mem_Ico one_pos x 0
          exact hw ⟨(x', s), ⟨⟨hx'.1, by linarith [hx'.2]⟩,
            (abs_lt.1 hlt).1.le, (abs_lt.1 hlt).2.le⟩, hxx'.symm⟩
        simp [hψ, b.zero_of_le_dist (show (3 / 4 : ℝ) ≤ dist s 0 by simpa [Real.dist_eq] using hs)]
      · simp only [hφ, hwe, if_false]
  · simp only [hφ]
    split_ifs
    exacts [(hψ0 _).1, zero_le_one]
  · rw [← heγ, he.mem_range_parallel_iff]
    simp only [hφ]
    split_ifs with h
    · simp [h, (hψ0 _).2]
    · simp [h]
  · rw [happ]
    simp [hψ, b.one_of_mem_closedBall (show q.2 ∈ Metric.closedBall (0 : ℝ) (1 / 2) by
      simpa [Real.dist_eq] using hq.le)]

omit [IsManifold (𝓡 2) ∞ F] in
/-- Where a function is the square of the height in a band times a positive factor, a curve
transverse to the core meets each positive level at most twice near a crossing. -/
theorem exists_nhds_injOn_level {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    {d : SimpleClosedCurve (𝓡 2) F} (ht : (he.parallel 0).IsTransverse d) {G f : F → ℝ}
    (hGs : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ G)
    (hfG : ∀ q : ℝ × ℝ, |q.2| < 1 / 2 → f (e q) = q.2 ^ 2 * G (e q))
    {p : F} (hpd : p ∈ d.range) (hpe : p ∈ (he.parallel 0).range) (hG0 : 0 < G p) :
    ∃ W ∈ 𝓝 p, ∃ σ : F → Bool, ∀ ε > 0, InjOn σ (W ∩ (d.range ∩ f ⁻¹' {ε})) := by
  obtain ⟨t₀, rfl⟩ := hpd
  obtain ⟨hre, hy0⟩ := he.mem_range_parallel_iff.1 hpe
  set y := fun t => bandHeight e (d t) with hy
  set g := fun t => G (d t) with hg
  have hgs : ContDiff ℝ ∞ g := contMDiff_iff_contDiff.1 (hGs.comp d.contMDiff_toFun)
  set h := fun t => y t * √(g t) with hh
  have hys : ContDiffAt ℝ ∞ y t₀ := he.contDiffAt_height_comp d hre
  have hhs : ContDiffAt ℝ ∞ h t₀ :=
    hys.mul ((Real.contDiffAt_sqrt hG0.ne').comp t₀ hgs.contDiffAt)
  have hd0 : deriv y t₀ ≠ 0 := (he.isTransverse_parallel_iff d 0).1 ht t₀ hre hy0
  have hdh : deriv h t₀ ≠ 0 := by
    have hsd : HasDerivAt (fun t => √(g t)) (deriv g t₀ / (2 * √(g t₀))) t₀ :=
      (hgs.differentiable (by simp) t₀).hasDerivAt.sqrt hG0.ne'
    have hprod : HasDerivAt h (deriv y t₀ * √(g t₀) + y t₀ * (deriv g t₀ / (2 * √(g t₀)))) t₀ :=
      (hys.differentiableAt (by simp)).hasDerivAt.mul hsd
    rw [hprod.deriv, show y t₀ = 0 from hy0, zero_mul, add_zero]
    exact mul_ne_zero hd0 (Real.sqrt_pos.2 hG0).ne'
  have hev : ∀ᶠ t in 𝓝 t₀, d t ∈ range e ∧ |y t| < 1 / 2 ∧ 0 < g t ∧
      HasStrictDerivAt.localInverse h (deriv h t₀) t₀
        (hhs.hasStrictDerivAt (by simp)) hdh (h t) = t :=
    (d.contMDiff_toFun.continuous.continuousAt.eventually (he.isOpen_range.mem_nhds hre)).and
      (((continuous_abs.continuousAt.comp hys.continuousAt).eventually
        (gt_mem_nhds (show |y t₀| < 1 / 2 by rw [show y t₀ = 0 from hy0]; simp))).and
      ((hgs.continuous.continuousAt.eventually (lt_mem_nhds hG0)).and
        ((hhs.hasStrictDerivAt (by simp)).eventually_left_inverse hdh)))
  obtain ⟨r, hr, hrev⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨W, hW, hsolve⟩ := exists_nhds_exists_param d t₀ hr
  choose! v hv hdv using hsolve
  refine ⟨W, hW, fun x => decide (0 ≤ h (v x)), fun ε hε => ?_⟩
  rintro x ⟨hxW, hxd, hxf⟩ x' ⟨hx'W, hx'd, hx'f⟩ hσ
  have hsq : ∀ {z}, z ∈ W → z ∈ d.range → f z = ε → h (v z) ^ 2 = ε := by
    intro z hzW hzd hzf
    obtain ⟨⟨q, hq⟩, hy', hG', -⟩ := hrev (hv z hzW hzd)
    have hq2 : y (v z) = q.2 := by simp only [hy]; rw [← hq, he.bandHeight_apply]
    rw [hh, mul_pow, Real.sq_sqrt hG'.le, hq2, hg]
    simp only
    rw [← hq, ← hfG q (hq2 ▸ hy'), hq, hdv z hzW hzd, hzf]
  have e₁ := hsq hxW hxd hxf
  have e₂ := hsq hx'W hx'd hx'f
  have heq : h (v x) = h (v x') := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (e₁.trans e₂.symm) with e' | e'
    · exact e'
    · have hne : h (v x') ≠ 0 := fun h0 => by rw [h0] at e₂; simp at e₂; exact hε.ne e₂
      rcases hne.lt_or_gt with hlt | hgt
      · exact absurd (decide_eq_decide.1 hσ) (by intro hiff; linarith [hiff.1 (by linarith)])
      · exact absurd (decide_eq_decide.1 hσ) (by intro hiff; linarith [hiff.2 hgt.le])
  rw [← hdv x hxW hxd, ← hdv x' hx'W hx'd]
  exact congrArg d.toFun ((hrev (hv x hxW hxd)).2.2.2.symm.trans
    ((congrArg _ heq).trans (hrev (hv x' hx'W hx'd)).2.2.2))

/-- **The level function.**  A smooth non-negative function vanishes exactly on the curves, and a
curve transverse to them through none of their common points meets its small levels at most twice
as often as it crosses them. -/
theorem exists_levelFunction (o : ManifoldOrientation (𝓡 2) F) {ι : Type*}
    [Fintype ι] (c : ι → SimpleClosedCurve (𝓡 2) F) :
    ∃ f : F → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f ∧ (∀ z, 0 ≤ f z) ∧
      (∀ z, f z = 0 ↔ ∃ i, z ∈ (c i).range) ∧
      ∀ d : SimpleClosedCurve (𝓡 2) F, d.IsGenericTo c → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (d.range ∩ f ⁻¹' {ε}).Finite ∧
        (d.range ∩ f ⁻¹' {ε}).ncard ≤ 2 * ∑ i, (d.range ∩ (c i).range).ncard := by
  classical
  choose e he φ heγ hφs hφ0 hφz hφsq using fun i => exists_curveSquare o (c i)
  refine ⟨fun z => ∏ i, φ i z, contMDiff_finsetProd fun i _ => hφs i,
    fun z => Finset.prod_nonneg fun i _ => hφ0 i z,
    fun z => by simp [Finset.prod_eq_zero_iff, hφz], fun d hd => ?_⟩
  set f : F → ℝ := fun z => ∏ i, φ i z with hf
  have hfc : Continuous f := continuous_finsetProd _ fun i _ => (hφs i).continuous
  set P : Set F := ⋃ i, d.range ∩ (c i).range
  have hPfin : P.Finite := finite_iUnion fun i => finite_inter_range o (hd.transverse i)
  -- near each crossing each small level is met at most twice
  have hnear : ∀ p ∈ P, ∃ W ∈ 𝓝 p, ∃ σ : F → Bool, ∀ ε > 0,
      InjOn σ (W ∩ (d.range ∩ f ⁻¹' {ε})) := by
    intro p hp
    obtain ⟨i, hpd, hpi⟩ := mem_iUnion.1 hp
    refine exists_nhds_injOn_level (he i) ((heγ i).symm ▸ (hd.transverse i).symm)
      (contMDiff_finsetProd fun j _ => hφs j : ContMDiff (𝓡 2) 𝓘(ℝ) ∞
        fun z => ∏ j ∈ Finset.univ.erase i, φ j z) (fun q hq => ?_) hpd ((heγ i).symm ▸ hpi) ?_
    · rw [← hφsq i q hq]
      exact (Finset.mul_prod_erase Finset.univ (fun j => φ j (e i q)) (Finset.mem_univ i)).symm
    · exact Finset.prod_pos fun j hj => (hφ0 j _).lt_of_ne fun h =>
        disjoint_left.1 (hd.triple i j (Ne.symm (Finset.ne_of_mem_erase hj)))
          ⟨hpd, hpi⟩ ((hφz j _).1 h.symm)
  choose! W hW σ hσ using hnear
  -- away from the crossings the function is bounded below on the curve
  set O := ⋃ p ∈ P, interior (W p)
  have hO : IsOpen O := isOpen_biUnion fun p _ => isOpen_interior
  obtain ⟨δ, hδ, hlow⟩ : ∃ δ > 0, ∀ x ∈ d.range \ O, δ ≤ f x := by
    rcases (d.range \ O).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨x₀, hx₀, hmin⟩ := (d.isCompact_range.diff hO).exists_isMinOn h hfc.continuousOn
    refine ⟨f x₀, (Finset.prod_nonneg fun i _ => hφ0 i x₀).lt_of_ne fun h0 => ?_,
      fun x hx => hmin hx⟩
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h0.symm
    have hxP : x₀ ∈ P := mem_iUnion.2 ⟨i, hx₀.1, (hφz i x₀).1 hi⟩
    exact hx₀.2 (mem_biUnion hxP (mem_interior_iff_mem_nhds.2 (hW _ hxP)))
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  set S := d.range ∩ f ⁻¹' {ε}
  have hcov : ∀ x ∈ S, ∃ p ∈ P, x ∈ W p := fun x hx => by
    by_contra hno
    refine (hε.2.trans_le (hlow x ⟨hx.1, fun hxO => hno ?_⟩)).ne' hx.2
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hxO
    exact ⟨p, hp, interior_subset hxp⟩
  choose! π hπ hπW using hcov
  set Φ : F → F × Bool := fun x => (π x, σ (π x) x)
  have hmaps : MapsTo Φ S (P ×ˢ (univ : Set Bool)) := fun x hx => ⟨hπ x hx, trivial⟩
  have hinj : InjOn Φ S := fun x hx x' hx' hΦ => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hΦ
    simp only [Φ] at h₁ h₂
    refine hσ _ (hπ x hx) ε hε.1 ⟨hπW x hx, hx⟩ ⟨h₁ ▸ hπW x' hx', hx'⟩ ?_
    rw [h₂, h₁]
  have hfin : (P ×ˢ (univ : Set Bool)).Finite := hPfin.prod finite_univ
  refine ⟨Set.Finite.of_injOn hmaps hinj hfin, (ncard_le_ncard_of_injOn Φ hmaps hinj hfin).trans ?_⟩
  rw [ncard_prod, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm]
  exact Nat.mul_le_mul_left _ (Set.ncard_iUnion_le_of_fintype _)

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A function constant on the core of a band, with zero derivative across it at a point, has a
critical point there. -/
theorem isCriticalPoint_of_deriv {b : ℝ × ℝ → F} (hb : IsAnnularBand (𝓡 2) b) {g : F → ℝ}
    (hgs : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ g) {τ : ℝ} (hcore : ∀ x, g (b (x, 0)) = τ)
    (hdu : HasDerivAt (fun v => g (b (0, v))) 0 0) : IsCriticalPoint (𝓡 2) g (b (0, 0)) := by
  refine ⟨hgs.mdifferentiable (by simp) _, ?_⟩
  have hcomp := mfderiv_comp ((0, 0) : ℝ × ℝ) (hgs.mdifferentiable (by simp) (b (0, 0)))
    (hb.contMDiff.mdifferentiable (by simp) (0, 0))
  rw [mfderiv_eq_fderiv] at hcomp
  set H : ℝ × ℝ → ℝ := fun q => g (b q)
  have hHs : ContDiff ℝ ∞ H := contMDiff_iff_contDiff.1 (hgs.comp hb.contMDiff)
  have hfd : fderiv ℝ H (0, 0) = 0 := by
    have hd := (hHs.differentiable (by simp) (0, 0)).hasFDerivAt
    have h1 : fderiv ℝ H (0, 0) (1, 0) = 0 := by
      have hc : HasDerivAt (fun x : ℝ => H (x, 0)) (fderiv ℝ H (0, 0) (1, 0)) 0 :=
        HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => ((x, 0) : ℝ × ℝ)) (0 : ℝ) hd
          ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : ℝ)))
      exact hc.unique (by simpa [H, hcore] using hasDerivAt_const (0 : ℝ) τ)
    have h2 : fderiv ℝ H (0, 0) (0, 1) = 0 :=
      (HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => ((0, x) : ℝ × ℝ)) (0 : ℝ) hd
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id' (0 : ℝ)))).unique hdu
    refine ContinuousLinearMap.ext fun v => ?_
    rw [show v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • (0, 1) by simp, map_add, map_smul,
      map_smul, h1, h2]
    simp
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ := (hb.bijective_mfderiv (0, 0)).2 w
  exact (DFunLike.congr_fun hcomp v).symm.trans (by
    rw [show fderiv ℝ (g ∘ b) (0, 0) = fderiv ℝ H (0, 0) from rfl, hfd]; rfl)

/-- A function with a non-zero derivative changes side of its value. -/
theorem exists_sub_mul_sub_neg {u : ℝ → ℝ} {τ D : ℝ} (hdu : HasDerivAt u D 0) (hD : D ≠ 0)
    (h0 : u 0 = τ) : ∃ v > 0, (τ - u (-v)) * (τ - u v) < 0 := by
  have hslope := hasDerivAt_iff_tendsto_slope_zero.1 hdu
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < t⁻¹ • (u (0 + t) - u 0) * D :=
    (hslope.mul_const D).eventually (lt_mem_nhds (mul_self_pos.2 hD))
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[≠] 0) := by
    simpa using (tendsto_neg_nhdsGT (a := (0 : ℝ))).mono_right (nhdsLT_le_nhdsNE _)
  obtain ⟨v, ⟨hp, hm⟩, hv⟩ := (((hev.filter_mono (nhdsGT_le_nhdsNE 0)).and
    (hneg.eventually hev)).and self_mem_nhdsWithin).exists
  simp only [zero_add, smul_eq_mul, h0] at hp hm
  refine ⟨v, hv, ?_⟩
  have key := mul_pos hp hm
  have hv' : (0 : ℝ) < v⁻¹ * v⁻¹ * (D * D) :=
    mul_pos (mul_pos (inv_pos.2 hv) (inv_pos.2 hv)) (mul_self_pos.2 hD)
  rw [inv_neg, show v⁻¹ * (u v - τ) * D * (-v⁻¹ * (u (-v) - τ) * D)
    = v⁻¹ * v⁻¹ * (D * D) * (-((τ - u (-v)) * (τ - u v))) by ring] at key
  exact neg_pos.1 ((pos_iff_pos_of_mul_pos key).1 hv')

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A smooth function with a regular value on the core of a band, taken only there, is below
that value on exactly one side. -/
theorem exists_sign_lt_iff {b : ℝ × ℝ → F} (hb : IsAnnularBand (𝓡 2) b) {g : F → ℝ}
    (hgs : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ g) {τ : ℝ} (hcore : ∀ x, g (b (x, 0)) = τ)
    (hoff : ∀ q : ℝ × ℝ, g (b q) = τ → q.2 = 0) (hcrit : ¬ IsCriticalPoint (𝓡 2) g (b (0, 0))) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ q : ℝ × ℝ, g (b (q.1, σ * q.2)) < τ ↔ q.2 < 0 := by
  set H : ℝ × ℝ → ℝ := fun q => g (b q) with hH
  have hHs : ContDiff ℝ ∞ H := contMDiff_iff_contDiff.1 (hgs.comp hb.contMDiff)
  -- across the circle the function has a non-zero derivative
  set u : ℝ → ℝ := fun v => H (0, v) with hu
  have hdu : HasDerivAt u (deriv u 0) 0 :=
    ((hHs.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)).differentiable
      (by simp) 0).hasDerivAt
  have hud : deriv u 0 ≠ 0 := fun h0 => hcrit
    (isCriticalPoint_of_deriv hb hgs hcore (by have := hdu; rwa [h0] at this))
  -- so exactly one side is below
  have hside : ∀ {S : Set ℝ}, IsPreconnected S → (0 : ℝ) ∉ S → ∀ q q' : ℝ × ℝ, q.2 ∈ S →
      q'.2 ∈ S → H q < τ → H q' < τ := by
    intro S hS h0 q q' hq hq' hlt
    by_contra! hle
    obtain ⟨p, hp, hpe⟩ := (isPreconnected_univ.prod hS).intermediate_value₂
      (⟨trivial, hq⟩ : q ∈ univ ×ˢ S) (⟨trivial, hq'⟩ : q' ∈ univ ×ˢ S) hHs.continuous.continuousOn
      continuousOn_const hlt.le hle
    exact h0 (hoff p hpe ▸ hp.2)
  obtain ⟨v, hv, hsign⟩ : ∃ v > 0, u (-v) < τ ∧ ¬ u v < τ ∨ u v < τ ∧ ¬ u (-v) < τ := by
    obtain ⟨v, hv, h⟩ := exists_sub_mul_sub_neg hdu hud (hcore 0)
    refine ⟨v, hv, ?_⟩
    rcases mul_neg_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact .inl ⟨by linarith, by linarith⟩
    · exact .inr ⟨by linarith, by linarith⟩
  have hiff : ∀ q : ℝ × ℝ, q.2 ≠ 0 → (H q < τ ↔ if q.2 < 0 then u (-v) < τ else u v < τ) := by
    intro q hq
    split_ifs with h
    · exact ⟨hside isPreconnected_Iio self_notMem_Iio q (0, -v) h (neg_lt_zero.2 hv),
        hside isPreconnected_Iio self_notMem_Iio (0, -v) q (neg_lt_zero.2 hv) h⟩
    · have h' : 0 < q.2 := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hq)
      exact ⟨hside isPreconnected_Ioi self_notMem_Ioi q (0, v) h' hv,
        hside isPreconnected_Ioi self_notMem_Ioi (0, v) q hv h'⟩
  rcases hsign with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · refine ⟨1, .inl rfl, fun q => ?_⟩
    rcases eq_or_ne q.2 0 with h | h
    · simp [h, hcore]
    · rw [one_mul]
      refine (hiff q h).trans ?_
      split_ifs with h' <;> simp [h', hl, hr]
  · refine ⟨-1, .inr rfl, fun q => ?_⟩
    rcases eq_or_ne q.2 0 with h | h
    · simp [h, hcore]
    · refine (hiff (q.1, -1 * q.2) (by simpa using h)).trans ?_
      rcases lt_or_gt_of_ne h with h' | h' <;> simp [h', h'.not_gt, hl, hr]

/-- **Small regular levels.**  Below any positive bound a level is a family of disjoint circles,
and in a band about each of them the function is below the level just on the lower side. -/
theorem exists_level_lt [CompactSpace F] (o : ManifoldOrientation (𝓡 2) F) {f : F → ℝ}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε ∈ Ioo 0 δ, ∃ (n : ℕ) (γ : Fin n → SimpleClosedCurve (𝓡 2) F),
      Pairwise (Disjoint on fun k => (γ k).range) ∧ (∀ z, f z = ε ↔ ∃ k, z ∈ (γ k).range) ∧
      ∀ k, ∃ (b : ℝ × ℝ → F) (hb : IsAnnularBand (𝓡 2) b), hb.parallel 0 = γ k ∧
        (∀ l, l ≠ k → Disjoint (range b) (γ l).range) ∧
        ∀ q : ℝ × ℝ, f (b q) < ε ↔ q.2 < 0 := by
  have : SecondCountableTopology F :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) F
  set g : F → ℝ := fun z => f z / δ with hg
  have hgs : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ g :=
    ((contDiff_id.div_const δ).contMDiff).comp hf
  obtain ⟨τ, hτ, hreg⟩ := exists_regularValue hgs
  have hcrit : ∀ z, g z = τ → ¬ IsCriticalPoint (𝓡 2) g z := fun z hz =>
    let ⟨_, hzw, hne⟩ := hreg z hz
    not_isCriticalPoint_of_fderiv_chart hzw hne
  obtain ⟨n, γ, hdis, hlev⟩ := exists_levelCurves o hgs
    ((isClosed_singleton.preimage hgs.continuous).isCompact) hcrit
  have hiff : ∀ z, f z = τ * δ ↔ ∃ k, z ∈ (γ k).range := fun z => by
    rw [← mem_iUnion, ← hlev, mem_preimage, mem_singleton_iff, hg]
    simp only
    rw [div_eq_iff hδ.ne']
  refine ⟨τ * δ, ⟨mul_pos hτ.1 hδ, by nlinarith [hτ.2]⟩, n, γ, hdis, hiff, fun k => ?_⟩
  set U : Set F := (⋃ l ∈ {l | l ≠ k}, (γ l).range)ᶜ
  have hU : IsOpen U := ((toFinite _).isClosed_biUnion
    fun l _ => (γ l).isCompact_range.isClosed).isOpen_compl
  have hkU : (γ k).range ⊆ U := fun z hz hz' => by
    obtain ⟨l, hl, hzl⟩ := mem_iUnion₂.1 hz'
    exact disjoint_left.1 (hdis hl) hzl hz
  obtain ⟨b, hb, hbk, hbU⟩ := exists_annularBand_subset o hU hkU
  have hboth : ∀ q : ℝ × ℝ, g (b q) = τ → q.2 = 0 := by
    intro q hq
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hlev.subset (show b q ∈ g ⁻¹' {τ} from hq))
    rcases eq_or_ne l k with rfl | hlk
    · rw [← hbk, hb.mem_range_parallel_iff, hb.bandHeight_apply] at hl
      exact hl.2
    · exact absurd (mem_iUnion₂.2 ⟨l, hlk, hl⟩) (hbU (mem_range_self q))
  have hcrit' : ∀ x, g (b (x, 0)) = τ := fun x => by
    have : (γ k) x ∈ g ⁻¹' {τ} := hlev.symm.subset (mem_iUnion.2 ⟨k, x, rfl⟩)
    rw [← hbk] at this
    exact this
  obtain ⟨σ, hσ, hside⟩ := exists_sign_lt_iff hb hgs hcrit' hboth (hcrit _ (hcrit' 0))
  have hband : IsAnnularBand (𝓡 2) fun q => b (q.1, σ * q.2) := by
    rcases hσ with rfl | rfl
    · simpa using hb
    · simpa using Band.isAnnularBand_exchange_sides hb
  refine ⟨fun q => b (q.1, σ * q.2), hband, ?_, fun l hl => ?_, fun q => ?_⟩
  · refine SimpleClosedCurve.ext_toFun (funext fun x => ?_)
    show b (x, σ * 0) = γ k x
    rw [mul_zero, ← hbk]
    rfl
  · exact disjoint_left.2 fun z ⟨q, hq⟩ hzl =>
      hbU (hq ▸ mem_range_self (q.1, σ * q.2)) (mem_iUnion₂.2 ⟨l, hl, hzl⟩)
  · rw [← hside q, hg]
    simp only
    rw [div_lt_iff₀ hδ]

end NormalSurfaces.Conjugacy

end
