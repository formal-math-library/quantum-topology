import Canon.Other.Proofs.Lemmas.Manifold.Disc.Thickening
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Band
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Splice
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.DiscPlane

/-!
# Slabs round a meridian disc

A band round the curve of a meridian disc gives a slab round a compact part of the disc: a map of
the product of the plane and the line which is an embedding near the part, is the disc on the plane
and, high in the collar, is the band times the height in the round coordinates of the disc.

## Main results

* `Canon.DiscPlane.exists_slab`
-/

noncomputable section

open Set Filter Function Bundle
open scoped Manifold ContDiff Topology Real

namespace Canon

open Skein.LineKink (Space)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
  {oP : ManifoldOrientation (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
  {oU : ManifoldOrientation (𝓡 3) U} {c : F × openUnitInterval → U}
  {hc : IsBoundaryCollar oP oU c} {γ : SimpleClosedCurve I F} {d : openUnitDisc → U}

/-- The point at the logarithmic polar coordinates of a point of the plane, as coordinates of a
slab. -/
def slabCoord (q : ℂ × ℝ) : ℝ × ℝ × ℝ :=
  ((Complex.log q.1).re / (2 * π), (Complex.log q.1).im / (2 * π), q.2)

/-- A function of period one in the second variable, read in the punctured plane, is smooth. -/
lemma contDiffAt_comp_slabCoord {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : ℝ × ℝ × ℝ → V} (hP : ContDiff ℝ ∞ P)
    (hper : ∀ σ s y, ∀ m : ℤ, P (σ, s + m, y) = P (σ, s, y)) {q : ℂ × ℝ} (hq : q.1 ≠ 0) :
    ContDiffAt ℝ ∞ (P ∘ slabCoord) q := by
  set z := q.1
  set b : ℂ × ℝ → ℂ := fun r => Complex.log z + Complex.log (r.1 / z)
  have hb : ContDiffAt ℝ ∞ b q := contDiffAt_const.add (((Complex.contDiffAt_log (n := ∞)
    (by simp [z, hq] : z / z ∈ Complex.slitPlane)).restrict_scalars ℝ).comp
      (f := fun r : ℂ × ℝ => r.1 / z) q (contDiffAt_fst.div_const z))
  have hev : P ∘ slabCoord =ᶠ[𝓝 q] fun r => P ((b r).re / (2 * π), (b r).im / (2 * π), r.2) := by
    filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds hq] with r hr
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
      ((Complex.exp_log hr).trans (show r.1 = Complex.exp (b r) by
        rw [Complex.exp_add, Complex.exp_log hq, Complex.exp_log (div_ne_zero hr hq),
          mul_div_cancel₀ _ hq]))
    show P _ = P _
    rw [show slabCoord r = ((b r).re / (2 * π), (b r).im / (2 * π) + m, r.2) by
      rw [slabCoord, hm]
      have := Real.pi_ne_zero
      refine Prod.ext (by simp) (Prod.ext ?_ rfl)
      simp
      field_simp, hper]
  exact (hP.contDiffAt.comp q (((Complex.reCLM.contDiff.contDiffAt.comp q hb).div_const _).prodMk
    (((Complex.imCLM.contDiff.contDiffAt.comp q hb).div_const _).prodMk
      contDiffAt_snd))).congr_of_eventuallyEq hev

lemma slabCoord_polarExp (σ s y : ℝ) :
    ∃ m : ℤ, slabCoord (polarExp σ s, y) = (σ, s + m, y) := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (Complex.exp_log (Complex.exp_ne_zero (2 * π * ((σ : ℂ) + s * Complex.I))))
  refine ⟨m, ?_⟩
  have := Real.pi_ne_zero
  rw [slabCoord, polarExp, hm]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> (simp; try field_simp)

lemma exists_polarExp_eq {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ∃ σ s, 0 ≤ σ ∧ polarExp σ s = z := by
  refine ⟨Real.log ‖z‖ / (2 * π), z.arg / (2 * π),
    div_nonneg (Real.log_nonneg hz) (by positivity), ?_⟩
  have hz0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hz)
  have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  conv_rhs => rw [← Complex.exp_log hz0, ← Complex.re_add_im (Complex.log z), Complex.log_re,
    Complex.log_im]
  rw [polarExp]
  congr 1
  push_cast
  field_simp

/-- A vector with a non-zero component along the normal of two independent vectors completes them
to a frame. -/
lemma eq_zero_of_dot_normal {a b v : Space} (hab : LinearIndependent ℝ ![a, b])
    (hv : ∑ i, normalVector a b i * v i ≠ 0) {x y z : ℝ} (h : x • a + y • b + z • v = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have e : ∀ i, x * a i + y * b i + z * v i = 0 := fun i => by
    simpa using congrArg (fun u : Space => u i) h
  have hz : z = 0 := by
    refine (mul_eq_zero.1 (?_ : z * ∑ i, normalVector a b i * v i = 0)).resolve_right hv
    have n0 : normalVector a b 0 = a 1 * b 2 - a 2 * b 1 := by simp [normalVector, cross_apply]
    have n1 : normalVector a b 1 = a 2 * b 0 - a 0 * b 2 := by simp [normalVector, cross_apply]
    have n2 : normalVector a b 2 = a 0 * b 1 - a 1 * b 0 := by simp [normalVector, cross_apply]
    rw [Fin.sum_univ_three, n0, n1, n2]
    linear_combination (a 1 * b 2 - a 2 * b 1) * e 0 + (a 2 * b 0 - a 0 * b 2) * e 1 +
      (a 0 * b 1 - a 1 * b 0) * e 2
  obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1 hab x y (by simpa [hz] using h)
  exact ⟨hx, hy, hz⟩

/-- The normal of two independent vectors has positive component along itself. -/
lemma dot_normal_self_pos {a b : Space} (hab : LinearIndependent ℝ ![a, b]) :
    0 < ∑ i, normalVector a b i * normalVector a b i := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h0 => ?_
  have hn : ∀ i, normalVector a b i = 0 := fun i => mul_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h0.symm i
      (Finset.mem_univ i))
  have ha : a ≠ 0 := hab.ne_zero 0
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact ha (PiLp.ext fun i => hc i)
  have h := LinearIndependent.pair_iff.1 hab (b j) (-(a j)) ?_
  · exact hj (neg_eq_zero.1 h.2)
  ext i
  have h0 := hn 0
  have h1 := hn 1
  have h2 := hn 2
  simp [normalVector, cross_apply] at h0 h1 h2
  fin_cases i <;> fin_cases j <;> simp <;> linarith

section Slab

variable (D : DiscPlane hc γ d) (e : ℝ × ℝ → F)

/-- The band times the height, in the logarithmic polar coordinates of a slab. -/
def slabBand (x : ℝ × ℝ × ℝ) : Space := (c (e (x.2.1, x.2.2), D.height x.1) : Space)

variable {e}

lemma contDiff_slabBand (he : IsAnnularBand I e) : ContDiff ℝ ∞ (slabBand D e) := by
  have hh := D.contMDiff_height
  exact (contMDiff_subtype_val.comp (hc.contMDiff.comp
    ((he.contMDiff.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).contMDiff).prodMk
      (hh.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).contMDiff)))).contDiff

lemma slabBand_add_int (he : IsAnnularBand I e) (σ s y : ℝ) (m : ℤ) :
    slabBand D e (σ, s + m, y) = slabBand D e (σ, s, y) := by
  simp [slabBand, he.apply_add_int]

lemma slabBand_slabCoord (he : IsAnnularBand I e) (σ s y : ℝ) :
    slabBand D e (slabCoord (polarExp σ s, y)) = c (e (s, y), D.height σ) := by
  obtain ⟨m, hm⟩ := slabCoord_polarExp σ s y
  rw [hm, slabBand_add_int D he]
  rfl

lemma injective_fderiv_slabBand (he : IsAnnularBand I e) (x : ℝ × ℝ × ℝ) :
    Injective (fderiv ℝ (slabBand D e) x) := by
  have hh := D.contMDiff_height
  set pr : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  have hd := ((he.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp x
    pr.hasFDerivAt.hasMFDerivAt).prodMk ((hh.mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.hasMFDerivAt)
  have hg := (hc.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp x hd
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞
      (fun z : ℝ × ℝ × ℝ => c ((e ∘ pr) z, (D.height ∘ Prod.fst) z)) :=
    hc.contMDiff.comp ((he.contMDiff.comp pr.contDiff.contMDiff).prodMk
      (hh.comp contDiff_fst.contMDiff))
  intro v w h
  have e1 : ∀ v, fderiv ℝ (slabBand D e) x v = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3)
      (fun z : ℝ × ℝ × ℝ => c ((e ∘ pr) z, (D.height ∘ Prod.fst) z)) x v := fun v =>
    (congrArg (fun L : ℝ × ℝ × ℝ →L[ℝ] Space => L v) mfderiv_eq_fderiv.symm).trans
      (DiscChart.mfderiv_val hG x v)
  rw [e1, e1] at h
  have h' := (congrArg (fun L : ℝ × ℝ × ℝ →L[ℝ] Space => L v = L w) hg.mfderiv).mp h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective_mfderiv _ h')
  refine Prod.ext ?_ ((he.bijective_mfderiv _).1 h1)
  exact mul_left_cancel₀ (D.deriv_height_pos x.1).ne'
    ((D.mfderiv_height x.1 v.1).symm.trans (h2.trans (D.mfderiv_height x.1 w.1)))

/-- The disc in space. -/
def DiscPlane.spaceMap (z : ℂ) : Space := (D.toFun z : Space)

lemma DiscPlane.contDiff_spaceMap : ContDiff ℝ ∞ D.spaceMap :=
  (contMDiff_subtype_val.comp D.contMDiff).contDiff

lemma DiscPlane.linearIndependent_fderiv_spaceMap (z : ℂ) :
    LinearIndependent ℝ ![fderiv ℝ D.spaceMap z 1, fderiv ℝ D.spaceMap z Complex.I] := by
  have e1 : ∀ v, fderiv ℝ D.spaceMap z v = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D.toFun z v := fun v =>
    (congrArg (fun L : ℂ →L[ℝ] Space => L v) mfderiv_eq_fderiv.symm).trans
      (DiscChart.mfderiv_val D.contMDiff z v)
  have hinj : Injective (fderiv ℝ D.spaceMap z) := fun a b h => by
    rw [e1, e1] at h
    exact D.injective_mfderiv z h
  refine LinearIndependent.pair_iff.2 fun x y h => ?_
  rw [← map_smul, ← map_smul, ← map_add] at h
  have h' := hinj (h.trans (map_zero _).symm)
  exact ⟨by simpa using congrArg Complex.re h', by simpa using congrArg Complex.im h'⟩

/-- Outside the unit circle the band times the height is the disc on the middle of the band. -/
lemma slabBand_slabCoord_zero (he : IsAnnularBand I e) (hcore : ∀ t, e (t, 0) = γ t) {z : ℂ}
    (hz : 1 ≤ ‖z‖) : slabBand D e (slabCoord (z, 0)) = D.spaceMap z := by
  obtain ⟨σ, s, hσ, rfl⟩ := exists_polarExp_eq hz
  rw [slabBand_slabCoord D he, hcore, DiscPlane.spaceMap, D.apply_polarExp σ s hσ]

/-- Across the band the band times the height leaves the disc. -/
lemma dot_normal_ne_zero (he : IsAnnularBand I e) (hcore : ∀ t, e (t, 0) = γ t) {σ : ℝ}
    (hσ : 0 < σ) (s : ℝ) :
    ∑ i, normalVector (fderiv ℝ D.spaceMap (polarExp σ s) 1)
      (fderiv ℝ D.spaceMap (polarExp σ s) Complex.I) i *
        (fderiv ℝ (slabBand D e ∘ slabCoord) (polarExp σ s, 0) (0, 1)) i ≠ 0 := by
  set z := polarExp σ s
  set a := fderiv ℝ D.spaceMap z 1
  set b := fderiv ℝ D.spaceMap z Complex.I
  set v := fderiv ℝ (slabBand D e ∘ slabCoord) (z, (0 : ℝ)) (0, 1)
  have hz0 : ((z, (0 : ℝ)) : ℂ × ℝ).1 ≠ 0 := Complex.exp_ne_zero _
  have hC := (contDiffAt_comp_slabCoord (contDiff_slabBand D he)
    (fun σ s y m => slabBand_add_int D he σ s y m) hz0).differentiableAt (by simp)
  have hpol : ContDiff ℝ ∞ fun r : ℝ × ℝ × ℝ => (polarExp r.1 r.2.1, r.2.2) :=
    ((contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul
        contDiff_const))).cexp).prodMk (contDiff_snd.comp contDiff_snd)
  have hcomp : (slabBand D e ∘ slabCoord) ∘ (fun r : ℝ × ℝ × ℝ => (polarExp r.1 r.2.1, r.2.2)) =
      slabBand D e := funext fun r => slabBand_slabCoord D he r.1 r.2.1 r.2.2
  have hinj := injective_fderiv_slabBand D he (σ, s, 0)
  rw [← hcomp, fderiv_comp (σ, s, (0 : ℝ)) hC (hpol.differentiable (by simp) _)] at hinj
  have hbij : Surjective (fderiv ℝ (slabBand D e ∘ slabCoord) (z, (0 : ℝ))) := by
    have h2 : Surjective ((fderiv ℝ (slabBand D e ∘ slabCoord) (z, (0 : ℝ))).comp
        (fderiv ℝ (fun r : ℝ × ℝ × ℝ => (polarExp r.1 r.2.1, r.2.2)) (σ, s, 0))).toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj
    exact Surjective.of_comp h2
  -- on the plane the derivative is that of the disc
  have hplane : ∀ w, fderiv ℝ (slabBand D e ∘ slabCoord) (z, (0 : ℝ)) (w, 0) =
      fderiv ℝ D.spaceMap z w := fun w => by
    have hev : (slabBand D e ∘ slabCoord) ∘ (fun u : ℂ => (u, (0 : ℝ))) =ᶠ[𝓝 z] D.spaceMap := by
      refine eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds
        (?_ : 1 < ‖z‖)) fun u (hu : 1 < ‖u‖) => slabBand_slabCoord_zero D he hcore hu.le
      rw [norm_polarExp]
      exact Real.one_lt_exp_iff.2 (by positivity)
    have h1 := hC.hasFDerivAt.comp (f := fun u : ℂ => (u, (0 : ℝ))) z
      ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (0 : ℝ) z))
    rw [← hev.fderiv_eq, h1.fderiv]
    simp
  intro h0
  have hall : ∀ u : Space, ∑ i, normalVector a b i * u i = 0 := fun u => by
    obtain ⟨⟨w, y⟩, rfl⟩ := hbij u
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
    have e : fderiv ℝ (slabBand D e ∘ slabCoord) (z, (0 : ℝ)) (w, y) =
        w.re • a + w.im • b + y • v := by
      rw [show ((w, y) : ℂ × ℝ) = (w, 0) + y • ((0 : ℂ), (1 : ℝ)) by simp, map_add, map_smul,
        hplane]
      conv_lhs => rw [hw, map_add, map_smul, map_smul]
    rw [e]
    simp [Fin.sum_univ_three, normalVector, cross_apply] at h0 ⊢
    linear_combination y * h0
  exact (dot_normal_self_pos (D.linearIndependent_fderiv_spaceMap z)).ne' (hall _)

/-- The normal field of the disc. -/
def DiscPlane.normal (z : ℂ) : Space :=
  normalVector (fderiv ℝ D.spaceMap z 1) (fderiv ℝ D.spaceMap z Complex.I)

lemma DiscPlane.contDiff_normal : ContDiff ℝ ∞ D.normal := by
  have h := fun v => contDiff_euclidean.1
    ((D.contDiff_spaceMap.fderiv_right (m := ∞) le_rfl).clm_apply (contDiff_const (c := v)))
  have ha := h 1
  have hb := h Complex.I
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [DiscPlane.normal, normalVector, cross_apply]
  · exact ((ha 1).mul (hb 2)).sub ((ha 2).mul (hb 1))
  · exact ((ha 2).mul (hb 0)).sub ((ha 0).mul (hb 2))
  · exact ((ha 0).mul (hb 1)).sub ((ha 1).mul (hb 0))

/-- **Slabs.** Round the part of a meridian disc inside the circle of height `σ₂` a band round its
curve gives an embedded slab, which is the band times the height from `σ₁` to `σ₂`. -/
theorem DiscPlane.exists_slab (he : IsAnnularBand I e) (hcore : ∀ t, e (t, 0) = γ t) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) :
    ∃ (G : ℂ × ℝ → Space) (ε : ℝ) (O : Set (ℂ × ℝ)), 0 < ε ∧ IsOpen O ∧
      Metric.closedBall 0 (Real.exp (2 * π * σ₂)) ×ˢ Icc (-ε) ε ⊆ O ∧ ContDiff ℝ ∞ G ∧
      InjOn G O ∧ (∀ q ∈ O, Bijective (fderiv ℝ G q)) ∧ MapsTo G O U ∧
      (∀ z, G (z, 0) = D.toFun z) ∧
      ∀ σ s y, σ₁ ≤ σ → G (polarExp σ s, y) = c (e (s, y), D.height σ) := by
  set g : ℂ → ℝ := fun z => ∑ i, D.normal z i *
    (fderiv ℝ (slabBand D e ∘ slabCoord) (z, 0) (0, 1)) i
  have hC : ∀ q : ℂ × ℝ, q.1 ≠ 0 → ContDiffAt ℝ ∞ (slabBand D e ∘ slabCoord) q := fun q hq =>
    contDiffAt_comp_slabCoord (contDiff_slabBand D he)
      (fun σ s y m => slabBand_add_int D he σ s y m) hq
  set S : Set ℂ := {z | 1 < ‖z‖}
  have hS0 : ∀ z ∈ S, g z ≠ 0 := fun z (hz : 1 < ‖z‖) => by
    obtain ⟨σ, s, hσ, rfl⟩ := exists_polarExp_eq hz.le
    refine dot_normal_ne_zero D he hcore (hσ.lt_of_ne fun h => ?_) s
    rw [← h, norm_polarExp, mul_zero, Real.exp_zero] at hz
    exact hz.false
  have hSc : ContinuousOn g S := fun z (hz : 1 < ‖z‖) => by
    refine ContinuousAt.continuousWithinAt (tendsto_finsetSum _ fun i _ => ?_)
    refine ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      D.contDiff_normal.continuous).continuousAt.mul ?_
    have hz' : z ≠ 0 := norm_pos_iff.1 (one_pos.trans hz)
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp
      (((ContinuousLinearMap.apply ℝ Space ((0 : ℂ), (1 : ℝ))).continuous.continuousAt.comp
        (((hC (z, 0) hz').fderiv_right (m := ∞) le_rfl).continuousAt)).comp
        (f := fun u : ℂ => (u, (0 : ℝ))) (continuous_id.prodMk continuous_const).continuousAt)
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ∀ z ∈ S, 0 < ν * g z := by
    have hcon : IsPreconnected S := by
      have := isPreconnected_setOf_norm_mem (J := Ioi 1) isPreconnected_Ioi
        fun r hr => (one_pos.trans hr).le
      exact this
    have h2 : (2 : ℂ) ∈ S := by simp [S]
    refine ⟨g 2, fun z hz => ?_⟩
    rcases (hS0 2 h2).lt_or_gt with h | h
    · refine mul_pos_of_neg_of_neg h (not_le.1 fun h0 => ?_)
      obtain ⟨u, hu, hu0⟩ := hcon.intermediate_value h2 hz hSc ⟨h.le, h0⟩
      exact hS0 u hu hu0
    · refine mul_pos h (not_le.1 fun h0 => ?_)
      obtain ⟨u, hu, hu0⟩ := hcon.intermediate_value hz h2 hSc ⟨h0, h.le⟩
      exact hS0 u hu hu0
  have hν0 : ν ≠ 0 := fun h => by simpa [h] using hν 2 (by simp [S])
  set b : ℝ := Real.exp (2 * π * σ₁)
  have hb : 1 < b := Real.one_lt_exp_iff.2 (by positivity)
  set χ : ℂ → ℝ := fun z => Real.smoothTransition ((‖z‖ ^ 2 - 1) / (b ^ 2 - 1))
  have hb2 : 0 < b ^ 2 - 1 := by nlinarith
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)
  have hχ0 : ∀ z, ‖z‖ ≤ 1 → χ z = 0 := fun z hz => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg z]) hb2.le)
  have hχ1 : ∀ z, b ≤ ‖z‖ → χ z = 1 := fun z hz => Real.smoothTransition.one_of_one_le
    ((one_le_div hb2).2 (by nlinarith [norm_nonneg z]))
  set T : ℂ × ℝ → Space := fun q => D.spaceMap q.1 + q.2 • ν • D.normal q.1
  set G : ℂ × ℝ → Space := fun q => T q + χ q.1 • ((slabBand D e ∘ slabCoord) q - T q)
  have hT : ContDiff ℝ ∞ T := (D.contDiff_spaceMap.comp contDiff_fst).add
    (contDiff_snd.smul ((D.contDiff_normal.comp contDiff_fst).const_smul ν))
  have hG : ContDiff ℝ ∞ G := hT.add (contDiff_iff_contDiffAt.2 fun q => by
    by_cases hq : q.1 = 0
    · refine (contDiffAt_const (c := (0 : Space))).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_norm.comp continuous_fst).continuousAt.preimage_mem_nhds
        ((isOpen_Iio (a := (1 : ℝ))).mem_nhds (by simp [hq]))] with r hr
      rw [hχ0 r.1 (le_of_lt hr), zero_smul]
    · exact ((hχ.comp contDiff_fst).contDiffAt).smul ((hC q hq).sub hT.contDiffAt))
  have hG0 : ∀ z, G (z, 0) = D.toFun z := fun z => by
    have hT0 : T (z, 0) = D.spaceMap z := by simp [T]
    show T (z, 0) + χ z • (_ - T (z, 0)) = _
    rcases le_or_gt ‖z‖ 1 with hz | hz
    · rw [hχ0 z hz, zero_smul, add_zero, hT0]; rfl
    · rw [comp_apply, slabBand_slabCoord_zero D he hcore hz.le, hT0, sub_self, smul_zero,
        add_zero]
      rfl
  have hplane : ∀ z w, fderiv ℝ G (z, 0) (w, 0) = fderiv ℝ D.spaceMap z w := fun z w => by
    have h1 := ((hG.differentiable (by simp) (z, (0 : ℝ))).hasFDerivAt.comp
      (f := fun u : ℂ => (u, (0 : ℝ))) z
      ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (0 : ℝ) z))).fderiv
    rw [show G ∘ (fun u : ℂ => (u, (0 : ℝ))) = D.spaceMap from funext hG0] at h1
    rw [h1]
    simp
  have hbij : ∀ z, Bijective (fderiv ℝ G (z, 0)) := fun z => by
    have hy : ∑ i, D.normal z i * (fderiv ℝ G (z, (0 : ℝ)) (0, 1)) i ≠ 0 := by
      have hline : HasDerivAt (fun y : ℝ => ((z, y) : ℂ × ℝ)) ((0 : ℂ), (1 : ℝ)) 0 :=
        (hasDerivAt_const 0 z).prodMk (hasDerivAt_id 0)
      have hGy := (hG.differentiable (by simp) (z, (0 : ℝ))).hasFDerivAt.comp_hasDerivAt 0 hline
      have hTy : HasDerivAt (fun y : ℝ => T (z, y)) (ν • D.normal z) 0 := by
        simpa [T] using ((hasDerivAt_id (0 : ℝ)).smul_const (ν • D.normal z)).const_add
          (D.spaceMap z)
      have hnn := dot_normal_self_pos (D.linearIndependent_fderiv_spaceMap z)
      rcases le_or_gt ‖z‖ 1 with hz | hz
      · have h := hTy.congr_of_eventuallyEq (f₁ := G ∘ fun y : ℝ => (z, y))
          (Eventually.of_forall fun y => by simp [G, hχ0 z hz])
        rw [hGy.unique h]
        show ∑ i, D.normal z i * (ν * D.normal z i) ≠ 0
        rw [Finset.sum_congr rfl fun i _ => mul_left_comm _ ν _, ← Finset.mul_sum]
        exact mul_ne_zero hν0 hnn.ne'
      · have hz' : z ≠ 0 := norm_pos_iff.1 (one_pos.trans hz)
        have hCy := ((hC (z, 0) hz').differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
          0 hline
        have h := hTy.add ((hCy.sub hTy).const_smul (χ z))
        rw [hGy.unique (h.congr_of_eventuallyEq (Eventually.of_forall fun y => rfl))]
        have hk : 0 ≤ χ z ∧ χ z ≤ 1 :=
          ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
        intro h0
        have key : ν * (∑ i, D.normal z i *
            (fderiv ℝ (slabBand D e ∘ slabCoord) (z, (0 : ℝ)) (0, 1)) i) * χ z +
            (1 - χ z) * (ν * ν * ∑ i, D.normal z i * D.normal z i) = 0 := by
          simp [Fin.sum_univ_three] at h0 ⊢
          linear_combination ν * h0
        have h1 := hν z hz
        have h2 : 0 < ν * ν * ∑ i, D.normal z i * D.normal z i :=
          mul_pos (mul_self_pos.2 hν0) hnn
        rcases hk.2.eq_or_lt with hk1 | hk1
        · rw [hk1] at key; linarith
        · nlinarith [mul_nonneg h1.le hk.1, mul_pos (sub_pos.2 hk1) h2]
    have hinj : Injective (fderiv ℝ G (z, 0)) := (injective_iff_map_eq_zero _).2 fun v hv => by
      have hw : v.1 = v.1.re • (1 : ℂ) + v.1.im • Complex.I := by apply Complex.ext <;> simp
      rw [show v = (v.1, 0) + v.2 • ((0 : ℂ), (1 : ℝ)) by ext <;> simp, map_add, map_smul, hplane,
        hw, map_add, map_smul, map_smul] at hv
      obtain ⟨h1, h2, h3⟩ := eq_zero_of_dot_normal (D.linearIndependent_fderiv_spaceMap z) hy hv
      exact Prod.ext (Complex.ext h1 h2) h3
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)
      (f := (fderiv ℝ G (z, 0)).toLinearMap)).1 hinj⟩
  set K : Set (ℂ × ℝ) := Metric.closedBall 0 (Real.exp (2 * π * σ₂)) ×ˢ {0}
  have hloc : ∀ q ∈ K, ∃ u ∈ 𝓝 q, InjOn G u := by
    rintro ⟨z, y⟩ ⟨-, rfl⟩
    let L := (LinearEquiv.ofBijective (fderiv ℝ G (z, 0)).toLinearMap
      (hbij z)).toContinuousLinearEquiv
    have hL : HasStrictFDerivAt G (L : _ →L[ℝ] Space) (z, 0) := by
      refine (hG.contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv ?_
      ext v <;> rfl
    exact ⟨_, (hL.toOpenPartialHomeomorph G).open_source.mem_nhds
      hL.mem_toOpenPartialHomeomorph_source, (hL.toOpenPartialHomeomorph G).injOn⟩
  have hinjK : InjOn G K := by
    rintro ⟨z, y⟩ ⟨-, rfl⟩ ⟨z', y'⟩ ⟨-, rfl⟩ h
    rw [hG0, hG0] at h
    exact Prod.ext (D.injective (Subtype.ext h)) rfl
  obtain ⟨W, hW, hKW, hWinj⟩ := hinjK.exists_isOpen_superset
    ((isCompact_closedBall _ _).prod isCompact_singleton)
    (fun q _ => hG.continuous.continuousAt) hloc
  have hopen : IsOpen {q | Bijective (fderiv ℝ G q)} := by
    suffices e : {q | Bijective (fderiv ℝ G q)} =
        fderiv ℝ G ⁻¹' range ContinuousLinearEquiv.toContinuousLinearMap from
      e ▸ ContinuousLinearEquiv.isOpen.preimage (hG.continuous_fderiv (by simp))
    ext q
    refine ⟨fun h => ⟨(LinearEquiv.ofBijective (fderiv ℝ G q).toLinearMap
      h).toContinuousLinearEquiv, ?_⟩, ?_⟩
    · ext v <;> rfl
    · rintro ⟨L, hL⟩
      rw [mem_ofPred_eq, ← hL]
      exact L.bijective
  set O := W ∩ {q | Bijective (fderiv ℝ G q)} ∩ G ⁻¹' U
  have hO : IsOpen O := (hW.inter hopen).inter (U.isOpen.preimage hG.continuous)
  have hKO : K ⊆ O := by
    rintro ⟨z, y⟩ hq
    obtain rfl : y = 0 := hq.2
    exact ⟨⟨hKW hq, hbij z⟩, by show G (z, 0) ∈ U; rw [hG0]; exact (D.toFun z).2⟩
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma (isCompact_closedBall _ _)
    (isCompact_singleton (x := (0 : ℝ))) hO hKO
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
  refine ⟨G, ε / 2, O, half_pos hε, hO, fun q hq => huv ⟨hu hq.1, hεv ?_⟩, hG,
    hWinj.mono fun q hq => hq.1.1, fun q hq => hq.1.2, fun q hq => hq.2, hG0, fun σ s y hσ => ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_le.2 hq.2).trans_lt (half_lt_self hε)
  · show T _ + χ (polarExp σ s) • (_ - T _) = _
    rw [hχ1 _ (by rw [norm_polarExp]; exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])),
      one_smul, add_sub_cancel, comp_apply, slabBand_slabCoord D he]

end Slab

end Canon
