import Canon.Other.Proofs.Lemmas.Skein.Encircling.GraphPath
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Turn
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# A straight window in a strand of a box

Where a strand of a box is straight and vertically framed, and alone, a chart of the box that
follows the parameter of the component makes it a straight window. One turn of the framing there
multiplies the class by `-A³`; the framing so obtained is again a graph over the height.
-/

noncomputable section

open Set Function Filter Bundle Real
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Encircling

open LineKink (Space framed axis oneTurn)

/-- The chart round a piece of the vertical axis of the box. -/
def windowChart (w : ℝ) (c : ℝ → ℝ) (p : Space) : Space := !₂[w * p 0, c (p 1), p 2]

variable {w : ℝ} {c : ℝ → ℝ}

lemma contDiff_windowChart (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (windowChart w c) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [windowChart] <;> fun_prop

lemma windowChart_axis (σ : ℝ) : windowChart w c (axis σ) = axis (c σ) := by
  ext i; fin_cases i <;> simp [windowChart, axis]

lemma fderiv_windowChart_apply (hc : ContDiff ℝ ∞ c) (p v : Space) :
    fderiv ℝ (windowChart w c) p v = !₂[w * v 0, deriv c (p 1) * v 1, v 2] := by
  have hd := ((contDiff_windowChart (w := w) hc).differentiable (by simp) p).hasFDerivAt
  have hi : ∀ i, HasFDerivAt (fun q => windowChart w c q i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (windowChart w c) p)) p :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p hd
  have hp : ∀ i, HasFDerivAt (fun q : Space => q i) (EuclideanSpace.proj (𝕜 := ℝ) i) p :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  ext i
  fin_cases i
  · exact DFunLike.congr_fun ((hi 0).unique (by simpa [windowChart] using! (hp 0).const_mul w)) v
  · exact DFunLike.congr_fun ((hi 1).unique (by
      simpa [windowChart, Function.comp_def] using!
        ((hc.differentiable (by simp) (p 1)).hasDerivAt.comp_hasFDerivAt p (hp 1)))) v
  · exact DFunLike.congr_fun ((hi 2).unique (by simpa [windowChart] using! hp 2)) v

lemma isPositiveEmbedding_windowChart (hc : ContDiff ℝ ∞ c) (h : ∀ t, 0 < w * deriv c t) :
    IsPositiveEmbedding (standardOrientation 3) (windowChart w c) := by
  have hw : w ≠ 0 := fun e => by simpa [e] using h 0
  refine isPositiveEmbedding_of_isOrientationPreserving (contDiff_windowChart hc).contMDiff
    (fun p q e => ?_) fun p => ?_
  · have hinj : Injective c := by
      rcases hw.lt_or_gt with hneg | hpos
      · exact (strictAnti_of_deriv_neg fun t => by nlinarith [h t]).injective
      · exact (strictMono_of_deriv_pos fun t => by nlinarith [h t]).injective
    have e0 := congrArg (fun p : Space => p 0) e
    have e1 := congrArg (fun p : Space => p 1) e
    have e2 := congrArg (fun p : Space => p 2) e
    simp [windowChart, hw] at e0 e1 e2
    ext i
    fin_cases i
    exacts [e0, hinj e1, e2]
  · refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, Closure.differential_eq_fderiv, fderiv_windowChart_apply hc, b]
    exact h _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {φ : Space → M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
lemma framed_comp_windowChart (hφ : ContMDiff (𝓡 3) I ∞ φ) (hc : ContDiff ℝ ∞ c) (p v : Space) :
    framed I (φ ∘ windowChart w c) (p, v) =
      framed I φ (windowChart w c p, !₂[w * v 0, deriv c (p 1) * v 1, v 2]) := by
  rw [framed, tangentMap_comp_at _ (hφ.mdifferentiableAt (by simp))
    ((contDiff_windowChart hc).contMDiff.mdifferentiableAt (n := ∞) (by simp))]
  exact congrArg (tangentMap (𝓡 3) I φ) (TotalSpace.ext rfl (heq_of_eq
    ((DFunLike.congr_fun (Closure.differential_eq_fderiv _ _) v).trans
      (fderiv_windowChart_apply hc p v))))

/-- A smooth function with non-vanishing derivative, on the real line, has a smooth inverse on its
range, which may be cut off to a function that is constant outside a compact part. -/
lemma exists_angle_of_reparam (hc : ContDiff ℝ ∞ c) {e : ℝ} (he : e = 1 ∨ e = -1)
    (h : ∀ t, 0 < e * deriv c t) :
    ∃ T : ℝ → ℝ, ContDiff ℝ ∞ T ∧ (∀ σ, T (c σ) = e * oneTurn σ + (1 - e) * π) ∧
      (∀ y, y ≤ min (c (-(1 / 2))) (c (1 / 2)) → T y = 0) ∧
      ∀ y, max (c (-(1 / 2))) (c (1 / 2)) ≤ y → T y = 2 * π := by
  classical
  have hne : ∀ t, deriv c t ≠ 0 := fun t e' => by simpa [e'] using h t
  have hinj : Injective c := by
    rcases he with rfl | rfl
    · exact (strictMono_of_deriv_pos fun t => by simpa using h t).injective
    · exact (strictAnti_of_deriv_neg fun t => by simpa using h t).injective
  have hopen : IsOpenMap c := isOpenMap_of_hasStrictDerivAt
    (fun t => hc.contDiffAt.hasStrictDerivAt (by simp)) hne
  have hemb : Topology.IsOpenEmbedding c :=
    .of_continuous_injective_isOpenMap hc.continuous hinj hopen
  set lo := min (c (-(1 / 2))) (c (1 / 2))
  set hi := max (c (-(1 / 2))) (c (1 / 2))
  -- on the range the angle is read through the inverse
  let U : ℝ → ℝ := fun σ => e * oneTurn σ + (1 - e) * π
  have hmono : ∀ {a b}, c a ≤ c b → (e = 1 → a ≤ b) ∧ (e = -1 → b ≤ a) := fun {a b} hab => by
    constructor <;> rintro rfl
    · exact (strictMono_of_deriv_pos fun t => by simpa using h t).le_iff_le.1 hab
    · exact (strictAnti_of_deriv_neg fun t => by simpa using h t).le_iff_ge.1 hab
  have hlow : ∀ σ, c σ ≤ lo → U σ = 0 := fun σ hσ => by
    rcases he with rfl | rfl
    · simp [U, LineKink.oneTurn_of_le ((hmono (hσ.trans (min_le_left _ _))).1 rfl)]
    · simp [U, LineKink.oneTurn_of_ge ((hmono (hσ.trans (min_le_right _ _))).2 rfl)]
      ring
  have hhigh : ∀ σ, hi ≤ c σ → U σ = 2 * π := fun σ hσ => by
    rcases he with rfl | rfl
    · simp [U, LineKink.oneTurn_of_ge ((hmono ((le_max_right _ _).trans hσ)).1 rfl)]
    · simp [U, LineKink.oneTurn_of_le ((hmono ((le_max_left _ _).trans hσ)).2 rfl)]
      ring
  let T : ℝ → ℝ := fun y => if y ≤ lo then 0 else if hi ≤ y then 2 * π else U (invFun c y)
  have hTc : ∀ σ, T (c σ) = U σ := fun σ => by
    simp only [T]
    split_ifs with h1 h2
    · exact (hlow σ h1).symm
    · exact (hhigh σ h2).symm
    · rw [leftInverse_invFun hinj σ]
  have hlh : lo ≤ hi := min_le_max
  have hTlo : ∀ y, y ≤ lo → T y = 0 := fun y hy => if_pos hy
  have hThi : ∀ y, hi ≤ y → T y = 2 * π := fun y hy => by
    rcases le_or_gt y lo with h1 | h1
    · exfalso
      have heq : c (-(1 / 2)) = c (1 / 2) :=
        le_antisymm ((le_max_left _ _).trans (hy.trans (h1.trans (min_le_right _ _))))
          ((le_max_right _ _).trans (hy.trans (h1.trans (min_le_left _ _))))
      exact absurd (hinj heq) (by norm_num)
    · simp [T, hy, not_le.2 h1]
  refine ⟨T, contDiff_iff_contDiffAt.2 fun y => ?_, hTc, hTlo, hThi⟩
  by_cases hy : y ∈ range c
  · obtain ⟨σ, rfl⟩ := hy
    have hU : ContDiff ℝ ∞ U := (contDiff_const.mul LineKink.contDiff_oneTurn).add contDiff_const
    have hi' : ContDiffAt ℝ ∞ (invFun c) (c σ) :=
      contMDiffAt_iff_contDiffAt.1 (contMDiffAt_invFun (V := ℝ) hc.contMDiff hemb (by
        rw [mfderiv_eq_fderiv]
        show Bijective fun a : ℝ => fderiv ℝ c σ a
        simp only [fderiv_eq_smul_deriv, smul_eq_mul]
        exact ⟨fun a b hab => mul_right_cancel₀ (hne σ) hab,
          fun b => ⟨b / deriv c σ, div_mul_cancel₀ b (hne σ)⟩⟩))
    refine (hU.contDiffAt.comp (c σ) hi').congr_of_eventuallyEq ?_
    filter_upwards [hemb.isOpen_range.mem_nhds (mem_range_self σ)] with z hz
    obtain ⟨τ, rfl⟩ := hz
    rw [hTc, comp_apply, leftInverse_invFun hinj τ]
  · have hout : y < lo ∨ hi < y := by
      by_contra hcon
      rw [not_or, not_lt, not_lt] at hcon
      exact hy (image_subset_range c _ (intermediate_value_uIcc hc.continuous.continuousOn
        (show y ∈ uIcc (c (-(1 / 2))) (c (1 / 2)) from hcon)))
    rcases hout with h1 | h1
    · exact contDiffAt_const.congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds h1) fun z hz => hTlo z (mem_Iio.1 hz).le)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds h1) fun z hz => hThi z (mem_Ioi.1 hz).le)

variable {C : Set (TangentBundle I M)} {Q : Set (Space × Space)} {L : FramedLink I M}
  {o : ManifoldOrientation I M}

/-- **A turn in a window.** If inside a slab the link is just the straight vertically framed axis
then some link holds the same points with one more turn of the framing, a graph over the height,
and has `-A³` times its class. -/
theorem exists_turn_in_window (hφ : IsPositiveEmbedding o φ) {R : Type*} [CommRing R] (A : Rˣ)
    {w₀ y₀ η : ℝ} (hw₀ : 0 < w₀) (hw₁ : w₀ < 1) (hη : 0 < η) (hy₀ : |y₀| + η ≤ 1)
    (hL : HoldsInBox φ C Q L)
    (honly : ∀ q ∈ inBox Q, |q.1 0| < w₀ → |q.1 1 - y₀| < η →
      ∃ y, q = (axis y, vertical))
    (hmem : ∀ y, |y - y₀| < η → (axis y, vertical) ∈ Q) :
    ∃ (L' : FramedLink I M) (T : ℝ → ℝ) (w : ℝ), 0 < w ∧ w < w₀ ∧ ContDiff ℝ ∞ T ∧
      (∀ y, y ≤ y₀ - η → T y = 0) ∧ (∀ y, y₀ + η ≤ y → T y = 2 * π) ∧
      HoldsInBox φ C ({q ∈ Q | ¬(q.1 0 = 0 ∧ q.1 2 = 0 ∧ |q.1 1 - y₀| < η)} ∪
        (fun y => (axis y, graphPt (w * sin (T y), cos (T y)) 0)) '' Metric.ball y₀ η) L' ∧
      SkeinModule.mk o R A L' = (-(A : R) ^ 3) • SkeinModule.mk o R A L := by
  have hinj := hφ.1.injective
  have hball : ∀ y, |y - y₀| < η → |y| < 1 := fun y hy => by
    have := abs_sub_abs_le_abs_sub y y₀
    linarith
  -- the component through the centre, and its height there
  obtain ⟨i, t₀, ht₀⟩ : ∃ i t, L.band i t = framed I φ (axis y₀, vertical) := by
    simpa [FramedLink.support] using hL.framed_mem (hmem y₀ (by simpa using hη))
      (LineKink.axis_mem_modelBox.2 (hball y₀ (by simpa using hη)))
  set U : Set Space := {p | |p 0| < w₀ ∧ |p 1 - y₀| < η ∧ |p 2| < 1}
  have hUbox : U ⊆ modelBox := fun p hp i => by
    fin_cases i
    exacts [hp.1.trans hw₁, hball _ hp.2.1, hp.2.2]
  have hUopen : IsOpen U := by
    exact (isOpen_lt (f := fun p : Space => |p 0|) (by fun_prop) continuous_const).inter
      ((isOpen_lt (f := fun p : Space => |p 1 - y₀|) (by fun_prop) continuous_const).inter
        (isOpen_lt (f := fun p : Space => |p 2|) (by fun_prop) continuous_const))
  have hcurve : ∀ j t, L.curve j t ∈ φ '' U → ∃ y, |y - y₀| < η ∧
      L.band j t = framed I φ (axis y, vertical) := fun j t ⟨p, hp, e⟩ => by
    obtain ⟨v, hv, hb⟩ := hL.mem_of_proj hinj (mem_iUnion.2 ⟨j, t, rfl⟩) (hUbox hp) e.symm
    obtain ⟨y, hy⟩ := honly _ ⟨hv, hUbox hp⟩ hp.1 hp.2.1
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hy
    exact ⟨y, by simpa [axis] using hp.2.1, hb⟩
  set height : ℝ → ℝ := fun t => invFun φ (L.curve i t) 1 with hheight
  have hnear : ∀ᶠ t in 𝓝 t₀, |height t - y₀| < η ∧
      L.band i t = framed I φ (axis (height t), vertical) := by
    have hm : L.curve i t₀ ∈ φ '' U :=
      ⟨axis y₀, by simp [U, axis, hw₀, hη], (congrArg TotalSpace.proj ht₀).symm⟩
    filter_upwards [(L.contMDiff_curve i).continuous.continuousAt.preimage_mem_nhds
      ((hφ.1.isOpenMap _ hUopen).mem_nhds hm)] with t ht
    obtain ⟨y, hy, e⟩ := hcurve i t ht
    have : height t = y := by
      simp only [hheight]
      rw [show L.curve i t = φ (axis y) from congrArg TotalSpace.proj e,
        leftInverse_invFun hinj (axis y)]
      simp [axis]
    rw [this]
    exact ⟨hy, e⟩
  have hsm : ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ ∞ height t := hnear.mono fun t ht => by
    have h := (contMDiffAt_invFun hφ.2.1 hφ.1 (hφ.bijective_mfderiv (axis (height t)))).comp_of_eq
      (L.contMDiff_curve i t) (congrArg TotalSpace.proj ht.2)
    exact contDiffAt_euclidean.1 (contMDiffAt_iff_contDiffAt.1 h) 1
  have hder : deriv height t₀ ≠ 0 := fun h0 => by
    apply L.curveVelocity_ne_zero i t₀
    have hd : HasDerivAt (axis ∘ height) 0 t₀ := by
      simpa [h0] using (LineKink.hasDerivAt_axis (height t₀)).scomp t₀
        ((hsm.self_of_nhds.differentiableAt (by simp)).hasDerivAt)
    have he : L.curve i =ᶠ[𝓝 t₀] φ ∘ (axis ∘ height) :=
      hnear.mono fun t ht => congrArg TotalSpace.proj ht.2
    rw [curveVelocity, he.mfderiv_eq, mfderiv_comp t₀ (hφ.2.1.mdifferentiableAt (by simp))
      hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv]
    show mfderiv (𝓡 3) I φ ((axis ∘ height) t₀) (fderiv ℝ (axis ∘ height) t₀ 1) = 0
    rw [← deriv, hd.deriv]
    exact map_zero _
  set e : ℝ := if 0 < deriv height t₀ then 1 else -1 with hedef
  have he : e = 1 ∨ e = -1 := by rw [hedef]; split_ifs <;> simp
  have hepos : 0 < e * deriv height t₀ := by
    rw [hedef]; split_ifs with hp
    · simpa using hp
    · simpa using lt_of_le_of_ne (not_lt.1 hp) hder
  have hev : ∀ᶠ t in 𝓝 t₀, 0 < e * deriv height t :=
    ((continuousAt_const.mul
        (((hsm.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt).clm_apply
      continuousAt_const))).eventually_const_lt hepos
  obtain ⟨ε, hε, hball'⟩ := Metric.eventually_nhds_iff.1 (hnear.and (hsm.and hev))
  set h : ℝ := min (ε / 4) (1 / 4)
  have hh : 0 < h := lt_min (by linarith) (by norm_num)
  have hhε : h ≤ ε / 4 := min_le_left _ _
  set c : ℝ → ℝ := fun σ => height (t₀ + h * Torus.squash σ) with hcdef
  have hin : ∀ σ, dist (t₀ + h * Torus.squash σ) t₀ < ε := fun σ => by
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hh]
    nlinarith [Torus.squash_abs_lt σ, abs_nonneg (Torus.squash σ)]
  have hc : ContDiff ℝ ∞ c := contDiff_iff_contDiffAt.2 fun σ =>
    (hball' (hin σ)).2.1.comp σ (f := fun σ => t₀ + h * Torus.squash σ)
      ((contDiff_const.add (contDiff_const.mul Torus.contDiff_squash)).contDiffAt)
  have hcpos : ∀ σ, 0 < e * deriv c σ := fun σ => by
    have hd := (((hball' (hin σ)).2.1.differentiableAt (by simp)).hasDerivAt).comp σ
      (((Torus.contDiff_squash.differentiable (by simp) σ).hasDerivAt.const_mul h).const_add t₀)
    rw [show deriv c σ = _ from hd.deriv, ← mul_assoc]
    exact mul_pos (hball' (hin σ)).2.2 (mul_pos hh (Torus.deriv_squash_pos σ))
  have hcη : ∀ σ, |c σ - y₀| < η := fun σ => (hball' (hin σ)).1.1
  -- the chart of the window
  set w : ℝ := e * (w₀ / 2) with hwdef
  have hwabs : |w| = w₀ / 2 := by
    rcases he with h1 | h1 <;> simp [hwdef, h1] <;> linarith
  have hwpos : ∀ σ, 0 < w * deriv c σ := fun σ => by
    rw [hwdef, mul_right_comm]
    exact mul_pos (hcpos σ) (by linarith)
  have hψ := isPositiveEmbedding_windowChart hc hwpos
  have hχ : IsPositiveEmbedding o (φ ∘ windowChart w c) :=
    hψ.comp hφ.2.1 hφ.1.injective hφ.isOrientationPreserving
  have hboxU : windowChart w c '' modelBox ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨?_, hcη _, hp 2⟩
    show |w * p 0| < w₀
    rw [abs_mul, hwabs]
    nlinarith [hp 0, abs_nonneg (p 0)]
  have hW : LineKink.IsLineWindow (φ ∘ windowChart w c) L i t₀ h := by
    refine ⟨hχ.1, hχ.2.1, fun p => (hχ.bijective_mfderiv p).injective, hh, ?_, fun σ hσ => ?_,
      fun j t ht => ?_⟩
    · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    · have hs : t₀ + h * Torus.squash σ = t₀ + h * σ := by rw [Torus.squash_eq_self hσ]
      rw [← hs, (hball' (hin σ)).1.2, framed_comp_windowChart hφ.2.1 hc, windowChart_axis]
      refine congrArg (fun v => framed I φ (axis (c σ), v)) ?_
      ext k; fin_cases k <;> simp [vertical]
    · rw [image_comp] at ht
      obtain ⟨_, ⟨p, hp, rfl⟩, hpe⟩ := ht
      obtain ⟨y, -, hy⟩ := hcurve j t ⟨_, hboxU ⟨p, hp, rfl⟩, hpe⟩
      have hpy : windowChart w c p = axis y :=
        hinj (hpe.trans (congrArg TotalSpace.proj hy))
      have hσ : |p 1| ≤ 1 := (hp 1).le
      have hsame : L.curve j t = L.curve i (t₀ + h * p 1) := by
        have h1 : t₀ + h * Torus.squash (p 1) = t₀ + h * p 1 := by rw [Torus.squash_eq_self hσ]
        rw [← h1]
        refine hpe.symm.trans ((congrArg φ ?_).trans
          (congrArg TotalSpace.proj (hball' (hin (p 1))).1.2).symm)
        rw [hpy]
        exact congrArg axis (by simpa [windowChart, axis] using
          (congrArg (fun q : Space => q 1) hpy).symm)
      obtain ⟨rfl, k, hk⟩ := L.isFramedLinkBand.injective j i t _ hsame
      refine ⟨rfl, -k, ?_⟩
      rw [show t - t₀ - ((-k : ℤ) : ℝ) = h * p 1 by push_cast; linarith, abs_mul, abs_of_pos hh]
      nlinarith [hp 1]
  obtain ⟨T, hT, hTc, hTlo, hThi⟩ := exists_angle_of_reparam hc he hcpos
  have hwpos' : 0 < w₀ / 2 := by linarith
  refine ⟨hW.spliced LineKink.isLocalFamily_turned 0, T, w₀ / 2, hwpos', by linarith, hT,
    fun y hy => hTlo y (hy.trans (le_min ?_ ?_)), fun y hy => hThi y ((max_le ?_ ?_).trans hy),
    ⟨hL.1, ?_⟩, hW.mk_turned hχ A⟩
  iterate 4 (first
    | linarith [(abs_lt.1 (hcη (-(1 / 2)))).1, (abs_lt.1 (hcη (-(1 / 2)))).2]
    | linarith [(abs_lt.1 (hcη (1 / 2))).1, (abs_lt.1 (hcη (1 / 2))).2])
  -- the framed points of the turned link
  have hturn : ∀ σ, framed I (φ ∘ windowChart w c) (LineKink.turned (0, σ)) =
      framed I φ (axis (c σ), graphPt (w₀ / 2 * sin (T (c σ)), cos (T (c σ))) 0) := fun σ => by
    rw [show LineKink.turned (0, σ) = (axis σ, LineKink.twistFrame (oneTurn σ)) by
      simp [LineKink.turned, LineKink.retwist], framed_comp_windowChart hφ.2.1 hc,
      windowChart_axis, hTc σ]
    refine congrArg (fun v => framed I φ (axis (c σ), v)) ?_
    ext k
    rcases he with h1 | h1 <;> fin_cases k <;>
      simp [LineKink.twistFrame, hwdef, h1, graphPt, sin_add, cos_add, one_add_one_eq_two]
  rw [hW.support_spliced]
  ext z
  constructor
  · rintro (⟨hz, hout⟩ | ⟨_, ⟨⟨σ, rfl⟩, hσ⟩, rfl⟩)
    · rcases hL.2.subset hz with hC | ⟨q, ⟨hq, hb⟩, rfl⟩
      · exact .inl hC
      refine .inr ?_
      by_cases hq' : q.1 0 = 0 ∧ q.1 2 = 0 ∧ |q.1 1 - y₀| < η
      · -- a point of the axis beside the turn keeps its vertical framing
        obtain ⟨y, rfl⟩ := honly q ⟨hq, hb⟩ (by simpa [hq'.1] using hw₀) hq'.2.2
        simp [axis] at hq'
        refine ⟨_, ⟨.inr ⟨y, by simpa [Metric.mem_ball, Real.dist_eq] using hq', rfl⟩, hb⟩, ?_⟩
        refine congrArg (fun v => framed I φ (axis y, v)) ?_
        have hT' : T y = 0 ∨ T y = 2 * π := by
          rcases le_or_gt y (min (c (-(1 / 2))) (c (1 / 2))) with h1 | h1
          · exact .inl (hTlo y h1)
          rcases le_or_gt (max (c (-(1 / 2))) (c (1 / 2))) y with h2 | h2
          · exact .inr (hThi y h2)
          exfalso
          obtain ⟨σ, hσ, rfl⟩ := intermediate_value_uIcc hc.continuous.continuousOn
            (show y ∈ uIcc (c (-(1 / 2))) (c (1 / 2)) from ⟨h1.le, h2.le⟩)
          refine hout ⟨axis σ, LineKink.axis_mem_modelBox.2 ?_, ?_⟩
          · rw [uIcc_of_le (by norm_num)] at hσ
            rw [abs_lt]; constructor <;> linarith [hσ.1, hσ.2]
          · simp [windowChart_axis]
        rcases hT' with h1 | h1 <;> rw [h1] <;> simp [graphPt_frame_vertical]
      · exact ⟨q, ⟨.inl ⟨hq, hq'⟩, hb⟩, rfl⟩
    · exact .inr ⟨_, ⟨.inr ⟨c σ, by simpa [Metric.mem_ball, Real.dist_eq] using hcη σ, rfl⟩,
        LineKink.axis_mem_modelBox.2 (hball _ (hcη σ))⟩, (hturn σ).symm⟩
  · rintro (hC | ⟨q, ⟨⟨hq, hq'⟩ | ⟨y, hy, rfl⟩, hb⟩, rfl⟩)
    · refine .inl ⟨hL.2.symm.subset (.inl hC), fun ⟨p, hp, e'⟩ => ?_⟩
      exact hL.1.notMem_of_mem_left (mem_image_of_mem _ hC)
        ⟨_, hUbox (hboxU ⟨p, hp, rfl⟩), e'⟩
    · refine .inl ⟨hL.framed_mem hq hb, ?_⟩
      rintro ⟨p, hp, e'⟩
      have hqU : q.1 ∈ U := hboxU ⟨p, hp, hinj e'⟩
      obtain ⟨y, rfl⟩ := honly q ⟨hq, hb⟩ hqU.1 hqU.2.1
      exact hq' ⟨by simp [axis], by simp [axis], hqU.2.1⟩
    · rw [Metric.mem_ball, Real.dist_eq] at hy
      by_cases hr : ∃ σ, |σ| < 1 ∧ c σ = y
      · obtain ⟨σ, hσ, rfl⟩ := hr
        exact .inr ⟨_, ⟨⟨σ, rfl⟩, by
          simpa [LineKink.turned, LineKink.retwist] using LineKink.axis_mem_modelBox.2 hσ⟩,
          hturn σ⟩
      · have hT' : T y = 0 ∨ T y = 2 * π := by
          rcases le_or_gt y (min (c (-(1 / 2))) (c (1 / 2))) with h1 | h1
          · exact .inl (hTlo y h1)
          rcases le_or_gt (max (c (-(1 / 2))) (c (1 / 2))) y with h2 | h2
          · exact .inr (hThi y h2)
          obtain ⟨σ, hσ, e'⟩ := intermediate_value_uIcc hc.continuous.continuousOn
            (show y ∈ uIcc (c (-(1 / 2))) (c (1 / 2)) from ⟨h1.le, h2.le⟩)
          rw [uIcc_of_le (by norm_num)] at hσ
          exact absurd ⟨σ, abs_lt.2 ⟨by linarith [hσ.1], by linarith [hσ.2]⟩, e'⟩ hr
        have hv : graphPt (w₀ / 2 * sin (T y), cos (T y)) 0 = vertical := by
          rcases hT' with h1 | h1 <;> rw [h1] <;> simp [graphPt_frame_vertical]
        beta_reduce
        rw [hv]
        refine .inl ⟨hL.framed_mem (hmem y hy) hb, ?_⟩
        rintro ⟨p, hp, e'⟩
        refine hr ⟨p 1, hp 1, ?_⟩
        simpa [windowChart, axis] using congrArg (fun q : Space => q 1) (hinj e')

end Canon.Skein.Encircling
