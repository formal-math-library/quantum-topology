import Canon.Other.Proofs.Lemmas.Manifold.Cylinder
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Chart
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianExists
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.BoxLevel
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.Knot
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.Outward
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.Profiles
import Canon.Other.Proofs.Lemmas.Topology.PlaneWinding

/-!
# Winding round the boxed circle

When a box is cut by a level in its middle slice there is a function on the complement of the unit
circle of the slice that is real on the level, negative inside the circle and positive outside,
and that turns an odd number of times along a meridian. Hence loops of the level off the circle
have no turns, and the meridian has some.

## Main results

* `Canon.SphereHandle.exists_levelWinding`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon.SphereHandle

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The radial coordinate, capped. -/
private def cap1 (y : E3) : ℝ := min 3 (‖y‖ ^ 2 - 1)

/-- There is a function without zeros off the boxed circle, real on the level, negative on its
disc and positive outside, of non-zero winding on a meridian of the circle. -/
theorem exists_levelWinding {Φ : E3 → E3} (hΦ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ)
    (hinj : Injective Φ) {f : SphereThree → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hfd : ∀ q, f q = 0 → differential (𝓡 3) 𝓘(ℝ, ℝ) f q ≠ 0)
    (hfΦ : ∀ y, SignType.sign (f (toSphereThree (Φ y))) = SignType.sign (y 0)) :
    ∃ F : C(↥(boxKnot hΦ hinj).toLink.sphereImageᶜ, {z : ℂ // z ≠ 0}),
      (∀ (q : ↥(boxKnot hΦ hinj).toLink.sphereImageᶜ), f q = 0 → (F q : ℂ).im = 0 ∧
        ((∀ x, ‖x‖ ≤ 1 → (q : SphereThree) ≠ toSphereThree (Φ (slice x))) → 0 < (F q : ℂ).re) ∧
        ∀ x, ‖x‖ < 1 → (q : SphereThree) = toSphereThree (Φ (slice x)) → (F q : ℂ).re < 0) ∧
      ∀ C : Set E3, IsClosed C → (∀ p, boxTube Φ 0 p ∉ C) →
        ∃ μ : C(Circle, ↥((boxKnot hΦ hinj).toLink.image ∪ C)ᶜ),
          IsMeridianLoop (standardOrientation 3) ((boxKnot hΦ hinj).toLink.image ∪ C)
            ((boxKnot hΦ hinj).curve (0 : Fin 1)) univ μ ∧
          ∀ μS : C(Circle, ↥(boxKnot hΦ hinj).toLink.sphereImageᶜ),
            (∀ w, (μS w : SphereThree) = toSphereThree (μ w)) →
            ∃ k : ℤ, CircleWinding.increment (F.comp μS) = (2 * k + 1) * (2 * π * Complex.I) := by
  set P : E3 → SphereThree := fun y ↦ toSphereThree (Φ y)
  have hP : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ P := fun y ↦ IsLocalDiffeomorphAt.comp
    (K := 𝓡 3) (P := SphereThree) (hΦ y) (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)
  have hPi : Injective P := toSphereThree_injective.comp hinj
  obtain ⟨f', hf', -, hsign, hbox⟩ := exists_boxLevel hP hPi hf hfd hfΦ
  set h : SphereThree → ℝ := extend P cap1 fun _ ↦ 3 with hhdef
  have hh : ∀ y, h (P y) = cap1 y := fun y ↦ hPi.extend_apply _ _ y
  have hhc : Continuous h := by
    refine continuous_iff_continuousAt.2 fun q ↦ ?_
    by_cases hq : q ∈ range P
    · obtain ⟨y, rfl⟩ := hq
      rw [ContinuousAt, ← (IsLocalDiffeomorph.isOpenEmbedding hP hPi).map_nhds_eq, tendsto_map'_iff]
      simp only [Function.comp_def, hh]
      exact (by unfold cap1; fun_prop : Continuous cap1).tendsto y
    · refine (continuousAt_const (y := (3 : ℝ))).congr ?_
      filter_upwards [((isCompact_closedBall (0 : E3) 2).image
        hP.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds
        fun ⟨y, _, e⟩ ↦ hq ⟨y, e⟩] with z hz
      by_cases hz' : z ∈ range P
      · obtain ⟨y, rfl⟩ := hz'
        have : 2 < ‖y‖ := not_le.1 fun e ↦ hz ⟨y, mem_closedBall_zero_iff.2 e, rfl⟩
        rw [hh, cap1, min_eq_left (by nlinarith)]
      · exact (extend_apply' (f := P) cap1 (fun _ ↦ (3 : ℝ)) z hz').symm
  set K := boxKnot hΦ hinj
  have hKimg : ∀ x, ‖x‖ = 1 → P (slice x) ∈ K.toLink.sphereImage := fun x hx ↦ by
    obtain ⟨r, u, -, hn, hx', -⟩ := exists_polar (x := x) (norm_pos_iff.1 (hx ▸ one_pos))
    refine ⟨_, mem_iUnion.2 ⟨(0 : Fin 1), u, rfl⟩, congrArg P ?_⟩
    show SliceBox.tube (u, 0) = slice x
    rw [hx', ← hn, hx, one_smul]
    ext i
    fin_cases i <;> simp [SliceBox.tube, SliceBox.cylinder, squeeze_zero, slice_apply]
  have hlevel : ∀ q, f q = 0 → h q ≤ 0 → ∃ x, ‖x‖ ≤ 1 ∧ q = P (slice x) ∧
      h q = ‖x‖ ^ 2 - 1 := fun q hq hh' ↦ by
    by_cases hr : q ∈ range P
    · obtain ⟨y, rfl⟩ := hr
      have h0 : y 0 = 0 := by
        have h1 := hfΦ y
        rwa [show f (toSphereThree (Φ y)) = 0 from hq, sign_zero, eq_comm, sign_eq_zero_iff] at h1
      have hy : y = slice !₂[y 1, y 2] := by
        ext i
        fin_cases i <;> simp [slice_apply, h0]
      have hn : ‖y‖ = ‖(!₂[y 1, y 2] : EuclideanSpace ℝ (Fin 2))‖ := by
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_two, h0]
      rw [hh, cap1] at hh'
      have hle : ‖y‖ ^ 2 - 1 ≤ 0 := by
        rcases min_le_iff.1 hh' with e | e
        · linarith
        · exact e
      refine ⟨_, ?_, congrArg P hy, ?_⟩
      · rw [← hn]; nlinarith [norm_nonneg y]
      · rw [hh, cap1, min_eq_right (by linarith), hn]
    · rw [show h q = 3 from extend_apply' _ _ _ hr] at hh'
      linarith
  have hne : ∀ q : ↥K.toLink.sphereImageᶜ, (⟨h q, f' q⟩ : ℂ) ≠ 0 := fun q e ↦ by
    have h0 : f q = 0 := by
      have := hsign q
      rwa [show f' q = 0 from congrArg Complex.im e, sign_zero, eq_comm, sign_eq_zero_iff] at this
    have h1 : h q = 0 := congrArg Complex.re e
    obtain ⟨x, hx, hq, hv⟩ := hlevel q h0 h1.le
    refine q.2 (hq ▸ hKimg x ?_)
    nlinarith [norm_nonneg x]
  have hcd : Continuous fun q : SphereThree ↦ (⟨h q, f' q⟩ : ℂ) :=
    (Complex.continuous_ofReal.comp hhc).add
      ((Complex.continuous_ofReal.comp hf'.continuous).mul
        (continuous_const (y := Complex.I))) |>.congr fun q ↦ by
        simp [Complex.ext_iff]
  let F : C(↥K.toLink.sphereImageᶜ, {z : ℂ // z ≠ 0}) :=
    ⟨fun q ↦ ⟨_, hne q⟩, (hcd.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨F, fun q hq ↦ ⟨?_, fun hout ↦ ?_, fun x hx hqx ↦ ?_⟩, fun C hC hoff ↦ ?_⟩
  · show f' q = 0
    have := hsign q
    rwa [hq, sign_zero, sign_eq_zero_iff] at this
  · show 0 < h q
    by_contra hle
    obtain ⟨x, hx, hqx, -⟩ := hlevel q hq (not_lt.1 hle)
    exact hout x hx hqx
  · show h q < 0
    have hn : ‖slice x‖ = ‖x‖ := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_two, slice_apply]
    rw [show (q : SphereThree) = P (slice x) from hqx, hh, cap1, hn,
      min_eq_right (by nlinarith [norm_nonneg x])]
    nlinarith [norm_nonneg x]
  · have hτ := (isTubeSystem_boxTube hΦ hinj).isOpenTubeFamily
    obtain ⟨ε, hε, hdet⟩ := hτ.exists_det_pos (0 : Fin 1)
    have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    obtain ⟨h1, h2, h3, h4, h5⟩ := hτ.axisChart_tube (0 : Fin 1) hε0 hdet
    set φ := fun x : E3 ↦ boxTube Φ 0 (Real.arctan (x 2) / (2 * π), ⟨x 0, ε * x 1⟩)
    have hch : IsMeridianChart (standardOrientation 3) (K.toLink.image ∪ C)
        (K.curve (0 : Fin 1)) φ fun z ↦ Real.arctan z / (2 * π) :=
      ⟨h1, h2, h3, fun x ↦ by rw [mem_union, or_iff_left (show φ x ∉ C from hoff _)]; exact h4 x,
        Real.arctan_strictMono.div_const Real.two_pi_pos, by fun_prop, h5⟩
    obtain ⟨μ, hμ, hμw⟩ := hch.exists_loop
    refine ⟨μ, hμ, fun μS hμS ↦ ?_⟩
    let v : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ squeeze (1 / 2) ⟨x 0, ε * x 1⟩
    have hv : ∀ x, |(v x).re| < 1 / 2 ∧ |(v x).im| < 1 / 2 := fun x ↦
      SliceBox.squeeze_re_abs_lt _
    let G : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
      ⟨(1 + (v x).re) ^ 2 + (v x).im ^ 2 - 1, (v x).im⟩
    have hvc : Continuous v := (OpenPartialHomeomorph.continuous_univBall (0 : ℂ) (1 / 2)).comp
      (by simp only [Complex.mk_eq_add_mul_I]; fun_prop)
    have hGc : Continuous G := by simp only [G, Complex.mk_eq_add_mul_I]; fun_prop
    have hvi : Injective v := fun x y e ↦ by
      have e' := squeeze_injective e
      have hre : x 0 = y 0 := congrArg Complex.re e'
      have him : ε * x 1 = ε * y 1 := congrArg Complex.im e'
      ext i
      fin_cases i
      exacts [hre, mul_left_cancel₀ hε0 him]
    have hGi : Injective G := fun x y e ↦ hvi (by
      obtain ⟨ax, -⟩ := hv x
      obtain ⟨ay, -⟩ := hv y
      have him := congrArg Complex.im e
      have hre := congrArg Complex.re e
      simp only [G] at him hre
      rw [him] at hre
      refine Complex.ext ?_ him
      have := (sq_eq_sq₀ (by linarith [(abs_lt.1 ax).1]) (by linarith [(abs_lt.1 ay).1])).1
        (show (1 + (v x).re) ^ 2 = (1 + (v y).re) ^ 2 by linarith)
      linarith)
    have hG0 : G 0 = 0 := by
      have : v 0 = 0 := by
        show squeeze (1 / 2) _ = 0
        rw [show (⟨(0 : EuclideanSpace ℝ (Fin 2)) 0, ε * (0 : EuclideanSpace ℝ (Fin 2)) 1⟩ : ℂ) = 0
          by simp [Complex.ext_iff], squeeze_zero]
      simp [G, this, Complex.ext_iff]
    refine CircleWinding.exists_odd_increment_of_zero hGc
      (fun x ↦ ⟨fun e ↦ hGi (e.trans hG0.symm), fun e ↦ e ▸ hG0⟩) one_pos hGi.injOn _ fun z ↦ ?_
    set y : E3 := SliceBox.tube (0, ⟨(z : ℂ).re, ε * (z : ℂ).im⟩)
    have hμy : (μS z : SphereThree) = P y := by
      rw [hμS, hμw]
      simp [φ, boxTube, y, P]
    have hvz : v (CircleWinding.unitVector z) =
        squeeze (1 / 2) ⟨(z : ℂ).re, ε * (z : ℂ).im⟩ := by simp [v, CircleWinding.unitVector]
    obtain ⟨a, b⟩ := hv (CircleWinding.unitVector z)
    have hy0 : y 0 = (v (CircleWinding.unitVector z)).im := by
      rw [hvz]; simp [y, SliceBox.tube, SliceBox.cylinder]
    have hyn : ‖y‖ ^ 2 = (1 + (v (CircleWinding.unitVector z)).re) ^ 2 +
        (v (CircleWinding.unitVector z)).im ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hvz]
      simp [y, SliceBox.tube, SliceBox.cylinder]
      ring
    have ha := abs_lt.1 a
    have hb := abs_lt.1 b
    have hy2 : ‖y‖ ≤ 2 := by nlinarith [norm_nonneg y, ha.1, ha.2, hb.1, hb.2]
    show (⟨h (μS z), f' (μS z)⟩ : ℂ) = G _
    rw [hμy, hh, hbox y hy2, cap1, min_eq_right, hy0, hyn]
    nlinarith [ha.1, ha.2, hb.1, hb.2]

end Canon.SphereHandle

end
