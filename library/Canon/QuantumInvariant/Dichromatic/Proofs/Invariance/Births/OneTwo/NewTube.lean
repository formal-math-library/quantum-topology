/-
The new tube of a born pair of indices one and two is a parallel of the oval.
-/
import Canon.Lemmas.Topology.CircleLift
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.Narrow
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.OneTwo.Solid

/-!
# The born tube in the solid torus

After a birth of a pair of indices one and two the narrowed new tube runs once around the solid
torus about the oval, with the normal coordinate of the torus as its own.  A tube isotopy that
keeps the framed cores of the old tubes makes the turning uniform and moves the new tube to a
small tube about any parallel of the oval.

## Main results

* `HandleCalculus.birthSolid_eq_imp`, `HandleCalculus.fderiv_birthSolid_injective`
* `HandleCalculus.exists_isTubeIsotopy_parallel`
-/

noncomputable section

open Set Filter Function Metric Real
open Kirby Kirby.Straightening
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open Cerf

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-! ### Coordinates of the solid torus -/

/-- The angle and the normal coordinate of a point near the oval. -/
private def solidCoord (q : E4) : ℂ × ℂ :=
  (‖firstCoord q + 1‖⁻¹ • (firstCoord q + 1), unsquash ((8 : ℝ) • secondCoord q))

private theorem solidCoord_birthSolid (x : ℝ × ℂ) :
    solidCoord (birthSolid x) = (Complex.exp ((solidAngle x.1 : ℂ) * Complex.I), x.2) := by
  obtain ⟨-, -, he⟩ := birthSolid_bounds x
  have hμ := sq_solidNormal_lt x.2
  have hρ := (ovalRad_spec (solidAngle x.1) (Q := ‖(1 / 8 : ℝ) • squash x.2‖ ^ 2)
    (by nlinarith [sq_nonneg ‖(1 / 8 : ℝ) • squash x.2‖]) (by linarith)).1.1
  rw [solidCoord, he, norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_of_nonneg (by linarith), inv_smul_smul₀ (by linarith), secondCoord_birthSolid,
    smul_smul]
  norm_num [unsquash_squash]

private theorem differentiableAt_solidCoord_birthSolid (x : ℝ × ℂ) :
    DifferentiableAt ℝ solidCoord (birthSolid x) := by
  obtain ⟨-, -, he⟩ := birthSolid_bounds x
  have hμ := sq_solidNormal_lt x.2
  have hρ := (ovalRad_spec (solidAngle x.1) (Q := ‖(1 / 8 : ℝ) • squash x.2‖ ^ 2)
    (by nlinarith [sq_nonneg ‖(1 / 8 : ℝ) • squash x.2‖]) (by linarith)).1.1
  have hne : firstCoord (birthSolid x) + 1 ≠ 0 := by
    rw [he]
    exact smul_ne_zero (by linarith) (Complex.exp_ne_zero _)
  have h1 : ContDiffAt ℝ ∞ (fun q : E4 => firstCoord q + 1) (birthSolid x) :=
    contDiff_firstCoord.contDiffAt.add contDiffAt_const
  have h2 : ‖(8 : ℝ) • secondCoord (birthSolid x)‖ < 1 := by
    rw [secondCoord_birthSolid, smul_smul]
    norm_num [norm_squash_lt_one]
  exact ((((h1.norm ℝ hne).inv (norm_ne_zero_iff.2 hne)).smul h1).prodMk
    (ContDiffAt.comp (g := unsquash) (f := fun q : E4 => (8 : ℝ) • secondCoord q) (birthSolid x)
      (contDiffAt_unsquash h2)
      (contDiff_secondCoord.const_smul (8 : ℝ)).contDiffAt)).differentiableAt (by simp)

/-- The solid torus is injective up to the period. -/
theorem birthSolid_eq_imp {s t : ℝ} {z z' : ℂ} (h : birthSolid (s, z) = birthSolid (t, z')) :
    z = z' ∧ ∃ k : ℤ, s - t = k := by
  have h' := congrArg solidCoord h
  simp only [solidCoord_birthSolid, Prod.mk.injEq] at h'
  refine ⟨h'.2, ?_⟩
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h'.1
  refine ⟨k, ?_⟩
  have hk' := congrArg Complex.im hk
  simp [solidAngle] at hk'
  apply mul_left_cancel₀ (by positivity : 2 * π ≠ 0)
  linarith

/-- The solid torus is immersed. -/
theorem fderiv_birthSolid_injective (x : ℝ × ℂ) : Injective (fderiv ℝ birthSolid x) := by
  have hc : solidCoord ∘ birthSolid =
      fun y => (Complex.exp ((solidAngle y.1 : ℂ) * Complex.I), y.2) :=
    funext solidCoord_birthSolid
  have hd := (differentiableAt_solidCoord_birthSolid x).hasFDerivAt.comp x
    (contDiff_birthSolid.differentiable (by simp) x).hasFDerivAt
  rw [hc] at hd
  have ha : HasDerivAt (fun t : ℝ => Complex.exp ((solidAngle t : ℂ) * Complex.I))
      (Complex.exp ((solidAngle x.1 : ℂ) * Complex.I) * (((2 * π : ℝ) : ℂ) * Complex.I)) x.1 := by
    have h1 : HasDerivAt solidAngle (2 * π) x.1 := by
      show HasDerivAt (fun t => 2 * π * t + π / 2) _ _
      simpa using ((hasDerivAt_id x.1).const_mul (2 * π)).add_const (π / 2)
    exact ((h1.ofReal_comp).mul_const Complex.I).cexp
  have h' := hd.unique ((ha.hasFDerivAt.comp x hasFDerivAt_fst).prodMk
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ)))
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have e := congrArg (fun L : ℝ × ℂ →L[ℝ] ℂ × ℂ => L v) h'
  simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at e
  refine Prod.ext ?_ (congrArg Prod.snd e).symm
  have e1 := (congrArg Prod.fst e).symm
  simpa [Complex.exp_ne_zero, Real.pi_ne_zero] using e1

/-- A point of the born level over the oval is the point of the solid torus over its angle. -/
private theorem eq_birthSolid {q : E4} {z : ℂ} (hq : ‖q‖ < 4) (h0 : birthHeight q = 0)
    (hlt : q 0 < 1 / 2) (hz : secondCoord q = (1 / 8 : ℝ) • squash z) :
    firstCoord q + 1 ≠ 0 ∧ ∀ θ : ℝ,
      Complex.exp ((θ : ℂ) * Complex.I) = ‖firstCoord q + 1‖⁻¹ • (firstCoord q + 1) →
        q = birthSolid ((θ - π / 2) / (2 * π), z) := by
  set v := firstCoord q + 1 with hv
  have hQ := sq_solidNormal_lt z
  rw [birthHeight_eq, planeHeight_eq_ovalQ (by
    rw [← Kirby.Straightening.norm_sq_eq]; nlinarith [norm_nonneg q]), ← hv, hz] at h0
  have hQv : ovalQ v = ‖(1 / 8 : ℝ) • squash z‖ ^ 2 := by linarith
  have hne : v ≠ 0 := fun e => by
    have := ovalQ_neg (v := v) (by rw [e, norm_zero]; norm_num)
    nlinarith [sq_nonneg ‖(1 / 8 : ℝ) • squash z‖]
  have hre : v.re < 3 / 2 := by
    simp only [hv, Complex.add_re, Complex.one_re, firstCoord]
    linarith
  have hn2 : ‖v‖ < 2 := by
    have h1 : v.re ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← sq_abs v.re]; gcongr; exact Complex.abs_re_le_norm v
    have h2 : v.re ^ 3 / 3 ≤ v.re ^ 2 / 2 := by nlinarith [sq_nonneg v.re]
    have h3 : ‖v‖ ^ 2 - v.re ^ 3 / 3 - 2 / 3 < 1 / 64 := lt_of_eq_of_lt hQv hQ
    nlinarith [norm_nonneg v]
  refine ⟨hne, fun θ hθ => ?_⟩
  have hpolar : ‖v‖ • Complex.exp ((θ : ℂ) * Complex.I) = v := by
    rw [hθ, smul_inv_smul₀ (norm_ne_zero_iff.2 hne)]
  have hrad : ovalRad θ (‖(1 / 8 : ℝ) • squash z‖ ^ 2) = ‖v‖ :=
    (eq_ovalRad (by nlinarith [sq_nonneg ‖(1 / 8 : ℝ) • squash z‖]) (by linarith)
      (norm_pos_iff.2 hne) hn2 (by rw [hpolar]; exact hQv)).symm
  have hs : solidAngle ((θ - π / 2) / (2 * π)) = θ := by
    simp only [solidAngle]
    field_simp [pi_ne_zero]
    ring
  refine ext_coords ?_ ?_
  · rw [birthSolid, firstCoord_join, hs, hrad, hpolar, hv]
    abel
  · rw [secondCoord_birthSolid, hz]

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]

omit [IsManifold (𝓡 4) ∞ M] in
/-- The inverse of a chart, composed with a map into its target, keeps an immersion. -/
private theorem injective_mfderiv_symm_comp {ψ : OpenPartialHomeomorph M E4}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) {G : ℝ × ℂ → E4} (hG : ContDiff ℝ ∞ G)
    (hmem : ∀ x, G x ∈ ψ.target) (p : ℝ × ℂ) (hd : Injective (fderiv ℝ G p)) :
    Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (ψ.symm ∘ G) p) := by
  have hs := ((contMDiffOn_symm_of_mem_maximalAtlas hψ).contMDiffAt
    (ψ.open_target.mem_nhds (hmem p))).mdifferentiableAt (by simp)
  have hψd := ((contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt
    (ψ.open_source.mem_nhds (ψ.map_target (hmem p)))).mdifferentiableAt (by simp)
  have hev : ψ ∘ ψ.symm =ᶠ[𝓝 (G p)] id :=
    eventually_of_mem (ψ.open_target.mem_nhds (hmem p)) fun y hy => ψ.right_inv hy
  have h1 : (mfderiv (𝓡 4) (𝓡 4) ψ (ψ.symm (G p))).comp (mfderiv (𝓡 4) (𝓡 4) ψ.symm (G p)) =
      ContinuousLinearMap.id ℝ E4 := by
    rw [← mfderiv_comp (G p) hψd hs, hev.mfderiv_eq, mfderiv_id]
    rfl
  have hinj : Injective (mfderiv (𝓡 4) (𝓡 4) ψ.symm (G p)) := fun u v e => by
    have hu := DFunLike.congr_fun h1 u
    have hv := DFunLike.congr_fun h1 v
    simp only [ContinuousLinearMap.comp_apply] at hu hv
    exact hu.symm.trans ((congrArg _ e).trans hv)
  rw [mfderiv_comp p hs ((contMDiff_cylinder hG).mdifferentiableAt (by simp))]
  refine hinj.comp ?_
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]

/-! ### The turning of the born tube -/

omit [IsManifold (𝓡 4) ∞ M] in
/-- The narrowed born tube turns once, with the normal coordinate of the solid torus as its own:
it has the angle `Θ`, growing or falling with the time. -/
private theorem exists_turning {T : ℝ × ℂ → M} {ψ : OpenPartialHomeomorph M E4}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M)
    (hT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ T)
    (hper : ∀ t w, T (t + 2 * π, w) = T (t, w))
    (hd : ∀ p, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) T p))
    (hinj : ∀ s t w w', T (s, w) = T (t, w') → w = w' ∧ ∃ k : ℤ, s - t = k * (2 * π))
    (hsrc : ∀ p, T p ∈ ψ.source) (hball : ∀ p, ‖ψ (T p)‖ < 4)
    (hh : ∀ p, birthHeight (ψ (T p)) = 0) (hlt : ∀ p, ψ (T p) 0 < 1 / 2)
    (hz : ∀ p, secondCoord (ψ (T p)) = (1 / 8 : ℝ) • squash p.2) :
    ∃ (Θ : ℝ × ℂ → ℝ) (d : ℝ), ContDiff ℝ ∞ Θ ∧ (d = 1 ∨ d = -1) ∧
      (∀ s w, Θ (s + 2 * π, w) = Θ (s, w) + d) ∧ (∀ p, 0 < d * fderiv ℝ Θ p (1, 0)) ∧
      ∀ p, T p = ψ.symm (birthSolid (Θ p, p.2)) := by
  set q : ℝ × ℂ → E4 := fun p => ψ (T p)
  have hq : ContDiff ℝ ∞ q := by
    have h := (contMDiffOn_of_mem_maximalAtlas hψ).comp_contMDiff hT hsrc
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiff
  set v : ℝ × ℂ → ℂ := fun p => firstCoord (q p) + 1
  have hv : ∀ p, v p ≠ 0 := fun p => (eq_birthSolid (hball p) (hh p) (hlt p) (hz p)).1
  have hvs : ContDiff ℝ ∞ v := (contDiff_firstCoord.comp hq).add contDiff_const
  let C : ℝ × ℂ → Circle := fun p => ⟨‖v p‖⁻¹ • v p, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hv p))])⟩
  obtain ⟨φ, hφ, hφC⟩ := Circle.exists_contDiff_lift (c := C)
    (((hvs.norm ℝ hv).inv fun p => norm_ne_zero_iff.2 (hv p)).smul hvs)
  set Θ : ℝ × ℂ → ℝ := fun p => (φ p - π / 2) / (2 * π)
  have hΘ : ContDiff ℝ ∞ Θ := (hφ.sub contDiff_const).div_const _
  have hqΘ : ∀ p, q p = birthSolid (Θ p, p.2) := fun p =>
    (eq_birthSolid (hball p) (hh p) (hlt p) (hz p)).2 (φ p)
      (by rw [← Circle.coe_exp, hφC])
  have hTΘ : ∀ p, T p = ψ.symm (birthSolid (Θ p, p.2)) := fun p => by
    rw [← hqΘ, ψ.left_inv (hsrc p)]
  -- the turning number
  have hCper : ∀ x : ℝ × ℂ, C (x + (2 * π, 0)) = C x := fun x => Subtype.ext (by
    simp only [C, v, q]
    rw [show T (x + (2 * π, 0)) = T x by rw [← hper x.1 x.2]; congr 1; simp [Prod.ext_iff]])
  have hexp : ∀ x, Circle.exp (φ (x + (2 * π, 0))) = Circle.exp (φ x) := fun x => by
    rw [hφC, hφC, hCper]
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hexp 0)
  have hstep : ∀ s w, Θ (s + 2 * π, w) = Θ (s, w) + k := fun s w => by
    have h1 := Circle.lift_add_eq hφ.continuous hexp (s, w)
    simp only [zero_add, Prod.mk_add_mk, add_zero] at h1 hk
    simp only [Θ, h1, hk]
    field_simp
    ring
  -- the angle never stops
  have hDne : ∀ p, fderiv ℝ Θ p (1, 0) ≠ 0 := fun p h0 => by
    have hG : HasFDerivAt (fun x : ℝ × ℂ => (Θ x, x.2))
        ((fderiv ℝ Θ p).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
      (hΘ.differentiable (by simp) p).hasFDerivAt.prodMk hasFDerivAt_snd
    have hc := (contDiff_birthSolid.differentiable (by simp) _).hasFDerivAt.comp p hG
    have hTe : T = ψ.symm ∘ q := funext fun x => (ψ.left_inv (hsrc x)).symm
    have hs := ((contMDiffOn_symm_of_mem_maximalAtlas hψ).contMDiffAt
      (ψ.open_target.mem_nhds (ψ.map_source (hsrc p)))).mdifferentiableAt (by simp)
    have hTd := hd p
    rw [hTe, mfderiv_comp p hs ((contMDiff_cylinder hq).mdifferentiableAt (by simp))] at hTd
    have he : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) q p = fderiv ℝ q p := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
    rw [he] at hTd
    have hqd : Injective (fderiv ℝ q p) := fun a b e =>
      hTd (congrArg (mfderiv (𝓡 4) (𝓡 4) ψ.symm (q p)) e)
    rw [show q = birthSolid ∘ fun x : ℝ × ℂ => (Θ x, x.2) from funext hqΘ, hc.fderiv] at hqd
    have := hqd (a₁ := ((1 : ℝ), (0 : ℂ))) (a₂ := 0) (by simp [h0])
    simp at this
  set D : ℝ × ℂ → ℝ := fun p => fderiv ℝ Θ p (1, 0)
  have hDc : Continuous D :=
    (hΘ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsign : (∀ p, 0 < D p) ∨ ∀ p, D p < 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨p, hp⟩, p', hp'⟩ := hcon
    obtain ⟨x, hx⟩ := (isPreconnected_range hDc).ordConnected.out
      (mem_range_self p) (mem_range_self p') ⟨hp, hp'⟩
    exact hDne x hx
  have hline : ∀ t w, HasDerivAt (fun s => Θ (s, w)) (D (t, w)) t := fun t w =>
    (hΘ.differentiable (by simp) (t, w)).hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, w)) t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t w))
  have hf : Continuous fun s => Θ (s, (0 : ℂ)) :=
    hΘ.continuous.comp (continuous_id.prodMk continuous_const)
  -- one turn only: a value one turn further is not taken within the period
  have hone : ∀ r : ℤ, (r = 1 ∨ r = -1) → ∀ t ∈ Ioo (0 : ℝ) (2 * π),
      Θ (t, 0) ≠ Θ (0, 0) + r := fun r hr t ht e => by
    have hq0 : T (t, 0) = T (0, 0) := by
      rw [hTΘ, hTΘ, e]
      rcases hr with rfl | rfl <;> simp only [Int.cast_one, Int.cast_neg]
      · rw [birthSolid_add_one]
      · rw [← birthSolid_add_one (Θ (0, 0) + -1), neg_add_cancel_right]
    obtain ⟨-, j, hj⟩ := hinj _ _ _ _ hq0
    rw [sub_zero] at hj
    have h1 : (0 : ℝ) < j := pos_of_mul_pos_left (hj ▸ ht.1) two_pi_pos.le
    have h2 : (j : ℝ) < 1 := lt_of_mul_lt_mul_right ((hj ▸ ht.2).trans_eq (one_mul _).symm)
      two_pi_pos.le
    norm_cast at h1 h2
    omega
  have h2π : Θ (2 * π, 0) = Θ (0, 0) + k := by
    simpa using hstep 0 0
  rcases hsign with hpos | hneg
  · have hm : StrictMono fun s => Θ (s, (0 : ℂ)) :=
      strictMono_of_hasDerivAt_pos (fun s => hline s 0) fun s => hpos _
    have hk1 : k = 1 := by
      have h0 : (0 : ℝ) < k := by linarith [hm two_pi_pos]
      norm_cast at h0
      by_contra hne
      have h2 : (2 : ℝ) ≤ k := by exact_mod_cast (show (2 : ℤ) ≤ k by omega)
      obtain ⟨t, ht, hte⟩ := intermediate_value_Ioo two_pi_pos.le hf.continuousOn
        (show Θ (0, 0) + ((1 : ℤ) : ℝ) ∈ Ioo (Θ (0, 0)) (Θ (2 * π, 0)) by
          push_cast; constructor <;> linarith)
      exact hone 1 (.inl rfl) t ht hte
    exact ⟨Θ, 1, hΘ, .inl rfl, fun s w => by simp [hstep, hk1],
      fun p => (one_mul (D p)).symm ▸ hpos p, hTΘ⟩
  · have hm : StrictAnti fun s => Θ (s, (0 : ℂ)) :=
      strictAnti_of_hasDerivAt_neg (fun s => hline s 0) fun s => hneg _
    have hk1 : k = -1 := by
      have h0 : (k : ℝ) < 0 := by linarith [hm two_pi_pos]
      norm_cast at h0
      by_contra hne
      have h2 : (k : ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
      obtain ⟨t, ht, hte⟩ := intermediate_value_Ioo' two_pi_pos.le hf.continuousOn
        (show Θ (0, 0) + ((-1 : ℤ) : ℝ) ∈ Ioo (Θ (2 * π, 0)) (Θ (0, 0)) by
          push_cast; constructor <;> linarith)
      exact hone (-1) (.inr rfl) t ht hte
    refine ⟨Θ, -1, hΘ, .inr rfl, fun s w => by simp [hstep, hk1],
      fun p => ?_, hTΘ⟩
    rw [neg_one_mul, neg_pos]
    exact hneg p

/-- The straightening of an angle that turns once in the direction `d`, with a move of the normal
coordinate to a disc of radius `ε` about `c`. -/
private theorem exists_straightening {Θ : ℝ × ℂ → ℝ} (hΘ : ContDiff ℝ ∞ Θ) {d : ℝ}
    (hd : d = 1 ∨ d = -1) (hΘper : ∀ s w, Θ (s + 2 * π, w) = Θ (s, w) + d)
    (hΘD : ∀ p, 0 < d * fderiv ℝ Θ p (1, 0)) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ℝ → ℝ × ℂ → ℝ × ℂ, ContDiff ℝ ∞ (uncurry F) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, (∀ p, Injective (fderiv ℝ (F r) p)) ∧
        (∀ s w, F r (s + 2 * π, w) = ((F r (s, w)).1 + d, (F r (s, w)).2)) ∧
        ∀ s t w w' (k : ℤ), (F r (s, w)).2 = (F r (t, w')).2 →
          (F r (s, w)).1 - (F r (t, w')).1 = k → w = w' ∧ ∃ j : ℤ, s - t = j * (2 * π)) ∧
      (∀ p, F 0 p = (Θ p, p.2)) ∧
      ∀ p, F 1 p = (d * p.1 / (2 * π), c + Complex.I * (ε • squash p.2)) := by
  obtain ⟨g, hg, hginj, hgd, hg0, hg1, -, -⟩ := exists_narrowing
  have hga : ∀ r, ContDiff ℝ ∞ (g r) := fun r => hg.comp (contDiff_const.prodMk contDiff_id)
  set rot : ℝ → ℂ := fun r => Complex.exp (((r * (π / 2) : ℝ) : ℂ) * Complex.I)
  let Z : ℝ → ℂ → ℂ := fun r w => (r * c : ℝ) + rot r * ((1 - r + r * ε) • g r w)
  let A : ℝ → ℝ × ℂ → ℝ := fun r p => (1 - r) * Θ p + r * (d * p.1 / (2 * π))
  have hrot : ContDiff ℝ ∞ rot :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const)).mul contDiff_const).cexp
  have hZ : ContDiff ℝ ∞ (uncurry Z) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul contDiff_const)).add
      ((hrot.comp contDiff_fst).mul
        (((contDiff_const.sub contDiff_fst).add (contDiff_fst.mul contDiff_const)).smul hg))
  have hA : ContDiff ℝ ∞ (uncurry A) :=
    ((contDiff_const.sub contDiff_fst).mul (hΘ.comp contDiff_snd)).add
      (contDiff_fst.mul ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).div_const _))
  have hdd : d * d = 1 := by rcases hd with rfl | rfl <;> norm_num
  refine ⟨fun r p => (A r p, Z r p.2),
    hA.prodMk (hZ.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))),
    fun r hr => ?_, fun p => ?_, fun p => ?_⟩
  · obtain ⟨h0, h1⟩ := hr
    have hl : 0 < 1 - r + r * ε := by
      rcases h0.lt_or_eq with h | h
      · nlinarith
      · simp [← h]
    have hzi : ∀ w w', Z r w = Z r w' → w = w' := fun w w' e =>
      hginj r (smul_right_injective ℂ hl.ne'
        (mul_left_cancel₀ (Complex.exp_ne_zero _) (add_left_cancel e)))
    have hAd : ∀ p, HasFDerivAt (A r) ((1 - r) • fderiv ℝ Θ p +
        r • ((2 * π)⁻¹ • (d • ContinuousLinearMap.fst ℝ ℝ ℂ))) p := fun p =>
      ((hΘ.differentiable (by simp) p).hasFDerivAt.const_mul (1 - r)).add
        ((((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul d).mul_const (2 * π)⁻¹).const_mul r)
    -- the angle turns in the direction `d`
    have hangle : ∀ p, 0 < d * fderiv ℝ (A r) p (1, 0) := fun p => by
      have e : d * ((fderiv ℝ (A r) p) (1, 0)) =
          (1 - r) * (d * fderiv ℝ Θ p (1, 0)) + r * (2 * π)⁻¹ := by
        rw [(hAd p).fderiv]
        simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, mul_one]
        linear_combination r * (2 * π)⁻¹ * hdd
      rw [e]
      rcases h0.lt_or_eq with h | h
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hΘD p).le) (by positivity)
      · simp [← h, hΘD p]
    have hAper : ∀ s w, A r (s + 2 * π, w) = A r (s, w) + d := fun s w => by
      simp only [A, hΘper]
      field_simp
      ring
    refine ⟨fun p => ?_, fun s w => Prod.ext (hAper s w) rfl, fun s t w w' k hz hk => ?_⟩
    · have hZd : HasFDerivAt (Z r) (rot r • ((1 - r + r * ε) • fderiv ℝ (g r) p.2)) p.2 :=
        ((((hga r).differentiable (by simp) p.2).hasFDerivAt.const_smul
          (1 - r + r * ε)).const_mul (rot r)).const_add _
      have hF : HasFDerivAt (fun x : ℝ × ℂ => (A r x, Z r x.2)) ((fderiv ℝ (A r) p).prod
          ((rot r • ((1 - r + r * ε) • fderiv ℝ (g r) p.2)).comp
            (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
        (hAd p).differentiableAt.hasFDerivAt.prodMk (hZd.comp p hasFDerivAt_snd)
      rw [hF.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero, ContinuousLinearMap.comp_apply,
        smul_apply, ContinuousLinearMap.coe_snd', smul_eq_zero, hl.ne', rot, Complex.exp_ne_zero,
        false_or] at hv
      have hv2 : v.2 = 0 := hgd r p.2 (hv.2.trans (map_zero _).symm)
      have hv1 : v = v.1 • ((1 : ℝ), (0 : ℂ)) := Prod.ext (by simp) (by simp [hv2])
      have h1' := hv.1
      rw [hv1, map_smul, smul_eq_mul, mul_eq_zero] at h1'
      rcases h1' with h' | h'
      · exact Prod.ext h' hv2
      · exact absurd (hangle p) (by simp [h'])
    · obtain rfl := hzi _ _ hz
      have hmono : Injective fun s => d * A r (s, w) :=
        (strictMono_of_hasDerivAt_pos (f := fun s => d * A r (s, w))
          (f' := fun s => d * fderiv ℝ (A r) (s, w) (1, 0))
          (fun s => ((hAd (s, w)).differentiableAt.hasFDerivAt.comp_hasDerivAt
            (f := fun u : ℝ => (u, w)) s
            ((hasDerivAt_id s).prodMk (hasDerivAt_const s w))).const_mul d)
          fun s => hangle _).injective
      have hit : ∀ j : ℤ, A r (t + j * (2 * π), w) = A r (t, w) + j * d := by
        intro j
        induction j using Int.induction_on with
        | zero => simp
        | succ i ih =>
          rw [show t + ((i + 1 : ℤ) : ℝ) * (2 * π) = t + (i : ℤ) * (2 * π) + 2 * π by
            push_cast; ring, hAper, ih]
          push_cast
          ring
        | pred i ih =>
          have := hAper (t + ((-i - 1 : ℤ) : ℝ) * (2 * π)) w
          rw [show t + ((-i - 1 : ℤ) : ℝ) * (2 * π) + 2 * π = t + ((-i : ℤ) : ℝ) * (2 * π) by
            push_cast; ring, ih] at this
          push_cast at this ⊢
          linarith
      refine ⟨rfl, ?_⟩
      have hk' : A r (s, w) - A r (t, w) = k := hk
      rcases hd with rfl | rfl
      · exact ⟨k, sub_eq_iff_eq_add'.2 (hmono (by simp only [hit]; linarith))⟩
      · exact ⟨-k, sub_eq_iff_eq_add'.2 (hmono (by simp only [hit]; push_cast; linarith))⟩
  · simp [A, Z, rot, hg0]
  · refine Prod.ext (by simp [A]) ?_
    simp [Z, rot, hg1 1 le_rfl, Complex.exp_pi_div_two_mul_I]

omit [IsManifold (𝓡 4) ∞ M] in
/-- A tube isotopy narrows all tubes and then carries the tube numbered `e (.inr ())` along a
family that starts at the narrowed tube and misses the others. -/
private theorem exists_isTubeIsotopy_moving {N N' : Cerf.Node M} (hN' : N'.IsRegular)
    {e : Fin N.count ⊕ Unit ≃ Fin N'.count} (hold : ∀ k, N'.tube (e (.inl k)) = N.tube k)
    {Q : ℝ → ℝ × ℂ → M}
    (hQ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
      fun y : ℝ × ℝ × ℂ => Q y.1 y.2)
    (hone : ∀ r ∈ Icc (0 : ℝ) 1, (∀ s w, Q r (s + 2 * π, w) = Q r (s, w)) ∧
      (∀ p, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (Q r) p)) ∧
      ∀ s t w w', Q r (s, w) = Q r (t, w') → w = w' ∧ ∃ k : ℤ, s - t = k * (2 * π))
    (hmem : ∀ r p, Q r p ∈ N'.level) (hdis : ∀ r p k, Q r p ∉ N.closedTube k)
    (h0 : ∀ p : ℝ × ℂ, Q 0 p = N'.tube (e (.inr ())) (p.1, squash p.2)) :
    ∃ T : Fin N'.count → ℝ × ℂ → M, IsTubeSystem N'.level T ∧
      N'.IsTubeIsotopy (N'.withTube T) ∧
      (∀ k s, T (e (.inl k)) (s, 0) = N.tube k (s, 0) ∧
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (T (e (.inl k))) (s, 0) =
          mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (N.tube k) (s, 0)) ∧
      T (e (.inr ())) = Q 1 := by
  obtain ⟨g, hg, hginj, hgd, hg0, hg1, hgz, hgD⟩ := exists_narrowing
  have hga : ∀ r, ContDiff ℝ ∞ (g r) := fun r => hg.comp (contDiff_const.prodMk contDiff_id)
  have hT₀ := hN'.isTubeSystem
  set σ := Real.smoothTransition
  set n := e (.inr ())
  let P : ℝ → ℝ × ℂ → M := fun u p => Q (σ (3 * u - 2)) p
  let H : ℝ → Fin N'.count → ℝ × ℂ → M := fun u i p =>
    if i = n ∧ 1 / 2 ≤ u then P u p else N'.tube i (p.1, g (3 * u) p.2)
  -- the stages agree in between
  have hmid : ∀ u, 1 / 3 ≤ u → u ≤ 2 / 3 → ∀ p,
      P u p = N'.tube n (p.1, g (3 * u) p.2) := fun u h1 h2 p => by
    simp only [P]
    rw [show σ (3 * u - 2) = 0 from Real.smoothTransition.zero_of_nonpos (by linarith),
      hg1 _ (by linarith), h0]
  have hH1 : ∀ u i, u ≤ 2 / 3 → ∀ p, H u i p = N'.tube i (p.1, g (3 * u) p.2) :=
    fun u i hu p => by
    simp only [H]
    split_ifs with hc
    · obtain ⟨rfl, hc⟩ := hc
      exact hmid u (by linarith) hu p
    · rfl
  have hH2 : ∀ u, 1 / 3 ≤ u → ∀ p, H u n p = P u p := fun u hu p => by
    simp only [H]
    split_ifs with hc
    · rfl
    · exact (hmid u hu (by simp only [true_and, not_le] at hc; linarith) p).symm
  have hH3 : ∀ u i, i ≠ n → ∀ p, H u i p = N'.tube i (p.1, g (3 * u) p.2) := fun u i hi p => by
    simp [H, hi]
  have hsys₁ : ∀ u, IsTubeSystem N'.level fun i p => N'.tube i (p.1, g (3 * u) p.2) := fun u =>
    hT₀.comp_normal (hga _) (hginj _) (hgd _)
  have hsys : ∀ u, IsTubeSystem N'.level (H u) := fun u => by
    rcases le_total u (1 / 2) with hu | hu
    · rw [show H u = fun i p => N'.tube i (p.1, g (3 * u) p.2) from
        funext fun i => funext fun p => hH1 u i (by linarith) p]
      exact hsys₁ _
    obtain ⟨hi1, hi2, hi3⟩ := hone (σ (3 * u - 2))
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    rw [show H u = update (fun i p => N'.tube i (p.1, g (3 * u) p.2)) n (P u) from
      funext fun i => funext fun p => by
        rcases eq_or_ne i n with rfl | hi
        · rw [update_self, hH2 u (by linarith)]
        · rw [update_of_ne hi, hH3 u i hi]]
    refine isTubeSystem_update (hsys₁ _) n
      (hQ.comp (contMDiff_const.prodMk contMDiff_id)) hi1 hi2 hi3
      (fun i hi p p' he => ?_) fun p => hmem _ p
    obtain ⟨k | k, rfl⟩ := e.surjective i
    · refine hdis (σ (3 * u - 2)) p' k ?_
      rw [show Q (σ (3 * u - 2)) p' = N'.tube (e (.inl k)) (p.1, g (3 * u) p.2) from he.symm,
        hold k]
      refine mem_image_of_mem _ ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩
      rw [hg1 _ (by linarith)]
      exact (norm_squash_lt_one _).le
    · exact hi rfl
  refine ⟨H 1, hsys 1, ⟨rfl, rfl, Equiv.refl _, H, fun i => ?_, hsys, ?_, fun i => rfl⟩,
    fun k s => ?_, funext fun p => ?_⟩
  · have hfirst : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
        fun x : ℝ × ℝ × ℂ => N'.tube i (x.2.1, g (3 * x.1) x.2.2) :=
      (hT₀.contMDiff i).comp ((contMDiff_fst.comp contMDiff_snd).prodMk
        (hg.contMDiff.comp (((contDiff_const.mul contDiff_id).contMDiff.comp
          contMDiff_fst).prodMk_space (contMDiff_snd.comp contMDiff_snd))))
    rcases eq_or_ne i n with rfl | hi
    · intro x
      rcases lt_or_ge x.1 (2 / 3) with hx | hx
      · exact hfirst.contMDiffAt.congr_of_eventuallyEq (by
          filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
            (show x.1 < 2 / 3 from hx)] with y hy
          exact hH1 y.1 n (le_of_lt hy) y.2)
      · have hPc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
            fun y : ℝ × ℝ × ℂ => P y.1 y.2 :=
          hQ.comp (((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
            contDiff_const)).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
        exact hPc.contMDiffAt.congr_of_eventuallyEq (by
          filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
            (show (1 / 3 : ℝ) < x.1 by linarith)] with y hy
          exact hH2 y.1 (le_of_lt hy) y.2)
    · exact hfirst.congr fun x => hH3 x.1 i hi x.2
  · funext i p
    rw [hH1 0 i (by norm_num) p, mul_zero, hg0 0 le_rfl]
    rfl
  · have hi : e (.inl k) ≠ n := e.injective.ne (by simp)
    have he : H 1 (e (.inl k)) = fun p : ℝ × ℂ => N.tube k (p.1, g (3 * 1) p.2) :=
      funext fun p => by rw [hH3 1 _ hi p, hold k]
    refine ⟨by rw [he]; simp [hgz], ?_⟩
    rw [he]
    exact mfderiv_comp_narrowed (hold k ▸ hT₀.contMDiff (e (.inl k))) (hga _) (hgz _) (hgD _) s
  · rw [hH2 1 (by norm_num)]
    simp only [P]
    rw [show σ (3 * 1 - 2) = 1 from Real.smoothTransition.one_of_one_le (by norm_num)]

omit [IsManifold (𝓡 4) ∞ M] in
/-- **The born tube is a parallel of the oval.**  After the birth of a pair of indices one and two
a tube isotopy narrows all tubes and carries the new one to the tube of radius `ε` about the
parallel of the oval at the normal coordinate `c`, run in the direction `d`; the framed cores of
the other tubes are those from before the birth. -/
theorem exists_isTubeIsotopy_parallel {N N' : Cerf.Node M} (hN' : N'.IsRegular)
    {e : Fin N.count ⊕ Unit ≃ Fin N'.count} {ψ : OpenPartialHomeomorph M E4} {a : ℝ}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) (ha : 0 < a)
    (htarget : closedBall 0 128 ⊆ ψ.target)
    (hcut : ∀ x ∈ ψ.source, N.cut x = a * birthFlat (ψ x) ∧ N'.cut x = a * birthHeight (ψ x))
    (hdis : ∀ k, Disjoint ψ.source (N.closedTube k))
    (hold : ∀ k, N'.tube (e (.inl k)) = N.tube k)
    (hnew : ∀ s w, ‖w‖ ≤ 1 → N'.tube (e (.inr ())) (s, w) ∈ ψ.source ∧
      ‖ψ (N'.tube (e (.inr ())) (s, w))‖ < 4 ∧
      ψ (N'.tube (e (.inr ())) (s, w)) 0 < 1 / 2 ∧
      ψ (N'.tube (e (.inr ())) (s, w)) 2 = w.re / 8 ∧
      ψ (N'.tube (e (.inr ())) (s, w)) 3 = w.im / 8) :
    ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ ∀ c ε : ℝ, 0 < ε →
      ∃ T : Fin N'.count → ℝ × ℂ → M, IsTubeSystem N'.level T ∧
        N'.IsTubeIsotopy (N'.withTube T) ∧
        (∀ k s, T (e (.inl k)) (s, 0) = N.tube k (s, 0) ∧
          mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (T (e (.inl k))) (s, 0) =
            mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (N.tube k) (s, 0)) ∧
        ∀ s w, T (e (.inr ())) (s, w) =
          ψ.symm (birthSolid (d * s / (2 * π), c + Complex.I * (ε • squash w))) := by
  obtain ⟨g, hg, hginj, hgd, -, hg1, -, -⟩ := exists_narrowing
  have hg1' : g 1 = squash := hg1 1 le_rfl
  have hT₀ := hN'.isTubeSystem
  set n := e (.inr ())
  have hT₁ : IsTubeSystem N'.level fun i p => N'.tube i (p.1, squash p.2) :=
    hT₀.comp_normal contDiff_squash (hg1' ▸ hginj 1) (hg1' ▸ hgd 1)
  have hn := fun p : ℝ × ℂ => hnew p.1 (squash p.2) (norm_squash_lt_one _).le
  obtain ⟨Θ, d, hΘ, hd, hΘper, hΘD, hTΘ⟩ :=
    exists_turning (T := fun p => N'.tube n (p.1, squash p.2)) hψ (hT₁.contMDiff n)
      (hT₁.periodic n) (hT₁.mfderiv_injective n)
      (fun s t w w' h => (hT₁.injective n n s t w w' h).2) (fun p => (hn p).1)
      (fun p => (hn p).2.1)
      (fun p => by
        have h1 := (hcut _ (hn p).1).2
        rw [show N'.cut _ = 0 from hT₀.mem n _] at h1
        exact (mul_eq_zero.1 h1.symm).resolve_left ha.ne')
      (fun p => (hn p).2.2.1) fun p => by
        refine Complex.ext ?_ ?_
        · show ψ (N'.tube n (p.1, squash p.2)) 2 = _
          rw [(hn p).2.2.2.1, Complex.smul_re, smul_eq_mul]
          ring
        · show ψ (N'.tube n (p.1, squash p.2)) 3 = _
          rw [(hn p).2.2.2.2, Complex.smul_im, smul_eq_mul]
          ring
  refine ⟨d, hd, fun c ε hε => ?_⟩
  obtain ⟨F, hF, hFone, hF0, hF1⟩ := exists_straightening hΘ hd hΘper hΘD c hε
  have hFr : ∀ r, ContDiff ℝ ∞ (F r) := fun r => hF.comp (contDiff_const.prodMk contDiff_id)
  have hball : ∀ x, birthSolid x ∈ ψ.target := fun x =>
    htarget (mem_closedBall_zero_iff.2 (by linarith [(birthSolid_bounds x).2.1]))
  obtain ⟨T, hT, hiso, hcore, hTn⟩ :=
    exists_isTubeIsotopy_moving hN' hold (Q := fun r p => ψ.symm (birthSolid (F r p)))
      ((contMDiffOn_symm_of_mem_maximalAtlas hψ).comp_contMDiff
        ((contDiff_birthSolid.comp hF).contMDiff.comp (contMDiff_fst.prodMk_space
          ((contMDiff_fst.comp contMDiff_snd).prodMk_space (contMDiff_snd.comp contMDiff_snd))))
        fun y : ℝ × ℝ × ℂ => hball _)
      (fun r hr => by
        obtain ⟨hi1, hi2, hi3⟩ := hFone r hr
        refine ⟨fun s w => ?_, fun p => injective_mfderiv_symm_comp hψ
          (contDiff_birthSolid.comp (hFr r)) (fun x => hball _) p ?_, fun s t w w' he => ?_⟩
        · show ψ.symm (birthSolid (F r (s + 2 * π, w))) = ψ.symm (birthSolid (F r (s, w)))
          rw [hi2]
          refine congrArg _ ?_
          rcases hd with rfl | rfl
          · exact birthSolid_add_one _ _
          · rw [← birthSolid_add_one ((F r (s, w)).1 + -1), neg_add_cancel_right]
        · rw [fderiv_comp p (contDiff_birthSolid.differentiable (by simp) _)
            ((hFr r).differentiable (by simp) p)]
          exact (fderiv_birthSolid_injective _).comp (hi1 p)
        · obtain ⟨hz, k, hk⟩ := birthSolid_eq_imp (ψ.symm.injOn (hball _) (hball _) he)
          exact hi3 s t w w' k hz hk)
      (fun r p => show N'.cut _ = 0 by
        rw [(hcut _ (ψ.map_target (hball _))).2, ψ.right_inv (hball _), birthHeight_birthSolid,
          mul_zero])
      (fun r p k h => disjoint_left.1 (hdis k) (ψ.map_target (hball _)) h)
      fun p => by rw [hF0, ← hTΘ]
  exact ⟨T, hT, hiso, hcore, fun s w => by
    rw [hTn]
    show ψ.symm (birthSolid (F 1 (s, w))) = _
    rw [hF1]⟩

end HandleCalculus

end
