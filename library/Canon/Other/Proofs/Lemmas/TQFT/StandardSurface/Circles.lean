import Canon.Other.Proofs.Lemmas.Skein.LoopClass
import Canon.Other.Proofs.Lemmas.Skein.Transverse
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcBand
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Generators
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Circles of the standard surface

The circle round a hole and the section of the surface by the vertical plane through the centre
of that hole on one side of the axis are simple closed curves that cross transversely in one
point. They represent the loop round the hole, run backwards, and the loop across it.

## Main results

* `Canon.StandardSurface.exists_holeCircle`;
* `Canon.StandardSurface.exists_meridianCircle`;
* `Canon.StandardSurface.isTransverse_and_ncard_of_circles`.
-/

noncomputable section

open Set Filter
open scoped Topology unitInterval Manifold ContDiff
open Path.Homotopic.Quotient (mk)

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

/-- The velocity of a curve of the surface is seen in space as the derivative. -/
theorem differential_incl_velocity {γ : SimpleClosedCurve (𝓡 2) (Surface g)} {c : ℝ → Space}
    (hγ : ∀ t, incl (γ t) = c t) {t : ℝ} {d : Space} (hd : HasDerivAt c d t) :
    differential (𝓡 2) (𝓡 3) incl (γ t) (γ.velocity t) = d := by
  have h := mfderiv_comp t (contMDiff_incl.mdifferentiableAt (by simp) : MDifferentiableAt
    (𝓡 2) (𝓡 3) (incl (f := regular g)) (γ t)) (γ.contMDiff_toFun.mdifferentiableAt (by simp))
  rw [show incl ∘ γ.toFun = c from funext hγ, mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv] at h
  exact (congrArg (fun D => D (1 : ℝ)) h).symm.trans (one_smul ℝ d)

/-- A periodic immersed curve of space on the surface is a simple closed curve of the surface. -/
theorem exists_simpleClosedCurve_of_incl {c : ℝ → Space} (hc : ContDiff ℝ ∞ c)
    (h0 : ∀ t, rounded g (c t) = 0) (hp : Function.Periodic c 1)
    (hinj : ∀ s t, c s = c t → ∃ n : ℤ, t = s + n) (hd : ∀ t, deriv c t ≠ 0) :
    ∃ γ : SimpleClosedCurve (𝓡 2) (Surface g), ∀ t, incl (γ t) = c t := by
  let f : ℝ → Surface g := fun t => ⟨c t, h0 t⟩
  have hf : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ f := contMDiff_of_incl hc.contMDiff
  refine ⟨⟨f, hf, fun t => Subtype.ext (hp t), fun s t h => hinj s t (congrArg Subtype.val h),
    fun t h => hd t ?_⟩, fun t => rfl⟩
  have h' := mfderiv_comp t (contMDiff_incl.mdifferentiableAt (by simp) : MDifferentiableAt
    (𝓡 2) (𝓡 3) (incl (f := regular g)) (f t)) (hf.mdifferentiableAt (by simp))
  rw [show incl ∘ f = c from rfl, mfderiv_eq_fderiv] at h'
  rw [← fderiv_apply_one_eq_deriv]
  exact (congrArg (fun D => D (1 : ℝ)) h').trans
    ((congrArg (mfderiv (𝓡 2) (𝓡 3) incl (f t)) h).trans (map_zero _))

/-- A closed curve in two quarters, changing between them at the parameters zero and one half,
read from a parameter of the first half and based by a path in the first quarter, is the product
of the two switches. -/
theorem fromPath_two_quarters {γ : ℝ → Surface g} (hγ : Continuous γ)
    (hp : Function.Periodic γ 1) {q q' : Bool × Bool}
    (h : ∀ t ∈ Icc (0 : ℝ) (1 / 2), γ t ∈ quarter g q)
    (h' : ∀ t ∈ Icc (1 / 2 : ℝ) 1, γ t ∈ quarter g q') (ha : γ 0 ∈ quarter g q)
    (ha' : γ 0 ∈ quarter g q') (hb : γ (1 / 2) ∈ quarter g q) (hb' : γ (1 / 2) ∈ quarter g q')
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) (1 / 2)) {x : Surface g} (c : Path (base g) x)
    (hc : range c ⊆ quarter g q) (ℓ : Path x x) (hℓ : ∀ t : I, ℓ t = γ (t₀ + t)) :
    FundamentalGroup.fromPath (mk ((c.trans ℓ).trans c.symm)) =
      switch ha ha' * switch hb' hb := by
  obtain rfl : x = γ t₀ := by simpa using hℓ 0
  have h1 : γ 1 = γ 0 := by simpa using hp 0
  let γ₁ : Path (γ 0) (γ (1 / 2)) :=
    ⟨⟨fun t => γ ((t : ℝ) / 2), hγ.comp (by fun_prop)⟩, by simp, by simp⟩
  let γ₂ : Path (γ (1 / 2)) (γ 0) :=
    ⟨⟨fun t => γ ((1 + (t : ℝ)) / 2), hγ.comp (by fun_prop)⟩, by simp,
      by simpa [show ((1 : ℝ) + 1) / 2 = 1 by norm_num] using h1⟩
  let α : Path (γ 0) (γ t₀) :=
    ⟨⟨fun t => γ ((t : ℝ) * t₀), hγ.comp (by fun_prop)⟩, by simp, by simp⟩
  have hr₁ : range γ₁ ⊆ quarter g q := range_subset_iff.2 fun t =>
    h _ ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have hr₂ : range γ₂ ⊆ quarter g q' := range_subset_iff.2 fun t =>
    h' _ ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have hrα : range α ⊆ quarter g q := range_subset_iff.2 fun t =>
    h _ ⟨mul_nonneg t.2.1 ht₀.1, (mul_le_of_le_one_left ht₀.1 t.2.2).trans ht₀.2⟩
  have hℓ' : mk ℓ = ((mk α).symm.trans ((mk γ₁).trans (mk γ₂))).trans (mk α) := by
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
    -- the lifts to the line have the same ends
    let u : Path t₀ (t₀ + 1) := ⟨⟨fun t => t₀ + t, by fun_prop⟩, by simp, by simp⟩
    let v : Path t₀ (t₀ + 1) :=
      ((Path.segment t₀ 0).trans ((Path.segment 0 (1 / 2)).trans (Path.segment (1 / 2) 1))).trans
        ((Path.segment 1 (1 + t₀)).cast rfl (add_comm t₀ 1))
    have e := (SimplyConnectedSpace.paths_homotopic u v).map ⟨γ, hγ⟩
    have hend : γ t₀ = γ (t₀ + 1) := (hp t₀).symm
    refine Path.Homotopic.Quotient.eq.2 ?_
    have hcast := e.pathCast (rfl : γ t₀ = γ t₀) hend
    convert hcast using 1
    · ext t
      simp [u, hℓ]
    · ext t
      simp only [Path.trans_apply, Path.symm_apply, v, Path.cast_coe, Path.map_coe,
        Function.comp_apply, ContinuousMap.coe_mk]
      split_ifs <;>
        simp [γ₁, γ₂, α, unitInterval.symm, Path.segment_apply, AffineMap.lineMap_apply] <;>
        first
          | exact congrArg γ (by ring1)
          | exact (hp _).symm.trans (congrArg γ (by ring1))
  have e₀ : (mk c).trans (mk α).symm = ray ha := by
    rw [mk_eq_ray (hc ⟨1, c.target⟩) hc, ← ray_trans_mk ha (hc ⟨1, c.target⟩) hrα,
      Path.Homotopic.Quotient.trans_assoc]
    simp
  have e₁ := ray_trans_mk ha hb hr₁
  have e₂ := ray_trans_mk hb' ha' hr₂
  simp only [switch, FundamentalGroup.mul_def, FundamentalGroup.fromPath,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, hℓ']
  show ((mk c).trans (((mk α).symm.trans ((mk γ₁).trans (mk γ₂))).trans (mk α))).trans
    (mk c).symm = _
  rw [← e₂, ← e₁, ← e₀]
  simp only [symm_trans, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (ray hb').symm,
    show (mk α).symm.symm = mk α by
      rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]]
  simp

/-- A closed curve in two quarters, changing between them at the parameters zero and one half,
represents the product of the two switches. -/
theorem loopRepresents_two_quarters {γ : ℝ → Surface g} (hγ : Continuous γ)
    (hp : Function.Periodic γ 1) {q q' : Bool × Bool}
    (h : ∀ t ∈ Icc (0 : ℝ) (1 / 2), γ t ∈ quarter g q)
    (h' : ∀ t ∈ Icc (1 / 2 : ℝ) 1, γ t ∈ quarter g q') (ha : γ 0 ∈ quarter g q)
    (ha' : γ 0 ∈ quarter g q') (hb : γ (1 / 2) ∈ quarter g q) (hb' : γ (1 / 2) ∈ quarter g q') :
    LoopRepresents γ (switch ha ha' * switch hb' hb) := by
  let ℓ : Path (γ 0) (γ 0) :=
    ⟨⟨fun t => γ t, hγ.comp continuous_subtype_val⟩, by simp, by simpa using hp 0⟩
  exact ⟨ℓ, (joinedIn_base ha).somePath, fun t => rfl,
    (fromPath_two_quarters hγ hp h h' ha ha' hb hb' ⟨le_rfl, by norm_num⟩ _
      (range_subset_iff.2 (joinedIn_base ha).somePath_mem) ℓ fun t => by simp [ℓ]).symm⟩

/-- Angles with the same cosine and sine differ by an integer number of turns. -/
private theorem exists_eq_add_int {s t : ℝ}
    (hc : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * t))
    (hs : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * t)) : ∃ n : ℤ, t = s + n := by
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj hc.symm hs.symm)
  exact ⟨n, mul_left_cancel₀ (mul_pos two_pos Real.pi_pos).ne' (by linear_combination hn)⟩

/-- The derivatives of the cosine and sine of a number of turns. -/
private theorem hasDerivAt_turn (t : ℝ) :
    HasDerivAt (fun u => Real.cos (2 * Real.pi * u))
        (-(2 * Real.pi) * Real.sin (2 * Real.pi * t)) t ∧
      HasDerivAt (fun u => Real.sin (2 * Real.pi * u))
        (2 * Real.pi * Real.cos (2 * Real.pi * t)) t := by
  have h : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  exact ⟨h.cos.congr_deriv (by ring), h.sin.congr_deriv (by ring)⟩

/-- A curve of space from its coordinates. -/
private theorem hasDerivAt_coords {x y z : ℝ → ℝ} {x' y' z' t : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun u => (!₂[x u, y u, z u] : Space)) !₂[x', y', z'] t := by
  have h : HasDerivAt (fun u => ![x u, y u, z u]) ![x', y', z'] t :=
    hasDerivAt_pi.2 fun i => by fin_cases i <;> simpa
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt t h

/-- The sine of at most half a turn is not negative. -/
theorem sin_turn_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    0 ≤ Real.sin (2 * Real.pi * t) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by positivity) ht.1)
    (by nlinarith [ht.2, Real.pi_pos])

/-- The sine of between half a turn and a turn is not positive. -/
theorem sin_turn_nonpos {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    Real.sin (2 * Real.pi * t) ≤ 0 := by
  have := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * Real.pi * t - Real.pi)
    (by nlinarith [ht.1, Real.pi_pos]) (by nlinarith [ht.2, Real.pi_pos])
  rw [Real.sin_sub_pi] at this
  simpa using this

/-- The circle round a hole is a simple closed curve representing the inverse of the loop round
the hole. -/
theorem exists_holeCircle {k : ℕ} (hk : k < g) :
    ∃ a : SimpleClosedCurve (𝓡 2) (Surface g),
      LoopRepresents a.toFun (upperLoop g k)⁻¹ ∧ ∀ t, incl (a t) =
        !₂[3 * ((k : ℝ) + 1) + Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 0] := by
  set c : ℝ := 3 * ((k : ℝ) + 1) with hcdef
  have hk' : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
  have hπ : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  let co : ℝ → ℝ := fun t => Real.cos (2 * Real.pi * t)
  let si : ℝ → ℝ := fun t => Real.sin (2 * Real.pi * t)
  have hsq : ∀ t, si t ^ 2 + co t ^ 2 = 1 := fun t => Real.sin_sq_add_cos_sq _
  have hper : ∀ t, co (t + 1) = co t ∧ si (t + 1) = si t := fun t => by
    simp [co, si, mul_add, mul_one]
  let ca : ℝ → Space := fun t => !₂[c + co t, si t, 0]
  let da : ℝ → Space := fun t => !₂[-(2 * Real.pi) * si t, 2 * Real.pi * co t, 0]
  have hfa : ∀ t, factor g (some ⟨k, hk⟩) (ca t) = 0 := fun t => by
    simp only [factor, ca, hcdef]
    simp
    linear_combination hsq t
  have hda : ∀ t, HasDerivAt ca (da t) t := fun t =>
    hasDerivAt_coords ((hasDerivAt_turn t).1.const_add c) (hasDerivAt_turn t).2
      (hasDerivAt_const _ _)
  obtain ⟨a, ha⟩ := exists_simpleClosedCurve_of_incl (g := g) (c := ca)
    (contDiff_piLp' 2 fun i => by fin_cases i <;> simp [ca, co, si] <;> fun_prop)
    (fun t => by simp [rounded, profile_eq_zero (hfa t), ca])
    (fun t => by simp only [ca, hper t])
    (fun s t h => exists_eq_add_int (by simpa [ca, co] using congrArg (· 0) h)
      (by simpa [ca, si] using congrArg (· 1) h))
    (fun t h => by
      rw [(hda t).deriv] at h
      have h0 : si t = 0 := by simpa [da, hπ.ne'] using congrArg (· 0) h
      have h1 : co t = 0 := by simpa [da, hπ.ne'] using congrArg (· 1) h
      have := hsq t
      rw [h0, h1] at this
      norm_num at this)
  refine ⟨a, ?_, ha⟩
  have hsi : ∀ t ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ si t := fun t ht => sin_turn_nonneg ht
  have hsi' : ∀ t ∈ Icc (1 / 2 : ℝ) 1, si t ≤ 0 := fun t ht => sin_turn_nonpos ht
  have hq : ∀ t, 0 ≤ si t → ∀ τ, a t ∈ quarter g (true, τ) := fun t ht τ => by
    simp [quarter, ha, ca, sign, ht]
  have hq' : ∀ t, si t ≤ 0 → ∀ τ, a t ∈ quarter g (false, τ) := fun t ht τ => by
    simp [quarter, ha, ca, sign, ht]
  have h0 : si 0 = 0 := by simp [si]
  have h2 : si (1 / 2) = 0 := by simp [si, show 2 * Real.pi * (2⁻¹ : ℝ) = Real.pi by ring]
  have hl := loopRepresents_two_quarters a.contMDiff_toFun.continuous a.periodic
    (q := (true, true)) (q' := (false, true)) (fun t ht => hq t (hsi t ht) _)
    (fun t ht => hq' t (hsi' t ht) _) (hq 0 h0.ge _) (hq' 0 h0.le _) (hq _ h2.ge _)
    (hq' _ h2.le _)
  have hreg : ∀ t, InRegion g ((ca t) 0, (ca t) 1) := fun t l => by
    have := factor_nonneg (profile_eq_zero (hfa t)).ge l
    simpa [ca] using this
  have hlift : ∀ t, a t = lift g true ((ca t) 0, (ca t) 1) := fun t =>
    isEmbedding_incl.injective (by
      rw [ha, incl_lift true (hreg t)]
      have e : profile g !₂[c + co t, si t, 0] = 0 := profile_eq_zero (hfa t)
      simp [ca, e])
  have hp0 : a 0 = lift g true (3 * (k : ℝ) + 4, 0) := by
    rw [hlift]; simp [ca, co, si, hcdef]; ring_nf
  have hp2 : a (1 / 2) = rightEnd g k := by
    rw [hlift, rightEnd]
    simp [ca, co, si, hcdef, show 2 * Real.pi * (2⁻¹ : ℝ) = Real.pi by ring]
    ring_nf
  have hseg : JoinedIn (quarter g (true, true) ∩ quarter g (false, true)) (a 0)
      (rightEnd g (k + 1)) := hp0 ▸ joinedIn_segment (k := k + 1) hk
    (by linarith) (Or.inr (by push_cast; linarith)) (by push_cast; linarith) true false true
  have e0 : switch (hq 0 h0.ge true) (hq' 0 h0.le true) =
      crossing g (true, true) (false, true) (k + 1) :=
    switch_eq_of_joinedIn hseg.symm _ _ _ _
  have e2 : switch (hq' _ h2.le true) (hq _ h2.ge true) =
      crossing g (false, true) (true, true) k :=
    switch_eq_of_joinedIn (by rw [hp2]; exact JoinedIn.refl ⟨rightEnd_mem k _, rightEnd_mem k _⟩)
      _ _ _ _
  have e3 : crossing g (false, true) (true, true) k =
      (crossing g (true, true) (false, true) k)⁻¹ := (switch_inv _ _).symm
  rw [e0, e2, e3] at hl
  rw [upperLoop, mul_inv_rev, inv_inv]
  exact hl

/-- The halves of the curve across a hole are in the quarters of their sheets. -/
theorem arcCurve_mem_quarter {k : ℕ} (hk : k < g) (s : Bool) {τ : Bool} {t : ℝ}
    (ht : 0 ≤ sign τ * Real.sin (2 * Real.pi * t)) : arcCurve g s hk t ∈ quarter g (s, τ) := by
  refine ⟨(arcBand_coord hk s (t, 0)).2.le, ?_⟩
  obtain ⟨-, -, hr, -⟩ := arcPlane_mem hk (t, 0)
  show 0 ≤ sign τ * incl (arcBand g k s (t, 0)) 2
  simp only [incl_arcBand hk, arcPoint, Matrix.cons_val]
  rw [← mul_assoc, mul_left_comm (sign τ)]
  exact mul_nonneg (mul_nonneg hr.le ht) (Real.sqrt_nonneg _)

/-- The sine vanishes at half a turn. -/
theorem sin_turn_half : Real.sin (2 * Real.pi * (1 / 2)) = 0 := by
  rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi]

/-- The switches where the curve across a hole changes sheets compose to the crossing at the
hole. -/
theorem switch_arcCurve {k : ℕ} (hk : k < g) (s : Bool)
    (ha : arcCurve g s hk 0 ∈ quarter g (s, true)) (ha' : arcCurve g s hk 0 ∈ quarter g (s, false))
    (hb : arcCurve g s hk (1 / 2) ∈ quarter g (s, true))
    (hb' : arcCurve g s hk (1 / 2) ∈ quarter g (s, false)) :
    switch ha ha' * switch hb' hb = crossing g (s, false) (s, true) k := by
  set b := arcCurve g s hk
  obtain ⟨-, -, -, hB⟩ := holeEdge_lt_rim hk (abs_arcAbscissa (k := k) 0)
  have hc : arcAbscissa k 0 = holeAbscissa k := by simp [arcAbscissa]
  have hp0 : b 0 = lift g true (holeAbscissa k, sign s * rim g (holeAbscissa k)) := by
    rw [← lift_plane (p := b 0) (b := true) ha.2]
    congr 1
    simp [b, arcCurve, plane, incl_arcBand hk, arcPoint, arcPlane, arcMiddle, arcRadius, hc]
    ring_nf
    simp
  have hp2 : b (1 / 2) = lift g true (holeAbscissa k, sign s * holeEdge k (holeAbscissa k)) := by
    rw [← lift_plane (p := b (1 / 2)) (b := true) hb.2]
    congr 1
    simp [b, arcCurve, plane, incl_arcBand hk, arcPoint, arcPlane, arcMiddle, arcRadius, hc,
      show 2 * Real.pi * 2⁻¹ = Real.pi by ring]
    ring_nf
    simp
  have hx : |holeAbscissa k| ≤ 3 * (g : ℝ) + 2 := by
    rw [hc] at hB
    exact abs_le_of_sq_le_sq (by linarith) (by positivity)
  have e0 : switch ha ha' = 1 := by
    refine (switch_eq_of_joinedIn ?_ _ _ (base_mem _) (base_mem _)).symm.trans (switch_base _ _)
    exact hp0 ▸ joinedIn_rim hx s true false
  have e2 : switch hb' hb = crossing g (s, false) (s, true) k := by
    refine switch_eq_of_joinedIn (JoinedIn.symm ?_) _ _ _ _
    rw [hp2]
    exact joinedIn_arc ⟨k, hk⟩ (x := holeAbscissa k) (by simp [holeAbscissa]) s false true
  rw [e0, e2, one_mul]

/-- The curve across a hole on a side of the axis represents the crossing from the lower to the
upper sheet on that side at the hole. -/
theorem loopRepresents_arcCurve {k : ℕ} (hk : k < g) (s : Bool) :
    LoopRepresents (arcCurve g s hk).toFun (crossing g (s, false) (s, true) k) := by
  have h0 : ∀ τ, 0 ≤ sign τ * Real.sin (2 * Real.pi * 0) := fun τ => by simp
  have h2 : ∀ τ, 0 ≤ sign τ * Real.sin (2 * Real.pi * (1 / 2)) := fun τ => by
    rw [sin_turn_half, mul_zero]
  have hl := loopRepresents_two_quarters (arcCurve g s hk).contMDiff_toFun.continuous
    (arcCurve g s hk).periodic
    (fun t ht => arcCurve_mem_quarter hk s (τ := true) (by simpa [sign] using sin_turn_nonneg ht))
    (fun t ht => arcCurve_mem_quarter hk s (τ := false) (by simpa [sign] using sin_turn_nonpos ht))
    (arcCurve_mem_quarter hk s (h0 true)) (arcCurve_mem_quarter hk s (h0 false))
    (arcCurve_mem_quarter hk s (h2 true)) (arcCurve_mem_quarter hk s (h2 false))
  rwa [switch_arcCurve hk s] at hl

/-- The vertical section through the centre of a hole on one side of the axis is a simple closed
curve representing the loop across the hole; it touches the hole in one point. -/
theorem exists_meridianCircle {k : ℕ} (hk : k < g) :
    ∃ b : SimpleClosedCurve (𝓡 2) (Surface g), LoopRepresents b.toFun (arcLoop g k) ∧
      (∀ t, incl (b t) 0 = 3 * ((k : ℝ) + 1) ∧ 1 ≤ incl (b t) 1) ∧
        ∃ t, incl (b t) = !₂[3 * ((k : ℝ) + 1), 1, 0] := by
  have hc : arcAbscissa k 0 = 3 * ((k : ℝ) + 1) := by simp [arcAbscissa, holeAbscissa]
  refine ⟨arcCurve g true hk, ?_, fun t => ?_, 1 / 2, ?_⟩
  · have h := loopRepresents_arcCurve hk true
    rwa [show crossing g (true, false) (true, true) k = arcLoop g k from
      (switch_inv _ _).symm] at h
  · obtain ⟨hy, -, -, -⟩ := arcPlane_mem hk (t, 0)
    refine ⟨(arcBand_coord hk true (t, 0)).1.trans hc, ?_⟩
    simpa [arcCurve, incl_arcBand hk, arcPoint, sign, holeEdge, hc, holeAbscissa] using hy.1
  · show incl (arcBand g k true (1 / 2, 0)) = _
    simp [incl_arcBand hk, arcPoint, arcPlane, arcMiddle, arcRadius, sign, hc, holeEdge,
      holeAbscissa, show 2 * Real.pi * 2⁻¹ = Real.pi by ring]
    ring

/-- A circle round a hole and a curve in the vertical section through its centre that reaches it
cross transversely in one point. -/
theorem isTransverse_and_ncard_of_circles {k : ℕ} {a b : SimpleClosedCurve (𝓡 2) (Surface g)}
    (ha : ∀ t, incl (a t) =
      !₂[3 * ((k : ℝ) + 1) + Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 0])
    (hb : ∀ t, incl (b t) 0 = 3 * ((k : ℝ) + 1) ∧ 1 ≤ incl (b t) 1) {t₁ : ℝ}
    (ht₁ : incl (b t₁) = !₂[3 * ((k : ℝ) + 1), 1, 0]) :
    a.IsTransverse b ∧ (a.range ∩ b.range).ncard = 1 := by
  set c : ℝ := 3 * ((k : ℝ) + 1)
  have hmeet : ∀ s t, a s = b t →
      Real.sin (2 * Real.pi * s) = 1 ∧ incl (a s) = !₂[c, 1, 0] := fun s t h => by
    have h0 := (hb t).1
    have h1 := (hb t).2
    rw [← h, ha] at h0 h1
    have hs : Real.sin (2 * Real.pi * s) = 1 :=
      le_antisymm (Real.sin_le_one _) (by simpa using h1)
    have hc : Real.cos (2 * Real.pi * s) = 0 := by simpa using h0
    exact ⟨hs, by rw [ha, hs, hc, add_zero]⟩
  constructor
  · rw [SimpleClosedCurve.isTransverse_iff_linearIndependent finrank_euclideanSpace_fin]
    intro s t h
    refine LinearIndependent.pair_iff.2 fun u v huv => ?_
    have hdb : HasDerivAt (fun r => incl (b r)) (deriv (fun r => incl (b r)) t) t :=
      ((contMDiff_incl.comp b.contMDiff_toFun).contDiff.differentiable (by simp) t).hasDerivAt
    have hd0 : deriv (fun r => incl (b r)) t 0 = 0 := by
      refine ((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
        hdb).unique ((hasDerivAt_const t c).congr_of_eventuallyEq (.of_forall fun r => ?_))
      simpa using (hb r).1
    have hda := hasDerivAt_coords ((hasDerivAt_turn s).1.const_add c) (hasDerivAt_turn s).2
      (hasDerivAt_const s 0)
    have e := congrArg (differential (𝓡 2) (𝓡 3) incl (a s)) huv
    rw [map_add, map_smul, map_smul, map_zero, differential_incl_velocity ha hda, h,
      differential_incl_velocity (fun _ => rfl) hdb] at e
    have hu : u = 0 := by
      simpa [(hmeet s t h).1, hd0, Real.pi_ne_zero] using congrArg (· 0) e
    rw [hu, zero_smul, zero_add] at huv
    exact ⟨hu, (smul_eq_zero.1 huv).resolve_right (b.immersion t)⟩
  · have ha4 : incl (a (1 / 4)) = !₂[c, 1, 0] := by
      rw [ha]; simp [show 2 * Real.pi * (4⁻¹ : ℝ) = Real.pi / 2 by ring]
    refine ncard_eq_one.2 ⟨a (1 / 4), subset_antisymm ?_ ?_⟩
    · rintro _ ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
      exact isEmbedding_incl.injective ((hmeet s t ht.symm).2.trans ha4.symm)
    · exact singleton_subset_iff.2 ⟨⟨_, rfl⟩, t₁,
        isEmbedding_incl.injective (ht₁.trans ha4.symm)⟩

end Canon.StandardSurface

end
