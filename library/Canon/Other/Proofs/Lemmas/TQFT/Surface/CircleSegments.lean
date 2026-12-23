import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleReparam
import Mathlib.Topology.Order.IntermediateValue

/-!
# Moving parametrised arcs of the circle

Any one, or any two disjoint, positively parametrised arcs of the circle are carried onto any
others, parameters included, by an orientation-preserving diffeomorphism: both configurations are
carried onto arcs traversed at constant speed.

## Main results

* `exists_circle_diffeomorph_segment`: the case of one arc;
* `exists_circle_diffeomorph_segments`: the case of two arcs.
-/

open Set Filter Function Real
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.TQFT

/-- A positively parametrised arc of a one-manifold: on `(-R, R)` the map is smooth, injective
and orientation preserving. -/
structure IsSegment (X : ClosedOrientedManifold 1) (R : ℝ) (J : ℝ → X.carrier) : Prop where
  /-- The map is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ J (Ioo (-R) R)
  /-- The map is injective. -/
  injOn : InjOn J (Ioo (-R) R)
  /-- The map preserves orientation. -/
  preserves : ∀ u ∈ Ioo (-R) R, PreservesOrientation
    (differential 𝓘(ℝ, ℝ) (𝓡 1) J u).toLinearMap realOrientation (X.orientation.orient (J u))

/-- An orientation-preserving diffeomorphism carries arcs to arcs. -/
theorem IsSegment.comp {X Y : ClosedOrientedManifold 1} {R : ℝ} {J : ℝ → X.carrier}
    (h : IsSegment X R J) {Γ : X.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.carrier}
    (hΓ : IsOrientationPreserving X.orientation Y.orientation Γ) :
    IsSegment Y R (Γ ∘ J) := by
  refine ⟨Γ.contMDiff.comp_contMDiffOn h.contMDiffOn, Γ.injective.comp_injOn h.injOn,
    fun u hu => ?_⟩
  rw [show differential 𝓘(ℝ, ℝ) (𝓡 1) (Γ ∘ J) u =
    (differential (𝓡 1) (𝓡 1) Γ (J u)).comp (differential 𝓘(ℝ, ℝ) (𝓡 1) J u) from
    mfderiv_comp u (Γ.mdifferentiable (by simp) _)
      ((h.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds hu)).mdifferentiableAt (by simp))]
  exact (h.preserves u hu).comp (hΓ (J u))

/-- Turning the circle by an angle is an orientation-preserving diffeomorphism. -/
theorem exists_circle_rotation (a : ℝ) : ∃ Γ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle,
    IsOrientationPreserving circleOrientation circleOrientation Γ ∧
    ∀ t, Γ (Circle.exp t) = Circle.exp (t + a) := by
  have hd : ∀ a : ℝ, ContMDiff (𝓡 1) (𝓡 1) ∞ fun z : Circle => z * Circle.exp a := fun a =>
    contMDiff_id.mul contMDiff_const
  let Γ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle :=
    { toFun := fun z => z * Circle.exp a
      invFun := fun z => z * Circle.exp (-a)
      left_inv := fun z => by simp [mul_assoc]
      right_inv := fun z => by simp [mul_assoc]
      contMDiff_toFun := hd a
      contMDiff_invFun := hd (-a) }
  refine ⟨Γ, fun z => ?_, fun t => (Circle.exp_add t a).symm⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  refine (isOrientationPreserving_circleExp t).of_comp_right ?_
  have hshift : IsOrientationPreserving ManifoldOrientation.real ManifoldOrientation.real
      fun s : ℝ => s + a := fun s =>
    preservesOrientationAt_line_of_deriv_pos (by simp)
  have hg : Γ ∘ Circle.exp = Circle.exp ∘ fun s => s + a :=
    funext fun s => (Circle.exp_add s a).symm
  have h := (isOrientationPreserving_circleExp.comp hshift
    (contMDiff_circleExp.mdifferentiable one_ne_zero)
    ((differentiable_id.add_const a).mdifferentiable)) t
  rw [← hg, show differential 𝓘(ℝ, ℝ) (𝓡 1) (Γ ∘ Circle.exp) t =
    (differential (𝓡 1) (𝓡 1) Γ (Circle.exp t)).comp
      (differential 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t) from
    mfderiv_comp t (Γ.mdifferentiable (by simp) _)
      (contMDiff_circleExp.mdifferentiableAt one_ne_zero)] at h
  exact h

/-- The angle of an arc which avoids `-1` increases. -/
theorem IsSegment.strictMonoOn_arg {R : ℝ} {J : ℝ → Circle} (h : IsSegment circle R J) {l r : ℝ}
    (hlr : Ioo l r ⊆ Ioo (-R) R) (hne : ∀ u ∈ Ioo l r, Complex.arg (J u) ≠ π) :
    ContDiffOn ℝ ∞ (fun u => Complex.arg (J u)) (Ioo l r) ∧
    (∀ u ∈ Ioo l r, 0 < deriv (fun u => Complex.arg (J u)) u) ∧
    StrictMonoOn (fun u => Complex.arg (J u)) (Ioo l r) := by
  set θ : ℝ → ℝ := fun u => Complex.arg (J u)
  have hθ : ∀ u ∈ Ioo l r, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ θ u := fun u hu =>
    (contMDiffAt_circleArg (hne u hu)).comp u
      (h.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds (hlr hu)))
  have hcd : ContDiffOn ℝ ∞ θ (Ioo l r) := fun u hu =>
    (contMDiffAt_iff_contDiffAt.1 (hθ u hu)).contDiffWithinAt
  have hpos : ∀ u ∈ Ioo l r, 0 < deriv θ u := by
    intro u hu
    have hJ : J = Circle.exp ∘ θ := funext fun x => (Circle.exp_arg (J x)).symm
    have hp := h.preserves u (hlr hu)
    have hdiff : differential 𝓘(ℝ, ℝ) (𝓡 1) J u =
        (differential 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (θ u)).comp
          (differential 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ u) := by
      conv_lhs => rw [hJ]
      exact mfderiv_comp u (contMDiff_circleExp.mdifferentiableAt one_ne_zero)
        ((hθ u hu).mdifferentiableAt (by simp))
    have hpt : J u = Circle.exp (θ u) := congrFun hJ u
    rw [hdiff, hpt] at hp
    have hθp := PreservesOrientation.of_comp_left
      (A := (differential 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ u).toLinearMap)
      (isOrientationPreserving_circleExp (θ u)) hp
    rw [show ManifoldOrientation.real.orient (θ u) = realOrientation from rfl,
      preservesOrientation_self_iff_det_pos, differential, mfderiv_eq_fderiv,
      LinearMap.det_ring] at hθp
    exact hθp
  exact ⟨hcd, hpos, strictMonoOn_of_deriv_pos (convex_Ioo l r) hcd.continuousOn
    (by rw [interior_Ioo]; exact hpos)⟩

/-- The inverse of the angle of an arc, on an interval around the middle part of the arc. -/
theorem exists_angle_inverse {θ : ℝ → ℝ} {b l r : ℝ} (hb : 0 ≤ b) (hl : l < -b) (hr : b < r)
    (hθ : ContDiffOn ℝ ∞ θ (Ioo l r)) (hpos : ∀ u ∈ Ioo l r, 0 < deriv θ u) :
    ∃ (p' q' : ℝ) (w : ℝ → ℝ), p' < θ (-b) ∧ θ b < q' ∧ θ (-b) ≤ θ b ∧
      Icc p' q' ⊆ θ '' Ioo l r ∧
      ContDiffOn ℝ ∞ w (Ioo p' q') ∧ (∀ t ∈ Ioo p' q', 0 < deriv w t) ∧
      ∀ u ∈ Icc (-b) b, θ u ∈ Icc (θ (-b)) (θ b) ∧ w (θ u) = u := by
  have hmono : StrictMonoOn θ (Ioo l r) :=
    strictMonoOn_of_deriv_pos (convex_Ioo l r) hθ.continuousOn (by rw [interior_Ioo]; exact hpos)
  set l' := (l + -b) / 2 with hl'
  set r' := (b + r) / 2 with hr'
  have hl'm : l' ∈ Ioo l r := ⟨by linarith, by linarith⟩
  have hr'm : r' ∈ Ioo l r := ⟨by linarith, by linarith⟩
  have hbm : b ∈ Ioo l r := ⟨by linarith, hr⟩
  have hbm' : -b ∈ Ioo l r := ⟨hl, by linarith⟩
  have himg : Icc (θ l') (θ r') ⊆ θ '' Ioo l r :=
    (intermediate_value_Icc (by linarith)
      (hθ.continuousOn.mono (Icc_subset_Ioo hl'm.1 hr'm.2))).trans
      (image_mono (Icc_subset_Ioo hl'm.1 hr'm.2))
  have hinj : InjOn θ (Ioo l r) := hmono.injOn
  set w := invFunOn θ (Ioo l r)
  have hcd : ∀ u ∈ Ioo l r, ContDiffAt ℝ ∞ w (θ u) ∧ deriv w (θ u) = (deriv θ u)⁻¹ := by
    intro u hu
    have hθu : HasDerivAt θ (deriv θ u) u :=
      ((hθ.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hu)).hasDerivAt
    have hbij : Bijective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ u) := by
      have hne := (hpos u hu).ne'
      rw [mfderiv_eq_fderiv, hθu.hasFDerivAt.fderiv]
      refine ⟨fun (x : ℝ) (y : ℝ) (hxy : x • deriv θ u = y • deriv θ u) => ?_,
        fun (y : ℝ) => ⟨((y / deriv θ u : ℝ) : ℝ), ?_⟩⟩
      · exact smul_left_injective ℝ hne hxy
      · show (y / deriv θ u) • deriv θ u = y
        rw [smul_eq_mul, div_mul_cancel₀ _ hne]
    have hw : ContDiffAt ℝ ∞ w (θ u) := contMDiffAt_iff_contDiffAt.1
      (map_nhds_and_contMDiffAt_invFunOn isOpen_Ioo hθ.contMDiffOn hinj hu hbij).2
    refine ⟨hw, ?_⟩
    have hid : HasDerivAt (w ∘ θ) 1 u := (hasDerivAt_id u).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun x hx => hinj.leftInvOn_invFunOn hx)
    have := (((hw.differentiableAt (by simp)).hasDerivAt).comp u hθu).unique hid
    exact eq_inv_of_mul_eq_one_left this
  refine ⟨θ l', θ r', w, hmono hl'm hbm' (by linarith), hmono hbm hr'm (by linarith),
    hmono.monotoneOn hbm' hbm (by linarith), himg, fun t ht => ?_, fun t ht => ?_,
    fun u hu => ⟨⟨?_, ?_⟩, hinj.leftInvOn_invFunOn ⟨hl.trans_le hu.1, hu.2.trans_lt hr⟩⟩⟩
  · obtain ⟨u, hu, rfl⟩ := himg (Ioo_subset_Icc_self ht)
    exact (hcd u hu).1.contDiffWithinAt
  · obtain ⟨u, hu, rfl⟩ := himg (Ioo_subset_Icc_self ht)
    rw [(hcd u hu).2]
    exact inv_pos.2 (hpos u hu)
  · exact hmono.monotoneOn hbm' ⟨hl.trans_le hu.1, hu.2.trans_lt hr⟩ hu.1
  · exact hmono.monotoneOn ⟨hl.trans_le hu.1, hu.2.trans_lt hr⟩ hbm hu.2

/-- An arc can be turned so that it starts at `-1`, and a second one, disjoint from it, then has
larger angles. -/
theorem IsSegment.exists_rotation {R c : ℝ} {J : ℝ → Circle} (h : IsSegment circle R J)
    (hc : -R < -c) (hcR : -c < R) :
    ∃ Γ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle,
      IsOrientationPreserving circleOrientation circleOrientation Γ ∧
      (∀ u ∈ Ioo (-c) R, Complex.arg (Γ (J u)) ≠ π) ∧
      ∀ J' : ℝ → Circle, IsSegment circle R J' →
        Disjoint (J '' Ioo (-R) R) (J' '' Ioo (-R) R) →
        (∀ u ∈ Ioo (-R) R, Complex.arg (Γ (J' u)) ≠ π) ∧
        ∀ u ∈ Ioo (-c) R, ∀ v ∈ Ioo (-R) R, Complex.arg (Γ (J u)) < Complex.arg (Γ (J' v)) := by
  obtain ⟨Γ, hΓ, hΓe⟩ := exists_circle_rotation (π - Complex.arg (J (-c)))
  have hcm : -c ∈ Ioo (-R) R := ⟨hc, hcR⟩
  have hcut : ∀ z, Complex.arg (Γ z) = π → z = J (-c) := fun z hz => by
    refine Γ.injective ?_
    show Γ z = Γ (J (-c))
    rw [← Circle.exp_arg (Γ z), hz]
    conv_rhs => rw [← Circle.exp_arg (J (-c))]
    rw [hΓe]
    ring_nf
  have hsub : Ioo (-c) R ⊆ Ioo (-R) R := Ioo_subset_Ioo_left hc.le
  have hne : ∀ u ∈ Ioo (-c) R, Complex.arg (Γ (J u)) ≠ π := fun u hu he =>
    hu.1.ne' (h.injOn (hsub hu) hcm (hcut _ he))
  refine ⟨Γ, hΓ, hne, fun J' h' hd => ?_⟩
  have hne' : ∀ u ∈ Ioo (-R) R, Complex.arg (Γ (J' u)) ≠ π := fun u hu he =>
    disjoint_left.1 hd ⟨-c, hcm, rfl⟩ ⟨u, hu, hcut _ he⟩
  refine ⟨hne', fun u hu v hv => ?_⟩
  obtain ⟨hc₁, -, hm₁⟩ := (h.comp (Y := circle) hΓ).strictMonoOn_arg hsub hne
  set θ : ℝ → ℝ := fun x => Complex.arg (Γ (J x))
  set y := Complex.arg (Γ (J' v)) with hy
  have hny : ∀ x ∈ Ioo (-c) R, θ x ≠ y := fun x hx he => by
    refine disjoint_left.1 hd ⟨x, hsub hx, rfl⟩ ⟨v, hv, Γ.injective ?_⟩
    show Γ (J' v) = Γ (J x)
    rw [← Circle.exp_arg (Γ (J' v)), ← Circle.exp_arg (Γ (J x))]
    exact congrArg Circle.exp he.symm
  by_contra hcon
  have hlt : y < θ u := lt_of_le_of_ne (not_lt.1 hcon) (hny u hu).symm
  have hall : ∀ x ∈ Ioo (-c) R, y < θ x := fun x hx => by
    by_contra hcon'
    obtain ⟨z, hz, hze⟩ := (isPreconnected_Ioo.intermediate_value hx hu hc₁.continuousOn)
      ⟨not_lt.1 hcon', hlt.le⟩
    exact hny z hz hze
  have hcw : Tendsto (fun x => Γ (J x)) (𝓝[>] (-c)) (𝓝 (Γ (J (-c)))) :=
    ((Γ.continuous.continuousAt).comp
      (h.contMDiffOn.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hcm))).mono_left
      nhdsWithin_le_nhds
  have hbdd : BddBelow (θ '' Ioo (-c) R) := ⟨y, by rintro _ ⟨x, hx, rfl⟩; exact (hall x hx).le⟩
  have hlim : Tendsto θ (𝓝[>] (-c)) (𝓝 (sInf (θ '' Ioo (-c) R))) :=
    hm₁.monotoneOn.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.2 hcR) hbdd |>.mono_left
      le_rfl
  have he : Circle.exp (sInf (θ '' Ioo (-c) R)) = Γ (J (-c)) := by
    refine tendsto_nhds_unique ((Circle.exp.continuous.tendsto _).comp hlim) (hcw.congr fun x => ?_)
    exact (Circle.exp_arg _).symm
  have hlo : y ≤ sInf (θ '' Ioo (-c) R) :=
    le_csInf ((nonempty_Ioo.2 hcR).image θ) (by rintro _ ⟨x, hx, rfl⟩; exact (hall x hx).le)
  have hhi : sInf (θ '' Ioo (-c) R) < π :=
    (csInf_le hbdd ⟨u, hu, rfl⟩).trans_lt ((Complex.arg_le_pi _).lt_of_ne (hne u hu))
  have : Complex.arg (Γ (J (-c))) = π := by
    conv_lhs => rw [← Circle.exp_arg (J (-c)), hΓe]
    rw [add_sub_cancel, Circle.arg_exp (by linarith [pi_pos]) le_rfl]
  rw [← he, Circle.arg_exp ((Complex.neg_pi_lt_arg _).trans_le hlo) hhi.le] at this
  linarith

/-- A step from `0` to `1` inside an open interval. -/
theorem exists_smooth_step {a a' : ℝ} (h : a < a') : ∃ ν : ℝ → ℝ, ContDiff ℝ ∞ ν ∧
    Monotone ν ∧ (∀ t ≤ a, ν t = 0) ∧ ∀ t, a' ≤ t → ν t = 1 := by
  refine ⟨fun t => smoothTransition ((t - a) / (a' - a)),
    smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _),
    fun x y hxy => smoothTransition.monotone
      (div_le_div_of_nonneg_right (by linarith) (by linarith)),
    fun t ht => smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    fun t ht => smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))⟩

/-- One arc is carried to an arc at constant speed, for every large total length. -/
theorem IsSegment.exists_normalForm {R b : ℝ} {J : ℝ → Circle} (h : IsSegment circle R J)
    (hb : 0 < b) (hbR : b < R) :
    ∃ K₀, ∀ K ≥ K₀, ∃ Γ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle,
      IsOrientationPreserving circleOrientation circleOrientation Γ ∧
      ∀ u ∈ Icc (-b) b, Γ (J u) = Circle.exp (2 * π / (2 * b + K) * (u + b)) := by
  obtain ⟨Γ₀, hΓ₀, hne, -⟩ := h.exists_rotation (c := (b + R) / 2) (by linarith) (by linarith)
  set l := -((b + R) / 2) with hl
  obtain ⟨hcd, hpos, -⟩ := (h.comp (Y := circle) hΓ₀).strictMonoOn_arg
    (Ioo_subset_Ioo_left (by linarith)) hne
  set θ : ℝ → ℝ := fun u => Complex.arg (Γ₀ (J u))
  obtain ⟨p', q', w, hp, hq, hpq, hsub, hw, hw', hinv⟩ :=
    exists_angle_inverse (θ := θ) hb.le (show l < -b by linarith) hbR hcd hpos
  have hrange : ∀ y ∈ θ '' Ioo l R, -π < y ∧ y < π := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨Complex.neg_pi_lt_arg _, (Complex.arg_le_pi _).lt_of_ne (hne u hu)⟩
  have hp' := hrange _ (hsub ⟨le_rfl, by linarith⟩)
  have hq' := hrange _ (hsub ⟨by linarith, le_rfl⟩)
  obtain ⟨F, T, hF, hFd, hFe, hFC⟩ := exists_unit_speed_primitive (ι := Unit) (fun _ => θ (-b))
    (fun _ => θ b) (fun _ => p') (fun _ => q') (fun _ => w) (fun _ => ⟨hp, hpq, hq⟩) (fun _ => hw)
    (fun _ => hw') (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ => ⟨hp'.1, hq'.2⟩)
  obtain ⟨C, hC⟩ := hFC ()
  obtain ⟨a, ha₁, ha₂⟩ := exists_between hq'.2
  obtain ⟨ν, hν, hνm, hν0, hν1⟩ := exists_smooth_step (show q' < a from ha₁)
  obtain ⟨ε, ⟨hεl, hεh⟩, hεm⟩ := (hFe.and (Ioo_mem_nhdsGT (show (0 : ℝ) < min (π - a) (q' + π)
    from lt_min (by linarith) (by linarith [hp'.1, hq'.1])))).exists
  have hεa : ε < π - a := hεm.2.trans_le (min_le_left _ _)
  have hεq : ε < q' + π := hεm.2.trans_le (min_le_right _ _)
  refine ⟨2 * π + T - 2 * b, fun K hK => ?_⟩
  set κ := 2 * b + K - (2 * π + T) with hκ
  set G : ℝ → ℝ := fun t => t + F t + κ * ν t
  have hGd : ∀ t, 0 < deriv G t := fun t => by
    have h₁ : HasDerivAt G (1 + deriv F t + κ * deriv ν t) t :=
      (((hasDerivAt_id t).add (hF.differentiable (by simp) t).hasDerivAt)).add
        (((hν.differentiable (by simp) t).hasDerivAt).const_mul κ)
    rw [h₁.deriv]
    nlinarith [hFd t, hνm.deriv_nonneg (x := t), show 0 ≤ κ by linarith]
  obtain ⟨hL, Γ₁, hΓ₁, hΓ₁e⟩ := exists_circle_reparam ((contDiff_id.add hF).add
    (contDiff_const.mul hν)) hGd (ε := ε) (T := T + κ) hεm.1 (by linarith [hq'.1, hp'.1, pi_pos])
    (fun t ht => by simp [hεl t ht, hν0 t (by linarith)])
    (fun t ht => by simp [hεh t ht, hν1 t (by linarith)]; ring)
  have hL' : 2 * π + (T + κ) = 2 * b + K := by rw [hκ]; ring
  rw [hL'] at hΓ₁e
  obtain ⟨Γ₂, hΓ₂, hΓ₂e⟩ := exists_circle_rotation (2 * π / (2 * b + K) * (b - C))
  refine ⟨(Γ₀.trans Γ₁).trans Γ₂, hΓ₂.comp (hΓ₁.comp hΓ₀ (Γ₁.mdifferentiable (by simp))
    (Γ₀.mdifferentiable (by simp))) (Γ₂.mdifferentiable (by simp))
    ((Γ₀.trans Γ₁).mdifferentiable (by simp)), fun u hu => ?_⟩
  obtain ⟨hmem, hwu⟩ := hinv u hu
  have hθu : θ u ∈ Icc (-π) π := ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  have : Γ₁ (Γ₀ (J u)) = Circle.exp (2 * π / (2 * b + K) * G (θ u)) := by
    refine Eq.trans (congrArg Γ₁ ?_) (hΓ₁e _ hθu)
    exact (Circle.exp_arg _).symm
  simp only [Diffeomorph.coe_trans, comp_apply]
  rw [this, hΓ₂e]
  congr 1
  simp only [G]
  rw [show θ u + F (θ u) = w (θ u) + C from hC _ hmem, show w (θ u) = u from hwu,
    hν0 _ (by linarith [hmem.2])]
  ring

/-- Two disjoint arcs are carried to arcs at constant speed half a turn apart, for every large
total length. -/
theorem IsSegment.exists_normalForm₂ {R b : ℝ} {J J' : ℝ → Circle} (h : IsSegment circle R J)
    (h' : IsSegment circle R J') (hd : Disjoint (J '' Ioo (-R) R) (J' '' Ioo (-R) R))
    (hb : 0 < b) (hbR : b < R) :
    ∃ K₀, ∀ K ≥ K₀, ∃ Γ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle,
      IsOrientationPreserving circleOrientation circleOrientation Γ ∧
      ∀ u ∈ Icc (-b) b, Γ (J u) = Circle.exp (2 * π / (4 * b + 2 * K) * (u + b)) ∧
        Γ (J' u) = Circle.exp (2 * π / (4 * b + 2 * K) * (u + 3 * b + K)) := by
  obtain ⟨Γ₀, hΓ₀, hne, h2⟩ := h.exists_rotation (c := (b + R) / 2) (by linarith) (by linarith)
  obtain ⟨hne', hord⟩ := h2 J' h' hd
  set l := -((b + R) / 2) with hl
  obtain ⟨hcd, hpos, -⟩ := (h.comp (Y := circle) hΓ₀).strictMonoOn_arg
    (Ioo_subset_Ioo_left (by linarith)) hne
  obtain ⟨hcd', hpos', -⟩ := (h'.comp (Y := circle) hΓ₀).strictMonoOn_arg Subset.rfl hne'
  set θ : ℝ → ℝ := fun u => Complex.arg (Γ₀ (J u))
  set θ' : ℝ → ℝ := fun u => Complex.arg (Γ₀ (J' u))
  obtain ⟨p₀, q₀, w₀, hp₀, hq₀, hpq₀, hsub₀, hw₀, hw₀', hinv₀⟩ :=
    exists_angle_inverse (θ := θ) hb.le (show l < -b by linarith) hbR hcd hpos
  obtain ⟨p₁, q₁, w₁, hp₁, hq₁, hpq₁, hsub₁, hw₁, hw₁', hinv₁⟩ :=
    exists_angle_inverse (θ := θ') hb.le (show -R < -b by linarith) hbR hcd' hpos'
  have hgap : q₀ < p₁ := by
    obtain ⟨u, hu, hue⟩ := hsub₀ (show q₀ ∈ Icc p₀ q₀ from ⟨by linarith, le_rfl⟩)
    obtain ⟨v, hv, hve⟩ := hsub₁ (show p₁ ∈ Icc p₁ q₁ from ⟨le_rfl, by linarith⟩)
    rw [← hue, ← hve]
    exact hord u hu v hv
  have hrange₁ : q₁ < π := by
    obtain ⟨v, hv, hve⟩ := hsub₁ (show q₁ ∈ Icc p₁ q₁ from ⟨by linarith, le_rfl⟩)
    exact hve ▸ (Complex.arg_le_pi _).lt_of_ne (hne' v hv)
  have hrange₀ : -π < p₀ := by
    obtain ⟨u, -, hue⟩ := hsub₀ (show p₀ ∈ Icc p₀ q₀ from ⟨le_rfl, by linarith⟩)
    exact hue ▸ Complex.neg_pi_lt_arg _
  have hdis : Disjoint (Icc p₀ q₀) (Icc p₁ q₁) := disjoint_left.2 fun x hx hx' => by
    linarith [hx.2, hx'.1]
  obtain ⟨F, T, hF, hFd, hFe, hFC⟩ := exists_unit_speed_primitive (ι := Bool)
    (fun i => cond i (θ' (-b)) (θ (-b))) (fun i => cond i (θ' b) (θ b))
    (fun i => cond i p₁ p₀) (fun i => cond i q₁ q₀) (fun i => cond i w₁ w₀)
    (fun i => by cases i; exacts [⟨hp₀, hpq₀, hq₀⟩, ⟨hp₁, hpq₁, hq₁⟩])
    (fun i => by cases i; exacts [hw₀, hw₁]) (fun i => by cases i; exacts [hw₀', hw₁'])
    (fun i j hij => by cases i <;> cases j <;> first | exact absurd rfl hij | exact hdis |
      exact hdis.symm)
    (fun i => by
      cases i
      exacts [⟨hrange₀, by simp only [cond_false]; linarith⟩,
        ⟨by simp only [cond_true]; linarith, hrange₁⟩])
  obtain ⟨C, hC⟩ := hFC false
  obtain ⟨C', hC'⟩ := hFC true
  simp only [cond_false, cond_true] at hC hC'
  obtain ⟨a, ha₁, ha₂⟩ := exists_between hgap
  obtain ⟨ν, hν, hνm, hν0, hν1⟩ := exists_smooth_step ha₁
  obtain ⟨a', ha₁', ha₂'⟩ := exists_between hrange₁
  obtain ⟨μ, hμ, hμm, hμ0, hμ1⟩ := exists_smooth_step ha₁'
  obtain ⟨ε, ⟨hεl, hεh⟩, hεm⟩ := (hFe.and (Ioo_mem_nhdsGT (show (0 : ℝ) < min (π - a') (p₀ + π)
    from lt_min (by linarith) (by linarith)))).exists
  have hεa : ε < π - a' := hεm.2.trans_le (min_le_left _ _)
  have hεp : ε < p₀ + π := hεm.2.trans_le (min_le_right _ _)
  refine ⟨max (C' - C - 2 * b) (2 * π + T - (C' - C) - 2 * b), fun K hK => ?_⟩
  set κ := 2 * b + K - (C' - C) with hκ
  set κ' := 4 * b + 2 * K - (2 * π + T) - κ with hκ'
  have hκ0 : 0 ≤ κ := by linarith [le_max_left (C' - C - 2 * b) (2 * π + T - (C' - C) - 2 * b)]
  have hκ0' : 0 ≤ κ' := by linarith [le_max_right (C' - C - 2 * b) (2 * π + T - (C' - C) - 2 * b)]
  set G : ℝ → ℝ := fun t => t + F t + κ * ν t + κ' * μ t
  have hGd : ∀ t, 0 < deriv G t := fun t => by
    have h₁ : HasDerivAt G (1 + deriv F t + κ * deriv ν t + κ' * deriv μ t) t :=
      ((((hasDerivAt_id t).add (hF.differentiable (by simp) t).hasDerivAt)).add
        (((hν.differentiable (by simp) t).hasDerivAt).const_mul κ)).add
        (((hμ.differentiable (by simp) t).hasDerivAt).const_mul κ')
    rw [h₁.deriv]
    nlinarith [hFd t, hνm.deriv_nonneg (x := t), hμm.deriv_nonneg (x := t)]
  obtain ⟨hL, Γ₁, hΓ₁, hΓ₁e⟩ := exists_circle_reparam (((contDiff_id.add hF).add
    (contDiff_const.mul hν)).add (contDiff_const.mul hμ)) hGd (ε := ε) (T := T + κ + κ') hεm.1
    (by linarith)
    (fun t ht => by simp [hεl t ht, hν0 t (by linarith), hμ0 t (by linarith)])
    (fun t ht => by simp [hεh t ht, hν1 t (by linarith), hμ1 t (by linarith)]; ring)
  have hL' : 2 * π + (T + κ + κ') = 4 * b + 2 * K := by rw [hκ']; ring
  rw [hL'] at hΓ₁e
  obtain ⟨Γ₂, hΓ₂, hΓ₂e⟩ := exists_circle_rotation (2 * π / (4 * b + 2 * K) * (b - C))
  refine ⟨(Γ₀.trans Γ₁).trans Γ₂, hΓ₂.comp (hΓ₁.comp hΓ₀ (Γ₁.mdifferentiable (by simp))
    (Γ₀.mdifferentiable (by simp))) (Γ₂.mdifferentiable (by simp))
    ((Γ₀.trans Γ₁).mdifferentiable (by simp)), fun u hu => ⟨?_, ?_⟩⟩
  · obtain ⟨hmem, hwu⟩ := hinv₀ u hu
    have hθu : θ u ∈ Icc (-π) π := ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
    have : Γ₁ (Γ₀ (J u)) = Circle.exp (2 * π / (4 * b + 2 * K) * G (θ u)) := by
      refine Eq.trans (congrArg Γ₁ ?_) (hΓ₁e _ hθu)
      exact (Circle.exp_arg _).symm
    simp only [Diffeomorph.coe_trans, comp_apply]
    rw [this, hΓ₂e]
    congr 1
    simp only [G]
    rw [show θ u + F (θ u) = w₀ (θ u) + C from hC _ hmem, show w₀ (θ u) = u from hwu,
      hν0 _ (by linarith [hmem.2]), hμ0 _ (by linarith [hmem.2])]
    ring
  · obtain ⟨hmem, hwu⟩ := hinv₁ u hu
    have hθu : θ' u ∈ Icc (-π) π := ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
    have : Γ₁ (Γ₀ (J' u)) = Circle.exp (2 * π / (4 * b + 2 * K) * G (θ' u)) := by
      refine Eq.trans (congrArg Γ₁ ?_) (hΓ₁e _ hθu)
      exact (Circle.exp_arg _).symm
    simp only [Diffeomorph.coe_trans, comp_apply]
    rw [this, hΓ₂e]
    congr 1
    simp only [G]
    rw [show θ' u + F (θ' u) = w₁ (θ' u) + C' from hC' _ hmem, show w₁ (θ' u) = u from hwu,
      hν1 _ (by linarith [hmem.1]), hμ0 _ (by linarith [hmem.2]), hκ]
    ring

/-- Any arc is carried onto any other, parameters included. -/
theorem exists_circle_diffeomorph_segment {R b : ℝ} {J J' : ℝ → Circle}
    (h : IsSegment circle R J) (h' : IsSegment circle R J') (hb : 0 < b) (hbR : b < R) :
    ∃ σ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle,
      IsOrientationPreserving circleOrientation circleOrientation σ ∧
      ∀ u ∈ Icc (-b) b, σ (J u) = J' u := by
  obtain ⟨K, hK⟩ := h.exists_normalForm hb hbR
  obtain ⟨K', hK'⟩ := h'.exists_normalForm hb hbR
  obtain ⟨Γ, hΓ, hΓe⟩ := hK _ (le_max_left K K')
  obtain ⟨Γ', hΓ', hΓe'⟩ := hK' _ (le_max_right K K')
  refine ⟨Γ.trans Γ'.symm,
    (IsOrientationPreserving.symm_diffeomorph hΓ').comp hΓ (Γ'.symm.mdifferentiable (by simp))
    (Γ.mdifferentiable (by simp)), fun u hu => ?_⟩
  exact Γ'.symm_apply_eq.2 ((hΓe u hu).trans (hΓe' u hu).symm)

/-- Any two disjoint arcs are carried onto any two others, parameters included. -/
theorem exists_circle_diffeomorph_segments {R b : ℝ} {J₀ J₁ J₀' J₁' : ℝ → Circle}
    (h₀ : IsSegment circle R J₀) (h₁ : IsSegment circle R J₁)
    (hd : Disjoint (J₀ '' Ioo (-R) R) (J₁ '' Ioo (-R) R))
    (h₀' : IsSegment circle R J₀') (h₁' : IsSegment circle R J₁')
    (hd' : Disjoint (J₀' '' Ioo (-R) R) (J₁' '' Ioo (-R) R)) (hb : 0 < b) (hbR : b < R) :
    ∃ σ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle,
      IsOrientationPreserving circleOrientation circleOrientation σ ∧
      ∀ u ∈ Icc (-b) b, σ (J₀ u) = J₀' u ∧ σ (J₁ u) = J₁' u := by
  obtain ⟨K, hK⟩ := h₀.exists_normalForm₂ h₁ hd hb hbR
  obtain ⟨K', hK'⟩ := h₀'.exists_normalForm₂ h₁' hd' hb hbR
  obtain ⟨Γ, hΓ, hΓe⟩ := hK _ (le_max_left K K')
  obtain ⟨Γ', hΓ', hΓe'⟩ := hK' _ (le_max_right K K')
  refine ⟨Γ.trans Γ'.symm,
    (IsOrientationPreserving.symm_diffeomorph hΓ').comp hΓ (Γ'.symm.mdifferentiable (by simp))
    (Γ.mdifferentiable (by simp)), fun u hu => ?_⟩
  exact ⟨Γ'.symm_apply_eq.2 ((hΓe u hu).1.trans (hΓe' u hu).1.symm),
    Γ'.symm_apply_eq.2 ((hΓe u hu).2.trans (hΓe' u hu).2.symm)⟩

end Canon.TQFT
