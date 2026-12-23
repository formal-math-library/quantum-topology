import Canon.Skein.WRT.Heisenberg

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff Real

local notation "E²" => EuclideanSpace ℝ (Fin 2)

attribute [local instance] finrank_real_complex_fact'

namespace QT.Witnesses.Skein.WRT.Heisenberg

/-- Near a simple zero `z` of `f`, `f y` has the sign of `f'(z) (y - z)`. -/
theorem exists_sign_near_simple_zero {f : ℝ → ℝ} {z d : ℝ} (hf : HasDerivAt f d z) (hz : f z = 0)
    (hd : d ≠ 0) : ∃ ε > 0, ∀ y, |y - z| < ε → y ≠ z → 0 < f y / (y - z) * d := by
  have hpos : ∀ᶠ w in 𝓝 d, 0 < w * d :=
    ((continuous_id.mul continuous_const).tendsto d).eventually
      (lt_mem_nhds (by simpa using mul_self_pos.2 hd))
  have h := hf.tendsto_slope.eventually hpos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, fun y hy hne => ?_⟩
  have := h (by rwa [Real.dist_eq]) hne
  simpa [slope_def_field, hz] using this

/-- The zeros of `f` in `[a, b]`. -/
def zerosIn (f : ℝ → ℝ) (a b : ℝ) : Set ℝ := {x | x ∈ Icc a b ∧ f x = 0}

/-- Propositional bookkeeping for `sign_iff_even_ncard`. -/
theorem iff_aux {p q r t e : Prop} (hs : r ↔ ¬t) (he : ¬e) :
    (p ↔ q) ↔ ((p ↔ r) ↔ (e ↔ (t ↔ q))) := by
  by_cases p <;> by_cases q <;> by_cases t <;> simp_all

/-- Parity of simple zeros: if `f` is continuous on `[a, b]`, nonzero at `a, b`, with only simple
zeros, finitely many of them, then `f a, f b` have the same sign iff their number is even. -/
theorem sign_iff_even_ncard (f : ℝ → ℝ) (hc : Continuous f)
    (hs : ∀ z, f z = 0 → ∃ d, HasDerivAt f d z ∧ d ≠ 0) :
    ∀ n : ℕ, ∀ a b, a ≤ b → f a ≠ 0 → f b ≠ 0 → (zerosIn f a b).Finite →
      (zerosIn f a b).ncard = n → ((0 < f a ↔ 0 < f b) ↔ Even n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hab ha hb hfin hn
  rcases (zerosIn f a b).eq_empty_or_nonempty with he | ⟨z, ⟨hza, hzb⟩, hz⟩
  · rw [he, ncard_empty] at hn
    subst hn
    simp only [show Even 0 from ⟨0, rfl⟩, iff_true]
    by_contra hne
    have hmem : (0 : ℝ) ∈ uIcc (f a) (f b) := by
      rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne hb with h2 | h2
      · exact absurd (iff_of_false (by linarith) (by linarith)) hne
      · exact ⟨by simp; left; linarith, by simp; right; linarith⟩
      · exact ⟨by simp; right; linarith, by simp; left; linarith⟩
      · exact absurd (iff_of_true h1 h2) hne
    obtain ⟨x, hx, hfx⟩ := intermediate_value_uIcc hc.continuousOn hmem
    rw [uIcc_of_le hab] at hx
    exact (he ▸ (show x ∈ zerosIn f a b from ⟨hx, hfx⟩) : x ∈ (∅ : Set ℝ))
  · obtain ⟨d, hd, hd0⟩ := hs z hz
    obtain ⟨ε, hε, hsign⟩ := exists_sign_near_simple_zero hd hz hd0
    have haz : a < z := lt_of_le_of_ne hza fun h => ha (h ▸ hz)
    have hzb' : z < b := lt_of_le_of_ne hzb fun h => hb (h.symm ▸ hz)
    set η := min (ε / 2) (min ((z - a) / 2) ((b - z) / 2)) with hη
    have hη0 : 0 < η := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hηε : η < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hηa : η ≤ (z - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hηb : η ≤ (b - z) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hloc : ∀ y, |y - z| ≤ η → y ≠ z → 0 < f y / (y - z) * d := fun y hy hne =>
      hsign y (hy.trans_lt hηε) hne
    have hl := hloc (z - η) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη0])
      (by linarith)
    have hr := hloc (z + η) (by rw [add_sub_cancel_left, abs_of_pos hη0]) (by linarith)
    rw [show z - η - z = -η by ring] at hl
    rw [show z + η - z = η by ring] at hr
    have hl' : f (z - η) * d < 0 := by
      have : 0 < -(f (z - η) * d) / η := by rw [neg_div]; convert hl using 1; ring
      have := (div_pos_iff_of_pos_right hη0).1 this
      linarith
    have hr' : 0 < f (z + η) * d := by
      have : 0 < f (z + η) * d / η := by convert hr using 1; ring
      exact (div_pos_iff_of_pos_right hη0).1 this
    have hfl : f (z - η) ≠ 0 := fun h => by simp [h] at hl'
    have hfr : f (z + η) ≠ 0 := fun h => by simp [h] at hr'
    have hswap : (0 < f (z - η) ↔ ¬ 0 < f (z + η)) := by
      rcases lt_or_gt_of_ne hd0 with hd1 | hd1
      · constructor
        · intro h1 h2; nlinarith
        · intro h2; by_contra h1; push Not at h1 h2
          have : f (z + η) < 0 := lt_of_le_of_ne h2 hfr
          have : f (z - η) < 0 := lt_of_le_of_ne h1 hfl
          nlinarith
      · constructor
        · intro h1 h2; nlinarith
        · intro h2; by_contra h1; push Not at h1 h2
          have : f (z + η) < 0 := lt_of_le_of_ne h2 hfr
          have : f (z - η) < 0 := lt_of_le_of_ne h1 hfl
          nlinarith
    have hsplit : zerosIn f a b =
        zerosIn f a (z - η) ∪ ({z} ∪ zerosIn f (z + η) b) := by
      ext x
      simp only [zerosIn, mem_ofPred_eq, mem_union, mem_singleton_iff, mem_Icc]
      constructor
      · rintro ⟨⟨hxa, hxb⟩, hx⟩
        by_cases h1 : x ≤ z - η
        · exact Or.inl ⟨⟨hxa, h1⟩, hx⟩
        by_cases h2 : z + η ≤ x
        · exact Or.inr (Or.inr ⟨⟨h2, hxb⟩, hx⟩)
        by_cases h3 : x = z
        · exact Or.inr (Or.inl h3)
        have := hloc x (abs_le.2 ⟨by linarith, by linarith⟩) h3
        simp [hx] at this
      · rintro (⟨⟨hxa, hxb⟩, hx⟩ | rfl | ⟨⟨hxa, hxb⟩, hx⟩)
        · exact ⟨⟨hxa, by linarith⟩, hx⟩
        · exact ⟨⟨hza, hzb⟩, hz⟩
        · exact ⟨⟨by linarith, hxb⟩, hx⟩
    have hd1 : Disjoint (zerosIn f a (z - η)) ({z} ∪ zerosIn f (z + η) b) := by
      rw [Set.disjoint_left]
      rintro x ⟨⟨_, hx1⟩, _⟩ (hx | ⟨⟨hx2, _⟩, _⟩)
      · rw [mem_singleton_iff] at hx; linarith
      · linarith
    have hd2 : Disjoint ({z} : Set ℝ) (zerosIn f (z + η) b) := by
      rw [Set.disjoint_singleton_left]
      rintro ⟨⟨hx2, _⟩, _⟩; linarith
    have hf1 : (zerosIn f a (z - η)).Finite := hfin.subset (hsplit ▸ subset_union_left)
    have hf2 : (zerosIn f (z + η) b).Finite :=
      hfin.subset (hsplit ▸ subset_union_right.trans (subset_union_right.trans le_rfl))
    have hcard : n = (zerosIn f a (z - η)).ncard + (1 + (zerosIn f (z + η) b).ncard) := by
      rw [← hn, hsplit, ncard_union_eq hd1 hf1 ((finite_singleton z).union hf2),
        ncard_union_eq hd2 (finite_singleton z) hf2, ncard_singleton]
    have e1 := ih _ (by omega) a (z - η) (by linarith) ha hfl hf1 rfl
    have e2 := ih _ (by omega) (z + η) b (by linarith) hfr hb hf2 rfl
    rw [hcard, Nat.even_add, Nat.even_add, ← e1, ← e2]
    exact iff_aux hswap Nat.not_even_one

/-- The identification `ℂ ≅ ℝ²`, `z ↦ (Re z, Im z)`. -/
def toPlane : ℂ ≃ₗᵢ[ℝ] E² := Complex.orthonormalBasisOneI.repr

theorem toPlane_apply_zero (z : ℂ) : toPlane z 0 = z.re := rfl

theorem toPlane_apply_one (z : ℂ) : toPlane z 1 = z.im := rfl

/-- The unit circle `s ↦ s` of the plane, counterclockwise. -/
def unitCircle : ClosedCurve E² :=
  ⟨fun s => toPlane s, toPlane.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_coe_sphere⟩

theorem unitCircle_apply (s : Circle) : unitCircle s = toPlane s := rfl

/-- The velocity of a closed curve of the plane is the derivative of `w ↦ δ(t e^{iw})` at `0`. -/
theorem hasDerivAt_velocity (δ : ClosedCurve E²) (t : Circle) :
    HasDerivAt (fun w : ℝ => δ (t * Circle.exp w)) (δ.velocity t) 0 := by
  have hsm : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (fun w : ℝ => δ (t * Circle.exp w)) :=
    δ.contMDiff.comp (contMDiff_const.mul contMDiff_circleExp)
  have hd : ContDiff ℝ ∞ (fun w : ℝ => δ (t * Circle.exp w)) := contMDiff_iff_contDiff.1 hsm
  have := ((hd.differentiable (by simp)) 0).hasDerivAt
  unfold ClosedCurve.velocity
  rw [mfderiv_eq_fderiv]
  exact this

theorem hasDerivAt_circle_mul_exp (t : Circle) :
    HasDerivAt (fun w : ℝ => ((t * Circle.exp w : Circle) : ℂ)) (t * Complex.I) 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp).const_mul (t : ℂ)
  simp only [id, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at h
  have e : (fun w : ℝ => ((t * Circle.exp w : Circle) : ℂ)) =
      fun y : ℝ => (t : ℂ) * Complex.exp (y * Complex.I) := by
    funext w; rw [Circle.coe_mul, Circle.coe_exp]
  rw [e]; simpa using h

theorem velocity_unitCircle (s : Circle) : unitCircle.velocity s = toPlane (s * Complex.I) := by
  refine (hasDerivAt_velocity unitCircle s).unique ?_
  exact toPlane.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _
    (hasDerivAt_circle_mul_exp s)

theorem unitCircle_sq (s : Circle) : unitCircle s 0 ^ 2 + unitCircle s 1 ^ 2 = 1 := by
  rw [unitCircle_apply, toPlane_apply_zero, toPlane_apply_one]
  have := Circle.normSq_coe s
  rw [Complex.normSq_apply] at this
  nlinarith

/-- A point of the plane at distance `1` from the origin lies on the unit circle. -/
theorem exists_unitCircle_eq {x : E²} (hx : x 0 ^ 2 + x 1 ^ 2 = 1) : ∃ s, unitCircle s = x := by
  have hn : ‖toPlane.symm x‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, hx, Real.sqrt_one]
  exact ⟨⟨toPlane.symm x, mem_sphere_zero_iff_norm.2 hn⟩, toPlane.apply_symm_apply x⟩

/-- The crossings of `δ` with the unit circle are the parameters where `|δ| = 1`. -/
theorem ncard_inter_eq (δ : ClosedCurve E²) :
    {st : Circle × Circle | unitCircle st.1 = δ st.2}.ncard =
      {t : Circle | δ t 0 ^ 2 + δ t 1 ^ 2 = 1}.ncard := by
  rw [← InjOn.ncard_image (f := Prod.snd)]
  · congr 1
    ext t
    constructor
    · rintro ⟨st, hst, rfl⟩
      show _ = _
      rw [← show unitCircle st.1 = δ st.2 from hst]
      exact unitCircle_sq _
    · intro ht
      obtain ⟨s, hs⟩ := exists_unitCircle_eq ht
      exact ⟨(s, t), hs, rfl⟩
  · rintro ⟨s, t⟩ h ⟨s', t'⟩ h' htt
    simp only at htt
    subst htt
    have h'' : unitCircle s = unitCircle s' := (show unitCircle s = δ t from h).trans h'.symm
    have : s = s' := Subtype.ext (toPlane.injective h'')
    rw [this]

/-- `F(u) = |δ(e^{iu})|² - 1`. -/
def normSqSub (δ : ClosedCurve E²) (u : ℝ) : ℝ :=
  δ (Circle.exp u) 0 ^ 2 + δ (Circle.exp u) 1 ^ 2 - 1

theorem hasDerivAt_normSqSub (δ : ClosedCurve E²) (u : ℝ) :
    HasDerivAt (normSqSub δ) (2 * (δ (Circle.exp u) 0 * δ.velocity (Circle.exp u) 0 +
      δ (Circle.exp u) 1 * δ.velocity (Circle.exp u) 1)) u := by
  have hg := hasDerivAt_velocity δ (Circle.exp u)
  have h0 := (EuclideanSpace.proj (0 : Fin 2) : E² →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ hg
  have h1 := (EuclideanSpace.proj (1 : Fin 2) : E² →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ hg
  have hG := ((h0.pow 2).add (h1.pow 2)).sub_const 1
  rw [← sub_self u] at hG
  have hc := hG.comp_sub_const u u
  refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · simp only [normSqSub, Pi.add_apply, Pi.pow_apply, Function.comp_apply,
      ← Circle.exp_add, add_sub_cancel]
    rfl
  · simp only [Function.comp_def, sub_self, Circle.exp_zero, mul_one]
    simp
    ring

/-- The standard orientation of the plane (preferred chart the identity, sign `+1`). -/
def planeOrientation : HQFT.ManifoldOrientation (𝓡 2) E² where
  sign _ := 1
  eventually_coherent x := Eventually.of_forall fun y => by
    have hd : tangentCoordChange (𝓡 2) x y y = ContinuousLinearMap.id ℝ _ := by
      rw [tangentCoordChange_def, show (extChartAt (𝓡 2) y ∘ (extChartAt (𝓡 2) x).symm) = id
        from rfl, modelWithCornersSelf_coe, range_id, fderivWithin_univ, fderiv_id]
    rw [hd]
    simp

/-- `(t, s) ↦ (1 - s/2) t`, the inward collar of the unit circle. -/
def innerCollarFun (p : Circle × ℝ) : E² := (1 - p.2 / 2) • toPlane p.1

theorem mfderiv_apply_one_of_hasDerivAt {f : ℝ → E²} {v : E²} (h : HasDerivAt f v 0) :
    (show ℝ →L[ℝ] E² from mfderiv 𝓘(ℝ) (𝓡 2) f 0) 1 = v := by
  rw [mfderiv_eq_fderiv]
  exact h.deriv

/-- The inward collar `Φ(t, s) = (1 - s/2) t` of the unit circle of the plane, positive for the
standard orientation: `(∂_t Φ, ∂_s Φ) = ((1 - s/2) i t, -t/2)` has determinant `(1 - s/2)/2`. -/
def innerCollar : FlatConnection.CurveCollar planeOrientation where
  toFun := innerCollarFun
  contMDiff := by
    have h1 : ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : Circle × ℝ => 1 - p.2 / 2) :=
      ((contDiff_const.sub (contDiff_id.div_const 2)).contMDiff).comp contMDiff_snd
    exact h1.smul (unitCircle.contMDiff.comp contMDiff_fst)
  injOn := by
    rintro ⟨t, s⟩ ⟨-, hs0, hs1⟩ ⟨t', s'⟩ ⟨-, hs0', hs1'⟩ h
    simp only [innerCollarFun] at h
    have hn := congrArg norm h
    simp only [norm_smul, LinearIsometryEquiv.norm_map, Circle.norm_coe, mul_one,
      Real.norm_eq_abs] at hn
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at hn
    have hss : s = s' := by linarith
    subst hss
    have hc : (1 - s / 2 : ℝ) ≠ 0 := by linarith
    have := smul_right_injective E² hc h
    simp only [Prod.mk.injEq, and_true]
    exact Subtype.ext (toPlane.injective this)
  positive := by
    intro t s hs
    have hdt : HasDerivAt (fun u : ℝ => innerCollarFun (t * Circle.exp u, s))
        ((1 - s / 2) • toPlane (t * Complex.I)) 0 :=
      (toPlane.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _
        (hasDerivAt_circle_mul_exp t)).const_smul (1 - s / 2)
    have hds : HasDerivAt (fun r : ℝ => innerCollarFun (t, s + r))
        ((-(1 / 2) : ℝ) • toPlane t) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_add s).div_const 2).const_sub 1
      have := this.smul_const (toPlane t)
      simpa [innerCollarFun] using this
    simp only [mfderiv_apply_one_of_hasDerivAt hdt, mfderiv_apply_one_of_hasDerivAt hds]
    simp only [planeOrientation, Units.val_one, Int.cast_one, one_mul, PiLp.smul_apply,
      smul_eq_mul, toPlane_apply_zero, toPlane_apply_one, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, add_zero]
    have h1 := Circle.normSq_coe t
    rw [Complex.normSq_apply] at h1
    nlinarith [hs.2]

end QT.Witnesses.Skein.WRT.Heisenberg
