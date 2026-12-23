import Canon.Published3.Surface.DehnTwistAlong
import Canon.Surface.DehnTwist

/-!
# Tests for Dehn twists as homeomorphisms

Every annulus in a surface has its Dehn twist, which turns the core by half a turn. On the torus a
Dehn twist is homotopic to a linear map. The inverse of a Dehn twist is one, in the other direction,
and neither the direction of the curve nor the way in which the angle grows from `0` to `2 π` plays
a role. The identity and the half turns of the plane are no Dehn twists, and the square of a Dehn
twist is none along the same curve. A mapping class that is a Dehn twist of a smooth surface
contains a Dehn twist in the sense of this file.
-/

namespace Published3.DehnTwistAlongSanity

open Set Topology unitInterval

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {a : Circle → X} {f : X ≃ₜ X}

/-- The middle of the unit interval. -/
noncomputable def middle : I := ⟨1 / 2, unitInterval.div_mem zero_le_one zero_le_two one_le_two⟩

/-! ### First properties -/

/-- The core is turned by half a turn. -/
theorem apply_core (h : IsDehnTwistAlong a f) (z : Circle) :
    f (a z) = a (Circle.exp Real.pi * z) := by
  obtain ⟨A, -, ha, hf, -⟩ := h
  rw [← ha, hf, ← ha]
  congr 4
  ring

/-- The curve is a simple closed curve. -/
theorem isEmbedding_core (h : IsDehnTwistAlong a f) : IsEmbedding a := by
  obtain ⟨A, hA, ha, -, -⟩ := h
  have h1 : a = A ∘ fun z => (middle, z) := funext fun z => (ha z).symm
  rw [h1]
  exact hA.comp (isEmbedding_prodMkRight _)

/-- Only the points of a compact set are moved. -/
theorem exists_isCompact (h : IsDehnTwistAlong a f) :
    ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, f x = x := by
  obtain ⟨A, hA, -, -, hf⟩ := h
  exact ⟨range A, isCompact_range hA.continuous, hf⟩

/-- **The identity is no Dehn twist**, along any curve. -/
theorem not_isDehnTwistAlong_refl : ¬IsDehnTwistAlong a (Homeomorph.refl X) := by
  intro h
  have h1 := (isEmbedding_core h).injective (apply_core h 1)
  rw [mul_one] at h1
  have h2 := congrArg (fun z : Circle => (z : ℂ).re) h1
  norm_num [Circle.coe_exp] at h2

/-- The square of a Dehn twist is no Dehn twist along the same curve: it turns the core twice. -/
theorem not_isDehnTwistAlong_trans (h : IsDehnTwistAlong a f) : ¬IsDehnTwistAlong a (f.trans f) := by
  intro h'
  have h1 : f (f (a 1)) = a (Circle.exp Real.pi * 1) := apply_core h' 1
  rw [apply_core h, apply_core h] at h1
  have h2 := congrArg (fun z : Circle => (z : ℂ).re) ((isEmbedding_core h).injective h1)
  norm_num [Circle.coe_exp] at h2

/-- The half turn of the plane about a point is no Dehn twist: it moves all other points. -/
theorem not_isDehnTwistAlong_neg {a : Circle → ℂ} : ¬IsDehnTwistAlong a (Homeomorph.neg ℂ) := by
  intro h
  obtain ⟨K, hK, h1⟩ := exists_isCompact h
  refine noncompact_univ ℂ ((hK.union (isCompact_singleton (x := 0))).of_isClosed_subset isClosed_univ
    fun x _ => or_iff_not_imp_left.2 fun hx => ?_)
  exact self_eq_neg.1 (h1 x hx).symm

/-- **The angle** may grow from `0` to `2 π` in any way that never stops. -/
theorem of_profile {A : I × Circle → X} (hA : IsEmbedding A) (ρ : I ≃ₜ I)
    (hf : ∀ t z, f (A (t, z)) = A (t, Circle.exp (2 * Real.pi * ρ t) * z))
    (hf' : ∀ x ∉ range A, f x = x) :
    IsDehnTwistAlong (fun z => A (ρ.symm middle, z)) f := by
  refine ⟨A ∘ Prod.map ρ.symm id, hA.comp (ρ.symm.isEmbedding.prodMap .id), fun z => rfl,
    fun t z => ?_, fun x hx => hf' x fun hx' => hx ?_⟩
  · change f (A (ρ.symm t, z)) = A (ρ.symm t, Circle.exp _ * z)
    rw [hf, ρ.apply_symm_apply]
  · rw [range_comp, (ρ.symm.surjective.prodMap Function.surjective_id).range_eq, image_univ]
    exact hx'

/-- A homeomorphism carries Dehn twists to Dehn twists. -/
theorem conj (h : IsDehnTwistAlong a f) (e : X ≃ₜ Y) :
    IsDehnTwistAlong (e ∘ a) ((e.symm.trans f).trans e) := by
  obtain ⟨A, hA, ha, hf, hf'⟩ := h
  refine ⟨e ∘ A, e.isEmbedding.comp hA, fun z => congrArg e (ha z), fun t z => ?_, fun y hy => ?_⟩
  · simp [hf]
  · have h1 : e.symm y ∉ range A := fun ⟨p, hp⟩ => hy ⟨p, by simp [hp]⟩
    simp [hf' _ h1]

/-- The inverse of a Dehn twist is a Dehn twist along the same curve, in the other direction. -/
theorem symm (h : IsDehnTwistAlong a f) : IsDehnTwistAlong a f.symm := by
  obtain ⟨A, hA, ha, hf, hf'⟩ := h
  have hσ : ∀ t : I, (σ t : ℝ) = 1 - t := fun t => rfl
  refine ⟨A ∘ Prod.map σ id, hA.comp (unitInterval.symmHomeomorph.isEmbedding.prodMap .id),
    fun z => ?_, fun t z => ?_, fun x hx => ?_⟩
  · rw [← ha]
    refine congrArg (fun t => A (t, z)) (Subtype.ext ?_)
    norm_num [hσ]
  · rw [Homeomorph.symm_apply_eq]
    change A (σ t, z) = f (A (σ t, Circle.exp _ * z))
    rw [hf, hσ, ← mul_assoc, ← Circle.exp_add]
    rw [show 2 * Real.pi * (1 - (t : ℝ)) + 2 * Real.pi * t = 2 * Real.pi by ring,
      Circle.exp_two_pi, one_mul]
  · rw [Homeomorph.symm_apply_eq]
    refine (hf' x fun ⟨p, hp⟩ => hx ⟨(σ p.1, p.2), ?_⟩).symm
    simp [hp]

/-- The direction of the curve plays no role. -/
theorem comp_inv (h : IsDehnTwistAlong a f) : IsDehnTwistAlong (fun z => a z⁻¹) f := by
  obtain ⟨A, hA, ha, hf, hf'⟩ := h
  have hσ : ∀ t : I, (σ t : ℝ) = 1 - t := fun t => rfl
  refine ⟨A ∘ Prod.map σ (·⁻¹), hA.comp (unitInterval.symmHomeomorph.isEmbedding.prodMap
    (Homeomorph.inv Circle).isEmbedding), fun z => ?_, fun t z => ?_, fun x hx => ?_⟩
  · refine Eq.trans ?_ (ha z⁻¹)
    refine congrArg (fun t => A (t, z⁻¹)) (Subtype.ext ?_)
    norm_num [hσ]
  · change f (A (σ t, z⁻¹)) = A (σ t, (_ * z)⁻¹)
    rw [hf, hσ, mul_inv, ← Circle.exp_neg, mul_sub, mul_one, sub_eq_add_neg, Circle.exp_add,
      Circle.exp_two_pi, one_mul]
  · exact hf' x fun ⟨p, hp⟩ => hx ⟨(σ p.1, p.2⁻¹), by simp [hp]⟩

/-! ### Existence -/

/-- The twist of the annulus itself. -/
noncomputable def annulusTwist : I × Circle ≃ₜ I × Circle where
  toFun p := (p.1, Circle.exp (2 * Real.pi * p.1) * p.2)
  invFun p := (p.1, Circle.exp (-(2 * Real.pi * p.1)) * p.2)
  left_inv p := by simp [← mul_assoc]
  right_inv p := by simp [← mul_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The extension by the identity of a self-map of the annulus that fixes the boundary circles. -/
theorem continuous_extend [T2Space X] {A : I × Circle → X} (hA : IsEmbedding A)
    (ho : IsOpen (A '' {p | (p.1 : ℝ) ∈ Ioo (0 : ℝ) 1})) {g : I × Circle → I × Circle}
    (hg : Continuous g) (hg' : ∀ p : I × Circle, (p.1 : ℝ) ∉ Ioo (0 : ℝ) 1 → g p = p) :
    Continuous (Function.extend A (A ∘ g) id) := by
  have hc : IsClosed (range A) := (isCompact_range hA.continuous).isClosed
  have h1 : ContinuousOn (Function.extend A (A ∘ g) id) (range A) := by
    rw [continuousOn_iff_continuous_domRestrict, ← hA.toHomeomorph.comp_continuous_iff']
    refine (hA.continuous.comp hg).congr fun p => ?_
    exact (hA.injective.extend_apply _ _ p).symm
  have h2 : ContinuousOn (Function.extend A (A ∘ g) id)
      (A '' {p | (p.1 : ℝ) ∈ Ioo (0 : ℝ) 1})ᶜ := by
    refine continuousOn_id.congr fun x hx => ?_
    by_cases h : x ∈ range A
    · obtain ⟨p, rfl⟩ := h
      rw [hA.injective.extend_apply, Function.comp_apply, hg' p fun h' => hx ⟨p, h', rfl⟩]
      rfl
    · exact Function.extend_apply' _ _ _ h
  have h3 := h1.union_of_isClosed h2 hc ho.isClosed_compl
  rwa [← continuousOn_univ, show univ = range A ∪ (A '' {p | (p.1 : ℝ) ∈ Ioo (0 : ℝ) 1})ᶜ from
    (eq_univ_of_forall fun x => or_iff_not_imp_left.2 fun h h' =>
      h (image_subset_range _ _ h')).symm]

/-- **Existence**: every annulus in a Hausdorff space whose interior is open has its Dehn twist. In
a surface the interior of an annulus is always open. -/
theorem exists_isDehnTwistAlong [T2Space X] {A : I × Circle → X} (hA : IsEmbedding A)
    (ho : IsOpen (A '' {p | (p.1 : ℝ) ∈ Ioo (0 : ℝ) 1})) :
    ∃ f : X ≃ₜ X, IsDehnTwistAlong (fun z => A (middle, z)) f := by
  have hT : ∀ (ε : ℝ), ε = 1 ∨ ε = -1 → ∀ p : I × Circle, (p.1 : ℝ) ∉ Ioo (0 : ℝ) 1 →
      (p.1, Circle.exp (ε * (2 * Real.pi * p.1)) * p.2) = p := by
    rintro ε hε ⟨t, z⟩ ht
    have h0 : (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
      by_contra h
      push Not at h
      exact ht ⟨lt_of_le_of_ne t.2.1 h.1.symm, lt_of_le_of_ne t.2.2 h.2⟩
    refine Prod.ext rfl ?_
    change Circle.exp (ε * (2 * Real.pi * t)) * z = z
    rcases h0 with h | h <;> rcases hε with rfl | rfl <;> rw [h] <;> simp [Circle.exp_neg]
  have hc := continuous_extend hA ho annulusTwist.continuous fun p hp => by
    have h := hT 1 (.inl rfl) p hp
    rwa [one_mul] at h
  have hc' := continuous_extend hA ho annulusTwist.symm.continuous fun p hp => by
    have h := hT (-1) (.inr rfl) p hp
    rwa [neg_one_mul] at h
  have hinv : ∀ (g g' : I × Circle ≃ₜ I × Circle), (∀ p, g' (g p) = p) → ∀ x,
      Function.extend A (A ∘ g') id (Function.extend A (A ∘ g) id x) = x := by
    intro g g' hg x
    by_cases h : x ∈ range A
    · obtain ⟨p, rfl⟩ := h
      rw [hA.injective.extend_apply, Function.comp_apply, hA.injective.extend_apply,
        Function.comp_apply, hg]
    · rw [Function.extend_apply' _ _ x h]
      exact Function.extend_apply' _ _ x h
  exact ⟨⟨⟨_, _, hinv _ _ annulusTwist.symm_apply_apply, hinv _ _ annulusTwist.apply_symm_apply⟩,
    hc, hc'⟩, A, hA, fun z => rfl, fun t z => hA.injective.extend_apply _ _ _,
    fun x hx => Function.extend_apply' _ _ _ hx⟩

/-! ### The torus -/

/-- The homeomorphism `(z, w) ↦ (z w exp (i s arccos (Re w)), w)` of the torus. -/
noncomputable def shear (s : ℝ) : Circle × Circle ≃ₜ Circle × Circle where
  toFun p := (p.1 * (p.2 * Circle.exp (s * Real.arccos (p.2 : ℂ).re)), p.2)
  invFun p := (p.1 * (p.2 * Circle.exp (s * Real.arccos (p.2 : ℂ).re))⁻¹, p.2)
  left_inv p := Prod.ext (mul_inv_cancel_right _ _) rfl
  right_inv p := Prod.ext (inv_mul_cancel_right _ _) rfl
  continuous_toFun := by
    have := Real.continuous_arccos
    fun_prop
  continuous_invFun := by
    have := Real.continuous_arccos
    fun_prop

/-- **The torus**: there is a Dehn twist along `z ↦ (z, i)` that is homotopic to the linear map
`(z, w) ↦ (z w, w)`. -/
theorem exists_torus : ∃ f : Circle × Circle ≃ₜ Circle × Circle,
    IsDehnTwistAlong (fun z => (z, Circle.exp (Real.pi / 2))) f ∧
      (f : C(Circle × Circle, Circle × Circle)).Homotopic
        ⟨fun p => (p.1 * p.2, p.2), by fun_prop⟩ := by
  have hπ := Real.pi_pos
  have hre : ∀ θ : ℝ, ((Circle.exp θ : Circle) : ℂ).re = Real.cos θ := fun θ => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have harg : ∀ t : I, Complex.arg (Circle.exp (Real.pi * t)) = Real.pi * t := fun t =>
    Circle.arg_exp (by nlinarith [t.2.1]) (by nlinarith [t.2.2])
  refine ⟨shear 1, ⟨fun p => (p.2, Circle.exp (Real.pi * p.1)), ?_, fun z => ?_, fun t z => ?_,
    ?_⟩, ⟨⟨⟨fun p => shear (1 - p.1) p.2, ?_⟩, fun p => ?_, fun p => ?_⟩⟩⟩
  · have hc : Continuous fun p : I × Circle => (p.2, Circle.exp (Real.pi * p.1)) := by fun_prop
    refine (hc.isClosedEmbedding fun p q h => ?_).isEmbedding
    have h1 := congrArg (fun x : Circle × Circle => Complex.arg x.2) h
    simp only [harg] at h1
    exact Prod.ext (Subtype.ext (mul_left_cancel₀ hπ.ne' h1)) (congrArg Prod.fst h)
  · change (z, Circle.exp (Real.pi * (1 / 2))) = _
    rw [mul_one_div]
  · change (z * (Circle.exp _ * Circle.exp (1 * Real.arccos _)), _) = (Circle.exp _ * z, _)
    rw [hre, Real.arccos_cos (by nlinarith [t.2.1]) (by nlinarith [t.2.2]), one_mul,
      ← Circle.exp_add, mul_comm z]
    congr 3
    ring
  · rintro ⟨z, w⟩ hw
    refine Prod.ext ?_ rfl
    change z * (w * Circle.exp (1 * Real.arccos _)) = z
    obtain ⟨h1, h2⟩ := Complex.arg_mem_Ioc (w : ℂ)
    have h3 : Complex.arg w < 0 := by
      by_contra h
      rw [not_lt] at h
      refine hw ⟨(⟨Complex.arg w / Real.pi, unitInterval.div_mem h hπ.le h2⟩, z), Prod.ext rfl ?_⟩
      change Circle.exp (Real.pi * (Complex.arg w / Real.pi)) = w
      rw [mul_div_cancel₀ _ hπ.ne', Circle.exp_arg]
    have h4 : Real.arccos (w : ℂ).re = -Complex.arg w := by
      conv_lhs => rw [← Circle.exp_arg w]
      rw [hre, ← Real.cos_neg, Real.arccos_cos (by linarith) (by linarith)]
    rw [h4, one_mul, Circle.exp_neg, Circle.exp_arg, mul_inv_cancel, mul_one]
  · have := Real.continuous_arccos
    exact Continuous.prodMk (by fun_prop) (by fun_prop)
  · simp
  · simp [shear]

/-! ### Mapping classes of smooth surfaces -/

/-- The smooth transition from `0` to `1` never stops in between. -/
theorem smoothTransition_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    Real.smoothTransition x < Real.smoothTransition y := by
  have h1 : expNegInvGlue x < expNegInvGlue y := by
    rcases hx.eq_or_lt with rfl | hx
    · rw [expNegInvGlue.zero]
      exact expNegInvGlue.pos_of_pos hxy
    · rw [expNegInvGlue, expNegInvGlue, if_neg (not_le.2 hx), if_neg (not_le.2 (hx.trans hxy)),
        Real.exp_lt_exp, neg_lt_neg_iff]
      exact inv_strictAnti₀ hx hxy
  have h2 : expNegInvGlue (1 - y) ≤ expNegInvGlue (1 - x) :=
    expNegInvGlue.monotone (by linarith)
  have h3 : 0 < expNegInvGlue (1 - x) := expNegInvGlue.pos_of_pos (by linarith)
  rw [Real.smoothTransition, Real.smoothTransition,
    div_lt_div_iff₀ (Real.smoothTransition.pos_denom x) (Real.smoothTransition.pos_denom y)]
  nlinarith [expNegInvGlue.nonneg x]

/-- The smooth transition as a homeomorphism of the unit interval. -/
theorem exists_homeomorph : ∃ ρ : I ≃ₜ I, ∀ t : I, (ρ t : ℝ) = Real.smoothTransition t := by
  let r : I → I := fun t => ⟨Real.smoothTransition t, Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩
  have hr : StrictMono r := fun s t h => smoothTransition_lt s.2.1 h t.2.2
  have hr' : Function.Surjective r := fun t => by
    obtain ⟨s, hs, hst⟩ := intermediate_value_Icc zero_le_one
      (Real.smoothTransition.continuous.continuousOn (s := Icc 0 1))
      (show (t : ℝ) ∈ Icc (Real.smoothTransition 0) (Real.smoothTransition 1) by
        rw [Real.smoothTransition.zero, Real.smoothTransition.one]
        exact t.2)
    exact ⟨⟨s, hs⟩, Subtype.ext hst⟩
  exact ⟨(hr.orderIsoOfSurjective r hr').toHomeomorph, fun t => rfl⟩

open scoped Manifold ContDiff in
/-- **Mapping classes**: a mapping class of a smooth surface that is a Dehn twist about the curve
`c` contains a Dehn twist along a parametrisation of `c`. -/
theorem exists_of_isDehnTwist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold J ∞ S] [T2Space S] {o : Manifold.Orientation J S} {P c : Set S}
    {φ : Surface.Mod o P} (h : Surface.IsDehnTwist o P c φ) :
    ∃ f : Surface.diffeoGroup o P, (QuotientGroup.mk f : Surface.Mod o P) = φ ∧
      ∃ a : Circle → S, range a = c ∧ IsDehnTwistAlong a (f : S ≃ₜ S) := by
  obtain ⟨e, f, he, -, -, -, hc, hf, hf', hφ⟩ := h
  obtain ⟨ρ, hρ⟩ := exists_homeomorph
  -- the third of the annulus where the angle grows
  let s : I → I := fun t => ⟨(1 + t) / 3, by linarith [t.2.1], by linarith [t.2.2]⟩
  have hs : Continuous s := by fun_prop
  have hs' : ∀ t, Surface.AnnulusTwist.profile (s t) = ρ t := fun t => by
    rw [hρ, Surface.AnnulusTwist.profile]
    congr 1
    change 3 * ((1 + (t : ℝ)) / 3) - 1 = t
    ring
  let A : I × Circle → S := fun p => e (p.2, s p.1)
  have hA : IsEmbedding A := by
    refine he.comp (Continuous.isClosedEmbedding (by fun_prop) fun p q h => ?_).isEmbedding
    have h1 := congrArg (fun x : Circle × I => (x.2 : ℝ)) h
    refine Prod.ext (Subtype.ext ?_) (congrArg Prod.fst h)
    change (1 + (p.1 : ℝ)) / 3 = (1 + (q.1 : ℝ)) / 3 at h1
    linarith
  have hmid : ρ.symm middle = middle := by
    rw [Homeomorph.symm_apply_eq]
    refine Subtype.ext ?_
    rw [hρ]
    change (1 / 2 : ℝ) = Real.smoothTransition (1 / 2)
    have h1 := expNegInvGlue.pos_of_pos (x := 1 / 2) (by norm_num)
    rw [Real.smoothTransition, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    field_simp
    ring
  refine ⟨f, hφ, _, ?_, of_profile hA ρ (fun t z => ?_) fun x hx => ?_⟩
  · rw [← hc, hmid]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨_, ?_, rfl⟩
      change (1 + (1 / 2 : ℝ)) / 3 = 1 / 2
      norm_num
    · rintro ⟨⟨z, t⟩, ht, rfl⟩
      refine ⟨z, congrArg (fun t => e (z, t)) (Subtype.ext ?_)⟩
      change (1 + (1 / 2 : ℝ)) / 3 = t
      rw [show (t : ℝ) = 1 / 2 from ht]
      norm_num
  · change (f : S ≃ₜ S) (e (z, s t)) = e (Circle.exp _ * z, s t)
    rw [hf, Surface.AnnulusTwist.twist_apply, hs', mul_one, mul_comm z]
  · by_cases h : x ∈ range e
    · obtain ⟨⟨z, t⟩, rfl⟩ := h
      rw [hf, Surface.AnnulusTwist.twist_apply]
      have ht : (t : ℝ) < 1 / 3 ∨ 2 / 3 < (t : ℝ) := by
        by_contra h
        push Not at h
        refine hx ⟨(⟨3 * t - 1, by linarith, by linarith⟩, z), ?_⟩
        refine congrArg (fun t => e (z, t)) (Subtype.ext ?_)
        change (1 + (3 * (t : ℝ) - 1)) / 3 = t
        ring
      rcases ht with ht | ht
      · rw [Surface.AnnulusTwist.profile_of_le ht.le, mul_zero, Circle.exp_zero, mul_one]
      · rw [Surface.AnnulusTwist.profile_of_ge ht.le, mul_one, mul_one, Circle.exp_two_pi, mul_one]
    · exact hf' x h

end Published3.DehnTwistAlongSanity
