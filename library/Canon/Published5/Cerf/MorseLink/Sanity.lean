/-
Tests of the attaching links of Morse functions.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Manifold.ChartLinearChange
import Canon.Lemmas.Published5.MorseLinks
import Canon.Lemmas.Published5.SaddleFraming
import Canon.Manifold.Morse.Sanity
import Canon.Published5.Cerf.MorseLink

/-!
# Tests of the attaching links of Morse functions
-/

namespace Published5.Cerf.MorseLinkTests

open Filter Set Metric Export.Manifold Manifold Manifold.HandleModels Published5.Saddle
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {f : M → ℝ} {X : ∀ x : M, TangentSpace (𝓡 4) x}

section AttachingTube

variable [IsManifold (𝓡 4) ∞ M] [T2Space M] {p : M} {T : ℝ × ℂ → M}

/-- Two integral curves of a pseudo-gradient with a common point have the same orbit. -/
theorem range_eq_of_apply_eq (hpg : IsPseudoGradient 4 f X) {γ γ' : ℝ → M}
    (hγ : IsMIntegralCurve γ X) (hγ' : IsMIntegralCurve γ' X) {a b : ℝ} (h : γ a = γ' b) :
    γ' = fun t => γ (t + (a - b)) :=
  isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := b)
    (hpg.contMDiff_field.of_le (by simp)) hγ' (hγ.comp_add (a - b)) (by simp [h])

/-- The orbits of the attaching circle tend to the critical point. -/
theorem tendsto_core (hpg : IsPseudoGradient 4 f X) (hT : IsAttachingTube f X p T) (t : ℝ) :
    ∃ γ : ℝ → M, IsMIntegralCurve γ X ∧ γ 0 = T (t, 0) ∧ Tendsto γ atTop (𝓝 p) := by
  obtain ⟨e, he, δ, hp, hp0, hform, hδ, hball, hT⟩ := hT
  have h : IsSaddleChart f X p e := ⟨he, hp, hp0, hform⟩
  obtain ⟨γ, hγ, ⟨a, ha⟩, ⟨b, hb⟩⟩ := hT t 0 (by simp)
  refine ⟨fun s => γ (s + a), hγ.comp_add a, by simpa using ha, ?_⟩
  refine (h.tendsto hpg.contMDiff_field (by linarith) hball hγ (y := SolidTorus.point δ t 0) hb ?_
    ?_).comp (tendsto_atTop_add_const_right atTop a tendsto_id)
  · rw [low_point, norm_zero]
    nlinarith
  · rw [high_point, norm_zero]
    ring

/-- Every orbit that tends to the critical point meets the attaching circle, but the resting one. -/
theorem exists_apply_eq_core (hpg : IsPseudoGradient 4 f X) (hT : IsAttachingTube f X p T)
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ X) (hlim : Tendsto γ atTop (𝓝 p)) (hne : ∀ r, γ r ≠ p) :
    ∃ s t, γ s = T (t, 0) := by
  obtain ⟨e, he, δ, hp, hp0, hform, hδ, hball, hT⟩ := hT
  have h : IsSaddleChart f X p e := ⟨he, hp, hp0, hform⟩
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨r, y, hr, hy, hy'⟩ := h.exists_apply_eq hpg.contMDiff_field (R := 2 * δ) (by linarith)
    hball hγ hlim hne (c := √2 * δ) (by positivity) (by nlinarith [Real.sqrt_nonneg 2])
  obtain ⟨t, ht⟩ : ∃ t, y = SolidTorus.point δ t 0 := by
    refine ⟨Complex.arg ⟨y 0, y 1⟩, ?_⟩
    have hn : ‖(⟨y 0, y 1⟩ : ℂ)‖ = √2 * δ := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (show 0 ≤ √2 * δ by positivity), ← hy',
        ← Complex.normSq_eq_norm_sq, Complex.normSq_mk, low]
      ring_nf
    have h0 := Complex.norm_mul_cos_arg ⟨y 0, y 1⟩
    have h1 := Complex.norm_mul_sin_arg ⟨y 0, y 1⟩
    have h2' : y 2 = 0 ∧ y 3 = 0 := by
      rw [high] at hy
      constructor <;> nlinarith [sq_nonneg (y 2), sq_nonneg (y 3)]
    rw [hn] at h0 h1
    ext i
    fin_cases i
    · simp [SolidTorus.point]
      linarith
    · simp [SolidTorus.point]
      linarith
    · simpa [SolidTorus.point] using h2'.1
    · simpa [SolidTorus.point] using h2'.2
  obtain ⟨γ', hγ', ⟨a, ha⟩, ⟨b, hb⟩⟩ := hT t 0 (by simp)
  have hb' : γ' b = γ r := by
    rw [hb, hr, ht]
    simp [SolidTorus.point]
  have heq := range_eq_of_apply_eq hpg hγ' hγ hb'
  refine ⟨a - (b - r), t, ?_⟩
  rw [heq, ← ha]
  simp

/-- The framing is determined: a framed attaching circle is none any more when its disc is turned
`k` times along the circle, unless `k` is zero. -/
theorem eq_zero_of_twist (hpg : IsPseudoGradient 4 f X) {k : ℤ} (hT : IsAttachingTube f X p T)
    (hT' : IsAttachingTube f X p fun q => T (q.1, Complex.exp (k * q.1 * Complex.I) * q.2)) :
    k = 0 := by
  obtain ⟨e, he, δ, hp, hp0, hform, hδ, hball, hT⟩ := hT
  obtain ⟨e', he', δ', hp', hp0', hform', hδ', hball', hT'⟩ := hT'
  refine twist_eq_zero hpg ⟨he, hp, hp0, hform⟩ ⟨he', hp', hp0', hform'⟩ hδ hδ' hball hball'
    fun t w hw => ?_
  have hw' : ‖Complex.exp (k * t * Complex.I) * w‖ ≤ 1 := by
    rw [norm_mul, show (k : ℂ) * t * Complex.I = ((k * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hw
  obtain ⟨γ, hγ, ⟨a, ha⟩, hb⟩ := hT t _ hw'
  obtain ⟨γ', hγ', ⟨a', ha'⟩, b', hb'⟩ := hT' t w hw
  have heq := range_eq_of_apply_eq hpg hγ hγ' (ha.trans ha'.symm)
  refine ⟨γ, hγ, hb, b' + (a - a'), ?_⟩
  rw [heq] at hb'
  exact hb'

end AttachingTube

/-- The change of signs of the second and the fourth coordinate. -/
noncomputable def signChange (a b : Bool) : E4 ≃ₗᵢ[ℝ] E4 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 4 =>
    (bif ![false, a, false, b] i then LinearIsometryEquiv.neg ℝ
      else LinearIsometryEquiv.refl ℝ ℝ : ℝ ≃ₗᵢ[ℝ] ℝ)

theorem signChange_apply (a b : Bool) (y : E4) :
    signChange a b y = !₂[y 0, bif a then -y 1 else y 1, y 2, bif b then -y 3 else y 3] := by
  ext i
  fin_cases i <;> cases a <;> cases b <;> simp [signChange]

theorem signChange_symm (a b : Bool) : (signChange a b).symm = signChange a b := by
  refine LinearIsometryEquiv.ext fun y => ?_
  rw [LinearIsometryEquiv.symm_apply_eq, signChange_apply, signChange_apply]
  ext i
  fin_cases i <;> cases a <;> cases b <;> simp

/-- A framed attaching circle stays one when its circle or its disc is reflected. -/
theorem isAttachingTube_reflect {p : M} {T : ℝ × ℂ → M} (a b : Bool)
    (hT : IsAttachingTube f X p T) : IsAttachingTube f X p fun q =>
      T (Knot.Link.flip a q.1, bif b then (starRingEnd ℂ) q.2 else q.2) := by
  obtain ⟨e, he, δ, hp, hp0, hform, hδ, hball, hT⟩ := hT
  set L := signChange a b
  have hd : ∀ x ∈ e.source, MDifferentiableAt (𝓡 4) (𝓡 4) e x := fun x hx =>
    (contMDiffAt_of_mem_maximalAtlas he hx).mdifferentiableAt (by simp)
  refine ⟨e.trans L.toContinuousLinearEquiv.toHomeomorph.toOpenPartialHomeomorph,
    trans_continuousLinearEquiv_mem_maximalAtlas he _, δ, by simpa using hp, ?_, fun x hx => ?_, hδ,
    fun y hy => ?_, fun t w hw => ?_⟩
  · show L (e p) = 0
    rw [hp0, map_zero]
  · have hx' : x ∈ e.source := by simpa using hx
    obtain ⟨h1, h2⟩ := hform x hx'
    have h3 : (show E4 from mfderiv (𝓡 4) (𝓡 4) (L ∘ e) x (X x)) =
        L (show E4 from mfderiv (𝓡 4) (𝓡 4) e x (X x)) := by
      have h4 : HasMFDerivAt (𝓡 4) (𝓡 4) L (e x)
          (L.toContinuousLinearEquiv : E4 →L[ℝ] E4) :=
        hasMFDerivAt_iff_hasFDerivAt.2 L.toContinuousLinearEquiv.hasFDerivAt
      rw [(h4.comp x (hd x hx').hasMFDerivAt).mfderiv]
      rfl
    refine ⟨?_, h3.trans ?_⟩
    · show f x = f p - L (e x) 0 ^ 2 - L (e x) 1 ^ 2 + L (e x) 2 ^ 2 + L (e x) 3 ^ 2
      rw [h1, signChange_apply]
      cases a <;> cases b <;> simp
    · show L _ = !₂[-2 * L (e x) 0, -2 * L (e x) 1, 2 * L (e x) 2, 2 * L (e x) 3]
      rw [show (show E4 from mfderiv (𝓡 4) (𝓡 4) e x (X x)) = _ from h2, signChange_apply,
        signChange_apply]
      ext i
      fin_cases i <;> cases a <;> cases b <;> simp
  · have hy' : L.symm y ∈ closedBall 0 (2 * δ) := by
      rwa [mem_closedBall, dist_zero_right, L.symm.norm_map, ← dist_zero_right, ← mem_closedBall]
    simpa using hball hy'
  · obtain ⟨γ, hγ, h1, h2⟩ := hT (Knot.Link.flip a t) (bif b then (starRingEnd ℂ) w else w)
      (by cases b <;> simpa using hw)
    refine ⟨γ, hγ, h1, ?_⟩
    show e.symm (L.symm _) ∈ range γ
    convert h2 using 2
    rw [signChange_symm, signChange_apply]
    ext i
    fin_cases i <;> cases a <;> cases b <;> simp [Knot.Link.flip]

section AttachingLinkOf

variable [IsManifold (𝓡 4) ∞ M] [CompactSpace M] [T2Space M] {L : AttachingLink M}

/-- Only Morse functions have attaching links. -/
theorem isMorseFunction (h : HasAttachingLink f L) : IsMorseFunction 4 f := by
  obtain ⟨X, h⟩ := h
  exact h.isPseudoGradient.isMorseFunction

/-- There are finitely many handles. -/
theorem finite_setOf_isCriticalPoint (h : IsAttachingLinkOf f X L) :
    {p | IsCriticalPoint (𝓡 4) f p}.Finite :=
  MorseSanity.finite_setOf_isCriticalPoint (𝓡 4) h.isPseudoGradient.isMorseFunction.contMDiff
    h.isPseudoGradient.isMorseFunction.nondegenerate

/-- The zeros of the field are the critical points. -/
theorem field_eq_zero_iff (h : IsAttachingLinkOf f X L) (x : M) :
    X x = 0 ↔ IsCriticalPoint (𝓡 4) f x := by
  refine ⟨fun hx => ?_, h.isPseudoGradient.eq_zero x⟩
  by_contra hn
  have h' := h.isPseudoGradient.pos x hn
  rw [hx, map_zero] at h'
  exact lt_irrefl _ h'

/-- There is one solid torus for each critical point of index two. -/
theorem numTubes_eq (h : IsAttachingLinkOf f X L) :
    L.numTubes = Nat.card {q // IsCriticalPoint (𝓡 4) f q ∧ morseIndexB (𝓡 4) f q = 2} := by
  obtain ⟨p, -⟩ := h.exists_equiv
  rw [← Nat.card_congr p, Nat.card_fin]

/-- The function of the link grows along an orbit where this crosses the level. -/
theorem deriv_cut_pos (h : IsAttachingLinkOf f X L) {γ : ℝ → M} (hγ : IsMIntegralCurve γ X) (t : ℝ)
    (ht : L.cut (γ t) = 0) : 0 < deriv (L.cut ∘ γ) t := by
  rw [(hasDerivAt_comp_integralCurve hγ t (L.contMDiff_cut.mdifferentiableAt (by simp))).deriv]
  exact h.pos _ ht

/-- An orbit that has reached the level stays above it. -/
theorem cut_pos_of_lt (h : IsAttachingLinkOf f X L) {γ : ℝ → M} (hγ : IsMIntegralCurve γ X)
    {a b : ℝ} (ha : 0 ≤ L.cut (γ a)) (hab : a < b) : 0 < L.cut (γ b) :=
  pos_of_growing (L.contMDiff_cut.continuous.comp hγ.continuous) (deriv_cut_pos h hγ) ha hab

/-- An orbit meets the level at most once. -/
theorem eq_of_cut_eq_zero (h : IsAttachingLinkOf f X L) {γ : ℝ → M} (hγ : IsMIntegralCurve γ X)
    {a b : ℝ} (ha : L.cut (γ a) = 0) (hb : L.cut (γ b) = 0) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd hb (cut_pos_of_lt h hγ ha.ge hab).ne'
  · exact hab
  · exact absurd ha (cut_pos_of_lt h hγ hb.ge hab).ne'

omit [CompactSpace M] in
/-- An orbit through a critical point rests there. -/
theorem apply_eq_of_apply_eq (hpg : IsPseudoGradient 4 f X) {p : M} (hp : IsCriticalPoint (𝓡 4) f p)
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ X) {r : ℝ} (hr : γ r = p) (t : ℝ) : γ t = p :=
  congrFun (range_eq_of_apply_eq hpg (isMIntegralCurve_const (hpg.eq_zero p hp)) hγ
    (a := 0) hr.symm) t

/-- The cores of the solid tori are the attaching spheres: the intersections of the level with the
descending discs of the critical points of index two. -/
theorem range_core_eq (h : IsAttachingLinkOf f X L) :
    ∃ p : Fin L.numTubes ≃ {q // IsCriticalPoint (𝓡 4) f q ∧ morseIndexB (𝓡 4) f q = 2},
      ∀ i, range (fun t : ℝ => L.tube i (t, 0)) = {x | L.cut x = 0 ∧ ∃ γ : ℝ → M,
        IsMIntegralCurve γ X ∧ γ 0 = x ∧ Tendsto γ atTop (𝓝 (p i).1)} := by
  obtain ⟨p, hp⟩ := h.exists_equiv
  refine ⟨p, fun i => Subset.antisymm ?_ ?_⟩
  · rintro - ⟨t, rfl⟩
    exact ⟨L.isTubeFamily.apply_eq_zero i _, tendsto_core h.isPseudoGradient (hp i) t⟩
  · rintro x ⟨hx, γ, hγ, hγ0, hlim⟩
    have hcut : 0 < L.cut (p i).1 := h.pos_of_two_le_index _ (p i).2.1 (p i).2.2.ge
    obtain ⟨s, t, hst⟩ := exists_apply_eq_core h.isPseudoGradient (hp i) hγ hlim fun r hr => by
      rw [← hγ0, apply_eq_of_apply_eq h.isPseudoGradient (p i).2.1 hγ hr 0] at hx
      exact hcut.ne' hx
    have h0 : (0 : ℝ) = s := eq_of_cut_eq_zero h hγ (by rw [hγ0, hx])
      (by rw [hst, L.isTubeFamily.apply_eq_zero])
    exact ⟨t, by rw [← hγ0, h0, hst]⟩

/-- No orbit leads from a critical point of index at least two to another one of index two. -/
theorem eq_of_tendsto (h : IsAttachingLinkOf f X L) {p q : M} (hp : IsCriticalPoint (𝓡 4) f p)
    (hp2 : morseIndexB (𝓡 4) f p = 2) (hq : IsCriticalPoint (𝓡 4) f q)
    (hq2 : 2 ≤ morseIndexB (𝓡 4) f q) {γ : ℝ → M} (hγ : IsMIntegralCurve γ X)
    (hlim : Tendsto γ atTop (𝓝 p)) (hlim' : Tendsto γ atBot (𝓝 q)) (t : ℝ) : γ t = p := by
  by_contra hne
  obtain ⟨e, he⟩ := h.exists_equiv
  have hT := he (e.symm ⟨p, hp, hp2⟩)
  rw [Equiv.apply_symm_apply] at hT
  obtain ⟨s, u, hs⟩ := exists_apply_eq_core h.isPseudoGradient hT hγ hlim fun r hr =>
    hne (apply_eq_of_apply_eq h.isPseudoGradient hp hγ hr t)
  have h1 : ∀ᶠ r in atBot, 0 < L.cut (γ r) :=
    ((L.contMDiff_cut.continuous.tendsto q).comp hlim').eventually
      (lt_mem_nhds (h.pos_of_two_le_index q hq hq2))
  obtain ⟨r, hr, hrs⟩ := (h1.and (eventually_lt_atBot s)).exists
  exact (cut_pos_of_lt h hγ hr.le hrs).ne' (by rw [hs, L.isTubeFamily.apply_eq_zero])

end AttachingLinkOf

section Examples

variable (v₁ v₂ : Sn 2)

/-- In `S² × S²` the level about the lowest point contains the framed attaching circles of the two
critical points of index two. -/
theorem isAttachingTube_sphereSquare (b : Bool) :
    IsAttachingTube (SphereSquare.height v₁ v₂) (SphereSquare.field v₁ v₂)
      (SphereSquare.saddle v₁ v₂ b) (SphereSquare.tube v₁ v₂ b) :=
  SphereSquare.isAttachingTube_tube v₁ v₂ b

/-- The level with these two solid tori is the attaching link of the function and its field. -/
theorem isAttachingLinkOf_sphereSquare :
    IsAttachingLinkOf (SphereSquare.height v₁ v₂) (SphereSquare.field v₁ v₂)
      (SphereSquare.link v₁ v₂) :=
  SphereSquare.isAttachingLinkOf_link v₁ v₂

theorem hasAttachingLink_sphereSquare :
    HasAttachingLink (SphereSquare.height v₁ v₂) (SphereSquare.link v₁ v₂) :=
  ⟨_, isAttachingLinkOf_sphereSquare v₁ v₂⟩

/-- The four-sphere with its function of two critical points gives a level without solid tori. -/
theorem hasAttachingLink_sphere (v : S4) : HasAttachingLink (sphereFun v 30) (SphereLink.link v) :=
  ⟨_, SphereLink.isAttachingLinkOf_link v⟩

/-- An attaching link of the function on `S² × S²` has two components. -/
theorem numTubes_eq_two {L : AttachingLink SphereSquare}
    (h : HasAttachingLink (SphereSquare.height v₁ v₂) L) : L.numTubes = 2 := by
  obtain ⟨X, h⟩ := h
  rw [numTubes_eq h, ← numTubes_eq (isAttachingLinkOf_sphereSquare v₁ v₂)]
  rfl

/-- An attaching link of the function on the four-sphere is empty. -/
theorem numTubes_eq_zero {v : S4} {L : AttachingLink S4} (h : HasAttachingLink (sphereFun v 30) L) :
    L.numTubes = 0 := by
  obtain ⟨X, h⟩ := h
  rw [numTubes_eq h, ← numTubes_eq (SphereLink.isAttachingLinkOf_link v)]
  rfl

/-- The level of an attaching link of the function on the four-sphere separates the two poles. -/
theorem cut_pole {v : S4} {L : AttachingLink S4} (h : HasAttachingLink (sphereFun v 30) L) :
    L.cut (-v) < 0 ∧ 0 < L.cut v := by
  obtain ⟨X, h⟩ := h
  obtain ⟨-, -, h4, h0⟩ := sphere_pseudoGradient v
  exact ⟨h.neg_of_index_le_one _ ((SphereLink.isCriticalPoint_iff v).2 (Or.inr rfl))
    (h0.trans_le zero_le_one), h.pos_of_two_le_index _ ((SphereLink.isCriticalPoint_iff v).2
      (Or.inl rfl)) (le_of_le_of_eq (by norm_num) h4.symm)⟩

/-- The link is not one of the function with the opposite poles, which is low where this is high. -/
theorem not_hasAttachingLink_neg :
    ¬HasAttachingLink (SphereSquare.height (-v₁) (-v₂)) (SphereSquare.link v₁ v₂) := by
  rintro ⟨X, h⟩
  have h1 := h.neg_of_index_le_one (SphereSquare.mk v₁ v₂)
    ((SphereSquare.isCriticalPoint_iff _ _).2 ⟨by simp, by simp⟩)
  obtain ⟨-, -, h0, -⟩ := SphereSquare.pseudoGradient (-v₁) (-v₂)
  rw [neg_neg, neg_neg] at h0
  have h2 : SphereSquare.height v₁ v₂ (SphereSquare.mk v₁ v₂) - 239 / 8 < 0 := h1 (by rw [h0]; simp)
  norm_num [SphereSquare.height] at h2

end Examples

end Published5.Cerf.MorseLinkTests
