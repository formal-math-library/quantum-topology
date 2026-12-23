import Canon.Other.Proofs.Lemmas.TQFT.Extended.SideShift
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Track

/-!
# Every diffeomorphism fixing end positions comes from a 2-bordism

For a diffeomorphism `φ : M → N` fixing the positions of the end lines, the sweep of `φ` is a
2-bordism from `M` to `N` diffeomorphic to the cylinder on `M` along the identity and `φ`.
-/

open Set Filter Topology Real Function
open scoped ContDiff

noncomputable section

namespace Canon

variable {ε : Type*} [InvolutiveNeg ε] {X Y : BordismPoints ε} {M N : MooreBordism X Y}

/-- Translations of end lines read on pairs of points. -/
theorem MooreBordism.Diffeo.sub_eq_of_far (φ : M.Diffeo N) {B : ℝ}
    (h : ∀ p ∈ M.toSubmanifold.carrier,
      (B < p.1 → (φ.toFun p).2 = p.2 ∧
        ∀ a : ℝ, 0 ≤ a → φ.toFun (p + a • (1, 0)) = φ.toFun p + a • (1, 0)) ∧
      (p.1 < -B → (φ.toFun p).2 = p.2 ∧
        ∀ a : ℝ, a ≤ 0 → φ.toFun (p + a • (1, 0)) = φ.toFun p + a • (1, 0)))
    {p q : ℝ × BordismAmbient} (hp : p ∈ M.toSubmanifold.carrier)
    (hq : q ∈ M.toSubmanifold.carrier) (hu : p.2 = q.2)
    (hside : B < p.1 ∧ B < q.1 ∨ p.1 < -B ∧ q.1 < -B) :
    φ.toFun p - φ.toFun q = p - q := by
  have e : ∀ {x y : ℝ × BordismAmbient}, x.2 = y.2 → x + (y.1 - x.1) • (1, 0) = y :=
    fun hxy => by simp [Prod.ext_iff, hxy]
  have e' : ∀ {x y : ℝ × BordismAmbient}, x.2 = y.2 →
      φ.toFun y = φ.toFun x + (y.1 - x.1) • (1, 0) → φ.toFun x - φ.toFun y = x - y := by
    intro x y hxy he
    rw [he]
    conv_rhs => rw [← e hxy]
    abel
  rcases le_total q.1 p.1 with hle | hle <;> rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := ((h q hq).1 h2).2 (p.1 - q.1) (sub_nonneg.2 hle)
    rw [e hu.symm] at this
    rw [← neg_sub (φ.toFun q), e' hu.symm this, neg_sub]
  · have := ((h p hp).2 h1).2 (q.1 - p.1) (sub_nonpos.2 hle)
    rw [e hu] at this
    exact e' hu this
  · have := ((h p hp).1 h1).2 (q.1 - p.1) (sub_nonneg.2 hle)
    rw [e hu] at this
    exact e' hu this
  · have := ((h q hq).2 h2).2 (p.1 - q.1) (sub_nonpos.2 hle)
    rw [e hu.symm] at this
    rw [← neg_sub (φ.toFun q), e' hu.symm this, neg_sub]

namespace TwoBordism

theorem abs_trackTime_sub_le {φ : ℝ × BordismAmbient → ℝ × BordismAmbient} {q : SurfaceAmbient}
    {D : ℝ} (h : |(φ q.2).1 - q.2.1| ≤ D) : |trackTime (q.1, (q.2, φ q.2)) - q.2.1| ≤ D := by
  have he : trackTime (q.1, (q.2, φ q.2)) - q.2.1 =
      smoothTransition (q.1 - 4) * ((φ q.2).1 - q.2.1) := by
    simp only [trackTime]; ring
  rw [he, abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _)).trans h

/-- Late or early in time, but past the shift, the sweep has the positions of the end lines. -/
theorem trackMap_position_of_far {φ : ℝ × BordismAmbient → ℝ × BordismAmbient} {K E : ℝ}
    {q : SurfaceAmbient} (h : q.1 ≤ 1 ∨ 7 ≤ q.1 ∨ E + 2 ≤ |trackTime (q.1, (q.2, φ q.2))|)
    (hu : (φ q.2).2 = q.2.2) : (trackMap K E φ q).2.2 = q.2.2 := by
  rw [trackMap_position h, hu, ← add_smul, sub_add_cancel, one_smul]

/-- The algebraic case in which the sweep is at a point of the source cylinder. -/
theorem trackMap_case {φ : M.Diffeo N} {B D E : ℝ} (hE : E = B + D + 1)
    (hD : ∀ p ∈ M.toSubmanifold.carrier, |(φ.toFun p).1 - p.1| ≤ D) {s : ℝ}
    {p : ℝ × BordismAmbient} (hp : p ∈ M.toSubmanifold.carrier) :
    let τ := trackTime (s, (p, φ.toFun p))
    (smoothTransition (s - 3) = 0 ∧ smoothTransition (s - 4) = 0) ∨
      (smoothTransition (s - 3) = 1 ∧ smoothTransition (s - 4) = 1) ∨
      (smoothPlateau 1 7 s * smoothPlateau (-E - 2) (E + 2) τ = 1 ∧
        smoothPlateau 2 6 s * smoothPlateau (-E - 1) (E + 1) τ = 1 ∧
        (smoothTransition (s - 4) ≠ 0 → smoothTransition (s - 3) = 1)) ∨
      (E < |τ| ∧ B + 1 < |p.1| ∧
        (smoothPlateau 2 6 s * smoothPlateau (-E - 1) (E + 1) τ = 0 ∨
          smoothPlateau 1 7 s * smoothPlateau (-E - 2) (E + 2) τ = 1)) := by
  intro τ
  rcases le_or_gt s 3 with h3 | h3
  · exact Or.inl ⟨smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by linarith)⟩
  rcases le_or_gt 5 s with h5 | h5
  · exact Or.inr (Or.inl ⟨smoothTransition.one_of_one_le (by linarith),
      smoothTransition.one_of_one_le (by linarith)⟩)
  obtain ⟨-, hone, hzero⟩ := trackCase (E := E) (τ := τ) h3 h5
  rcases le_or_gt |τ| E with h | h
  · refine Or.inr (Or.inr (Or.inl ⟨(hone h).1, (hone h).2, fun hne => ?_⟩))
    refine smoothTransition.one_of_one_le ?_
    by_contra hlt
    exact hne (smoothTransition.zero_of_nonpos (by linarith [not_le.1 hlt]))
  · refine Or.inr (Or.inr (Or.inr ⟨h, ?_, hzero⟩))
    have hbd : |τ - p.1| ≤ D :=
      abs_trackTime_sub_le (φ := φ.toFun) (q := (s, p)) (hD p hp)
    have := abs_sub_abs_le_abs_sub τ p.1
    linarith

/-- The sweep is injective on the cylinder. -/
theorem injOn_trackMap {φ : M.Diffeo N} {B D K E : ℝ} (hE : E = B + D + 1)
    (hD : ∀ p ∈ M.toSubmanifold.carrier, |(φ.toFun p).1 - p.1| ≤ D)
    (hfar : ∀ p ∈ M.toSubmanifold.carrier,
      (B < p.1 → (φ.toFun p).2 = p.2 ∧
        ∀ a : ℝ, 0 ≤ a → φ.toFun (p + a • (1, 0)) = φ.toFun p + a • (1, 0)) ∧
      (p.1 < -B → (φ.toFun p).2 = p.2 ∧
        ∀ a : ℝ, a ≤ 0 → φ.toFun (p + a • (1, 0)) = φ.toFun p + a • (1, 0))) :
    InjOn (trackMap K E φ.toFun) M.toSubmanifold.cylinder.carrier := by
  rintro ⟨s, p⟩ ⟨-, hp⟩ ⟨s', q⟩ ⟨-, hq⟩ he
  simp only [trackMap, trackPair, Prod.mk.injEq] at he
  obtain ⟨rfl, ht, hU⟩ := he
  have hτ : trackTime (s, (p, φ.toFun p)) = trackTime (s, (q, φ.toFun q)) := by linarith
  rw [← hτ, ← sub_eq_zero, ← interpPosition_sub] at hU
  have ht0 : (1 - smoothTransition (s - 4)) * (p - q).1 +
      smoothTransition (s - 4) * (φ.toFun p - φ.toFun q).1 = 0 := by
    simp only [trackTime] at hτ
    simp only [Prod.fst_sub]
    linear_combination hτ
  refine Prod.ext rfl ?_
  set τ := trackTime (s, (p, φ.toFun p)) with hτdef
  have hzone : E < |τ| → B + 1 < |p.1| →
      (φ.toFun p).2 = p.2 ∧ (φ.toFun q).2 = q.2 ∧
        (p.2 = q.2 → φ.toFun p - φ.toFun q = p - q) := by
    intro hτE _
    have hp' := abs_trackTime_sub_le (φ := φ.toFun) (q := (s, p)) (hD p hp)
    have hq' := abs_trackTime_sub_le (φ := φ.toFun) (q := (s, q)) (hD q hq)
    rw [← hτdef, abs_le] at hp'
    rw [← hτ, abs_le] at hq'
    simp only at hp' hq'
    rcases lt_abs.1 hτE with h | h
    · exact ⟨((hfar p hp).1 (by linarith)).1, ((hfar q hq).1 (by linarith)).1,
        fun hu => φ.sub_eq_of_far hfar hp hq hu (Or.inl ⟨by linarith, by linarith⟩)⟩
    · exact ⟨((hfar p hp).2 (by linarith)).1, ((hfar q hq).2 (by linarith)).1,
        fun hu => φ.sub_eq_of_far hfar hp hq hu (Or.inr ⟨by linarith, by linarith⟩)⟩
  have key := eq_zero_or_eq_zero_of_interpPosition ht0 hU (by
    rcases trackMap_case (s := s) hE hD hp with h | h | h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · obtain ⟨e1, e2, e3⟩ := hzone h1 h2
      refine Or.inr (Or.inr (Or.inr ⟨by simp [e1, e2], h3, fun hu => ?_⟩))
      rw [e3 (sub_eq_zero.1 (by simpa using hu))])
  rcases key with h | h
  · exact sub_eq_zero.1 h
  · rw [← φ.left_inv hp, ← φ.left_inv hq, sub_eq_zero.1 h]

/-- A diffeomorphism of bordisms fixing the positions of far points fixes far tangent vectors. -/
theorem fderivWithin_of_far {φ : M.Diffeo N} {B : ℝ} (hB : M.length ≤ B)
    (hfar : ∀ p ∈ M.toSubmanifold.carrier,
      (B < p.1 → (φ.toFun p).2 = p.2 ∧
        ∀ a : ℝ, 0 ≤ a → φ.toFun (p + a • (1, 0)) = φ.toFun p + a • (1, 0)) ∧
      (p.1 < -B → (φ.toFun p).2 = p.2 ∧
        ∀ a : ℝ, a ≤ 0 → φ.toFun (p + a • (1, 0)) = φ.toFun p + a • (1, 0)))
    {p : ℝ × BordismAmbient} (hp : p ∈ M.toSubmanifold.carrier) (hpB : B < |p.1|)
    {w : ℝ × BordismAmbient}
    (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ M.toSubmanifold.carrier p)) :
    fderivWithin ℝ φ.toFun M.toSubmanifold.carrier p w = w := by
  have hev : ∀ᶠ q in 𝓝 p, q ∈ M.toSubmanifold.carrier →
      q.2 = p.2 ∧ (B < p.1 ∧ B < q.1 ∨ p.1 < -B ∧ q.1 < -B) := by
    rcases lt_abs.1 hpB with h | h
    · have hpY := ((M.mem_iff_of_length_le (show M.length ≤ p.1 by linarith)).1.1 hp).2
      have hiso := (Y.finite_carrier.subset (sdiff_subset (t := {p.2}))).isClosed.isOpen_compl
      filter_upwards [continuous_fst.continuousAt.eventually (eventually_gt_nhds h),
        continuous_snd.continuousAt.preimage_mem_nhds (hiso.mem_nhds fun hh => hh.2 rfl)]
        with q hq hq' hqM
      refine ⟨?_, Or.inl ⟨h, hq⟩⟩
      by_contra hne
      exact hq' ⟨((M.mem_iff_of_length_le (by linarith)).1.1 hqM).2, hne⟩
    · have h' : p.1 < -B := by linarith
      have h0 : 0 ≤ B := M.length_nonneg.trans hB
      have hpX := ((M.mem_iff_of_neg (show p.1 ≤ 0 by linarith)).1.1 hp).2
      have hiso := (X.finite_carrier.subset (sdiff_subset (t := {p.2}))).isClosed.isOpen_compl
      filter_upwards [continuous_fst.continuousAt.eventually (eventually_lt_nhds h'),
        continuous_snd.continuousAt.preimage_mem_nhds (hiso.mem_nhds fun hh => hh.2 rfl)]
        with q hq hq' hqM
      refine ⟨?_, Or.inr ⟨h', hq⟩⟩
      by_contra hne
      exact hq' ⟨((M.mem_iff_of_neg (by linarith)).1.1 hqM).2, hne⟩
  have heq : φ.toFun =ᶠ[𝓝[M.toSubmanifold.carrier] p] fun q => q + (φ.toFun p - p) := by
    refine eventually_nhdsWithin_iff.2 (hev.mono fun q hq hqM => ?_)
    obtain ⟨hu, hside⟩ := hq hqM
    have := φ.sub_eq_of_far hfar hqM hp hu (hside.imp (fun h => ⟨h.2, h.1⟩) fun h => ⟨h.2, h.1⟩)
    rw [sub_eq_iff_eq_add] at this
    rw [this]
    abel_nf
  exact HasFDerivWithinAt.fderivWithin_apply (((hasFDerivAt_id p).add_const _).hasFDerivWithinAt
    |>.congr_of_eventuallyEq heq (by simp)) hw

/-- A tangent vector killed by the differential of the sweep does not change the height, the
time or the position. -/
theorem fderiv_trackPair_eq_zero {K E s ds : ℝ} {p p' dp dp' : ℝ × BordismAmbient}
    (h : fderiv ℝ (trackPair K E) (s, (p, p')) (ds, (dp, dp')) = 0) :
    ds = 0 ∧ (1 - smoothTransition (s - 4)) * dp.1 + smoothTransition (s - 4) * dp'.1 = 0 ∧
      interpPosition
        (smoothPlateau 1 7 s * smoothPlateau (-E - 2) (E + 2) (trackTime (s, (p, p'))))
        (smoothPlateau 2 6 s * smoothPlateau (-E - 1) (E + 1) (trackTime (s, (p, p'))))
        (smoothTransition (s - 3)) dp dp' = 0 := by
  have hline : HasDerivAt
      (fun r : ℝ => trackPair K E (s + r * ds, (p + r • dp, p' + r • dp'))) 0 0 := by
    have hl : HasDerivAt (fun r : ℝ => (s + r * ds, (p + r • dp, p' + r • dp')))
        (ds, (dp, dp')) 0 :=
      (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ds).const_add s :
          HasDerivAt (fun r : ℝ => s + r * ds) ds 0).prodMk
        ((by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dp).const_add p :
            HasDerivAt (fun r : ℝ => p + r • dp) dp 0).prodMk
          (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dp').const_add p' :
            HasDerivAt (fun r : ℝ => p' + r • dp') dp' 0))
    have := (((contDiff_trackPair K E).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt
      (0 : ℝ) hl
    simp only [zero_mul, zero_smul, add_zero, h] at this
    exact this
  have hds : ds = 0 := by
    have h1 := hline.fst
    simp only [trackPair] at h1
    have h2 : HasDerivAt (fun r : ℝ => s + r * ds) ds 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ds).const_add s
    exact h2.unique h1
  subst hds
  set L := (1 - smoothTransition (s - 4)) * dp.1 + smoothTransition (s - 4) * dp'.1 with hLdef
  have htime : ∀ r : ℝ, trackTime (s, (p + r • dp, p' + r • dp')) =
      trackTime (s, (p, p')) + r * L := fun r => by
    simp only [trackTime, hLdef, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    ring
  simp only [mul_zero, add_zero, trackPair, htime] at hline
  have hL : L = 0 := by
    have h2 : HasDerivAt
        (fun r : ℝ => trackTime (s, (p, p')) + r * L + K * smoothPlateau 0 8 s) L 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const L).const_add
        (trackTime (s, (p, p')))).add_const
        (K * smoothPlateau 0 8 s)
    exact h2.unique hline.snd.fst
  refine ⟨rfl, hL, ?_⟩
  simp only [hL, mul_zero, add_zero] at hline
  set α := smoothPlateau 1 7 s * smoothPlateau (-E - 2) (E + 2) (trackTime (s, (p, p')))
  set κ := smoothPlateau 2 6 s * smoothPlateau (-E - 1) (E + 1) (trackTime (s, (p, p')))
  set a := smoothTransition (s - 3)
  have h2 : HasDerivAt (fun r : ℝ => interpPosition α κ a (p + r • dp) (p' + r • dp'))
      (interpPosition α κ a dp dp') 0 := by
    have e : (fun r : ℝ => interpPosition α κ a (p + r • dp) (p' + r • dp')) = fun r : ℝ =>
        interpPosition α κ a p p' + r • interpPosition α κ a dp dp' := by
      funext r
      simp only [interpPosition, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        map_add, map_smul, smul_eq_mul]
      module
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (interpPosition α κ a dp dp')).const_add
      (interpPosition α κ a p p')
  exact h2.unique hline.snd.snd

/-- The sweep is injective on tangent vectors of the cylinder. -/
theorem eq_zero_of_fderivWithin_trackMap {φ : M.Diffeo N} {B D K E : ℝ} (hE : E = B + D + 1)
    (hB : M.length ≤ B) (hD : ∀ p ∈ M.toSubmanifold.carrier, |(φ.toFun p).1 - p.1| ≤ D)
    (hfar : ∀ p ∈ M.toSubmanifold.carrier,
      (B < p.1 → (φ.toFun p).2 = p.2 ∧
        ∀ a : ℝ, 0 ≤ a → φ.toFun (p + a • (1, 0)) = φ.toFun p + a • (1, 0)) ∧
      (p.1 < -B → (φ.toFun p).2 = p.2 ∧
        ∀ a : ℝ, a ≤ 0 → φ.toFun (p + a • (1, 0)) = φ.toFun p + a • (1, 0)))
    {q : SurfaceAmbient} (hq : q ∈ M.toSubmanifold.cylinder.carrier) {w : SurfaceAmbient}
    (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ M.toSubmanifold.cylinder.carrier q))
    (h0 : fderivWithin ℝ (trackMap K E φ.toFun) M.toSubmanifold.cylinder.carrier q w = 0) :
    w = 0 := by
  obtain ⟨s, p⟩ := q
  obtain ⟨ds, dp⟩ := w
  have hp : p ∈ M.toSubmanifold.carrier := hq.2
  have hdp : dp ∈ Submodule.span ℝ (tangentConeAt ℝ M.toSubmanifold.carrier p) :=
    snd_mem_span (S := M.toSubmanifold.carrier) (q := (s, p)) (w := (ds, dp)) hw
  have hJ : HasFDerivWithinAt (fun r : SurfaceAmbient => (r.1, (r.2, φ.toFun r.2)))
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × BordismAmbient)).prod
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × BordismAmbient)).prod
          ((fderivWithin ℝ φ.toFun M.toSubmanifold.carrier p).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × BordismAmbient)))))
      M.toSubmanifold.cylinder.carrier (s, p) :=
    hasFDerivWithinAt_fst.prodMk (hasFDerivWithinAt_snd.prodMk
      ((φ.isSignedMap_toFun.differentiableWithinAt hp).hasFDerivWithinAt.comp (s, p)
        hasFDerivWithinAt_snd fun r hr => hr.2))
  have hcomp := (((contDiff_trackPair K E).differentiable (by simp)
    (s, (p, φ.toFun p))).hasFDerivAt).comp_hasFDerivWithinAt (s, p) hJ
  have he : trackMap K E φ.toFun =
      trackPair K E ∘ fun r : SurfaceAmbient => (r.1, (r.2, φ.toFun r.2)) := rfl
  rw [he, HasFDerivWithinAt.fderivWithin_apply hcomp hw] at h0
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at h0
  obtain ⟨rfl, hL, hU⟩ := fderiv_trackPair_eq_zero h0
  have key := eq_zero_or_eq_zero_of_interpPosition hL hU (by
    rcases trackMap_case (s := s) hE hD hp with h | h | h | ⟨-, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · have e : fderivWithin ℝ φ.toFun M.toSubmanifold.carrier p dp = dp :=
        fderivWithin_of_far hB hfar hp (by linarith) hdp
      exact Or.inr (Or.inr (Or.inr ⟨by rw [e], h3, fun _ => by rw [e]⟩)))
  rcases key with h | h
  · simp [h]
  · simp [φ.isSignedMap_toFun.eq_zero_of_fderivWithin_eq_zero hp hdp h]

/-- A side of time which the shift reaches only past the lifted region. -/
structure IsTrackSide (M N : MooreBordism X Y) (Z : BordismPoints ε) (B D K E : ℝ) (r T : ℝ)
    (U : Set ℝ) : Prop where
  sign : r = 1 ∨ r = -1
  agreeOn : ∀ {L : MooreBordism X Y}, L = M ∨ L = N →
    SignedSubmanifold.AgreeOn {p | T < r * p.1} L.toSubmanifold Z.toSubmanifold.cylinder
  early : ∀ {τ k}, τ ∈ U → 0 ≤ k → k ≤ K → T < r * (τ - k)
  late : ∀ {τ}, τ ∈ U → E + 2 < r * (τ - K) ∧ T + D + B < r * (τ - K)
  isOpen : IsOpen U
  ordConnected : OrdConnected U

theorem IsTrackSide.collar {Z : BordismPoints ε} {B D K E r T : ℝ} {U : Set ℝ}
    (h : IsTrackSide M N Z B D K E r T U) {L : MooreBordism X Y} (hL : L = M ∨ L = N)
    (p : ℝ × BordismAmbient) (hp : T < r * p.1) :
    p ∈ L.toSubmanifold.carrier ↔ p.2 ∈ Z.toSubmanifold.carrier :=
  (h.agreeOn hL p hp).1.trans ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

/-- On such a side the carrier of the sweep is the double cylinder. -/
theorem mem_image_trackMap {φ : M.Diffeo N} {B D K E r T : ℝ} {U : Set ℝ} {Z : BordismPoints ε}
    (hE : E = B + D + 1) (hK : 0 ≤ K) (hD0 : 0 ≤ D) (hB0 : 0 ≤ B)
    (hD : ∀ p ∈ M.toSubmanifold.carrier, |(φ.toFun p).1 - p.1| ≤ D)
    (hfar : ∀ p ∈ M.toSubmanifold.carrier,
      (B < p.1 → (φ.toFun p).2 = p.2 ∧
        ∀ a : ℝ, 0 ≤ a → φ.toFun (p + a • (1, 0)) = φ.toFun p + a • (1, 0)) ∧
      (p.1 < -B → (φ.toFun p).2 = p.2 ∧
        ∀ a : ℝ, a ≤ 0 → φ.toFun (p + a • (1, 0)) = φ.toFun p + a • (1, 0)))
    (h : IsTrackSide M N Z B D K E r T U) {q : SurfaceAmbient} (hq : q.2.1 ∈ U) :
    q ∈ trackMap K E φ.toFun '' M.toSubmanifold.cylinder.carrier ↔
      q.2.2 ∈ Z.toSubmanifold.carrier := by
  obtain ⟨s, τ, u⟩ := q
  simp only at hq ⊢
  set b₀ := smoothPlateau 0 8 s
  have hb₀ : 0 ≤ K * b₀ ∧ K * b₀ ≤ K :=
    ⟨mul_nonneg hK (smoothPlateau_mem_Icc _ _ _).1,
      mul_le_of_le_one_right hK (smoothPlateau_mem_Icc _ _ _).2⟩
  have hrτ := h.early hq hb₀.1 hb₀.2
  have hlate := h.late hq
  have hmid : ∀ {x : ℝ}, |x - (τ - K)| ≤ D → T < r * x ∧ B + 1 < r * x := fun hx => by
    rcases h.sign with rfl | rfl <;> rw [abs_le] at hx <;> constructor <;> linarith
  -- outside the middle phases nothing is lifted on this side
  have hpos : s ≤ 1 ∨ 7 ≤ s ∨ E + 2 ≤ |τ - K * b₀| := by
    rcases le_or_gt s 1 with h1 | h1
    · exact Or.inl h1
    rcases le_or_gt 7 s with h7 | h7
    · exact Or.inr (Or.inl h7)
    refine Or.inr (Or.inr ?_)
    have : b₀ = 1 := smoothPlateau_eq_one (by linarith) (by linarith)
    rw [this, mul_one]
    rcases h.sign with rfl | rfl
    · exact le_abs.2 (Or.inl (by linarith))
    · exact le_abs.2 (Or.inr (by linarith))
  constructor
  · rintro ⟨⟨s', p⟩, ⟨-, hp⟩, he⟩
    obtain rfl : s' = s := congrArg Prod.fst he
    have hτ : trackTime (s', (p, φ.toFun p)) = τ - K * b₀ := by
      have := congrArg (fun x : SurfaceAmbient => x.2.1) he
      simp only [trackMap, trackPair] at this
      linarith
    have hU : (1 - smoothTransition (s' - 3)) • p.2 + smoothTransition (s' - 3) • (φ.toFun p).2 =
        u := by
      have := trackMap_position (K := K) (φ := φ.toFun) (q := (s', p)) (E := E) (by rwa [hτ])
      rw [he] at this
      exact this.symm
    rcases le_or_gt s' 3 with h3 | h3
    · have ha := smoothTransition.zero_of_nonpos (show s' - 3 ≤ 0 by linarith)
      have ha' := smoothTransition.zero_of_nonpos (show s' - 4 ≤ 0 by linarith)
      have ht : p.1 = τ - K * b₀ := by rw [← hτ]; simp [trackTime, ha']
      rw [← hU, ha]
      simpa using (h.collar (Or.inl rfl) p (by rw [ht]; exact hrτ)).1 hp
    rcases le_or_gt 5 s' with h5 | h5
    · have ha := smoothTransition.one_of_one_le (show (1 : ℝ) ≤ s' - 3 by linarith)
      have ha' := smoothTransition.one_of_one_le (show (1 : ℝ) ≤ s' - 4 by linarith)
      have ht : (φ.toFun p).1 = τ - K * b₀ := by rw [← hτ]; simp [trackTime, ha']
      rw [← hU, ha]
      simpa using (h.collar (Or.inr rfl) _ (by rw [ht]; exact hrτ)).1 (φ.isSignedMap_toFun.1 hp)
    have hb1 : b₀ = 1 := smoothPlateau_eq_one (by linarith) (by linarith)
    rw [hb1, mul_one] at hτ
    have hx := abs_trackTime_sub_le (φ := φ.toFun) (q := (s', p)) (hD p hp)
    rw [hτ, abs_sub_comm] at hx
    obtain ⟨hT, hB'⟩ := hmid hx
    have hfix : (φ.toFun p).2 = p.2 := by
      rcases h.sign with rfl | rfl
      · exact ((hfar p hp).1 (by linarith)).1
      · exact ((hfar p hp).2 (by linarith)).1
    rw [← hU, hfix, ← add_smul, sub_add_cancel, one_smul]
    exact (h.collar (Or.inl rfl) p hT).1 hp
  · intro hu
    rcases le_or_gt s 3 with h3 | h3
    · have ha := smoothTransition.zero_of_nonpos (show s - 3 ≤ 0 by linarith)
      have ha' := smoothTransition.zero_of_nonpos (show s - 4 ≤ 0 by linarith)
      refine ⟨(s, (τ - K * b₀, u)), ⟨trivial, (h.collar (Or.inl rfl) _ hrτ).2 hu⟩,
        Prod.ext rfl (Prod.ext ?_ ?_)⟩
      · simp [trackMap, trackPair, trackTime, ha', b₀]
      · rw [trackMap_position (by simpa [trackTime, ha'] using hpos)]
        simp [ha]
    rcases le_or_gt 5 s with h5 | h5
    · have ha := smoothTransition.one_of_one_le (show (1 : ℝ) ≤ s - 3 by linarith)
      have ha' := smoothTransition.one_of_one_le (show (1 : ℝ) ≤ s - 4 by linarith)
      have hN := (h.collar (Or.inr rfl) (τ - K * b₀, u) hrτ).2 hu
      have hback := φ.right_inv hN
      refine ⟨(s, φ.invFun (τ - K * b₀, u)), ⟨trivial, φ.isSignedMap_invFun.1 hN⟩,
        Prod.ext rfl (Prod.ext ?_ ?_)⟩
      · simp [trackMap, trackPair, trackTime, ha', hback, b₀]
      · rw [trackMap_position (by simpa [trackTime, ha', hback] using hpos)]
        simp [ha, hback]
    have hb1 : b₀ = 1 := smoothPlateau_eq_one (by linarith) (by linarith)
    rw [hb1, mul_one] at hpos
    -- solve for the time on the line through `u`
    set a₂ := smoothTransition (s - 4)
    set p₁ : ℝ × BordismAmbient := (τ - K, u)
    obtain ⟨hT, hB'⟩ := hmid (x := τ - K) (by simpa using hD0)
    have hp₁ : p₁ ∈ M.toSubmanifold.carrier := (h.collar (Or.inl rfl) p₁ hT).2 hu
    set c := (φ.toFun p₁).1 - p₁.1
    have hc : |c| ≤ D := hD p₁ hp₁
    have hac : |a₂ * c| ≤ D := by
      rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _)).trans hc
    set p : ℝ × BordismAmbient := (τ - K - a₂ * c, u)
    obtain ⟨hT', hB''⟩ := hmid (x := p.1) (by simpa [p] using hac)
    have hp : p ∈ M.toSubmanifold.carrier := (h.collar (Or.inl rfl) p hT').2 hu
    have hside : B < p.1 ∧ B < p₁.1 ∨ p.1 < -B ∧ p₁.1 < -B := by
      rcases h.sign with rfl | rfl
      · exact Or.inl ⟨by linarith, show B < τ - K by linarith⟩
      · exact Or.inr ⟨by linarith, show τ - K < -B by linarith⟩
    have hd := φ.sub_eq_of_far hfar hp hp₁ rfl hside
    have hfix : (φ.toFun p).2 = u := by
      rcases hside with ⟨h1, -⟩ | ⟨h1, -⟩
      exacts [((hfar p hp).1 h1).1, ((hfar p hp).2 h1).1]
    have htime : trackTime (s, (p, φ.toFun p)) = τ - K := by
      have : (φ.toFun p).1 = p.1 + c := by
        have := congrArg Prod.fst hd
        simp only [Prod.fst_sub] at this
        simp only [c]
        linarith
      simp only [trackTime, this, p, a₂]
      ring
    refine ⟨(s, p), ⟨trivial, hp⟩, Prod.ext rfl (Prod.ext ?_ ?_)⟩
    · simp [trackMap, trackPair, htime, hb1, b₀]
    · exact trackMap_position_of_far (by rwa [htime]) hfix

/-- Far out in time, the sweep commutes with translation in time outwards. -/
theorem trackMap_add_smul {φ : M.Diffeo N} {B D K E : ℝ} (hE : E = B + D + 1) (hB0 : 0 ≤ B)
    (hD0 : 0 ≤ D) (hBM : M.length ≤ B)
    (hD : ∀ p ∈ M.toSubmanifold.carrier, |(φ.toFun p).1 - p.1| ≤ D)
    (hfar : ∀ p ∈ M.toSubmanifold.carrier,
      (B < p.1 → (φ.toFun p).2 = p.2 ∧
        ∀ a : ℝ, 0 ≤ a → φ.toFun (p + a • (1, 0)) = φ.toFun p + a • (1, 0)) ∧
      (p.1 < -B → (φ.toFun p).2 = p.2 ∧
        ∀ a : ℝ, a ≤ 0 → φ.toFun (p + a • (1, 0)) = φ.toFun p + a • (1, 0)))
    {q : SurfaceAmbient} (hq : q ∈ M.toSubmanifold.cylinder.carrier) {a : ℝ}
    (ha : (B + D + E + 2 < q.2.1 ∧ 0 ≤ a) ∨ (q.2.1 < -(B + D + E + 2) ∧ a ≤ 0)) :
    q + a • ((0, (1, 0)) : SurfaceAmbient) ∈ M.toSubmanifold.cylinder.carrier ∧
      trackMap K E φ.toFun (q + a • (0, (1, 0))) =
        trackMap K E φ.toFun q + a • (0, (1, 0)) := by
  obtain ⟨s, x⟩ := q
  have hx : x ∈ M.toSubmanifold.carrier := hq.2
  simp only at ha
  have hx' : (s, x) + a • ((0, (1, 0)) : SurfaceAmbient) = (s, x + a • (1, 0)) := by
    simp [Prod.smul_mk]
  have hxa : (x + a • ((1, 0) : ℝ × BordismAmbient)).1 = x.1 + a ∧
      (x + a • ((1, 0) : ℝ × BordismAmbient)).2 = x.2 := by simp
  obtain ⟨hmem, hφ, hfix⟩ : x + a • ((1, 0) : ℝ × BordismAmbient) ∈ M.toSubmanifold.carrier ∧
      φ.toFun (x + a • (1, 0)) = φ.toFun x + a • (1, 0) ∧ (φ.toFun x).2 = x.2 := by
    rcases ha with ⟨h, h'⟩ | ⟨h, h'⟩
    · have hu := ((M.mem_iff_of_length_le (show M.length ≤ x.1 by linarith)).1.1 hx).2
      obtain ⟨h1, h2⟩ := (hfar x hx).1 (by linarith)
      exact ⟨(M.mem_iff_of_length_le (by rw [hxa.1]; linarith)).1.2
        ⟨trivial, by rwa [hxa.2]⟩, h2 a h', h1⟩
    · have hu := ((M.mem_iff_of_neg (show x.1 ≤ 0 by linarith)).1.1 hx).2
      obtain ⟨h1, h2⟩ := (hfar x hx).2 (by linarith)
      exact ⟨(M.mem_iff_of_neg (by rw [hxa.1]; linarith)).1.2
        ⟨trivial, by rwa [hxa.2]⟩, h2 a h', h1⟩
  have hbd := abs_le.1 (abs_trackTime_sub_le (φ := φ.toFun) (q := (s, x)) (hD x hx))
  simp only at hbd
  have htt : trackTime (s, (x + a • (1, 0), φ.toFun (x + a • (1, 0)))) =
      trackTime (s, (x, φ.toFun x)) + a := by
    simp only [trackTime, hφ, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one]
    ring
  have hfarτ : E + 2 ≤ |trackTime (s, (x, φ.toFun x))| ∧
      E + 2 ≤ |trackTime (s, (x + a • (1, 0), φ.toFun (x + a • (1, 0))))| := by
    rw [htt]
    rcases ha with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨le_abs.2 (Or.inl (by linarith)), le_abs.2 (Or.inl (by linarith))⟩
    · exact ⟨le_abs.2 (Or.inr (by linarith)), le_abs.2 (Or.inr (by linarith))⟩
  rw [hx']
  refine ⟨⟨trivial, hmem⟩, ?_⟩
  have e1 := trackMap_position_of_far (K := K) (q := (s, x + a • (1, 0)))
    (Or.inr (Or.inr hfarτ.2)) (by rw [hφ, Prod.snd_add, Prod.snd_add, hfix])
  have e2 := trackMap_position_of_far (K := K) (q := (s, x)) (Or.inr (Or.inr hfarτ.1)) hfix
  refine Prod.ext (by simp [trackMap, trackPair]) (Prod.ext ?_ ?_)
  · simp only [trackMap, trackPair, htt, Prod.snd_add, Prod.fst_add, Prod.smul_snd,
      Prod.smul_fst, smul_eq_mul, mul_one]
    ring
  · rw [e1, Prod.snd_add, Prod.snd_add, Prod.snd_add, e2]
    simp

/-- Every diffeomorphism fixing the positions of end lines is the upper boundary of a
diffeomorphism from the cylinder to some 2-bordism, which is the identity at the bottom. -/
theorem exists_isDiffeomorphicAlong (φ : M.Diffeo N)
    (hfix : ∃ R, ∀ p ∈ M.toSubmanifold.carrier, R < |p.1| → (φ.toFun p).2 = p.2) :
    ∃ S : TwoBordism M N,
      IsDiffeomorphicAlong (MooreBordism.Diffeo.refl M) φ (TwoBordism.id M) S := by
  obtain ⟨B, D, hBM, hBN, hD0, hD, hfar⟩ := φ.exists_bounds hfix
  have hB0 : 0 ≤ B := M.length_nonneg.trans hBM
  obtain ⟨δM, hδM, hMl, hMr⟩ := M.exists_collar
  obtain ⟨δN, hδN, hNl, hNr⟩ := N.exists_collar
  set E := B + D + 1 with hE
  set K := E + D + B + 4
  have hK : 0 ≤ K := by simp only [K, E]; linarith
  set δ := min 1 (min δM δN)
  have hδ : 0 < δ ∧ δ ≤ 1 ∧ δ ≤ δM ∧ δ ≤ δN :=
    ⟨lt_min one_pos (lt_min hδM hδN), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  set A := M.toSubmanifold.cylinder
  set G := trackMap K E φ.toFun
  have hinj : InjOn G A.carrier := injOn_trackMap hE hD hfar
  set g : SurfaceAmbient → SurfaceAmbient := invFunOn G A.carrier
  have hgf : LeftInvOn g G A.carrier := hinj.leftInvOn_invFunOn
  have hsmooth : ContDiffOn ℝ ∞ G A.carrier :=
    (contDiff_trackPair K E).comp_contDiffOn (contDiff_fst.contDiffOn.prodMk
      (contDiff_snd.contDiffOn.prodMk
        (φ.isSignedMap_toFun.2.1.comp contDiff_snd.contDiffOn fun _ hq => hq.2)))
  -- a point of the cylinder is not far in time from its image
  have hbound : ∀ q ∈ A.carrier, |(G q).2.1 - q.2.1| ≤ D + K := by
    intro q hq
    have h1 := abs_trackTime_sub_le (φ := φ.toFun) (q := q) (hD q.2 hq.2)
    have h2 : 0 ≤ K * smoothPlateau 0 8 q.1 ∧ K * smoothPlateau 0 8 q.1 ≤ K :=
      ⟨mul_nonneg hK (smoothPlateau_mem_Icc _ _ _).1,
        mul_le_of_le_one_right hK (smoothPlateau_mem_Icc _ _ _).2⟩
    rw [abs_le] at h1 ⊢
    simp only [G, trackMap, trackPair]
    constructor <;> linarith
  have hbox : ∀ a b c d : ℝ, IsCompact (A.carrier ∩ Icc a b ×ˢ (Icc c d ×ˢ univ)) := by
    intro a b c d
    have : A.carrier ∩ Icc a b ×ˢ (Icc c d ×ˢ univ) =
        Icc a b ×ˢ (M.toSubmanifold.carrier ∩ Icc c d ×ˢ univ) := by
      ext q
      exact ⟨fun ⟨h, hs, ht⟩ => ⟨hs, h.2, ht⟩, fun ⟨hs, h, ht⟩ => ⟨⟨trivial, h⟩, hs, ht⟩⟩
    rw [this]
    exact isCompact_Icc.prod (M.isCompact_inter c d)
  have hgm : MapsTo g (G '' A.carrier) A.carrier := fun y hy => invFunOn_mem hy
  have hfg : LeftInvOn G g (G '' A.carrier) := fun y hy => invFunOn_eq hy
  have hgc : ContinuousOn g (G '' A.carrier) := by
    refine continuousOn_of_leftInvOn_of_isCompact hsmooth.continuousOn hinj hgm hfg fun y _ => ?_
    refine ⟨_, inter_subset_left, hbox (y.1 - 1) (y.1 + 1) (y.2.1 - 1 - (D + K))
      (y.2.1 + 1 + (D + K)), ?_⟩
    refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [continuous_fst.continuousAt.eventually (Icc_mem_nhds (show y.1 - 1 < y.1 by
      linarith) (show y.1 < y.1 + 1 by linarith)),
      (continuous_fst.comp continuous_snd).continuousAt.eventually (Icc_mem_nhds
        (show y.2.1 - 1 < y.2.1 by linarith) (show y.2.1 < y.2.1 + 1 by linarith))]
      with z hz hz' hzG
    have hm := hgm hzG
    have h2 := hbound _ hm
    have h3 : (G (g z)).1 = (g z).1 := rfl
    rw [hfg hzG] at h2 h3
    rw [abs_le] at h2
    simp only [Function.comp_apply] at hz'
    exact ⟨hm, h3 ▸ hz, ⟨by linarith [hz'.1], by linarith [hz'.2]⟩, trivial⟩
  obtain ⟨W, hW, hG, hg⟩ := SignedSubmanifold.exists_image hsmooth
    (fun q hq w hw h => eq_zero_of_fderivWithin_trackMap hE hBM hD hfar hq hw h) hgf hgc
  have hlow : SignedSubmanifold.AgreeOn (Iio (0 : ℝ) ×ˢ univ) W M.toSubmanifold.cylinder := by
    refine SignedSubmanifold.agreeOn_of_isSignedMap hG (SignedSubmanifold.isSignedMap_id A)
      (isOpen_Iio.prod isOpen_univ) (fun q hq hqW => ?_) fun q hq hqA => ?_
    · rw [hW] at hqW
      obtain ⟨p, hp, rfl⟩ := hqW
      have hp0 : p.1 < 0 := hq.1
      exact ⟨p, hp, rfl, eventually_nhdsWithin_iff.2
        ((continuous_fst.continuousAt.eventually (eventually_lt_nhds hp0)).mono
          fun r hr _ => trackMap_of_le hr.le)⟩
    · exact ⟨q, hqA, rfl, eventually_nhdsWithin_iff.2
        ((continuous_fst.continuousAt.eventually (eventually_lt_nhds (show q.1 < 0 from hq.1))).mono
          fun r hr _ => trackMap_of_le hr.le)⟩
  have hhigh : SignedSubmanifold.AgreeOn (Ioi (8 : ℝ) ×ˢ univ) W N.toSubmanifold.cylinder := by
    refine SignedSubmanifold.agreeOn_of_isSignedMap hG φ.isSignedMap_toFun.cylinder
      (isOpen_Ioi.prod isOpen_univ) (fun q hq hqW => ?_) fun q hq hqN => ?_
    · rw [hW] at hqW
      obtain ⟨p, hp, rfl⟩ := hqW
      have hp8 : 8 < p.1 := hq.1
      exact ⟨p, hp, rfl, eventually_nhdsWithin_iff.2
        ((continuous_fst.continuousAt.eventually (eventually_gt_nhds hp8)).mono
          fun r hr _ => trackMap_of_ge hr.le)⟩
    · refine ⟨(q.1, φ.invFun q.2), ⟨trivial, φ.isSignedMap_invFun.1 hqN.2⟩,
        Prod.ext rfl (φ.right_inv hqN.2), ?_⟩
      exact eventually_nhdsWithin_iff.2 ((continuous_fst.continuousAt.eventually
        (eventually_gt_nhds (show 8 < (q.1, φ.invFun q.2).1 from hq.1))).mono
          fun r hr _ => trackMap_of_ge hr.le)
  -- the two sides
  have hside : ∀ {Z : BordismPoints ε} {r T : ℝ} {U : Set ℝ},
      IsTrackSide M N Z B D K E r T U →
      SignedSubmanifold.AgreeOn (univ ×ˢ (U ×ˢ univ)) W Z.sheet := by
    intro Z r T U h
    have hmem : ∀ q ∈ (univ : Set ℝ) ×ˢ (U ×ˢ (univ : Set BordismAmbient)),
        (q ∈ W.carrier ↔ q ∈ Z.sheet.carrier) := fun q hq => by
      rw [hW, mem_image_trackMap hE hK hD0 hB0 hD hfar h hq.2.1]
      exact ⟨fun h => ⟨trivial, trivial, h⟩, fun h => h.2.2⟩
    refine SignedSubmanifold.agreeOn_of_isPreconnected
      (isOpen_univ.prod (h.isOpen.prod isOpen_univ)) hmem fun q hq hqW => ?_
    have hu := ((hmem q hq).1 hqW).2.2
    set P : Set SurfaceAmbient := univ ×ˢ (U ×ˢ {q.2.2})
    refine ⟨P, isPreconnected_univ.prod (h.ordConnected.isPreconnected.prod
      isPreconnected_singleton), ?_, ⟨trivial, hq.2.1, rfl⟩, ?_⟩
    · rintro x ⟨-, hxU, hxu⟩
      refine ⟨⟨trivial, hxU, trivial⟩, (hmem x ⟨trivial, hxU, trivial⟩).2 ⟨trivial, trivial, ?_⟩⟩
      rwa [show x.2.2 = q.2.2 from hxu]
    set q₀ : SurfaceAmbient := (-1, (q.2.1, q.2.2))
    have hq₀ : q₀ ∈ W.carrier := (hmem q₀ ⟨trivial, hq.2.1, trivial⟩).2 ⟨trivial, trivial, hu⟩
    have hT : T < r * q.2.1 := by simpa using h.early hq.2.1 le_rfl hK
    have hXt : SignedSubmanifold.AgreeOn {x : ℝ × BordismAmbient | T < r * x.1} M.toSubmanifold
        Z.toSubmanifold.cylinder → ∃ v a, W.HasSign q₀ v a ∧ Z.sheet.HasSign q₀ v a := by
      intro hagree
      obtain ⟨v, a, hv⟩ := W.exists_hasSign hq₀
      refine ⟨v, a, hv, ((hagree.cylinder (isOpen_lt continuous_const
        (continuous_const.mul continuous_fst))) q₀ ⟨trivial, hT⟩).2 v a |>.1 ?_⟩
      exact ((hlow q₀ ⟨show (-1 : ℝ) < 0 by norm_num, trivial⟩).2 v a).1 hv
    exact ⟨q₀, ⟨trivial, hq.2.1, rfl⟩, hXt (h.agreeOn (Or.inl rfl))⟩
  refine ⟨⟨W, fun C hC => ?_, ⟨0, hlow⟩, ⟨8, hhigh⟩, ?_, ?_⟩, ?_⟩
  · obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
    set S := A.carrier ∩ Icc (-R) R ×ˢ (Icc (-R - (D + K)) (R + (D + K)) ×ˢ univ)
    have hGS : ContinuousOn G S := hsmooth.continuousOn.mono inter_subset_left
    have hScpt : IsCompact S := hbox _ _ _ _
    have heq : W.carrier ∩ heightTime ⁻¹' C = G '' (S ∩ G ⁻¹' (heightTime ⁻¹' C)) := by
      rw [hW]
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨⟨q, hq, rfl⟩, hqC⟩
        refine ⟨q, ⟨⟨hq, ?_⟩, hqC⟩, rfl⟩
        have hn := hR hqC
        rw [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_le, abs_le] at hn
        have hb := abs_le.1 (hbound q hq)
        simp only [heightTime] at hn
        exact ⟨hn.1, ⟨by linarith, by linarith⟩, trivial⟩
      · rintro _ ⟨q, ⟨hqS, hqC⟩, rfl⟩
        exact ⟨⟨q, hqS.1, rfl⟩, hqC⟩
    rw [heq]
    exact (hScpt.of_isClosed_subset
      (hGS.preimage_isClosed_of_isClosed hScpt.isClosed
          (hC.isClosed.preimage continuous_heightTime))
      inter_subset_left).image_of_continuousOn (hGS.mono inter_subset_left)
  · refine ⟨δ, hδ.1, hside (Z := X) (r := -1) (T := -δ)
      ⟨Or.inr rfl, fun hL => ?_, fun hτ hk _ => ?_, fun hτ => ⟨?_, ?_⟩, isOpen_Iio,
        ordConnected_Iio⟩⟩
    · rcases hL with rfl | rfl
      · exact hMl.mono fun q (hq : -δ < -1 * q.1) =>
          ⟨show q.1 < δM by linarith [hδ.2.2.1], trivial⟩
      · exact hNl.mono fun q (hq : -δ < -1 * q.1) =>
          ⟨show q.1 < δN by linarith [hδ.2.2.2], trivial⟩
    all_goals simp only [K, mem_Iio] at *; linarith
  · refine ⟨B + E + 2 + K + D + B, hside (Z := Y) (r := 1) (T := B)
      ⟨Or.inl rfl, fun hL => ?_, fun hτ _ hk => ?_, fun hτ => ⟨?_, ?_⟩, isOpen_Ioi,
        ordConnected_Ioi⟩⟩
    · rcases hL with rfl | rfl
      · exact hMr.mono fun q (hq : B < 1 * q.1) =>
          ⟨show _ < q.1 by linarith, trivial⟩
      · exact hNr.mono fun q (hq : B < 1 * q.1) =>
          ⟨show _ < q.1 by linarith, trivial⟩
    all_goals simp only [mem_Ioi] at hτ; linarith
  -- far out in time, the sweep commutes with translation
  set R₁ := B + D + E + 2
  have hshift := fun q hq a => trackMap_add_smul (K := K) hE hB0 hD0 hBM hD hfar
      (q := q) hq (a := a)
  refine ⟨G, g, hG, hg, hgf, fun q hq => hfg (by rwa [← hW]), ⟨⟨0, fun q hq => ?_⟩,
    ⟨8, fun q hq => ?_⟩, ⟨0, fun _ _ _ => rfl⟩, fun R' => ?_⟩, ⟨⟨0, fun q hq => ?_⟩,
    ⟨8, fun q hq => ?_⟩, ⟨0, fun q hq _ => ?_⟩, fun R' => ?_⟩⟩
  · exact trackMap_of_le (le_of_lt hq.2)
  · exact trackMap_of_ge (le_of_lt hq.2)
  · refine ⟨max R₁ (R' + (D + K)), fun q hq => ?_⟩
    have hb := abs_le.1 (hbound q hq)
    have h1 : R₁ ≤ max R₁ (R' + (D + K)) ∧ R' + (D + K) ≤ max R₁ (R' + (D + K)) :=
      ⟨le_max_left _ _, le_max_right _ _⟩
    exact ⟨fun h => ⟨by linarith, fun a ha => (hshift q hq a (Or.inl ⟨by linarith, ha⟩)).2⟩,
      fun h => ⟨by linarith, fun a ha => (hshift q hq a (Or.inr ⟨by linarith, ha⟩)).2⟩⟩
  · obtain ⟨x, hx, rfl⟩ := (hW ▸ hq.1 : q ∈ G '' A.carrier)
    rw [hgf hx]
    exact (trackMap_of_le (show x.1 ≤ 0 from le_of_lt hq.2)).symm
  · obtain ⟨x, hx, rfl⟩ := (hW ▸ hq.1 : q ∈ G '' A.carrier)
    rw [hgf hx, show G x = Prod.map id φ.toFun x from trackMap_of_ge (le_of_lt hq.2)]
    exact Prod.ext rfl (φ.left_inv hx.2).symm
  · obtain ⟨x, hx, rfl⟩ := (hW ▸ hq : q ∈ G '' A.carrier)
    rw [hgf hx]
    rfl
  · refine ⟨max (R₁ + (D + K)) (R' + (D + K)), fun q hq => ?_⟩
    obtain ⟨x, hx, rfl⟩ := (hW ▸ hq : q ∈ G '' A.carrier)
    have hb := abs_le.1 (hbound x hx)
    have h1 : R₁ + (D + K) ≤ max (R₁ + (D + K)) (R' + (D + K)) ∧
        R' + (D + K) ≤ max (R₁ + (D + K)) (R' + (D + K)) := ⟨le_max_left _ _, le_max_right _ _⟩
    rw [hgf hx]
    refine ⟨fun h => ⟨by linarith, fun a ha => ?_⟩, fun h => ⟨by linarith, fun a ha => ?_⟩⟩
    · obtain ⟨hm, he⟩ := hshift x hx a (Or.inl ⟨by linarith, ha⟩)
      rw [← he, hgf hm]
    · obtain ⟨hm, he⟩ := hshift x hx a (Or.inr ⟨by linarith, ha⟩)
      rw [← he, hgf hm]

end TwoBordism

end Canon
