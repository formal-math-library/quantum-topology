import Canon.Other.Proofs.TQFT.Extended.VerticalComp

/-!
# Horizontal composition of 2-bordisms

A surface is a horizontal composite of `S : M ⟶ M'` (bordisms from `X` to `Y`) and `T : N ⟶ N'`
(from `Y` to `Z`) if, for a smooth non-negative profile `ℓ` equal to the length of `M` at very
negative and to that of `M'` at very positive heights, it is `S` to the left of the curve `t = ℓ s`
and `T`, sheared by `ℓ`, to the right, both being the double cylinder on `Y` near the curve.

## Main definitions

* `TwoBordism.IsHorizComp S T U`: `U` is a horizontal composite of `S` and `T`.
* `TwoCell.hcomp`: horizontal composition of 2-morphisms.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon

variable {ε : Type*} [InvolutiveNeg ε] {X Y Z : BordismPoints ε}

/-- The points to the left of the curve `t = c s`. -/
def leftOfCurve (c : ℝ → ℝ) : Set SurfaceAmbient := {q | q.2.1 < c q.1}

/-- The points to the right of the curve `t = c s`. -/
def rightOfCurve (c : ℝ → ℝ) : Set SurfaceAmbient := {q | c q.1 < q.2.1}

theorem isOpen_leftOfCurve {c : ℝ → ℝ} (hc : Continuous c) : IsOpen (leftOfCurve c) :=
  isOpen_lt (continuous_fst.comp continuous_snd) (hc.comp continuous_fst)

theorem isOpen_rightOfCurve {c : ℝ → ℝ} (hc : Continuous c) : IsOpen (rightOfCurve c) :=
  isOpen_lt (hc.comp continuous_fst) (continuous_fst.comp continuous_snd)

/-- The shear `(s, t) ↦ (s, t + ℓ s)` of the plane. -/
def timeShearPlane (ℓ : ℝ → ℝ) (hℓ : ContDiff ℝ ∞ ℓ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun x := (x.1, x.2 + ℓ x.1)
  invFun x := (x.1, x.2 - ℓ x.1)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add (hℓ.continuous.comp continuous_fst))
  continuous_invFun :=
    continuous_fst.prodMk (continuous_snd.sub (hℓ.continuous.comp continuous_fst))

theorem contDiff_timeShearPlane {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ ∞ ℓ) :
    ContDiff ℝ ∞ (timeShearPlane ℓ hℓ) :=
  contDiff_fst.prodMk (contDiff_snd.add (hℓ.comp contDiff_fst))

theorem contDiff_timeShearPlane_symm {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ ∞ ℓ) :
    ContDiff ℝ ∞ (timeShearPlane ℓ hℓ).symm :=
  contDiff_fst.prodMk (contDiff_snd.sub (hℓ.comp contDiff_fst))

namespace SignedSubmanifold

variable {d : ℕ} (A : SignedSubmanifold ε 2 SurfaceAmbient) {ℓ ℓ' : ℝ → ℝ}

/-- The image of a signed surface under `(s, t, u) ↦ (s, t + ℓ s, u)`. -/
def shear (A : SignedSubmanifold ε 2 SurfaceAmbient) (ℓ : ℝ → ℝ) (hℓ : ContDiff ℝ ∞ ℓ) :
    SignedSubmanifold ε 2 SurfaceAmbient :=
  A.transport (planeProd BordismAmbient (timeShearPlane ℓ hℓ))
    (contDiff_planeProd (contDiff_timeShearPlane hℓ))
    (contDiff_planeProd_symm (contDiff_timeShearPlane_symm hℓ))

theorem mem_shear (hℓ : ContDiff ℝ ∞ ℓ) (q : SurfaceAmbient) :
    q ∈ (A.shear ℓ hℓ).carrier ↔ (q.1, (q.2.1 - ℓ q.1, q.2.2)) ∈ A.carrier :=
  mem_transport _ _ _ A q

theorem agreeOn_shear_congr (hℓ : ContDiff ℝ ∞ ℓ) (hℓ' : ContDiff ℝ ∞ ℓ') {U : Set SurfaceAmbient}
    (hU : IsOpen U) (h : ∀ q ∈ U, ℓ q.1 = ℓ' q.1) :
    AgreeOn U (A.shear ℓ hℓ) (A.shear ℓ' hℓ') :=
  agreeOn_transport_congr _ _ _ A _ _ _ hU fun q hq => by
    simp [planeProd_symm, planeProd_apply, timeShearPlane, h q hq]

theorem shear_congr (hℓ : ContDiff ℝ ∞ ℓ) (hℓ' : ContDiff ℝ ∞ ℓ') (h : ∀ s, ℓ s = ℓ' s) :
    A.shear ℓ hℓ = A.shear ℓ' hℓ' :=
  eq_of_agreeOn_univ (A.agreeOn_shear_congr hℓ hℓ' isOpen_univ fun _ _ => h _)

theorem shear_sheet (X : BordismPoints ε) (hℓ : ContDiff ℝ ∞ ℓ) :
    X.sheet.shear ℓ hℓ = X.sheet := by
  refine transport_planeProd_sheet _ (contDiff_timeShearPlane hℓ)
    (contDiff_timeShearPlane_symm hℓ) fun x => ?_
  have h : HasFDerivAt (timeShearPlane ℓ hℓ).symm
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ -
        (fderiv ℝ ℓ x.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) x :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub
      ((hℓ.differentiable (by simp) x.1).hasFDerivAt.comp x hasFDerivAt_fst))
  simp [planeJacobianDet, h.fderiv]

theorem shear_cylinder_const (M : SignedSubmanifold ε 1 (ℝ × BordismAmbient)) (L : ℝ) :
    M.cylinder.shear (fun _ => L) contDiff_const = (M.translate L).cylinder := by
  refine eq_of_agreeOn_univ (agreeOn_of_hasSign isOpen_univ (fun q _ => ?_) fun q _ hq => ?_)
  · rw [mem_shear]
    exact ⟨fun h => ⟨trivial, (M.mem_translate L q.2).2 h.2⟩,
      fun h => ⟨trivial, (M.mem_translate L q.2).1 h.2⟩⟩
  · rw [mem_shear] at hq
    obtain ⟨v, a, hv⟩ := (M.translate L).exists_hasSign ((M.mem_translate L q.2).2 hq.2)
    refine ⟨cylinderFrame v, a, ?_, (M.translate L).hasSign_cylinderFrame hv q.1⟩
    rw [shear, hasSign_transport]
    have hd : fderiv ℝ (planeProd BordismAmbient (timeShearPlane (fun _ => L) contDiff_const)).symm
        q = ContinuousLinearMap.id ℝ SurfaceAmbient := by
      have he : ((planeProd BordismAmbient (timeShearPlane (fun _ => L) contDiff_const)).symm :
          SurfaceAmbient → SurfaceAmbient) = fun x => x - (0, (L, 0)) := by
        funext x
        simp [planeProd_symm, planeProd_apply, timeShearPlane, Prod.ext_iff]
      rw [he]
      exact ((hasFDerivAt_id q).sub_const _).fderiv
    rw [hd]
    exact M.hasSign_cylinderFrame ((M.hasSign_translate L q.2 v a).1 hv) q.1

theorem AgreeOn.shear {U : Set SurfaceAmbient} {B : SignedSubmanifold ε 2 SurfaceAmbient}
    (h : AgreeOn U A B) (hℓ : ContDiff ℝ ∞ ℓ) :
    AgreeOn {q | (q.1, (q.2.1 - ℓ q.1, q.2.2)) ∈ U} (A.shear ℓ hℓ) (B.shear ℓ hℓ) :=
  fun q hq => h.transport (planeProd BordismAmbient (timeShearPlane ℓ hℓ))
    (contDiff_planeProd (contDiff_timeShearPlane hℓ))
    (contDiff_planeProd_symm (contDiff_timeShearPlane_symm hℓ)) q hq

/-- A sheared surface moved by a diffeomorphism agrees with the surface sheared by another
function where the inverses compose to that shear. -/
theorem agreeOn_transport_shear (hℓ : ContDiff ℝ ∞ ℓ) (hℓ' : ContDiff ℝ ∞ ℓ')
    (e : SurfaceAmbient ≃ₜ SurfaceAmbient) (he : ContDiff ℝ ∞ e) (he' : ContDiff ℝ ∞ e.symm)
    {U : Set SurfaceAmbient} (hU : IsOpen U)
    (h : ∀ q ∈ U, ((e.symm q).1, ((e.symm q).2.1 - ℓ (e.symm q).1, (e.symm q).2.2)) =
      (q.1, (q.2.1 - ℓ' q.1, q.2.2))) :
    AgreeOn U ((A.shear ℓ hℓ).transport e he he') (A.shear ℓ' hℓ') := by
  rw [shear, transport_transport _ _ _ _ _ _
    (he.comp (contDiff_planeProd (contDiff_timeShearPlane hℓ)))
    ((contDiff_planeProd_symm (contDiff_timeShearPlane_symm hℓ)).comp he')]
  exact agreeOn_transport_congr _ _ _ _ _ _ _ hU fun q hq => h q hq

end SignedSubmanifold

namespace MooreBordism

/-- To the left of its middle, a composite is the first bordism. -/
theorem comp_agreeOn_left (M : MooreBordism X Y) (N : MooreBordism Y Z) : ∃ δ > 0,
    SignedSubmanifold.AgreeOn (Iio (M.length + δ) ×ˢ univ) (M.comp N).toSubmanifold
        M.toSubmanifold ∧
      SignedSubmanifold.AgreeOn (Ioi (M.length - δ) ×ˢ univ) (M.comp N).toSubmanifold
        (N.toSubmanifold.translate M.length) := by
  obtain ⟨δ, hδ, hMN⟩ := M.exists_agreeOn N
  refine ⟨δ, hδ, fun q hq => ?_, fun q hq => ?_⟩
  · rcases le_or_gt q.1 M.length with h | h
    · simp [MooreBordism.comp, compSubmanifold, SignedSubmanifold.ofLocal, h, h.not_gt]
    · obtain ⟨h1, h2⟩ := hMN q ⟨⟨by linarith, hq.1⟩, trivial⟩
      simp only [MooreBordism.comp, compSubmanifold, SignedSubmanifold.ofLocal, mem_ofPred_eq,
        h.not_ge, false_and, h, true_and, false_or]
      exact ⟨(N.toSubmanifold.mem_translate _ q).symm.trans h1.symm,
        fun v a => (N.toSubmanifold.hasSign_translate _ q v a).symm.trans (h2 v a).symm⟩
  · rcases le_or_gt q.1 M.length with h | h
    · obtain ⟨h1, h2⟩ := hMN q ⟨⟨hq.1, by linarith⟩, trivial⟩
      simp only [MooreBordism.comp, compSubmanifold, SignedSubmanifold.ofLocal, mem_ofPred_eq, h,
        true_and, h.not_gt, false_and, or_false]
      exact ⟨h1, h2⟩
    · simp [MooreBordism.comp, compSubmanifold, SignedSubmanifold.ofLocal, h, h.not_ge,
        SignedSubmanifold.mem_translate, SignedSubmanifold.hasSign_translate]

end MooreBordism

namespace TwoBordism

variable {M M' : MooreBordism X Y} {N N' : MooreBordism Y Z}

/-- A profile for a horizontal composition: smooth, non-negative, and constant at the lengths of
the source and of the target outside an interval of heights. -/
def IsProfile (M M' : MooreBordism X Y) (ℓ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ℓ ∧ (∀ s, 0 ≤ ℓ s) ∧
    ∃ K, (∀ s, s ≤ -K → ℓ s = M.length) ∧ ∀ s, K ≤ s → ℓ s = M'.length

/-- A profile is smooth. -/
theorem IsProfile.contDiff {ℓ : ℝ → ℝ} (h : IsProfile M M' ℓ) : ContDiff ℝ ∞ ℓ := h.1

/-- A profile is non-negative. -/
theorem IsProfile.nonneg {ℓ : ℝ → ℝ} (h : IsProfile M M' ℓ) (s : ℝ) : 0 ≤ ℓ s := h.2.1 s

/-- Far enough down and up a profile is the length of the source and of the target. -/
theorem IsProfile.eventually_eq {ℓ : ℝ → ℝ} (h : IsProfile M M' ℓ) :
    ∃ K, (∀ s, s ≤ -K → ℓ s = M.length) ∧ ∀ s, K ≤ s → ℓ s = M'.length :=
  h.2.2

/-- `U` is a horizontal composite of `S` and `T`: for a profile `ℓ` and some `η > 0`, `S` is the
double cylinder on the middle object to the right of `t = ℓ s - η`, `T` sheared by `ℓ` is that
cylinder to the left of `t = ℓ s + η`, and `U` is `S` to the left of the second curve and the
sheared `T` to the right of the first. -/
def IsHorizComp (S : TwoBordism M M') (T : TwoBordism N N')
    (U : TwoBordism (M.comp N) (M'.comp N')) : Prop :=
  ∃ (ℓ : ℝ → ℝ) (hℓ : IsProfile M M' ℓ) (η : ℝ), 0 < η ∧
    SignedSubmanifold.AgreeOn (rightOfCurve fun s => ℓ s - η) S.toSubmanifold Y.sheet ∧
    SignedSubmanifold.AgreeOn (leftOfCurve fun s => ℓ s + η)
      (T.toSubmanifold.shear ℓ hℓ.contDiff) Y.sheet ∧
    SignedSubmanifold.AgreeOn (leftOfCurve fun s => ℓ s + η) U.toSubmanifold S.toSubmanifold ∧
    SignedSubmanifold.AgreeOn (rightOfCurve fun s => ℓ s - η) U.toSubmanifold
      (T.toSubmanifold.shear ℓ hℓ.contDiff)

theorem IsProfile.exists_bound {ℓ : ℝ → ℝ} (hℓ : IsProfile M M' ℓ) : ∃ D, ∀ s, ℓ s ≤ D := by
  obtain ⟨K, hl, hr⟩ := hℓ.eventually_eq
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -|K|) (b := |K|)).exists_bound_of_continuousOn
    hℓ.contDiff.continuous.continuousOn
  refine ⟨max C (max M.length M'.length), fun s => ?_⟩
  rcases le_or_gt s (-|K|) with h | h
  · rw [hl s (h.trans (neg_le_neg (le_abs_self K)))]
    exact (le_max_left _ _).trans (le_max_right _ _)
  rcases le_or_gt |K| s with h' | h'
  · rw [hr s ((le_abs_self K).trans h')]
    exact (le_max_right _ _).trans (le_max_right _ _)
  · exact ((le_abs_self _).trans (hC s ⟨h.le, h'.le⟩)).trans (le_max_left _ _)

/-- Near and to the left of the positive times, `T` sheared by a profile is a double cylinder. -/
theorem exists_leftOfCurve_shear (T : TwoBordism N N') :
    ∃ δ > 0, ∀ (ℓ : ℝ → ℝ) (hℓ : ContDiff ℝ ∞ ℓ),
      SignedSubmanifold.AgreeOn (leftOfCurve fun s => ℓ s + δ) (T.toSubmanifold.shear ℓ hℓ)
        Y.sheet := by
  obtain ⟨δ, hδ, h⟩ := T.exists_left
  refine ⟨δ, hδ, fun ℓ hℓ => ?_⟩
  rw [← SignedSubmanifold.shear_sheet Y hℓ]
  exact (SignedSubmanifold.AgreeOn.shear _ h hℓ).mono
    fun q (hq : q.2.1 < ℓ q.1 + δ) => ⟨trivial, show q.2.1 - ℓ q.1 < δ by linarith, trivial⟩

/-- Two 2-bordisms glued along a profile form a 2-bordism. -/
theorem exists_glue_profile (S : TwoBordism M M') (T : TwoBordism N N') {ℓ : ℝ → ℝ}
    (hℓ : IsProfile M M' ℓ) {η : ℝ} (hη : 0 < η)
    (hS : SignedSubmanifold.AgreeOn (rightOfCurve fun s => ℓ s - η) S.toSubmanifold Y.sheet)
    (hT : SignedSubmanifold.AgreeOn (leftOfCurve fun s => ℓ s + η)
      (T.toSubmanifold.shear ℓ hℓ.contDiff) Y.sheet) :
    ∃ U : TwoBordism (M.comp N) (M'.comp N'),
      SignedSubmanifold.AgreeOn (leftOfCurve fun s => ℓ s + η) U.toSubmanifold S.toSubmanifold ∧
      SignedSubmanifold.AgreeOn (rightOfCurve fun s => ℓ s - η) U.toSubmanifold
        (T.toSubmanifold.shear ℓ hℓ.contDiff) := by
  set A := S.toSubmanifold
  set B := T.toSubmanifold.shear ℓ hℓ.contDiff
  have hc := hℓ.contDiff.continuous
  set U₁ := leftOfCurve fun s => ℓ s + η
  set U₂ := rightOfCurve fun s => ℓ s - η
  have hAB : SignedSubmanifold.AgreeOn (U₁ ∩ U₂) A B :=
    (hS.mono inter_subset_right).trans (hT.mono inter_subset_left).symm
  set W := SignedSubmanifold.glue A B (isOpen_leftOfCurve (hc.add continuous_const))
    (isOpen_rightOfCurve (hc.sub continuous_const)) hAB
  have hWA : SignedSubmanifold.AgreeOn U₁ W A := fun q hq =>
    ⟨⟨fun h => h.elim And.left fun h => (hAB q ⟨hq, h.2⟩).1.2 h.1, fun h => Or.inl ⟨h, hq⟩⟩,
      fun v a => ⟨fun h => h.elim And.right fun h => ((hAB q ⟨hq, h.1⟩).2 v a).2 h.2,
        fun h => Or.inl ⟨hq, h⟩⟩⟩
  have hWB : SignedSubmanifold.AgreeOn U₂ W B := fun q hq =>
    ⟨⟨fun h => h.elim (fun h => (hAB q ⟨h.2, hq⟩).1.1 h.1) And.left, fun h => Or.inr ⟨h, hq⟩⟩,
      fun v a => ⟨fun h => h.elim (fun h => ((hAB q ⟨h.1, hq⟩).2 v a).1 h.2) And.right,
        fun h => Or.inr ⟨hq, h⟩⟩⟩
  have hcases : ∀ q : SurfaceAmbient, q ∈ U₁ ∨ q ∈ U₂ := fun q =>
    (lt_or_ge q.2.1 (ℓ q.1 + η)).imp id fun h => show ℓ q.1 - η < q.2.1 by linarith
  obtain ⟨K, hKl, hKr⟩ := hℓ.eventually_eq
  -- at very negative or positive heights the gluing is the cylinder on the composite
  have hend : ∀ {O : Set ℝ} {P : MooreBordism X Y} {Q : MooreBordism Y Z}, IsOpen O →
      (∀ s ∈ O, ℓ s = P.length) →
      SignedSubmanifold.AgreeOn (O ×ˢ univ) A P.toSubmanifold.cylinder →
      SignedSubmanifold.AgreeOn (O ×ˢ univ) T.toSubmanifold Q.toSubmanifold.cylinder →
      SignedSubmanifold.AgreeOn (O ×ˢ univ) W (P.comp Q).toSubmanifold.cylinder := by
    intro O P Q hO hℓO hA hTQ
    obtain ⟨δ, hδ, hl, hr⟩ := P.comp_agreeOn_left Q
    have hl' := hl.cylinder (isOpen_Iio.prod isOpen_univ)
    have hr' := hr.cylinder (isOpen_Ioi.prod isOpen_univ)
    have hB₁ : SignedSubmanifold.AgreeOn (O ×ˢ univ) B
        (Q.toSubmanifold.translate P.length).cylinder := by
      rw [← SignedSubmanifold.shear_cylinder_const]
      refine (T.toSubmanifold.agreeOn_shear_congr hℓ.contDiff contDiff_const
        (hO.prod isOpen_univ) fun q hq => hℓO q.1 hq.1).trans
        ((SignedSubmanifold.AgreeOn.shear _ hTQ contDiff_const).mono fun q hq => ?_)
      exact ⟨hq.1, trivial⟩
    intro q hq
    rcases lt_or_ge q.2.1 (P.length + min δ η) with h | h
    · have h1 : q ∈ U₁ := by
        show q.2.1 < ℓ q.1 + η
        rw [hℓO q.1 hq.1]
        linarith [min_le_right δ η]
      have e := ((hWA.mono inter_subset_left).trans (hA.mono inter_subset_right)) q ⟨h1, hq⟩
      have e' := hl' q ⟨trivial, show q.2.1 < P.length + δ by linarith [min_le_left δ η], trivial⟩
      exact ⟨e.1.trans e'.1.symm, fun v a => (e.2 v a).trans (e'.2 v a).symm⟩
    · have hpos : 0 < min δ η := lt_min hδ hη
      have h2 : q ∈ U₂ := by
        show ℓ q.1 - η < q.2.1
        rw [hℓO q.1 hq.1]
        linarith
      have e := ((hWB.mono inter_subset_left).trans (hB₁.mono inter_subset_right)) q ⟨h2, hq⟩
      have e' := hr' q ⟨trivial, show P.length - δ < q.2.1 by linarith, trivial⟩
      exact ⟨e.1.trans e'.1.symm, fun v a => (e.2 v a).trans (e'.2 v a).symm⟩
  obtain ⟨D, hD⟩ := hℓ.exists_bound
  refine ⟨⟨W, fun C hC => ?_, ?_, ?_, ?_, ?_⟩, hWA, hWB⟩
  · have hBc : IsCompact (B.carrier ∩ heightTime ⁻¹' C) := by
      have hℓc := hℓ.contDiff.continuous
      have he : B.carrier ∩ heightTime ⁻¹' C =
          (fun q : SurfaceAmbient => (q.1, (q.2.1 + ℓ q.1, q.2.2))) ''
            (T.toSubmanifold.carrier ∩
              heightTime ⁻¹' ((fun x : ℝ × ℝ => (x.1, x.2 - ℓ x.1)) '' C)) := by
        ext q
        constructor
        · rintro ⟨hq, hqC⟩
          exact ⟨(q.1, (q.2.1 - ℓ q.1, q.2.2)),
            ⟨(T.toSubmanifold.mem_shear hℓ.contDiff q).1 hq, _, hqC, rfl⟩, by simp⟩
        · rintro ⟨r, ⟨hr, x, hx, hxr⟩, rfl⟩
          refine ⟨(T.toSubmanifold.mem_shear hℓ.contDiff _).2 (by simpa using hr), ?_⟩
          have : heightTime (r.1, (r.2.1 + ℓ r.1, r.2.2)) = x := by
            simp only [heightTime, Prod.ext_iff] at hxr ⊢
            refine ⟨hxr.1.symm, ?_⟩
            rw [← hxr.1]
            linarith [hxr.2]
          rwa [mem_preimage, this]
      rw [he]
      exact (T.isCompact_inter _ (hC.image (by fun_prop))).image (by fun_prop)
    have he : W.carrier ∩ heightTime ⁻¹' C =
        (A.carrier ∩ heightTime ⁻¹' C ∩ {q | q.2.1 ≤ ℓ q.1}) ∪
          (B.carrier ∩ heightTime ⁻¹' C ∩ {q | ℓ q.1 ≤ q.2.1}) := by
      ext q
      constructor
      · rintro ⟨hq, hqC⟩
        rcases le_or_gt q.2.1 (ℓ q.1) with h | h
        · exact Or.inl ⟨⟨(hWA q (show q.2.1 < ℓ q.1 + η by linarith)).1.1 hq, hqC⟩, h⟩
        · exact Or.inr ⟨⟨(hWB q (show ℓ q.1 - η < q.2.1 by linarith)).1.1 hq, hqC⟩, h.le⟩
      · rintro (⟨⟨hq, hqC⟩, h⟩ | ⟨⟨hq, hqC⟩, h⟩)
        · exact ⟨(hWA q (show q.2.1 < ℓ q.1 + η by
            simp only [mem_ofPred_eq] at h; linarith)).1.2 hq, hqC⟩
        · exact ⟨(hWB q (show ℓ q.1 - η < q.2.1 by
            simp only [mem_ofPred_eq] at h; linarith)).1.2 hq, hqC⟩
    rw [he]
    exact ((S.isCompact_inter C hC).inter_right
      (isClosed_le (continuous_fst.comp continuous_snd) (hc.comp continuous_fst))).union
      (hBc.inter_right
        (isClosed_le (hc.comp continuous_fst) (continuous_fst.comp continuous_snd)))
  · obtain ⟨a, ha⟩ := S.exists_bottom
    obtain ⟨a', ha'⟩ := T.exists_bottom
    refine ⟨min (-K) (min a a'), hend isOpen_Iio
      (fun s hs => hKl s ((mem_Iio.1 hs).le.trans (min_le_left _ _))) (ha.mono ?_) (ha'.mono ?_)⟩
    · exact prod_mono (Iio_subset_Iio ((min_le_right _ _).trans (min_le_left _ _))) le_rfl
    · exact prod_mono (Iio_subset_Iio ((min_le_right _ _).trans (min_le_right _ _))) le_rfl
  · obtain ⟨b, hb⟩ := S.exists_top
    obtain ⟨b', hb'⟩ := T.exists_top
    refine ⟨max K (max b b'), hend isOpen_Ioi
      (fun s hs => hKr s ((le_max_left _ _).trans (mem_Ioi.1 hs).le)) (hb.mono ?_) (hb'.mono ?_)⟩
    · exact prod_mono (Ioi_subset_Ioi ((le_max_left _ _).trans (le_max_right _ _))) le_rfl
    · exact prod_mono (Ioi_subset_Ioi ((le_max_right _ _).trans (le_max_right _ _))) le_rfl
  · obtain ⟨δ, hδ, h⟩ := S.exists_left
    refine ⟨min δ η, lt_min hδ hη, ?_⟩
    intro q hq
    have hq' : q.2.1 < min δ η := hq.2.1
    have h1 : q ∈ U₁ := show q.2.1 < ℓ q.1 + η by
      linarith [hℓ.nonneg q.1, min_le_right δ η]
    have e := h q ⟨trivial, hq'.trans_le (min_le_left _ _), trivial⟩
    exact ⟨(hWA q h1).1.trans e.1, fun v a => ((hWA q h1).2 v a).trans (e.2 v a)⟩
  · obtain ⟨R, h⟩ := T.exists_right
    refine ⟨max D (R + D), ?_⟩
    intro q hq
    have hq' : max D (R + D) < q.2.1 := hq.2.1
    have h2 : q ∈ U₂ := show ℓ q.1 - η < q.2.1 by
      linarith [hD q.1, le_max_left D (R + D)]
    have hB := SignedSubmanifold.AgreeOn.shear _ h hℓ.contDiff
    rw [SignedSubmanifold.shear_sheet] at hB
    have e := hB q ⟨trivial, show R < q.2.1 - ℓ q.1 by
      linarith [hD q.1, le_max_right D (R + D)], trivial⟩
    exact ⟨(hWB q h2).1.trans e.1, fun v a => ((hWB q h2).2 v a).trans (e.2 v a)⟩

/-- A 2-bordism is a double cylinder to the right of every curve that is high enough over a long
enough interval of heights and not below the lengths of the ends outside it. -/
theorem exists_adapted_bound (S : TwoBordism M M') : ∃ η B₀ D₀, 0 < η ∧ η ≤ 1 ∧ 0 ≤ B₀ ∧
    M.length ≤ D₀ ∧ M'.length ≤ D₀ ∧
    ∀ B, B₀ ≤ B → ∀ k : ℝ → ℝ, (∀ s ∈ Icc (-B) B, D₀ ≤ k s) →
      (∀ s, s ≤ -B → M.length ≤ k s) → (∀ s, B ≤ s → M'.length ≤ k s) →
      SignedSubmanifold.AgreeOn (rightOfCurve fun s => k s - η) S.toSubmanifold Y.sheet := by
  obtain ⟨a, ha⟩ := S.exists_bottom
  obtain ⟨b, hb⟩ := S.exists_top
  obtain ⟨R, hR⟩ := S.exists_right
  obtain ⟨δ₁, hδ₁, -, hM⟩ := M.exists_collar
  obtain ⟨δ₂, hδ₂, -, hM'⟩ := M'.exists_collar
  refine ⟨min 1 (min δ₁ δ₂), max (max (-a) b) 0, max (max M.length M'.length) (R + 1),
    lt_min one_pos (lt_min hδ₁ hδ₂), min_le_left _ _, le_max_right _ _,
    (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
    fun B hB k hk hkL hkR q hq => ?_⟩
  have hB' : -a ≤ B ∧ b ≤ B :=
    ⟨((le_max_left _ _).trans (le_max_left _ _)).trans hB,
      ((le_max_right _ _).trans (le_max_left _ _)).trans hB⟩
  have hq' : k q.1 - min 1 (min δ₁ δ₂) < q.2.1 := hq
  have hη₁ := (min_le_right 1 (min δ₁ δ₂)).trans (min_le_left δ₁ δ₂)
  have hη₂ := (min_le_right 1 (min δ₁ δ₂)).trans (min_le_right δ₁ δ₂)
  rcases lt_or_ge R q.2.1 with h | hqR
  · exact hR q ⟨trivial, h, trivial⟩
  rcases lt_or_ge q.1 (-B) with h | hqa
  · have e := ha q ⟨show q.1 < a by linarith, trivial⟩
    have e' := hM.cylinder (isOpen_Ioi.prod isOpen_univ) q ⟨trivial,
      show M.length - δ₁ < q.2.1 by linarith [hkL q.1 h.le], trivial⟩
    exact ⟨e.1.trans e'.1, fun v c => (e.2 v c).trans (e'.2 v c)⟩
  rcases lt_or_ge B q.1 with h | hqb
  · have e := hb q ⟨show b < q.1 by linarith, trivial⟩
    have e' := hM'.cylinder (isOpen_Ioi.prod isOpen_univ) q ⟨trivial,
      show M'.length - δ₂ < q.2.1 by linarith [hkR q.1 h.le], trivial⟩
    exact ⟨e.1.trans e'.1, fun v c => (e.2 v c).trans (e'.2 v c)⟩
  · linarith [hk q.1 ⟨hqa, hqb⟩, min_le_left 1 (min δ₁ δ₂),
      le_max_right (max M.length M'.length) (R + 1)]

/-- Profiles with a plateau of any height not below the two lengths exist. -/
theorem exists_plateau_profile {B D : ℝ} (hB : 0 ≤ B) (hL : M.length ≤ D) (hL' : M'.length ≤ D) :
    ∃ k, IsProfile M M' k ∧ (∀ s ∈ Icc (-B) B, k s = D) ∧
      (∀ s, s ≤ -B → M.length ≤ k s) ∧ ∀ s, B ≤ s → M'.length ≤ k s := by
  obtain ⟨k, hk, hkl, hkr, hkm, hkL, hkR, -⟩ :=
    exists_smoothProfile (a := -B) (b := B) (by linarith) hL hL'
  refine ⟨k, ⟨hk, fun s => ?_, B + 1, fun s hs => hkl s (by linarith), hkr⟩, hkm, hkL, hkR⟩
  rcases le_or_gt s (-B) with h | h
  · exact M.length_nonneg.trans (hkL s h)
  rcases le_or_gt B s with h' | h'
  · exact M'.length_nonneg.trans (hkR s h')
  · rw [hkm s ⟨h.le, h'.le⟩]
    exact M.length_nonneg.trans hL

/-- Horizontal composites exist. -/
theorem exists_isHorizComp (S : TwoBordism M M') (T : TwoBordism N N') :
    ∃ U, IsHorizComp S T U := by
  obtain ⟨η, B₀, D₀, hη, -, hB₀, hL, hL', hp⟩ := S.exists_adapted_bound
  obtain ⟨k, hk, hkm, hkL, hkR⟩ := exists_plateau_profile hB₀ hL hL'
  have hS := hp B₀ le_rfl k (fun s hs => (hkm s hs).ge) hkL hkR
  obtain ⟨δ, hδ, hδT⟩ := T.exists_leftOfCurve_shear
  have hS' := hS.mono (U' := rightOfCurve fun s => k s - min η δ)
    fun q (hq : k q.1 - min η δ < q.2.1) => show k q.1 - η < q.2.1 by linarith [min_le_left η δ]
  have hT := (hδT k hk.contDiff).mono (U' := leftOfCurve fun s => k s + min η δ)
    fun q (hq : q.2.1 < k q.1 + min η δ) => show q.2.1 < k q.1 + δ by linarith [min_le_right η δ]
  obtain ⟨U, h₁, h₂⟩ := exists_glue_profile S T hk (lt_min hη hδ) hS' hT
  exact ⟨U, k, hk, _, lt_min hη hδ, hS', hT, h₁, h₂⟩

variable {S S' : TwoBordism M M'} {T T' : TwoBordism N N'}
  {U U' : TwoBordism (M.comp N) (M'.comp N')}

/-- A horizontal composite is determined by its profile. -/
theorem eq_of_profile {ℓ : ℝ → ℝ} {η η' : ℝ} (hη : 0 < η) (hη' : 0 < η')
    {A A' B B' C : SignedSubmanifold ε 2 SurfaceAmbient}
    (hB : SignedSubmanifold.AgreeOn (rightOfCurve fun s => ℓ s - η) B C)
    (hB₁ : SignedSubmanifold.AgreeOn (rightOfCurve fun s => ℓ s - η') B C)
    (hB' : SignedSubmanifold.AgreeOn (leftOfCurve fun s => ℓ s + η) B' C)
    (hB₁' : SignedSubmanifold.AgreeOn (leftOfCurve fun s => ℓ s + η') B' C)
    (h₁ : SignedSubmanifold.AgreeOn (leftOfCurve fun s => ℓ s + η) A B)
    (h₂ : SignedSubmanifold.AgreeOn (rightOfCurve fun s => ℓ s - η) A B')
    (h₁' : SignedSubmanifold.AgreeOn (leftOfCurve fun s => ℓ s + η') A' B)
    (h₂' : SignedSubmanifold.AgreeOn (rightOfCurve fun s => ℓ s - η') A' B') :
    A = A' := by
  refine SignedSubmanifold.eq_of_agreeOn_univ fun q _ => ?_
  rcases lt_or_ge q.2.1 (ℓ q.1 + η) with h | h
  · rcases lt_or_ge q.2.1 (ℓ q.1 + η') with h' | h'
    · exact ((h₁.mono inter_subset_left).trans (h₁'.mono inter_subset_right).symm) q ⟨h, h'⟩
    · exact (((h₁.mono inter_subset_left).trans (hB₁.mono inter_subset_right)).trans
        ((hB'.mono inter_subset_left).symm.trans (h₂'.mono inter_subset_right).symm)) q
          ⟨h, show ℓ q.1 - η' < q.2.1 by linarith⟩
  · have h0 : ℓ q.1 - η < q.2.1 := by linarith
    rcases lt_or_ge q.2.1 (ℓ q.1 + η') with h' | h'
    · exact (((h₂.mono inter_subset_left).trans (hB₁'.mono inter_subset_right)).trans
        ((hB.mono inter_subset_left).symm.trans (h₁'.mono inter_subset_right).symm)) q ⟨h0, h'⟩
    · exact ((h₂.mono inter_subset_left).trans (h₂'.mono inter_subset_right).symm) q
        ⟨h0, show ℓ q.1 - η' < q.2.1 by linarith⟩

/-- Composites along profiles `ℓ ≤ ℓ'` are equivalent, by a slide in time. -/
theorem isEquivalent_of_profile_le {ℓ ℓ' : ℝ → ℝ} (hℓ : IsProfile M M' ℓ)
    (hℓ' : IsProfile M M' ℓ') (hle : ∀ s, ℓ s ≤ ℓ' s) {η η' : ℝ} (hη : 0 < η) (hη' : 0 < η')
    (hS : SignedSubmanifold.AgreeOn (rightOfCurve fun s => ℓ s - η) S.toSubmanifold Y.sheet)
    (hT : SignedSubmanifold.AgreeOn (leftOfCurve fun s => ℓ s + η)
      (T.toSubmanifold.shear ℓ hℓ.contDiff) Y.sheet)
    (hT' : SignedSubmanifold.AgreeOn (leftOfCurve fun s => ℓ' s + η')
      (T.toSubmanifold.shear ℓ' hℓ'.contDiff) Y.sheet)
    (h₁ : SignedSubmanifold.AgreeOn (leftOfCurve fun s => ℓ s + η) U.toSubmanifold S.toSubmanifold)
    (h₂ : SignedSubmanifold.AgreeOn (rightOfCurve fun s => ℓ s - η) U.toSubmanifold
      (T.toSubmanifold.shear ℓ hℓ.contDiff))
    (h₁' : SignedSubmanifold.AgreeOn (leftOfCurve fun s => ℓ' s + η') U'.toSubmanifold
      S.toSubmanifold)
    (h₂' : SignedSubmanifold.AgreeOn (rightOfCurve fun s => ℓ' s - η') U'.toSubmanifold
      (T.toSubmanifold.shear ℓ' hℓ'.contDiff)) :
    IsEquivalent U U' := by
  obtain ⟨D, hD⟩ := hℓ'.exists_bound
  obtain ⟨K, hKl, hKr⟩ := hℓ.eventually_eq
  obtain ⟨K', hKl', hKr'⟩ := hℓ'.eventually_eq
  obtain ⟨RT, hright⟩ := T.exists_right
  have hD0 : 0 ≤ D := (hℓ'.nonneg 0).trans (hD 0)
  set δ := fun s => ℓ' s - ℓ s
  have hδ : ContDiff ℝ ∞ δ := hℓ'.contDiff.sub hℓ.contDiff
  have hδ0 : ∀ s, 0 ≤ δ s := fun s => sub_nonneg.2 (hle s)
  have hδD : ∀ s, δ s ≤ D := fun s => by simp only [δ]; linarith [hℓ.nonneg s, hD s]
  set a := fun s => ℓ s - η / 2
  set R := max RT 0 + D + η + 1
  have hR : 0 ≤ max RT 0 ∧ RT ≤ max RT 0 := ⟨le_max_right _ _, le_max_left _ _⟩
  obtain ⟨θ, R', hθ, hθ', hfst, hfix, hlow, hmove, hhigh, hslope, hbd⟩ :=
    exists_planeSlide hδ (a := a) (R := R) (hℓ.contDiff.sub contDiff_const) hδ0 hδD
      (half_pos hη) fun s => by simp only [a, R]; linarith [hD s, hle s]
  have hsymm1 : ∀ x, (θ.symm x).1 = x.1 := fun x => by
    conv_rhs => rw [← θ.apply_symm_apply x, hfst]
  have hdet : ∀ x, 0 < planeJacobianDet θ.symm x := fun x => by
    have h10 : (fderiv ℝ θ.symm x (1, 0)).1 = 1 ∧ (fderiv ℝ θ.symm x (0, 1)).1 = 0 := by
      have h1 := (hθ'.differentiable (by simp) x).hasFDerivAt.fst
      have h2 : HasFDerivAt (fun z => (θ.symm z).1) (ContinuousLinearMap.fst ℝ ℝ ℝ) x := by
        simp only [hsymm1]
        exact hasFDerivAt_fst
      exact ⟨DFunLike.congr_fun (h1.unique h2) (1, 0), DFunLike.congr_fun (h1.unique h2) (0, 1)⟩
    simpa [planeJacobianDet, h10.1, h10.2] using hslope x
  set e := planeProd BordismAmbient θ
  have he : ContDiff ℝ ∞ e := contDiff_planeProd hθ
  have he' : ContDiff ℝ ∞ e.symm := contDiff_planeProd_symm hθ'
  have hesymm : ∀ q, e.symm q = (q.1, ((θ.symm (q.1, q.2.1)).2, q.2.2)) := fun q => by
    simp [e, planeProd_symm, planeProd_apply, hsymm1]
  have hback : ∀ q : SurfaceAmbient, (θ.symm (q.1, q.2.1)).2 ≤ q.2.1 ∧
      q.2.1 ≤ (θ.symm (q.1, q.2.1)).2 + δ q.1 := fun q => by
    simpa [hsymm1] using hbd (θ.symm (q.1, q.2.1))
  have hlow' : ∀ q : SurfaceAmbient,
      q.2.1 ≤ a q.1 ∨ (θ.symm (q.1, q.2.1)).2 ≤ a q.1 → e.symm q = q := by
    intro q h
    have : θ.symm (q.1, q.2.1) = (q.1, q.2.1) := by
      rcases h with h | h
      · rw [θ.symm_apply_eq, hlow _ h]
      · conv_rhs => rw [← θ.apply_symm_apply (q.1, q.2.1), hlow _ (by rwa [hsymm1])]
    simp [hesymm, this]
  have hsheet : ∀ W : BordismPoints ε, W.sheet.transport e he he' = W.sheet := fun W =>
    SignedSubmanifold.transport_planeProd_sheet _ hθ hθ' hdet
  set V := U.toSubmanifold.transport e he he'
  have hV₁ : SignedSubmanifold.AgreeOn (leftOfCurve a) V S.toSubmanifold :=
    (SignedSubmanifold.agreeOn_transport_self he he' _
      (isOpen_leftOfCurve ((hℓ.contDiff.sub contDiff_const).continuous))
      fun q hq => hlow' q (Or.inl (le_of_lt hq))).trans
      (h₁.mono fun q hq => by simp only [leftOfCurve, mem_ofPred_eq] at hq ⊢; linarith)
  have hV₂ : (T.toSubmanifold.shear ℓ hℓ.contDiff).transport e he he' =
      T.toSubmanifold.shear ℓ' hℓ'.contDiff := by
    refine SignedSubmanifold.eq_of_agreeOn_univ fun q _ => ?_
    rcases lt_or_ge q.2.1 (ℓ' q.1 + min η η') with h | hqη
    · have hA := hT.transport e he he'
      rw [hsheet] at hA
      refine ((hA.mono inter_subset_left).trans (hT'.mono inter_subset_right).symm) q ⟨?_, ?_⟩
      · show (e.symm q).2.1 < ℓ (e.symm q).1 + η
        rw [hesymm]
        by_contra hc
        have hp : ℓ q.1 + η ≤ (θ.symm (q.1, q.2.1)).2 := not_lt.1 hc
        rcases le_or_gt (θ.symm (q.1, q.2.1)).2 R with hp' | hp'
        · have := hmove _ (by simp only [a, hsymm1]; linarith) hp'
          rw [θ.apply_symm_apply, hsymm1] at this
          have := congrArg Prod.snd this
          simp only [δ] at this
          linarith [min_le_left η η']
        · linarith [(hback q).1, hD q.1, min_le_left η η']
      · show q.2.1 < ℓ' q.1 + η'
        linarith [min_le_right η η']
    rcases lt_or_ge RT (q.2.1 - ℓ' q.1) with h | hqT
    · have hA := SignedSubmanifold.AgreeOn.shear _ hright hℓ.contDiff
      rw [SignedSubmanifold.shear_sheet] at hA
      have hA' := hA.transport e he he'
      rw [hsheet] at hA'
      have hB := SignedSubmanifold.AgreeOn.shear _ hright hℓ'.contDiff
      rw [SignedSubmanifold.shear_sheet] at hB
      refine ((hA'.mono inter_subset_left).trans (hB.mono inter_subset_right).symm) q
        ⟨⟨trivial, ?_, trivial⟩, ⟨trivial, h, trivial⟩⟩
      show RT < (e.symm q).2.1 - ℓ (e.symm q).1
      rw [hesymm]
      have := (hback q).2
      simp only [δ] at this
      linarith
    · set O : Set SurfaceAmbient := rightOfCurve ℓ' ∩ {r | r.2.1 < R}
      have hO : IsOpen O := (isOpen_rightOfCurve hℓ'.contDiff.continuous).inter
        (isOpen_lt (continuous_fst.comp continuous_snd) continuous_const)
      have hcomp : SignedSubmanifold.AgreeOn O
          ((T.toSubmanifold.shear ℓ hℓ.contDiff).transport e he he')
          (T.toSubmanifold.shear ℓ' hℓ'.contDiff) := by
        refine T.toSubmanifold.agreeOn_transport_shear _ _ e he he' hO fun r hr => ?_
        have hr₁ : ℓ' r.1 < r.2.1 := hr.1
        have hr₂ : r.2.1 < R := hr.2
        have hr₃ := hδ0 r.1
        simp only [δ] at hr₃
        have hs : θ.symm (r.1, r.2.1) = (r.1, r.2.1 - δ r.1) := by
          rw [θ.symm_apply_eq, hmove _ (by simp only [a, δ]; linarith)
            (by simp only [δ]; linarith)]
          simp
        simp only [hesymm, hs, δ]
        ring_nf
      refine hcomp q ⟨?_, ?_⟩
      · show ℓ' q.1 < q.2.1
        linarith [lt_min hη hη']
      · show q.2.1 < R
        simp only [R]
        linarith [hD q.1]
  have hV₂' : SignedSubmanifold.AgreeOn (rightOfCurve fun s => ℓ s - η) V
      (T.toSubmanifold.shear ℓ' hℓ'.contDiff) := by
    refine hV₂ ▸ (h₂.transport e he he').mono fun q hq => ?_
    show ℓ (e.symm q).1 - η < (e.symm q).2.1
    rw [hesymm]
    by_contra hc
    have hp : (θ.symm (q.1, q.2.1)).2 ≤ ℓ q.1 - η := not_lt.1 hc
    have hfixq := hlow' q (Or.inr (by simp only [a]; linarith))
    rw [hesymm] at hfixq
    have := congrArg (fun r : SurfaceAmbient => r.2.1) hfixq
    simp only [rightOfCurve, mem_ofPred_eq] at hq
    simp only at this
    linarith
  have hVU : V = U'.toSubmanifold := by
    refine SignedSubmanifold.eq_of_agreeOn_univ fun q _ => ?_
    have hTl : ∀ q : SurfaceAmbient, q.2.1 < ℓ q.1 + η →
        q ∈ leftOfCurve (fun s => ℓ' s + η) := fun q hq =>
      show q.2.1 < ℓ' q.1 + η by linarith [hle q.1]
    rcases lt_or_ge (ℓ q.1 - η) q.2.1 with h | h
    · rcases lt_or_ge q.2.1 (ℓ' q.1 + η') with h' | h'
      · rcases lt_or_ge (ℓ' q.1 - η') q.2.1 with h'' | h''
        · exact ((hV₂'.mono inter_subset_left).trans (h₂'.mono inter_subset_right).symm) q ⟨h, h''⟩
        · exact (((hV₂'.mono inter_subset_left).trans (hT'.mono inter_subset_right)).trans
            ((hS.mono inter_subset_left).symm.trans (h₁'.mono inter_subset_right).symm)) q ⟨h, h'⟩
      · exact ((hV₂'.mono inter_subset_left).trans (h₂'.mono inter_subset_right).symm) q
          ⟨h, show ℓ' q.1 - η' < q.2.1 by linarith⟩
    · have ha : q ∈ leftOfCurve a := show q.2.1 < ℓ q.1 - η / 2 by linarith
      have h' : q ∈ leftOfCurve fun s => ℓ' s + η' := show q.2.1 < ℓ' q.1 + η' by
        linarith [hle q.1]
      exact ((hV₁.mono inter_subset_left).trans (h₁'.mono inter_subset_right).symm) q ⟨ha, h'⟩
  refine ⟨max (max |K| |K'|) (max |R'| (D + η)), ?_⟩
  rw [← hVU]
  refine SignedSubmanifold.isDiffeomorphicRel_transport he he' _ fun q hq => ?_
  have hθq : θ (q.1, q.2.1) = (q.1, q.2.1) := by
    have hm₁ : |K| ≤ max (max |K| |K'|) (max |R'| (D + η)) :=
      (le_max_left _ _).trans (le_max_left _ _)
    have hm₂ : |K'| ≤ max (max |K| |K'|) (max |R'| (D + η)) :=
      (le_max_right _ _).trans (le_max_left _ _)
    have hm₃ : |R'| ≤ max (max |K| |K'|) (max |R'| (D + η)) :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hm₄ : D + η ≤ max (max |K| |K'|) (max |R'| (D + η)) :=
      (le_max_right _ _).trans (le_max_right _ _)
    rcases hq with h | h
    · refine hfix _ (sub_eq_zero.2 ?_)
      rcases le_total 0 q.1 with h0 | h0
      · rw [abs_of_nonneg h0] at h
        rw [hKr _ (by linarith [le_abs_self K]), hKr' _ (by linarith [le_abs_self K'])]
      · rw [abs_of_nonpos h0] at h
        rw [hKl _ (by linarith [le_abs_self K]), hKl' _ (by linarith [le_abs_self K'])]
    · rcases le_total 0 q.2.1 with h0 | h0
      · rw [abs_of_nonneg h0] at h
        exact hhigh _ (by simp only; linarith [le_abs_self R'])
      · rw [abs_of_nonpos h0] at h
        exact hlow _ (by simp only [a]; linarith [hℓ.nonneg q.1])
  simp [e, planeProd_apply, hθq]

/-- Any two horizontal composites of a pair are equivalent. -/
theorem IsHorizComp.isEquivalent_of_same (h : IsHorizComp S T U) (h' : IsHorizComp S T U') :
    IsEquivalent U U' := by
  obtain ⟨ℓ, hℓ, η, hη, hS, hT, h₁, h₂⟩ := h
  obtain ⟨ℓ', hℓ', η', hη', hS', hT', h₁', h₂'⟩ := h'
  obtain ⟨δ, hδ, hδT⟩ := T.exists_leftOfCurve_shear
  obtain ⟨K, hKl, hKr⟩ := hℓ.eventually_eq
  obtain ⟨K', hKl', hKr'⟩ := hℓ'.eventually_eq
  obtain ⟨D, hD⟩ := hℓ.exists_bound
  obtain ⟨D', hD'⟩ := hℓ'.exists_bound
  obtain ⟨ζ₀, B₀, D₀, hζ₀, -, hB₀, hL, hL', hp⟩ := S.exists_adapted_bound
  obtain ⟨k, hkK, hkm, hkL, hkR⟩ := exists_plateau_profile (B := max B₀ (max |K| |K'|))
    (D := max D₀ (max D D')) (hB₀.trans (le_max_left _ _)) (hL.trans (le_max_left _ _))
    (hL'.trans (le_max_left _ _))
  have hS₀ := hp (max B₀ (max |K| |K'|)) (le_max_left _ _) k
    (fun s hs => (le_max_left D₀ (max D D')).trans (hkm s hs).ge) hkL hkR
  set B := max B₀ (max |K| |K'|)
  have hBK : |K| ≤ B ∧ |K'| ≤ B :=
    ⟨(le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hle : ∀ s, ℓ s ≤ k s ∧ ℓ' s ≤ k s := fun s => by
    rcases le_or_gt s (-B) with h | h
    · rw [hKl s (by linarith [le_abs_self K]), hKl' s (by linarith [le_abs_self K'])]
      exact ⟨hkL s h, hkL s h⟩
    rcases le_or_gt B s with h' | h'
    · rw [hKr s (by linarith [le_abs_self K]), hKr' s (by linarith [le_abs_self K'])]
      exact ⟨hkR s h', hkR s h'⟩
    · rw [hkm s ⟨h.le, h'.le⟩]
      exact ⟨(hD s).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (hD' s).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  set ζ := min ζ₀ δ
  have hζ : 0 < ζ := lt_min hζ₀ hδ
  have hSk := hS₀.mono (U' := rightOfCurve fun s => k s - ζ)
    fun q (hq : k q.1 - ζ < q.2.1) => show k q.1 - ζ₀ < q.2.1 by linarith [min_le_left ζ₀ δ]
  have hTk := (hδT k hkK.contDiff).mono (U' := leftOfCurve fun s => k s + ζ)
    fun q (hq : q.2.1 < k q.1 + ζ) => show q.2.1 < k q.1 + δ by linarith [min_le_right ζ₀ δ]
  obtain ⟨W, hW₁, hW₂⟩ := exists_glue_profile S T hkK hζ hSk hTk
  exact isEquivalent_equivalence.trans
    (isEquivalent_of_profile_le hℓ hkK (fun s => (hle s).1) hη hζ hS hT hTk h₁ h₂ hW₁ hW₂)
    (isEquivalent_equivalence.symm
      (isEquivalent_of_profile_le hℓ' hkK (fun s => (hle s).2) hη' hζ hS' hT' hTk h₁' h₂'
        hW₁ hW₂))

/-- Horizontal composites of equivalent pairs are equivalent. -/
theorem IsHorizComp.isEquivalent (h : IsHorizComp S T U) (h' : IsHorizComp S' T' U')
    (hS : IsEquivalent S S') (hT : IsEquivalent T T') : IsEquivalent U U' := by
  obtain ⟨R, hSS⟩ := hS
  obtain ⟨R', hTT⟩ := hT
  obtain ⟨η₁, B₁, D₁, hη₁, hη₁1, hB₁, hL₁, hL₁', hp₁⟩ := S.exists_adapted_bound
  obtain ⟨η₂, B₂, D₂, hη₂, -, -, -, -, hp₂⟩ := S'.exists_adapted_bound
  obtain ⟨δ₁, hδ₁, hδT⟩ := T.exists_leftOfCurve_shear
  obtain ⟨δ₂, hδ₂, hδT'⟩ := T'.exists_leftOfCurve_shear
  set B := max (max B₁ B₂) (max R R')
  have hB : B₁ ≤ B ∧ B₂ ≤ B ∧ R ≤ B ∧ R' ≤ B :=
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  set H := max R' 0 + 1
  have hH : 1 ≤ H ∧ R' + 1 ≤ H :=
    ⟨by simp only [H]; linarith [le_max_right R' 0], by simp only [H]; linarith [le_max_left R' 0]⟩
  set D := max (max D₁ D₂) (R + 1) + H
  have hD : D₁ + H ≤ D ∧ D₂ + H ≤ D ∧ R + 1 + H ≤ D := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [D] <;>
      linarith [le_max_left (max D₁ D₂) (R + 1), le_max_right (max D₁ D₂) (R + 1),
        le_max_left D₁ D₂, le_max_right D₁ D₂]
  obtain ⟨k, hk, hkm, hkL, hkR⟩ := exists_plateau_profile (M := M) (M' := M') (B := B + 1) (D := D)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨χ, hχ, hχl, hχr, hχm, hχL, hχR, hχD⟩ :=
    exists_smoothProfile (L := 0) (L' := 0) (a := -B) (b := B) (D := H) (by linarith) (by linarith)
      (by linarith)
  set c := fun s => k s - χ s
  have hcL : ∀ s, s ≤ -B → M.length ≤ c s := fun s hs => by
    rcases le_or_gt s (-B - 1) with h | h
    · simp only [c, hχl s h, sub_zero]
      exact hkL s (by linarith)
    · simp only [c, hkm s ⟨by linarith, by linarith⟩]
      linarith [hχD s]
  have hcR : ∀ s, B ≤ s → M'.length ≤ c s := fun s hs => by
    rcases le_or_gt (B + 1) s with h | h
    · simp only [c, hχr s h, sub_zero]
      exact hkR s h
    · simp only [c, hkm s ⟨by linarith, by linarith⟩]
      linarith [hχD s]
  have hcm : ∀ s ∈ Icc (-B) B, c s = D - H := fun s hs => by
    simp only [c, hkm s ⟨by linarith [hs.1], by linarith [hs.2]⟩, hχm s hs]
  have hχ0 : ∀ s, c s ≤ k s := fun s => by
    simp only [c, sub_le_self_iff]
    rcases le_or_gt s (-B) with h | h
    · exact hχL s h
    rcases le_or_gt B s with h' | h'
    · exact hχR s h'
    · rw [hχm s ⟨h.le, h'.le⟩]
      linarith
  set η := min (min η₁ η₂) (min δ₁ δ₂)
  have hη : 0 < η := lt_min (lt_min hη₁ hη₂) (lt_min hδ₁ hδ₂)
  have hη' : η ≤ η₁ ∧ η ≤ η₂ ∧ η ≤ δ₁ ∧ η ≤ δ₂ :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hSc : SignedSubmanifold.AgreeOn (rightOfCurve fun s => c s - η) S.toSubmanifold Y.sheet :=
    (hp₁ B hB.1 c (fun s hs => by rw [hcm s hs]; linarith) hcL hcR).mono
      fun q (hq : c q.1 - η < q.2.1) => show c q.1 - η₁ < q.2.1 by linarith
  have hSc' : SignedSubmanifold.AgreeOn (rightOfCurve fun s => c s - η) S'.toSubmanifold Y.sheet :=
    (hp₂ B hB.2.1 c (fun s hs => by rw [hcm s hs]; linarith) hcL hcR).mono
      fun q (hq : c q.1 - η < q.2.1) => show c q.1 - η₂ < q.2.1 by linarith
  have hmono : rightOfCurve (fun s => k s - η) ⊆ rightOfCurve fun s => c s - η :=
    fun q (hq : k q.1 - η < q.2.1) => show c q.1 - η < q.2.1 by linarith [hχ0 q.1]
  have hTk := (hδT k hk.contDiff).mono (U' := leftOfCurve fun s => k s + η)
    fun q (hq : q.2.1 < k q.1 + η) => show q.2.1 < k q.1 + δ₁ by linarith
  have hTk' := (hδT' k hk.contDiff).mono (U' := leftOfCurve fun s => k s + η)
    fun q (hq : q.2.1 < k q.1 + η) => show q.2.1 < k q.1 + δ₂ by linarith
  obtain ⟨W, hW₁, hW₂⟩ := exists_glue_profile S T hk hη (hSc.mono hmono) hTk
  obtain ⟨W', hW₁', hW₂'⟩ := exists_glue_profile S' T' hk hη (hSc'.mono hmono) hTk'
  refine isEquivalent_equivalence.trans
    (h.isEquivalent_of_same ⟨k, hk, η, hη, hSc.mono hmono, hTk, hW₁, hW₂⟩)
    (isEquivalent_equivalence.trans ?_
      (IsHorizComp.isEquivalent_of_same ⟨k, hk, η, hη, hSc'.mono hmono, hTk', hW₁', hW₂'⟩ h'))
  have hπ : Continuous fun q : SurfaceAmbient => q.2.1 - c q.1 :=
    (continuous_fst.comp continuous_snd).sub
      ((hk.contDiff.continuous.sub hχ.continuous).comp continuous_fst)
  have hleft : {q : SurfaceAmbient | q.2.1 - c q.1 < η} ⊆ leftOfCurve fun s => k s + η :=
    fun q (hq : q.2.1 - c q.1 < η) => show q.2.1 < k q.1 + η by linarith [hχ0 q.1]
  -- right of the seam a composite is the sheared second surface
  have hright : ∀ {P : TwoBordism M M'} {Q : TwoBordism N N'}
      {V : TwoBordism (M.comp N) (M'.comp N')},
      SignedSubmanifold.AgreeOn (rightOfCurve fun s => c s - η) P.toSubmanifold Y.sheet →
      SignedSubmanifold.AgreeOn (leftOfCurve fun s => k s + η)
        (Q.toSubmanifold.shear k hk.contDiff) Y.sheet →
      SignedSubmanifold.AgreeOn (leftOfCurve fun s => k s + η) V.toSubmanifold P.toSubmanifold →
      SignedSubmanifold.AgreeOn (rightOfCurve fun s => k s - η) V.toSubmanifold
        (Q.toSubmanifold.shear k hk.contDiff) →
      SignedSubmanifold.AgreeOn {q : SurfaceAmbient | -η < q.2.1 - c q.1} V.toSubmanifold
        (Q.toSubmanifold.shear k hk.contDiff) := by
    intro P Q V hP hQ hV₁ hV₂ q hq
    rcases lt_or_ge (k q.1 - η) q.2.1 with h | h
    · exact hV₂ q h
    · exact (((hV₁.mono inter_subset_left).trans (hP.mono inter_subset_right)).trans
        (hQ.mono inter_subset_left).symm) q
          ⟨show q.2.1 < k q.1 + η by linarith,
            show c q.1 - η < q.2.1 by simp only [mem_ofPred_eq] at hq; linarith⟩
  obtain ⟨Dk, hDk⟩ := hk.exists_bound
  refine ⟨max R (R' + Dk), SignedSubmanifold.IsDiffeomorphicRel.of_cut hπ (neg_lt_self hη)
    (hW₁.mono hleft) (hW₁'.mono hleft) (hright hSc hTk hW₁ hW₂) (hright hSc' hTk' hW₁' hW₂')
    (hSS.mono ?_) ((hTT.transport _ _).mono ?_)⟩
  · rintro q (hq | hq)
    · exact exterior_anti (le_max_left _ _) hq
    · simp only [mem_ofPred_eq] at hq
      by_cases hs : q.1 ∈ Icc (-B) B
      · rw [hcm _ hs] at hq
        exact Or.inr ((show R < q.2.1 by linarith).trans_le (le_abs_self _))
      · refine Or.inl ?_
        rcases not_and_or.1 hs with h | h
        · linarith [neg_le_abs q.1]
        · linarith [le_abs_self q.1]
  · rintro q hq
    show R' < |q.1| ∨ R' < |q.2.1 - k q.1|
    rcases hq with (hq | hq) | hq
    · exact Or.inl (lt_of_le_of_lt (by linarith [le_max_right R (R' + Dk), hk.nonneg 0, hDk 0]) hq)
    · refine Or.inr ?_
      have := abs_sub_abs_le_abs_sub q.2.1 (k q.1)
      rw [abs_of_nonneg (hk.nonneg q.1)] at this
      linarith [le_max_right R (R' + Dk), hDk q.1]
    · simp only [mem_ofPred_eq] at hq
      by_cases hs : q.1 ∈ Icc (-B) B
      · rw [hcm _ hs] at hq
        have hk' : k q.1 = D := hkm _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
        refine Or.inr (lt_of_lt_of_le ?_ (neg_le_abs _))
        rw [hk']
        linarith
      · refine Or.inl ?_
        rcases not_and_or.1 hs with h | h
        · linarith [neg_le_abs q.1]
        · linarith [le_abs_self q.1]

end TwoBordism

/-- Horizontal composition of 2-morphisms: the class of a horizontal composite of representatives.

-/
def TwoCell.hcomp {M M' : MooreBordism X Y} {N N' : MooreBordism Y Z} (x : TwoCell M M')
    (y : TwoCell N N') : TwoCell (M.comp N) (M'.comp N') :=
  TwoCell.mk (TwoBordism.exists_isHorizComp x.exists_rep.choose y.exists_rep.choose).choose

/-- Horizontal composition is computed by any composite of any representatives. -/
theorem TwoCell.hcomp_mk {M M' : MooreBordism X Y} {N N' : MooreBordism Y Z}
    {S : TwoBordism M M'} {T : TwoBordism N N'} {U : TwoBordism (M.comp N) (M'.comp N')}
    (h : S.IsHorizComp T U) : (TwoCell.mk S).hcomp (TwoCell.mk T) = TwoCell.mk U :=
  TwoCell.mk_eq_mk_iff.2 (TwoBordism.IsHorizComp.isEquivalent
    (TwoBordism.exists_isHorizComp _ _).choose_spec h
    (TwoCell.mk_eq_mk_iff.1 (TwoCell.mk S).exists_rep.choose_spec)
    (TwoCell.mk_eq_mk_iff.1 (TwoCell.mk T).exists_rep.choose_spec))

end Canon
