import Canon.Other.Proofs.Lemmas.TQFT.Extended.BordismCurves
import Canon.Other.Proofs.TQFT.Extended.BordismDiffeo

/-!
# Bordisms with matching curves are diffeomorphic

If the curves of two bordisms correspond, with changes of time that identify the same times and
signs that agree at one time on each, the map sending a point to the point of the corresponding
time on the corresponding curve is a diffeomorphism.

## Main results

* `SignedSubmanifold.hasSign_of_hasSign_curve`: the sign along a regular curve is constant.
* `MooreBordism.CurveMatch.toFun`, `MooreBordism.CurveMatch.isSignedMap_toFun`: the matched map.
* `MooreBordism.CurveMatch.symm`: the match read backwards.
* `MooreBordism.CurveMatch.toDiffeo`: a match which shifts the end lines is a diffeomorphism.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace Canon

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ε : Type*} [InvolutiveNeg ε]

namespace SignedSubmanifold

/-- The velocity of a regular curve in a one-dimensional submanifold is a tangent frame. -/
theorem isTangentFrame_velocity {S : Set V} {ρ : ℝ → V} (hρ : Differentiable ℝ ρ)
    (hρS : ∀ t, ρ t ∈ S) (hρd : ∀ t, deriv ρ t ≠ 0) (t : ℝ) :
    IsTangentFrame S (ρ t) (fun _ : Fin 1 ↦ deriv ρ t) := by
  refine ⟨hρS t, linearIndependent_unique_iff.2 (hρd t), fun _ ↦ Submodule.subset_span ?_⟩
  have hmaps : MapsTo ρ univ S := fun x _ ↦ hρS x
  have h := tangentConeAt_mono hmaps.image_subset
    ((hρ t).hasDerivAt.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone
      (show (1 : ℝ) ∈ tangentConeAt ℝ univ t by rw [tangentConeAt_univ]; trivial))
  simpa using h

/-- The sign of the velocity of a regular curve is constant. -/
theorem hasSign_of_hasSign_curve (M : SignedSubmanifold ε 1 V) {ρ : ℝ → V}
    (hρ : ContDiff ℝ ∞ ρ) (hρS : ∀ t, ρ t ∈ M.carrier) (hρd : ∀ t, deriv ρ t ≠ 0) {s : ℝ} {a : ε}
    (h : M.HasSign (ρ s) (fun _ ↦ deriv ρ s) a) (t : ℝ) :
    M.HasSign (ρ t) (fun _ ↦ deriv ρ t) a := by
  have hframe := isTangentFrame_velocity (hρ.differentiable (by simp)) hρS hρd
  have hopen : ∀ b, IsOpen {x | M.HasSign (ρ x) (fun _ ↦ deriv ρ x) b} := fun b ↦
    isOpen_iff_mem_nhds.2 fun x hx ↦ by
      have ht : Tendsto (fun y ↦ (ρ y, fun _ : Fin 1 ↦ deriv ρ y)) (𝓝 x)
          (𝓝[{z : V × (Fin 1 → V) | IsTangentFrame M.carrier z.1 z.2}]
            (ρ x, fun _ : Fin 1 ↦ deriv ρ x)) :=
        tendsto_nhdsWithin_iff.2 ⟨(hρ.continuous.prodMk
          (continuous_pi fun _ ↦ hρ.continuous_deriv (by simp))).continuousAt,
          Eventually.of_forall hframe⟩
      exact ht.eventually (M.eventually_hasSign hx)
  have hclosed : IsClosed {x | M.HasSign (ρ x) (fun _ ↦ deriv ρ x) a} := by
    refine ⟨?_⟩
    have he : {x | M.HasSign (ρ x) (fun _ ↦ deriv ρ x) a}ᶜ =
        ⋃ b ∈ ({a}ᶜ : Set ε), {x | M.HasSign (ρ x) (fun _ ↦ deriv ρ x) b} := by
      ext x
      simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, mem_singleton_iff, exists_prop]
      refine ⟨fun hx ↦ ?_, fun ⟨b, hb, hxb⟩ hx ↦ hb (hasSign_unique hxb hx)⟩
      obtain ⟨b, hb, -⟩ := M.existsUnique_hasSign (hframe x)
      exact ⟨b, fun e ↦ hx (e ▸ hb), hb⟩
    exact he ▸ isOpen_biUnion fun b _ ↦ hopen b
  have := IsClopen.eq_univ ⟨hclosed, hopen a⟩ ⟨s, h⟩
  have ht : t ∈ {x | M.HasSign (ρ x) (fun _ ↦ deriv ρ x) a} := by rw [this]; trivial
  exact ht

end SignedSubmanifold

/-- A surjective change of time with velocity nowhere zero has a smooth inverse. -/
theorem exists_inverse_time {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (hd : ∀ t, deriv α t ≠ 0)
    (hs : Surjective α) : ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ LeftInverse β α ∧ RightInverse β α ∧
      ∀ t, deriv β (α t) = (deriv α t)⁻¹ := by
  have hi : Injective α := fun a b hab ↦ by
    by_contra hne
    rcases Ne.lt_or_gt hne with h | h
    · obtain ⟨c, -, hc⟩ := exists_deriv_eq_zero h hα.continuous.continuousOn hab
      exact hd c hc
    · obtain ⟨c, -, hc⟩ := exists_deriv_eq_zero h hα.continuous.continuousOn hab.symm
      exact hd c hc
  obtain ⟨β, hl, hr⟩ := bijective_iff_has_inverse.1 ⟨hi, hs⟩
  have hloc : ∀ t, ContDiffAt ℝ ∞ β (α t) := fun t ↦ by
    have hf := (hα.differentiable (by simp) t).hasDerivAt.hasFDerivAt_equiv (hd t)
    set e := hα.contDiffAt.toOpenPartialHomeomorph α hf (by simp)
    have he : ⇑e = α := hα.contDiffAt.toOpenPartialHomeomorph_coe hf (by simp)
    have hmem : α t ∈ e.target :=
      congrFun he t ▸ e.map_source (hα.contDiffAt.mem_toOpenPartialHomeomorph_source hf (by simp))
    refine (e.contDiffAt_symm_deriv (hd (e.symm (α t))) hmem
      (he ▸ (hα.differentiable (by simp) _).hasDerivAt)
      (he ▸ hα.contDiffAt)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds hmem] with z hz
    have := e.right_inv hz
    rw [he] at this
    conv_lhs => rw [← this, hl]
  have hβ : ContDiff ℝ ∞ β := contDiff_iff_contDiffAt.2 fun y ↦ hr y ▸ hloc (β y)
  refine ⟨β, hβ, hl, hr, fun t ↦ ?_⟩
  have h1 : HasDerivAt (β ∘ α) (deriv β (α t) * deriv α t) t :=
    (hβ.differentiable (by simp) _).hasDerivAt.comp t (hα.differentiable (by simp) t).hasDerivAt
  rw [hl.comp_eq_id] at h1
  exact eq_inv_of_mul_eq_one_left (h1.unique (hasDerivAt_id t))

/-- Scaling both of two signed lines by one factor keeps their signs equal. -/
theorem SignedSubmanifold.exists_hasSign_smul {V' : Type*} [NormedAddCommGroup V']
    [NormedSpace ℝ V'] (M : SignedSubmanifold ε 1 V) (N : SignedSubmanifold ε 1 V') {p : V}
    {q : V'} {v : V} {w : V'} {k : ℝ} (hk : k ≠ 0) {a : ε} (hv : M.HasSign p (fun _ ↦ v) a)
    (hw : N.HasSign q (fun _ ↦ w) a) :
    ∃ b, M.HasSign p (fun _ ↦ k • v) b ∧ N.HasSign q (fun _ ↦ k • w) b := by
  set A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ k
  have hA : A.det = k := by simp [A]
  have e₁ : frameComb A (fun _ ↦ v) = fun _ ↦ k • v := by
    funext i; simp [A, frameComb, Fin.fin_one_eq_zero i]
  have e₂ : frameComb A (fun _ ↦ w) = fun _ ↦ k • w := by
    funext i; simp [A, frameComb, Fin.fin_one_eq_zero i]
  rcases hk.lt_or_gt with h | h
  · exact ⟨-a, e₁ ▸ M.hasSign_of_det_neg hv (hA.symm ▸ h), e₂ ▸ N.hasSign_of_det_neg hw
        (hA.symm ▸ h)⟩
  · exact ⟨a, e₁ ▸ M.hasSign_of_det_pos hv (hA.symm ▸ h), e₂ ▸ N.hasSign_of_det_pos hw
        (hA.symm ▸ h)⟩

variable {X Y X' Y' : BordismPoints ε}

namespace MooreBordism

/-- Corresponding curves of two bordisms, with a change of time for each pair. -/
structure CurveMatch (M : MooreBordism X Y) (N : MooreBordism X' Y') (ι : Type*) where
  /-- The curves of `M`. -/
  source : ι → ℝ → ℝ × BordismAmbient
  /-- The curves of `N`. -/
  target : ι → ℝ → ℝ × BordismAmbient
  /-- The changes of time. -/
  time : ι → ℝ → ℝ
  isCurve_source : ∀ i, M.IsCurve (source i)
  isCurve_target : ∀ i, N.IsCurve (target i)
  contDiff_time : ∀ i, ContDiff ℝ ∞ (time i)
  deriv_time_ne_zero : ∀ i t, deriv (time i) t ≠ 0
  surjective_time : ∀ i, Surjective (time i)
  exists_source : ∀ p ∈ M.toSubmanifold.carrier, ∃ i t, source i t = p
  exists_target : ∀ q ∈ N.toSubmanifold.carrier, ∃ i t, target i t = q
  eq_iff : ∀ i j s t, source i s = source j t ↔ target i (time i s) = target j (time j t)
  exists_sign : ∀ i, ∃ t a, M.toSubmanifold.HasSign (source i t) (fun _ ↦ deriv (source i) t) a ∧
    N.toSubmanifold.HasSign (target i (time i t))
      (fun _ ↦ deriv (fun x ↦ target i (time i x)) t) a

namespace CurveMatch

variable {M : MooreBordism X Y} {N : MooreBordism X' Y'} {ι : Type*}

open Classical in
/-- The matched map: the point at time `t` of a curve goes to the point at the changed time of
the corresponding curve. -/
def toFun (m : CurveMatch M N ι) (p : ℝ × BordismAmbient) : ℝ × BordismAmbient :=
  if h : ∃ i t, m.source i t = p then m.target h.choose (m.time h.choose h.choose_spec.choose)
  else p

/-- The matched map takes corresponding points to each other. -/
theorem toFun_source (m : CurveMatch M N ι) (i : ι) (t : ℝ) :
    m.toFun (m.source i t) = m.target i (m.time i t) := by
  have h : ∃ j s, m.source j s = m.source i t := ⟨i, t, rfl⟩
  rw [toFun, dif_pos h]
  exact (m.eq_iff _ _ _ _).1 h.choose_spec.choose_spec

/-- The matched map is smooth on the curve. -/
theorem contDiffWithinAt_toFun (m : CurveMatch M N ι) (i : ι) (t : ℝ) :
    ContDiffWithinAt ℝ ∞ m.toFun M.toSubmanifold.carrier (m.source i t) := by
  obtain ⟨U, τ, hU, htU, hτ, hτt, hinv⟩ := IsUnitCurve.exists_local_inverse
    (M.toSubmanifold.isSubmanifold.image_equiv timeSpaceEquiv) (m.isCurve_source i) t one_pos
  have hg : ContDiffAt ℝ ∞ (fun q ↦ m.target i (m.time i (τ (timeSpaceEquiv q)))) (m.source i t) :=
    (((m.isCurve_target i).contDiff.comp (m.contDiff_time i)).contDiffAt).comp _
      (((hτ.contDiffAt (hU.mem_nhds htU)) :
        ContDiffAt ℝ ∞ τ (timeSpaceEquiv (m.source i t))).comp (m.source i t)
          timeSpaceEquiv.contDiff.contDiffAt)
  refine hg.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((hU.preimage timeSpaceEquiv.continuous).mem_nhds htU)] with q hq hqU
    have := (hinv _ ⟨mem_image_of_mem _ hq, hqU⟩).2
    conv_lhs => rw [← timeSpaceEquiv.injective this]
    exact m.toFun_source i _
  · rw [toFun_source]
    exact congrArg _ (congrArg _ hτt.symm)

/-- The velocity of a curve is not zero. -/
theorem deriv_source_ne_zero {L : MooreBordism X Y} {γ : ℝ → ℝ × BordismAmbient}
    (hγ : L.IsCurve γ) (t : ℝ) : deriv γ t ≠ 0 := fun h0 ↦ by
  have he : HasDerivAt (timeSpaceEquiv ∘ γ) (timeSpaceEquiv (deriv γ t)) t :=
    timeSpaceEquiv.hasFDerivAt.comp_hasDerivAt t
      (hγ.contDiff.differentiable (by simp) t).hasDerivAt
  have hn := IsUnitCurve.norm_deriv hγ t (mem_univ t)
  rw [he.deriv, h0, map_zero, norm_zero] at hn
  exact zero_ne_one hn

/-- The matched map is signed. -/
theorem isSignedMap_toFun (m : CurveMatch M N ι) :
    SignedSubmanifold.IsSignedMap m.toFun M.toSubmanifold N.toSubmanifold := by
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p v a hv ↦ ?_⟩
  · obtain ⟨i, t, rfl⟩ := m.exists_source p hp
    rw [toFun_source]
    exact (m.isCurve_target i).mem _
  · obtain ⟨i, t, rfl⟩ := m.exists_source p hp
    exact (m.contDiffWithinAt_toFun i t)
  · obtain ⟨i, t, rfl⟩ := m.exists_source p (M.toSubmanifold.isTangentFrame hv).1
    set γ := m.source i
    set ρ := fun x ↦ m.target i (m.time i x)
    have hγd : ∀ x, HasDerivAt γ (deriv γ x) x := fun x ↦
      ((m.isCurve_source i).contDiff.differentiable (by simp) x).hasDerivAt
    have hρd : ∀ x, HasDerivAt ρ (deriv (m.time i) x • deriv (m.target i) (m.time i x)) x :=
      fun x ↦ ((m.isCurve_target i).contDiff.differentiable (by simp) _).hasDerivAt.scomp x
        ((m.contDiff_time i).differentiable (by simp) x).hasDerivAt
    have hd : fderivWithin ℝ m.toFun M.toSubmanifold.carrier (γ t) (deriv γ t) = deriv ρ t := by
      have h1 := ((m.contDiffWithinAt_toFun i t).differentiableWithinAt (by simp)).hasFDerivWithinAt
        |>.comp_hasDerivAt t (hγd t) (Eventually.of_forall (m.isCurve_source i).mem)
      exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun x ↦
        (m.toFun_source i x).symm)).deriv.symm
    obtain ⟨s, b, hb, hb'⟩ := m.exists_sign i
    have hbM := M.toSubmanifold.hasSign_of_hasSign_curve (m.isCurve_source i).contDiff
      (m.isCurve_source i).mem (deriv_source_ne_zero (m.isCurve_source i)) hb t
    have hbN := N.toSubmanifold.hasSign_of_hasSign_curve
      ((m.isCurve_target i).contDiff.comp (m.contDiff_time i))
      (fun x ↦ (m.isCurve_target i).mem _) (fun x ↦ by
        rw [show deriv (m.target i ∘ m.time i) x = _ from (hρd x).deriv]
        exact smul_ne_zero (m.deriv_time_ne_zero i x) (deriv_source_ne_zero (m.isCurve_target i) _))
      hb' t
    obtain ⟨A, hA, rfl⟩ := M.toSubmanifold.isSubmanifold.exists_frameComb
      (M.toSubmanifold.isTangentFrame hbM) (M.toSubmanifold.isTangentFrame hv)
    have he : fderivWithin ℝ m.toFun M.toSubmanifold.carrier (γ t) ∘
        frameComb A (fun _ ↦ deriv γ t) = frameComb A (fun _ ↦ deriv ρ t) := by
      rw [← hd]
      exact map_frameComb (fderivWithin ℝ m.toFun M.toSubmanifold.carrier (γ t)).toLinearMap A _
    rw [he, m.toFun_source i t]
    rcases hA.lt_or_gt with hA | hA
    · rw [SignedSubmanifold.hasSign_unique hv (M.toSubmanifold.hasSign_of_det_neg hbM hA)]
      exact N.toSubmanifold.hasSign_of_det_neg hbN hA
    · rw [SignedSubmanifold.hasSign_unique hv (M.toSubmanifold.hasSign_of_det_pos hbM hA)]
      exact N.toSubmanifold.hasSign_of_det_pos hbN hA

/-- The inverse changes of time. -/
def timeInv (m : CurveMatch M N ι) (i : ι) : ℝ → ℝ :=
  (exists_inverse_time (m.contDiff_time i) (m.deriv_time_ne_zero i) (m.surjective_time i)).choose

/-- The inverse changes of time are smooth, inverse, and have inverse velocities. -/
theorem timeInv_spec (m : CurveMatch M N ι) (i : ι) :
    ContDiff ℝ ∞ (m.timeInv i) ∧ LeftInverse (m.timeInv i) (m.time i) ∧
      RightInverse (m.timeInv i) (m.time i) ∧
      ∀ t, deriv (m.timeInv i) (m.time i t) = (deriv (m.time i) t)⁻¹ :=
  (exists_inverse_time (m.contDiff_time i) (m.deriv_time_ne_zero i)
    (m.surjective_time i)).choose_spec

/-- The match read backwards. -/
@[simps source target time]
protected def symm (m : CurveMatch M N ι) : CurveMatch N M ι where
  source := m.target
  target := m.source
  time := m.timeInv
  isCurve_source := m.isCurve_target
  isCurve_target := m.isCurve_source
  contDiff_time i := (m.timeInv_spec i).1
  deriv_time_ne_zero i t := by
    obtain ⟨s, rfl⟩ := m.surjective_time i t
    rw [(m.timeInv_spec i).2.2.2]
    exact inv_ne_zero (m.deriv_time_ne_zero i s)
  surjective_time i := (m.timeInv_spec i).2.1.surjective
  exists_source := m.exists_target
  exists_target := m.exists_source
  eq_iff i j s t := by
    rw [m.eq_iff, (m.timeInv_spec i).2.2.1 s, (m.timeInv_spec j).2.2.1 t]
  exists_sign i := by
    obtain ⟨t, a, hM, hN⟩ := m.exists_sign i
    have hd : HasDerivAt (m.time i) (deriv (m.time i) t) t :=
      ((m.contDiff_time i).differentiable (by simp) t).hasDerivAt
    have hρ : HasDerivAt (fun x ↦ m.target i (m.time i x))
        (deriv (m.time i) t • deriv (m.target i) (m.time i t)) t :=
      ((m.isCurve_target i).contDiff.differentiable (by simp) _).hasDerivAt.scomp t hd
    obtain ⟨b, hM', hN'⟩ := SignedSubmanifold.exists_hasSign_smul M.toSubmanifold N.toSubmanifold
      (inv_ne_zero (m.deriv_time_ne_zero i t)) hM hN
    rw [hρ.deriv, inv_smul_smul₀ (m.deriv_time_ne_zero i t)] at hN'
    refine ⟨m.time i t, b, hN', ?_⟩
    have hσ : HasDerivAt (fun x ↦ m.source i (m.timeInv i x))
        ((deriv (m.time i) t)⁻¹ • deriv (m.source i) t) (m.time i t) := by
      have h1 := ((m.isCurve_source i).contDiff.differentiable (by simp)
        (m.timeInv i (m.time i t))).hasDerivAt.scomp (m.time i t)
          ((m.timeInv_spec i).1.differentiable (by simp) (m.time i t)).hasDerivAt
      rwa [(m.timeInv_spec i).2.2.2 t, (m.timeInv_spec i).2.1 t] at h1
    rw [hσ.deriv, (m.timeInv_spec i).2.1 t]
    exact hM'

/-- The map of the match read backwards undoes the matched map. -/
theorem toFun_symm_toFun (m : CurveMatch M N ι) :
    LeftInvOn m.symm.toFun m.toFun M.toSubmanifold.carrier := fun p hp ↦ by
  obtain ⟨i, t, rfl⟩ := m.exists_source p hp
  rw [m.toFun_source]
  exact (m.symm.toFun_source i _).trans (congrArg _ ((m.timeInv_spec i).2.1 t))

/-- The matched map undoes the map of the match read backwards. -/
theorem toFun_toFun_symm (m : CurveMatch M N ι) :
    LeftInvOn m.toFun m.symm.toFun N.toSubmanifold.carrier := fun q hq ↦ by
  obtain ⟨i, s, rfl⟩ := m.exists_target q hq
  obtain ⟨t, rfl⟩ := m.surjective_time i s
  rw [show m.symm.toFun (m.target i (m.time i t)) = m.source i t from
    (m.symm.toFun_source i _).trans (congrArg _ ((m.timeInv_spec i).2.1 t)), m.toFun_source]

/-- A match whose maps shift the end lines is a diffeomorphism. -/
@[simps]
def toDiffeo (m : CurveMatch M N ι)
    (h : IsShiftAtEnds Prod.fst (1, 0) m.toFun M.toSubmanifold.carrier)
    (h' : IsShiftAtEnds Prod.fst (1, 0) m.symm.toFun N.toSubmanifold.carrier) :
    MooreBordism.Diffeo M N where
  toFun := m.toFun
  invFun := m.symm.toFun
  isSignedMap_toFun := m.isSignedMap_toFun
  isSignedMap_invFun := m.symm.isSignedMap_toFun
  left_inv := m.toFun_symm_toFun
  right_inv := m.toFun_toFun_symm
  shift_toFun := h
  shift_invFun := h'

end CurveMatch

end MooreBordism

end Canon
