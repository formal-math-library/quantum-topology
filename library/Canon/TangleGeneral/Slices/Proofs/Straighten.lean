import Canon.Lemmas.Tangle.Higher.AffineFamily
import Canon.Lemmas.TangleGeneral.SmoothPreimage
import Canon.Lemmas.TangleGeneral.TimeChange
import Canon.TangleGeneral.Slices.Proofs.RegularPoint
import Canon.TangleGeneral.Slices.Proofs.SlicedLabels

/-!
# Straightening framed tangles without critical points of the last time

A framed family without critical points of the last time is pulled back along affine changes of
that time with rates in the unit interval.  Its normal planes are the shrunk ones, and they are
joined to the base plane by the track of shrinking followed by the old framing.

## Main definitions

* `TangleGeneral.Slices.timeChangeTang`: the pulled back framed family.

## Main results

* `TangleGeneral.Slices.timeChangeTang_framing`: its framing is the straightened path.
-/

open Set ContinuousLinearMap HigherBord HigherTangle
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Slices

variable {r e n d l : ℕ}

/-- Shrinking the last coordinate by a factor. -/
def lastShrinkMap (r d : ℕ) (ρ : ℝ) :
    EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1)) :=
  ContinuousLinearMap.id ℝ _ - (1 - ρ) • (innerSL ℝ (lastVec r d)).smulRight (lastVec r d)

/-- The shrinking map subtracts a multiple of the last vector. -/
theorem lastShrinkMap_apply (ρ : ℝ) (x : EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1))) :
    lastShrinkMap r d ρ x = x - ((1 - ρ) * x (Sum.inr (Fin.last d))) • lastVec r d := by
  rw [← inner_lastVec x]
  simp [lastShrinkMap, smul_smul]

/-- Vectors without last coordinate do not move. -/
theorem lastShrinkMap_of_last_eq_zero (ρ : ℝ) {x : EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1))}
    (h : x (Sum.inr (Fin.last d)) = 0) : lastShrinkMap r d ρ x = x := by
  simp [lastShrinkMap_apply, h]

/-- The plane of a shrunk tangle is the image of the plane under the adjoint of shrinking. -/
theorem toSubmodule_shrinkPlane {c : ℕ} (P : RegularPlane c (lastVec r d)) (ρ : unitInterval) :
    (shrinkPlane (P, ρ)).toSubmodule =
      P.1.toSubmodule.map (adjoint (lastShrinkMap r d ρ) : _ →ₗ[ℝ] _) := by
  rw [← Submodule.orthogonal_orthogonal P.1.toSubmodule, ← orthogonal_comap,
    ← Submodule.orthogonal_orthogonal (shrinkPlane (P, ρ)).toSubmodule]
  congr 1
  ext x
  rw [mem_orthogonal_shrinkPlane]
  exact (lastShrinkMap_apply (ρ : ℝ) x).symm ▸ Iff.rfl

/-- The change `t ↦ ρ * t + c` of the last coordinate. -/
def fibreTimeChange (r d : ℕ) (ρ c : ℝ) (v : EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1))) :
    EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1)) :=
  lastShrinkMap r d ρ v + c • lastVec r d

/-- The derivative of a change of time on a fibre is the shrinking map. -/
theorem hasFDerivAt_fibreTimeChange (ρ c : ℝ) (v : EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1))) :
    HasFDerivAt (fibreTimeChange r d ρ c) (lastShrinkMap r d ρ) v :=
  (lastShrinkMap r d ρ).hasFDerivAt.add_const _

/-- A change of time on a fibre is smooth. -/
theorem contDiff_fibreTimeChange (ρ c : ℝ) : ContDiff ℝ ∞ (fibreTimeChange r d ρ c) :=
  (lastShrinkMap r d ρ).contDiff.add contDiff_const

/-- The fibres of a pullback along a change of the last time. -/
theorem fibre_timeChange (R C : ExtSimplex l → ℝ) (M : Set (Total r (d + 1) l))
    (s : ExtSimplex l) :
    fibre (Total.timeChange R C ⁻¹' M) s =
      fibreTimeChange r d (R s) (C s) ⁻¹' fibre M s := by
  ext v
  have h : Total.timeChange R C ((fun i => v (Sum.inl i), fun j => v (Sum.inr j), s) :
      Total r (d + 1) l) = ((fun i => fibreTimeChange r d (R s) (C s) v (Sum.inl i)),
        (fun j => fibreTimeChange r d (R s) (C s) v (Sum.inr j)), s) := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext (Fin.lastCases ?_ fun j => ?_)) rfl)
    · simp [Total.timeChange, fibreTimeChange, lastShrinkMap_apply, lastVec]
    · simp [Total.timeChange, fibreTimeChange, lastShrinkMap_apply, lastVec]
      ring
    · simp [Total.timeChange, fibreTimeChange, lastShrinkMap_apply, lastVec,
        Fin.castSucc_ne_last]
  change Total.timeChange R C _ ∈ M ↔ _
  rw [h]
  rfl

section Straighten

variable {k : Fin (e + n + 1) → ℕ} (σ : TangSimplex r e (n + 1) k l)
  (hσ : IsRegular σ.toPBordSimplex)
include hσ

/-- The framing paths of a family without critical points, as regular paths. -/
def regularPaths : C({q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + (n + 1))) × ExtSimplex l //
      q.1 ∈ fibre σ.M q.2},
    RegularPaths (lastVec r (e + n)) (basePoint r e (n + 1))) where
  toFun q := ⟨(⟨(σ.framing q.1.2).toFun ⟨q.1.1, q.2⟩ 0,
        IsRegular.toFun_zero_apply_ne (σ := σ) hσ _ _⟩,
      ContinuousMap.curry ⟨_, σ.continuous_framing⟩ q), rfl,
    Subtype.ext (IsStarProjection.ext ((σ.framing q.1.2).toFun _ 1).2.1
      (basePoint r e (n + 1)).2.1 (((σ.framing q.1.2).map_one ⟨q.1.1, q.2⟩).trans
        (Submodule.range_starProjection (basePlane r e (n + 1))).symm))⟩
  continuous_toFun := Continuous.subtype_mk ((Continuous.subtype_mk
    (σ.continuous_framing.comp (continuous_id.prodMk continuous_const)) _).prodMk
      (ContinuousMap.curry ⟨_, σ.continuous_framing⟩).continuous) _

omit hσ in
/-- A change of the last time is transverse to a regular fibre at every rate. -/
theorem range_lastShrinkMap_sup (hσ : IsRegular σ.toPBordSimplex) (ρ : ℝ)
    (s : ExtSimplex l) {w : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n + 1))} (hw : w ∈ fibre σ.M s) :
    LinearMap.range (lastShrinkMap r (e + n) ρ).toLinearMap ⊔
      tangentSpace (fibre σ.M s) w = ⊤ := by
  have he : euclid r (e + n + 1) ((fun i => w (Sum.inl i)), fun j => w (Sum.inr j)) = w := by
    ext (i | j) <;> rfl
  have := range_sup_tangentSpace_fibre σ
    (x := ((fun i => w (Sum.inl i)), (fun j => w (Sum.inr j)), s)) hw (hσ _ hw)
    (L := (lastShrinkMap r (e + n) ρ).toLinearMap)
    fun u hu => ⟨u, lastShrinkMap_of_last_eq_zero ρ hu⟩
  rwa [he] at this

variable (ρ : ExtSimplex l → unitInterval) (C : ExtSimplex l → ℝ) (J : ∀ i, IntSimplex (k i) l)

/-- The preimage of a fibre under the change of the last time is framed by the straightened
paths. -/
def timeChangeFraming (s : ExtSimplex l) :
    Framing (StableFraming.self (EuclideanSpace ℝ (Fin r ⊕ Fin (e + (n + 1))))) (r + e)
      (fibreTimeChange r (e + n) (ρ s) (C s) ⁻¹' fibre σ.M s) (basePlane r e (n + 1)) where
  isSubmanifold v hv := exists_isLocalEquationAt_preimage (contDiff_fibreTimeChange _ _) hv
    ((σ.framing s).isSubmanifold _ hv) (by
      rw [(hasFDerivAt_fibreTimeChange _ _ _).fderiv]
      exact range_lastShrinkMap_sup σ hσ _ s hv)
  toFun v t := straightPath _ _
    ((unitInterval.symm (ρ s), regularPaths σ hσ
      ⟨(fibreTimeChange r (e + n) (ρ s) (C s) v, s), v.2⟩), t)
  continuous_toFun := by
    refine (straightPath _ _).continuous.comp (((continuous_const.prodMk
      ((regularPaths σ hσ).continuous.comp (Continuous.subtype_mk
        ((((contDiff_fibreTimeChange _ _).continuous.comp continuous_subtype_val).comp
          continuous_fst).prodMk continuous_const) _))).prodMk continuous_snd))
  map_zero v := by
    rw [straightPath_start, unitInterval.symm_symm]
    refine (toSubmodule_shrinkPlane _ _).trans ?_
    refine Eq.trans ?_ (gaussPlane_preimage (contDiff_fibreTimeChange _ _) v.2
      ((σ.framing s).isSubmanifold _ v.2) ?_).symm
    · rw [(hasFDerivAt_fibreTimeChange _ _ _).fderiv]
      exact congrArg _ ((σ.framing s).map_zero ⟨_, v.2⟩)
    · rw [(hasFDerivAt_fibreTimeChange _ _ _).fderiv]
      exact range_lastShrinkMap_sup σ hσ _ s v.2
  map_one v := by
    rw [straightPath_end]
    exact Submodule.range_starProjection _

variable (h : IsTimeChangeInto (d := e + n) (fun s => (ρ s : ℝ)) C σ.I J)

/-- The fibres of the pulled back family. -/
theorem fibre_timeChangeSimplex (s : ExtSimplex l) :
    fibre (timeChangeSimplex (d := e + n) σ.toPBordSimplex hσ _ C J h).M s =
      fibreTimeChange r (e + n) (ρ s) (C s) ⁻¹' fibre σ.M s ∩
        {v | (fun j => v (Sum.inr j), s) ∈ boxFamily J} := by
  rw [← fibre_timeChange (fun s => (ρ s : ℝ)) C]
  rfl

/-- **A framed family without critical points of the last time pulled back along a change of that
time.** -/
def timeChangeTang : TangSimplex r e (n + 1) k l where
  toPBordSimplex := timeChangeSimplex (d := e + n) σ.toPBordSimplex hσ _ C J h
  framing s := Framing.ofEuclidean
    (fun v hv => by
      have hE := fibre_timeChangeSimplex σ hσ ρ C J h s
      rw [hE] at hv ⊢
      exact ((timeChangeFraming σ hσ ρ C s).restrict
        (isOpen_setOf_mem_boxFamily r J s)).exists_isLocalEquation v hv)
    (fun x t => straightPath (lastVec r (e + n)) (basePoint r e (n + 1))
      ((unitInterval.symm (ρ s), regularPaths σ hσ
        ⟨(fibreTimeChange r (e + n) (ρ s) (C s) x, s),
          ((fibre_timeChangeSimplex σ hσ ρ C J h s).subset x.2).1⟩), t))
    ((straightPath _ _).continuous.comp (((continuous_const.prodMk
      ((regularPaths σ hσ).continuous.comp (Continuous.subtype_mk
        ((((contDiff_fibreTimeChange _ _).continuous.comp continuous_subtype_val).comp
          continuous_fst).prodMk continuous_const) _))).prodMk continuous_snd)))
    (fun x => (((timeChangeFraming σ hσ ρ C s).restrict
        (isOpen_setOf_mem_boxFamily r J s)).map_zero_eq
          ⟨_, (fibre_timeChangeSimplex σ hσ ρ C J h s).subset x.2⟩).trans
      (congrArg (fun M => (tangentSpace M x.1)ᗮ) (fibre_timeChangeSimplex σ hσ ρ C J h s).symm))
    fun x => (timeChangeFraming σ hσ ρ C s).map_one
      ⟨_, ((fibre_timeChangeSimplex σ hσ ρ C J h s).subset x.2).1⟩
  continuous_framing := by
    have hρ : Continuous ρ :=
      continuous_induced_rng.2 (ExtSimplex.IsSmooth.continuous h.smooth_rate)
    have hC : Continuous C := ExtSimplex.IsSmooth.continuous h.smooth_offset
    have hq : Continuous fun p : {q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + (n + 1))) ×
        ExtSimplex l // q.1 ∈ fibre (timeChangeSimplex (d := e + n) σ.toPBordSimplex hσ _ C J h).M
          q.2} × unitInterval => ((ρ p.1.1.2 : ℝ), C p.1.1.2, p.1.1.1) :=
      (continuous_subtype_val.comp (hρ.comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))).prodMk
        ((hC.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).prodMk
          (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))
    have hf : Continuous fun z : ℝ × ℝ × EuclideanSpace ℝ (Fin r ⊕ Fin (e + n + 1)) =>
        fibreTimeChange r (e + n) z.1 z.2.1 z.2.2 := by
      simp only [fibreTimeChange, lastShrinkMap_apply]
      fun_prop
    exact (straightPath _ _).continuous.comp ((((unitInterval.continuous_symm.comp (hρ.comp
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))).prodMk
        ((regularPaths σ hσ).continuous.comp (Continuous.subtype_mk ((hf.comp hq).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
            fun p => ((fibre_timeChangeSimplex σ hσ ρ C J h _).subset p.1.2).1))).prodMk
              continuous_snd))

/-- The pulled back family has no critical point of the last time. -/
theorem isRegular_timeChangeTang : IsRegular (timeChangeTang σ hσ ρ C J h).toPBordSimplex :=
  isRegularLast_timeChangeSimplex (d := e + n) σ.toPBordSimplex hσ h

/-- The framing of the pullback is the straightened path at the image point. -/
theorem timeChangeTang_framing (s : ExtSimplex l)
    (v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + (n + 1))))
    (hv : v ∈ fibre (timeChangeTang σ hσ ρ C J h).M s)
    (hv' : fibreTimeChange r (e + n) (ρ s) (C s) v ∈ fibre σ.M s) (t : unitInterval) :
    ((timeChangeTang σ hσ ρ C J h).framing s).toFun ⟨v, hv⟩ t =
      straightPath _ _ ((unitInterval.symm (ρ s),
        regularPaths σ hσ ⟨(fibreTimeChange r (e + n) (ρ s) (C s) v, s), hv'⟩), t) :=
  rfl

/-- At rate one without offset over the same intervals the framed family does not change. -/
theorem timeChangeTang_eq_self (hρ : ∀ s, ρ s = 1) (hC : ∀ s, C s = 0) (hJ : J = σ.I) :
    timeChangeTang σ hσ ρ C J h = σ := by
  subst hJ
  have hg : ∀ (s : ExtSimplex l) (v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n + 1))),
      fibreTimeChange r (e + n) (ρ s) (C s) v = v := fun s v => by
    simp [fibreTimeChange, lastShrinkMap_apply, hρ, hC]
  refine TangSimplex.ext_framing (PBordSimplex.ext rfl (Set.ext fun x => ?_))
    fun s v hv hv' t => ?_
  · have hx : Total.timeChange (fun s => (ρ s : ℝ)) C x = x := by
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      simp [Total.timeChange, hρ, hC]
    exact ⟨fun hm => hx ▸ hm.1, fun hm =>
      ⟨show Total.timeChange _ C x ∈ σ.M from hx.symm ▸ hm, σ.subset_box x hm⟩⟩
  · rw [timeChangeTang_framing σ hσ ρ C σ.I h s v hv ((hg s v).symm ▸ hv'),
      show unitInterval.symm (ρ s) = 0 by rw [hρ s, unitInterval.symm_one], straightPath_zero]
    exact σ.framing_congr_point s (hg s v) _ hv' t

end Straighten

end TangleGeneral.Slices
