import Canon.Other.Proofs.Lemmas.Analysis.IncreasingFixedOutside
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.ProductSlide
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Neck.Stretch
import Canon.Other.Proofs.Lemmas.TQFT.Collar.SeamPush

/-!
# The separating sphere of a composite with the neck

In the neck followed by two bordisms from spheres the middle shell of the neck is a shell chart of
the interior, for a level that is constant outside the neck. A compact set that misses one of the
levels of the shell is carried off the neck by a diffeomorphism that is the identity near the
boundary.

## Main definitions

* `Canon.Neck.cutLevel`, `Canon.Neck.shellPoint`.

## Main results

* `Canon.Neck.exists_isShellChart`
* `Canon.Neck.exists_diffeomorph_off_neck`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Neck

open Canon.Manifold
open SphereCurves (sphere₂)

variable {P Q : ClosedOrientedManifold 2} (X : Bordism sphere₂ P) (X' : Bordism sphere₂ Q)

/-- The gluing of the neck to two bordisms from spheres. -/
abbrev cutGluing :
    CollarGluing (𝓡 2) (UnitSphere 2 ⊕ UnitSphere 2) shell.carrier (X.sum X').carrier :=
  shell.gluing (X.sum X')

instance : Nonempty (UnitSphere 2 ⊕ UnitSphere 2) := ⟨Sum.inl (RadialCollar.direction 0)⟩

/-- A point of space as a point of the composite, junk outside the neck. -/
def shellPoint (v : EuclideanSpace ℝ (Fin 3)) : (shell.comp (X.sum X')).carrier :=
  (cutGluing X X').inl (shellDomain.retract v)

theorem val_retract_of_mem {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ ∈ Ioo 1 outerRadius) :
    shellDomain.val (shellDomain.retract v) = v :=
  shellDomain.val_retract (Ioo_subset_Icc_self hv)

theorem notMem_collarFoot {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ ∈ Ioo 1 outerRadius) :
    shellDomain.retract v ∉ shellDomain.collar '' {p | p.2 = 0} := by
  rintro ⟨⟨y, t⟩, ht, e⟩
  obtain rfl : t = 0 := ht
  have h := congrArg shellDomain.val e
  rw [val_retract_of_mem hv, CollaredDomain.val_collar, halfLineCoord_eq_zero.2 rfl] at h
  have hm : v ∈ collarMap '' {p | p.2 = 0} := ⟨(y, 0), rfl, h⟩
  rw [image_zero_collarMap] at hm
  rcases hm with e | e
  · exact hv.1.ne' e
  · exact hv.2.ne e

theorem retract_mem_away {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ ∈ Ioo 1 outerRadius) :
    shellDomain.retract v ∈ (cutGluing X X').away₁ := fun ⟨y, e⟩ =>
  notMem_collarFoot hv ⟨(y, 0), rfl, e⟩

theorem isOpen_shellInterior :
    IsOpen {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ ∈ Ioo 1 outerRadius} :=
  isOpen_Ioo.preimage continuous_norm

theorem isLocalDiffeomorphAt_retract {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ‖v‖ ∈ Ioo 1 outerRadius) :
    IsLocalDiffeomorphAt (𝓡 3) (collarModel 2) ∞ shellDomain.retract v := by
  have hs : ContMDiffAt (𝓡 3) (collarModel 2) ∞ shellDomain.retract v :=
    shellDomain.contMDiffOn_retract.contMDiffAt (mem_of_superset
      (isOpen_shellInterior.mem_nhds hv) fun w hw => Ioo_subset_Icc_self hw)
  refine (shellDomain.isLocalDiffeomorphAt_val (notMem_collarFoot hv)).of_comp hs.continuousAt ?_
  exact ((Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞).isLocalDiffeomorph v
    ).congr_of_eventuallyEq (by
      filter_upwards [isOpen_shellInterior.mem_nhds hv] with w hw
      exact val_retract_of_mem hw)

theorem isLocalDiffeomorphAt_shellPoint {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ‖v‖ ∈ Ioo 1 outerRadius) :
    IsLocalDiffeomorphAt (𝓡 3) (collarModel 2) ∞ (shellPoint X X') v :=
  (isLocalDiffeomorphAt_retract hv).comp _ _
    ((cutGluing X X').isLocalDiffeomorphAt_inl (retract_mem_away X X' hv))

theorem isInteriorPoint_shellPoint {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ‖v‖ ∈ Ioo 1 outerRadius) : (collarModel 2).IsInteriorPoint (shellPoint X X' v) :=
  ((isLocalDiffeomorphAt_shellPoint X X' hv).isInteriorPoint_iff (by simp)).1
    BoundarylessManifold.isInteriorPoint

theorem injOn_shellPoint :
    InjOn (shellPoint X X') {v | ‖v‖ ∈ Ioo 1 outerRadius} := fun v hv w hw e => by
  rw [← val_retract_of_mem hv, (cutGluing X X').inl_injective e, val_retract_of_mem hw]

theorem preservesOrientationAt_shellPoint {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ‖v‖ ∈ Ioo 1 outerRadius) :
    PreservesOrientationAt (standardOrientation 3) (shell.comp (X.sum X')).orientation
      (shellPoint X X') v := by
  have hr : PreservesOrientationAt (standardOrientation 3) shellDomain.orientation
      shellDomain.retract v := by
    refine PreservesOrientationAt.of_comp_left (g := shellDomain.val)
      (shellDomain.isOrientationPreserving_val _) ?_
      ((shellDomain.contMDiff_val _).mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_retract hv).mdifferentiableAt (by simp))
    refine PreservesOrientationAt.congr (isOrientationPreserving_id (standardOrientation 3) v) ?_
    filter_upwards [isOpen_shellInterior.mem_nhds hv] with w hw
    exact val_retract_of_mem hw
  exact ((cutGluing X X').preservesOrientationAt_inl
      (hc₁ := shell.isOrientationPreserving_gluing₁ (X.sum X'))
      (hc₂ := shell.isOrientationReversing_gluing₂ (X.sum X')) (retract_mem_away X X' hv)).comp hr
    (((cutGluing X X').isLocalDiffeomorphAt_inl (retract_mem_away X X' hv)).mdifferentiableAt
      (by simp))
    ((isLocalDiffeomorphAt_retract hv).mdifferentiableAt (by simp))

/-! ### The level -/

theorem inner_end_le : (1 : ℝ) ≤ middleRadius - (middleRadius - 1) * (7 / 8) := by
  linarith [one_lt_middleRadius]

theorem le_outer_end : middleRadius + (middleRadius - 1) * (7 / 8) ≤ outerRadius := by
  have := one_lt_middleRadius
  rw [outerRadius_eq_sq]
  nlinarith

/-- On the collar read along the whole line the level is constant on the far side. -/
theorem level_collarMap {p : (UnitSphere 2 ⊕ UnitSphere 2) × ℝ} (hp : p.2 ≤ 0) :
    level (collarMap p) = Sum.elim (fun _ => 1 / 4) (fun _ => 9 / 4) p.1 := by
  rcases p with ⟨y | y, t⟩
  · refine level_of_le ((le_of_eq ?_).trans
      (((RadialCollar.strictMono_radius one_pos one_pos).monotone hp).trans
        (RadialCollar.radius_zero.le.trans inner_end_le)))
    rw [← sub_zero (collarMap _)]
    exact RadialCollar.norm_collarMap_sub one_pos _
  · refine level_of_ge (le_outer_end.trans (RadialCollar.radius_zero.ge.trans
      (((RadialCollar.strictAnti_radius outerRadius_pos (σ := -1) (by norm_num)).antitone
        hp).trans (le_of_eq ?_))))
    rw [← sub_zero (collarMap _)]
    exact (RadialCollar.norm_collarMap_sub (c := 0) (σ := -1) outerRadius_pos (y, t)).symm

/-- The level in the composite: the radius read back in the neck, constant outside. -/
def cutLevel : (shell.comp (X.sum X')).carrier → ℝ :=
  (cutGluing X X').desc (fun w => level (shellDomain.val w))
    (Sum.elim (fun _ => 1 / 4) fun _ => 9 / 4) fun y => by
      show level (shellDomain.val (shellDomain.collar (y, 0))) =
        Sum.elim (fun _ => 1 / 4) (fun _ => 9 / 4) (Manifold.sumProdMap _ _ (y, 0))
      rw [CollaredDomain.val_collar]
      refine (level_collarMap (halfLineCoord_eq_zero.2 rfl).le).trans ?_
      rcases y with y | y <;> rfl

theorem cutLevel_shellPoint {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ ∈ Ioo 1 outerRadius) :
    cutLevel X X' (shellPoint X X' v) = level v :=
  congrArg level (val_retract_of_mem hv)

theorem contMDiff_cutLevel : ContMDiff (collarModel 2) 𝓘(ℝ) ∞ (cutLevel X X') := by
  refine (cutGluing X X').contMDiff_iff.2 ⟨fun w _ => ?_, fun w _ => ?_, ?_⟩
  · have h0 : shellDomain.val w ≠ 0 := fun e => by
      have h : (1 : ℝ) ≤ ‖shellDomain.val w‖ := (shellDomain.val_mem w).1
      rw [e, norm_zero] at h
      exact zero_lt_one.not_ge h
    exact (contDiffAt_level h0).contMDiffAt.comp w (shellDomain.contMDiff_val w)
  · exact (contMDiff_const.sumElim contMDiff_const :
      ContMDiff (collarModel 2) 𝓘(ℝ) ∞
        (Sum.elim (fun _ : X.carrier => (1 / 4 : ℝ)) fun _ : X'.carrier => 9 / 4)).contMDiffAt
  · have he : cutLevel X X' ∘ (cutGluing X X').seam =
        fun p => level (collarMap (p.1, -p.2)) := funext fun p => by
      show cutLevel X X' ((cutGluing X X').seam p) = _
      rcases le_total p.2 0 with h | h
      · rw [CollarGluing.seam_of_nonpos _ h]
        show level (shellDomain.val (shellDomain.collar (p.1, halfLineMk (-p.2)))) = _
        rw [CollaredDomain.val_collar, halfLineCoord_mk, max_eq_left (neg_nonneg.2 h)]
        rfl
      · rw [CollarGluing.seam_of_nonneg _ h, level_collarMap (neg_nonpos.2 h)]
        rcases p with ⟨y | y, t⟩ <;> rfl
    erw [he]
    have hflip : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
        fun p : (UnitSphere 2 ⊕ UnitSphere 2) × ℝ => (p.1, -p.2) :=
      contMDiff_fst.prodMk (contDiff_neg.contMDiff.comp contMDiff_snd)
    intro p
    have h0 : collarMap (p.1, -p.2) ≠ 0 := by
      rcases p with ⟨y | y, t⟩
      · show RadialCollar.collarMap 0 1 1 _ ≠ 0
        simpa using RadialCollar.collarMap_sub_ne_zero (c := 0) (σ := 1) one_pos (antipode y, -t)
      · show RadialCollar.collarMap 0 (-1) outerRadius _ ≠ 0
        simpa using
          RadialCollar.collarMap_sub_ne_zero (c := 0) (σ := -1) outerRadius_pos (y, -t)
    have hc : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞
        (fun p : (UnitSphere 2 ⊕ UnitSphere 2) × ℝ => collarMap (p.1, -p.2)) p :=
      (shellDomain.isLocalDiffeomorph_collarMap.contMDiff.comp hflip) p
    exact ContMDiffAt.comp (I' := 𝓡 3) (g := level) p (contDiffAt_level h0).contMDiffAt hc

theorem exists_shellPoint_of_cutLevel_mem {z : (shell.comp (X.sum X')).carrier}
    (hz : cutLevel X X' z ∈ Ioo (1 / 2 : ℝ) 2) :
    ∃ y ∈ Skein.Shell.shell, shellPoint X X' (stretch y) = z := by
  rcases (cutGluing X X').exists_inl_or_inr z with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · obtain ⟨y, hy, e⟩ := mem_image_stretch (show level (shellDomain.val w) ∈ _ from hz)
    exact ⟨y, hy, congrArg (cutGluing X X').inl
      ((congrArg shellDomain.retract e).trans (shellDomain.retract_val w))⟩
  · rcases w with w | w
    · exact absurd hz.1 (show ¬(1 / 2 : ℝ) < 1 / 4 by norm_num)
    · exact absurd hz.2 (show ¬(9 / 4 : ℝ) < 2 by norm_num)

theorem norm_stretch_mem {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ Skein.Shell.shell) :
    ‖stretch y‖ ∈ Ioo 1 outerRadius := by
  rw [norm_stretch (ne_zero_of_mem_shell hy)]
  exact stretchRadius_mem hy

/-- The stretched shell is a shell chart of the interior of the composite. -/
theorem exists_isShellChart {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} {ι : M → (shell.comp (X.sum X')).carrier}
    (hι : IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ ι) (hinj : Injective ι)
    (hr : range ι = (collarModel 2).interior (shell.comp (X.sum X')).carrier)
    (ho : IsOrientationPreserving o (shell.comp (X.sum X')).orientation ι) :
    ∃ Ψ, Skein.Shell.IsShellChart o (cutLevel X X' ∘ ι) Ψ := by
  have : Nonempty M := by
    obtain ⟨x, -⟩ := hr.ge (isInteriorPoint_shellPoint X X' (v := stretch
      (EuclideanSpace.single 0 1)) (norm_stretch_mem (by norm_num [Skein.Shell.shell])))
    exact ⟨x⟩
  let Ψ : EuclideanSpace ℝ (Fin 3) → M := fun y => invFun ι (shellPoint X X' (stretch y))
  have hΨ : ∀ y ∈ Skein.Shell.shell, ι (Ψ y) = shellPoint X X' (stretch y) := fun y hy =>
    invFun_eq (hr.ge (isInteriorPoint_shellPoint X X' (norm_stretch_mem hy)))
  have hinv : ∀ x, ContMDiffAt (collarModel 2) (𝓡 3) ∞ (invFun ι) (ι x) := fun x => by
    have h := hι x
    refine h.localInverse_isLocalDiffeomorphAt.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [h.localInverse.open_source.mem_nhds h.localInverse_mem_source] with z hz
    exact hinj ((invFun_eq ⟨_, h.localInverse_right_inv hz⟩).trans
      (h.localInverse_right_inv hz).symm)
  have hsd : ∀ y ∈ Skein.Shell.shell, ContMDiffAt (𝓡 3) (𝓡 3) ∞ stretch y := fun y hy =>
    (contDiffAt_stretch (ne_zero_of_mem_shell hy)).contMDiffAt
  refine ⟨Ψ, ?_, ?_, ?_, fun y hy => ?_, fun y hy => ?_, fun x hx => ?_⟩
  · exact (contMDiff_cutLevel X X').comp hι.contMDiff
  · intro y hy
    show ContMDiffWithinAt (𝓡 3) (𝓡 3) ∞ (invFun ι ∘ (shellPoint X X' ∘ stretch)) _ y
    refine (ContMDiffAt.comp y ?_ (((isLocalDiffeomorphAt_shellPoint X X'
      (norm_stretch_mem hy)).contMDiffAt).comp y (hsd y hy))).contMDiffWithinAt
    show ContMDiffAt _ _ _ (invFun ι) (shellPoint X X' (stretch y))
    rw [← hΨ y hy]
    exact hinv _
  · intro y hy z hz e
    refine injOn_stretch (ne_zero_of_mem_shell hy) (ne_zero_of_mem_shell hz)
      (injOn_shellPoint X X' (norm_stretch_mem hy) (norm_stretch_mem hz) ?_)
    rw [← hΨ y hy, ← hΨ z hz, e]
  · have hs := hsd y hy
    have hp := isLocalDiffeomorphAt_shellPoint X X' (norm_stretch_mem hy)
    have hΨd : MDifferentiableAt (𝓡 3) (𝓡 3) Ψ y := by
      show MDifferentiableAt (𝓡 3) (𝓡 3) (invFun ι ∘ (shellPoint X X' ∘ stretch)) y
      refine (ContMDiffAt.comp (n := ∞) y ?_ ((hp.contMDiffAt).comp y hs)).mdifferentiableAt
        (by simp)
      show ContMDiffAt _ _ _ (invFun ι) (shellPoint X X' (stretch y))
      rw [← hΨ y hy]
      exact hinv _
    refine PreservesOrientationAt.of_comp_left (g := ι) (ho _) ?_
      ((hι _).mdifferentiableAt (by simp)) hΨd
    refine ((preservesOrientationAt_shellPoint X X' (norm_stretch_mem hy)).comp
      (preservesOrientationAt_stretch (ne_zero_of_mem_shell hy))
      (hp.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))).congr ?_
    filter_upwards [Skein.Shell.isOpen_shell.mem_nhds hy] with z hz
    exact hΨ z hz
  · show cutLevel X X' (ι (Ψ y)) = _
    rw [hΨ y hy, cutLevel_shellPoint X X' (norm_stretch_mem hy), level_stretch hy]
  · obtain ⟨y, hy, e⟩ := exists_shellPoint_of_cutLevel_mem X X' hx
    exact ⟨y, hy, hinj ((hΨ y hy).trans e)⟩

/-! ### Off the neck -/

/-- A parameter of the line for the radii of the open neck. -/
def slabTime (t : ℝ) : ℝ := -1 / 2 + Real.exp t

/-- The open neck as the sphere times the line. -/
def slab (p : UnitSphere 2 × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  RadialCollar.collarMap 0 1 middleRadius (p.1, slabTime p.2)

theorem radius_neg_half : RadialCollar.radius 1 middleRadius (-1 / 2) = 1 := by
  rw [RadialCollar.radius, collarProfile_of_le (by norm_num), middleRadius, ← Real.exp_add]
  norm_num

theorem norm_slab (p : UnitSphere 2 × ℝ) :
    ‖slab p‖ = RadialCollar.radius 1 middleRadius (slabTime p.2) := by
  rw [← sub_zero (slab p)]
  exact RadialCollar.norm_collarMap_sub (zero_lt_one.trans one_lt_middleRadius) _

theorem norm_slab_mem (p : UnitSphere 2 × ℝ) : ‖slab p‖ ∈ Ioo 1 outerRadius := by
  have hm : 0 < middleRadius := zero_lt_one.trans one_lt_middleRadius
  rw [norm_slab]
  refine ⟨?_, (RadialCollar.radius_lt hm one_pos _).trans_eq ?_⟩
  · refine radius_neg_half.symm.trans_lt (RadialCollar.strictMono_radius hm one_pos ?_)
    exact lt_add_of_pos_right _ (Real.exp_pos _)
  · rw [middleRadius, outerRadius, ← Real.exp_add]
    norm_num

theorem injective_slab : Injective slab := fun p q e => by
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (RadialCollar.injective_collarMap
    (zero_lt_one.trans one_lt_middleRadius) one_ne_zero e)
  exact Prod.ext e₁ (Real.exp_injective (add_left_cancel e₂))

theorem isLocalDiffeomorph_slab :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ slab := fun p => by
  have hτ : IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ slabTime p.2 := by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
      (contDiff_const.add Real.contDiff_exp).contMDiff.contMDiffOn (mem_univ _) ?_
    rw [mfderiv_eq_fderiv, show fderiv ℝ slabTime p.2 =
      (1 : ℝ →L[ℝ] ℝ).smulRight (Real.exp p.2) from
        ((Real.hasDerivAt_exp p.2).const_add _).hasFDerivAt.fderiv]
    exact (show Bijective fun x : ℝ => x * Real.exp p.2 from
      (Equiv.mulRight₀ _ (Real.exp_pos p.2).ne').bijective)
  exact (((Diffeomorph.refl (𝓡 2) (UnitSphere 2) ∞).isLocalDiffeomorph p.1).prodMap hτ).comp _ _
    (RadialCollar.isLocalDiffeomorph_collarMap (zero_lt_one.trans one_lt_middleRadius) one_ne_zero
      _)

theorem exists_slab_eq {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ ∈ Ioo 1 outerRadius) :
    ∃ p, slab p = v := by
  have hm : 0 < middleRadius := zero_lt_one.trans one_lt_middleRadius
  have hv0 : 0 < ‖v‖ := zero_lt_one.trans hv.1
  obtain ⟨⟨y, s⟩, hs⟩ := RadialCollar.mem_range_collarMap (c := 0) (σ := 1) hm one_ne_zero
    (norm_pos_iff.1 hv0) (by
      have h := Real.log_lt_log hv0 hv.2
      rw [outerRadius, Real.log_exp] at h
      rw [sub_zero, RadialCollar.profileAt, Real.log_div hv0.ne' hm.ne', middleRadius,
        Real.log_exp, div_one]
      linarith)
  have hs' : -1 / 2 < s := by
    refine (RadialCollar.strictMono_radius hm one_pos).lt_iff_lt.1 ?_
    rw [radius_neg_half, ← RadialCollar.norm_collarMap_sub (c := 0) hm (y, s), hs, sub_zero]
    exact hv.1
  refine ⟨(y, Real.log (s + 1 / 2)), ?_⟩
  rw [slab, slabTime, Real.exp_log (by linarith)]
  exact (congrArg (fun r => RadialCollar.collarMap 0 1 middleRadius (y, r)) (by ring)).trans hs

/-- The sphere of middle radius is one level of the slab. -/
theorem norm_slab_middle (y : UnitSphere 2) :
    ‖slab (y, Real.log (1 / 2))‖ = middleRadius := by
  rw [norm_slab]
  show RadialCollar.radius 1 middleRadius (-1 / 2 + Real.exp (Real.log (1 / 2))) = _
  rw [Real.exp_log (by norm_num), show (-1 / 2 + 1 / 2 : ℝ) = 0 by norm_num,
    RadialCollar.radius_zero]

/-- A compact set that misses a level of the shell is carried into the two bordisms beside the
neck by an orientation preserving diffeomorphism fixed near the boundary. -/
theorem exists_diffeomorph_off_neck {K : Set (shell.comp (X.sum X')).carrier} (hK : IsCompact K)
    {u : ℝ} (hu : u ∈ Ioo (1 / 2 : ℝ) 2) (hKu : ∀ z ∈ K, cutLevel X X' z ≠ u) :
    ∃ Φ : (shell.comp (X.sum X')).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
        (shell.comp (X.sum X')).carrier,
      IsOrientationPreserving (shell.comp (X.sum X')).orientation
        (shell.comp (X.sum X')).orientation Φ ∧
      (∀ z ∈ (collarModel 2).boundary (shell.comp (X.sum X')).carrier, Φ =ᶠ[𝓝 z] id) ∧
      Φ '' K ⊆ (cutGluing X X').inr '' (cutGluing X X').away₂ := by
  set o := (shell.comp (X.sum X')).orientation
  have hψl : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) ∞ (shellPoint X X' ∘ slab) :=
    fun p => (isLocalDiffeomorph_slab p).comp _ _
      (isLocalDiffeomorphAt_shellPoint X X' (norm_slab_mem p))
  have hψi : Injective (shellPoint X X' ∘ slab) := fun p q e =>
    injective_slab (injOn_shellPoint X X' (norm_slab_mem p) (norm_slab_mem q) e)
  set mid := Real.log (1 / 2)
  -- the time of the level `u`
  have hu' : stretchRadius u ∈ Ioo 1 outerRadius := stretchRadius_mem hu
  obtain ⟨⟨y₀, tu⟩, hy₀⟩ := exists_slab_eq
    (v := stretchRadius u • EuclideanSpace.single 0 (1 : ℝ)) (by
      rwa [norm_smul, Real.norm_of_nonneg (zero_lt_one.trans hu'.1).le, PiLp.norm_single,
        norm_one, mul_one])
  have htu : ∀ y, ‖slab (y, tu)‖ = stretchRadius u := fun y => by
    have h := congrArg norm hy₀
    rw [norm_smul, Real.norm_of_nonneg (zero_lt_one.trans hu'.1).le, PiLp.norm_single,
      norm_one, mul_one] at h
    rw [← h, norm_slab, norm_slab]
  have hlevel : ∀ y, cutLevel X X' (shellPoint X X' (slab (y, tu))) = u := fun y => by
    have h1 : middleRadius - 1 ≠ 0 := by linarith [one_lt_middleRadius]
    rw [cutLevel_shellPoint X X' (norm_slab_mem _), level, htu, stretchRadius, add_sub_cancel_left,
      mul_div_cancel_left₀ _ h1, profile_eq_self
        (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)]
    ring
  set l := min tu mid - 1
  set r := max tu mid + 1
  obtain ⟨h₁, hh₁, hh₁', hfix₁, hval₁⟩ := exists_increasing_fixed_outside 0 ![tu] ![mid]
    (Subsingleton.strictMono (α := Fin 1) _) (Subsingleton.strictMono (α := Fin 1) _)
    (l := l) (r := r)
    (fun i => ⟨by fin_cases i; simp [l]; linarith [min_le_left tu mid],
      by fin_cases i; simp [r]; linarith [le_max_left tu mid]⟩)
    (fun i => ⟨by fin_cases i; simp [l]; linarith [min_le_right tu mid],
      by fin_cases i; simp [r]; linarith [le_max_right tu mid]⟩)
  have hh₁tu : h₁ tu = mid := hval₁ 0
  have : Nonempty (UnitSphere 2) := ⟨RadialCollar.direction 0⟩
  have : CompactSpace (UnitSphere 2) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  obtain ⟨Φ₁, hΦ₁ψ, hΦ₁C, hΦ₁o⟩ := exists_diffeomorph_slide
    (hψl.isOpenEmbedding hψi) hψl.contMDiff
    (fun p => ((hψl p).mfderivToContinuousLinearEquiv (by simp)).bijective) hh₁ hh₁' hfix₁ o
  have hmid : ∀ z ∈ Φ₁ '' K, ∀ w, (cutGluing X X').inl w = z →
      ‖shellDomain.val w‖ ≠ middleRadius := by
    rintro _ ⟨k, hk, rfl⟩ w hw hn
    have hwm : ‖shellDomain.val w‖ ∈ Ioo 1 outerRadius :=
      hn ▸ ⟨one_lt_middleRadius, middleRadius_lt_outerRadius⟩
    obtain ⟨⟨y, t⟩, hyt⟩ := exists_slab_eq hwm
    have ht : t = mid := by
      have e1 := norm_slab (y, t)
      have e2 := norm_slab_middle y
      rw [norm_slab] at e2
      exact Real.exp_injective (add_left_cancel
        ((RadialCollar.strictMono_radius (zero_lt_one.trans one_lt_middleRadius) one_pos).injective
          (e1.symm.trans ((congrArg norm hyt).trans (hn.trans e2.symm)))))
    subst ht
    have e : Φ₁ k = Φ₁ (shellPoint X X' (slab (y, tu))) := by
      rw [show Φ₁ (shellPoint X X' (slab (y, tu))) = shellPoint X X' (slab (y, h₁ tu)) from
        hΦ₁ψ (y, tu), hh₁tu, ← hw, shellPoint, hyt]
      exact congrArg (cutGluing X X').inl (shellDomain.retract_val w).symm
    exact hKu k hk ((congrArg (cutLevel X X') (Φ₁.injective e)).trans (hlevel y))
  -- along the seam
  set G := cutGluing X X'
  have hsub : Φ₁ '' K ∩ range G.inl ⊆ range G.seam := by
    rintro _ ⟨hz, w, rfl⟩
    obtain ⟨⟨y, t⟩, rfl⟩ : w ∈ range shellDomain.collar := by
      rw [range_collar]
      exact hmid _ hz w rfl
    exact ⟨_, (G.inl_collar₁ y t).symm⟩
  obtain ⟨Φ₂, hΦ₂o, hΦ₂b, hΦ₂K⟩ :=
    shell.exists_diffeomorph_off_first (X.sum X') (hK.image Φ₁.continuous) hsub
  refine ⟨Φ₁.trans Φ₂, fun z => ?_, fun z hz => ?_, ?_⟩
  · show PreservesOrientation (differential _ _ (Φ₂ ∘ Φ₁) z).toLinearMap _ _
    erw [differential_comp (Φ₂.mdifferentiable (by simp) _) (Φ₁.mdifferentiable (by simp) _)]
    exact PreservesOrientation.comp (hΦ₁o z) (hΦ₂o _)
  · have hz' : z ∉ (shellPoint X X' ∘ slab) '' (univ ×ˢ Icc l r) := fun ⟨p, _, hp⟩ => by
      have hb : (collarModel 2).IsBoundaryPoint z := hz
      rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, ← hp] at hb
      exact hb (isInteriorPoint_shellPoint X X' (norm_slab_mem p))
    filter_upwards [((isCompact_univ.prod (isCompact_Icc (a := l) (b := r))).image
      hψl.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds hz', hΦ₂b z hz] with x hx hx₂
    show Φ₂ (Φ₁ x) = x
    rw [hΦ₁C x hx]
    exact hx₂
  · exact (image_comp Φ₂ Φ₁ K).trans_subset hΦ₂K

end Canon.Neck

end
