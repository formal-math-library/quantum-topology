import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.TubeCollars
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsCollars
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsExistence
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Maps
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.CylinderPlanar
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.LowerShell
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PlanarClass

/-!
# What lies in a hole of round pants

The round pants shrunk four times and the shell between the radii `1/4` and `1` lie planar in the
unit ball about the centre of a hole, reach the unit sphere only in their outgoing face, and near
it their collar is the radial collar of the hole read backwards.

## Main definitions

* `Canon.RoundPants.IsHolePiece`.

## Main results

* `Canon.RoundPants.isHolePiece_shrink`, `Canon.RoundPants.isHolePiece_shell`.
-/

noncomputable section

open Set Metric Function Filter Canon.Manifold
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

open DecoratedSurface (gradingSphere gradingPoint)
open DecoratedCobordism

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

/-- `A` lies planar by `j` in the set `D` of the hole about `(c, 0, 0)`, has weight zero and
adapted collars, and meets the unit sphere there in its outgoing face, near which its collar is
the collar of the hole read backwards. -/
structure IsHolePiece (c : ℝ) (D : Set (EuclideanSpace ℝ (Fin 3))) {S : DecoratedSurface r}
    {a : ℤ} (A : DecoratedCobordism S (gradingSphere r a))
    (j : A.Carrier → EuclideanSpace ℝ (Fin 3)) : Prop where
  planar : A.IsPlanarIn D j
  weight : A.weight = 0
  adapted : A.HasAdaptedCollar
  adaptedIn : A.HasAdaptedInCollar
  subset : D ⊆ closedBall (planePoint c 0) 1
  exists_outFace : ∀ p, ‖j p - planePoint c 0‖ = 1 → ∃ y, p = A.bordism.outFace y
  outCollar : ∀ y : UnitSphere 2, ∀ᶠ p in 𝓝 (y, (0 : EuclideanHalfSpace 1)),
    j (A.bordism.outCollar p) =
      RadialCollar.collarMap (planePoint c 0) (1 / 4) 1 (p.1, -halfLineCoord p.2)
  joined : IsPathConnected (D ∩ {v | v 2 ≤ 0})


theorem planePoint_add_apply_two (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (planePoint c 0 + v) 2 = v 2 := by
  simp

/-- The lower half of the round pants is path connected. -/
theorem isPathConnected_region_low :
    IsPathConnected (region ∩ {v : EuclideanSpace ℝ (Fin 3) | v 2 ≤ 0}) := by
  rw [show region = RoundRegion.pants.closed from RoundRegion.closed_pants.symm]
  refine RoundRegion.pants.isPathConnected_lowerHalf ?_ fun i ↦ ?_
  · simp [RoundRegion.pants]
  · fin_cases i <;> simp [RoundRegion.pants]

/-- The radius along the collar of the hole, read backwards near the sphere. -/
theorem radius_neg {u : ℝ} (hu : -(1 / 16) ≤ u) :
    RadialCollar.radius (1 / 4) 1 (-u) = Real.exp (-u / 16) := by
  rw [RadialCollar.radius, one_mul, collarProfile_of_le (by linarith)]
  congr 1
  ring

theorem eventually_halfLineCoord_lt (y : UnitSphere 2) :
    ∀ᶠ p in 𝓝 (y, (0 : EuclideanHalfSpace 1)), halfLineCoord p.2 < 1 / 16 :=
  (continuous_halfLineCoord.comp continuous_snd).continuousAt.eventually
    (Iio_mem_nhds (by simp [halfLineCoord_zero]))

variable (k l : ℤ) (c : ℝ)

/-- The shrunk round pants are a piece of the hole. -/
theorem isHolePiece_shrink :
    IsHolePiece c (shrink c '' region) (cobordism k l r) (shrink c ∘ domain.val) := by
  have hd : ∀ x v, differential (collarModel 2) (𝓡 3) (shrink c ∘ domain.val) x v =
      (1 / 4 : ℝ) • differential (collarModel 2) (𝓡 3) domain.val x v := fun x v ↦ by
    rw [differential_comp ((contDiff_shrink c).contMDiff.mdifferentiableAt (by simp))
      (domain.contMDiff_val.mdifferentiableAt (by simp))]
    show differential (𝓡 3) (𝓡 3) (shrink c) _ (differential _ _ _ _ _) = _
    rw [differential, mfderiv_eq_fderiv, (hasFDerivAt_shrink c _).fderiv]
    rfl
  have hlow : ∀ v : E3, shrink c v 2 ≤ 0 ↔ v 2 ≤ 0 := fun v ↦ by
    rw [shrink, planePoint_add_apply_two, PiLp.smul_apply, smul_eq_mul]
    constructor <;> intro h <;> linarith
  refine ⟨⟨(contDiff_shrink c).contMDiff.comp domain.contMDiff_val,
      (injective_shrink c).comp domain.val_injective, fun x u v h ↦ ?_,
      (isOrientationPreserving_shrink c).comp domain.isOrientationPreserving_val
        ((contDiff_shrink c).contMDiff.mdifferentiable (by simp))
        (domain.contMDiff_val.mdifferentiable (by simp)),
      by rw [range_comp, domain.range_val]; rfl, fun z hz ↦ ?_, fun e t ht ↦ ?_,
      fun p q γ hp hq h ↦ pathValue_eq_zero k l r p q γ hp hq fun t ↦ (hlow _).1 (h t)⟩,
    rfl, hasAdaptedCollar_cobordism k l r, hasAdaptedInCollar_cobordism k l r, ?_, fun p hp ↦ ?_,
    fun y ↦ ?_, ?_⟩
  · rw [hd, hd] at h
    exact (domain.bijective_differential_val x).1
      (smul_right_injective E3 (by norm_num : (1 / 4 : ℝ) ≠ 0) h)
  · obtain ⟨h1, h2⟩ := val_image k l r hz
    simp [shrink, h1]
    exact h2
  · obtain ⟨a, ha, he⟩ := band_planar k l r e t ht
    refine ⟨a, ha, ?_⟩
    refine (hd _ _).trans ?_
    refine Eq.trans ?_ (congrArg (fun v ↦ a • planeFraming v) (hd _ _).symm)
    refine (congrArg ((1 / 4 : ℝ) • ·) he).trans ((smul_comm _ _ _).trans (congrArg (a • ·) ?_))
    ext i
    fin_cases i <;> simp [planeFraming]
  · rintro _ ⟨v, hv, rfl⟩
    rw [mem_closedBall, dist_eq_norm, norm_shrink_sub]
    linarith [(mem_region.1 hv).1]
  · have hv : ‖domain.val p‖ = 4 := by
      have := norm_shrink_sub c (domain.val p)
      rw [show shrink c (domain.val p) = (shrink c ∘ domain.val) p from rfl, hp] at this
      linarith
    refine ⟨RadialCollar.direction (domain.val p), domain.val_injective ?_⟩
    refine Eq.trans ?_ (val_outFace _).symm
    rw [RadialCollar.coe_direction (norm_pos_iff.1 (by rw [hv]; norm_num)), hv, smul_smul]
    norm_num
  · filter_upwards [eventually_halfLineCoord_lt y] with ⟨x, z⟩ hp
    have hu := halfLineCoord_nonneg z
    show planePoint c 0 + (1 / 4 : ℝ) • ((0 : E3) +
        RadialCollar.radius (-1 / 4) 4 (halfLineCoord z) • (Subtype.val x : E3)) =
      planePoint c 0 + RadialCollar.radius (1 / 4) 1 (-halfLineCoord z) • (Subtype.val x : E3)
    have hz : halfLineCoord z < 1 / 16 := hp
    rw [radius_neg (by linarith), zero_add, smul_smul, RadialCollar.radius,
      collarProfile_of_le hz.le, ← mul_assoc]
    norm_num
    congr 2
    ring
  · rw [show shrink c '' region ∩ {v | v 2 ≤ 0} = shrink c '' (region ∩ {v | v 2 ≤ 0}) by
      rw [image_inter (injective_shrink c)]
      ext v
      refine ⟨fun ⟨⟨w, hw, e⟩, hv⟩ ↦ ⟨⟨w, hw, e⟩, ⟨w, (hlow w).1 (e ▸ hv), e⟩⟩, ?_⟩
      rintro ⟨h, w, hw, rfl⟩
      exact ⟨h, (hlow w).2 hw⟩]
    exact isPathConnected_region_low.image (contDiff_shrink c).continuous

/-- The set of a shell. -/
def shellSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | ‖v - planePoint c 0‖ ∈ Icc (1 / 4 : ℝ) 1}

/-- A map into space moves a left shell below exactly where the sphere is below. -/
private theorem leftShell_two_nonpos (w : ℝ) {v : E3} (hv : ‖v‖ = 1) (h : v 2 ≤ 0) :
    PantsShell.leftShell w v 2 ≤ 0 := by
  have hN : 0 < ‖leftCentre + v - PantsShell.focus‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (PantsShell.left_add_ne_focus hv))) 2
  have e : PantsShell.leftShell w v 2 = Real.exp (w + PantsShell.sphereHeight) *
      (2 * √3 / ‖leftCentre + v - PantsShell.focus‖ ^ 2 * v 2) := by
    simp [PantsShell.leftShell, PantsShell.toShell, PantsShell.middle, PantsShell.flip_apply]
    simp [PantsShell.focus, PantsShell.leftCentre_eq]
  rw [e]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    (mul_nonpos_of_nonneg_of_nonpos (div_pos (by positivity) hN).le h)

/-- Vectors of the plane along and across a radius at a marked point. -/
private theorem exists_markVector_eq (m : Fin 3) :
    ∃ b : ℝ, 0 < b ∧ markVector m = b • planeFraming (markSign m • markDir m) := by
  refine ⟨![8 / 5, 2, 8 / 5] m, by fin_cases m <;> norm_num, ?_⟩
  ext j
  fin_cases m <;> fin_cases j <;>
    norm_num [markVector, markSign, markDir, planeFraming, planePoint, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]

/-- The shell is a piece of the hole. -/
theorem isHolePiece_shell :
    IsHolePiece c (shellSet c) (gradingSphere r k).identityCylinder
      (fun q : (gradingSphere r k).identityCylinder.Carrier ↦ shellMap c q) := by
  set S := gradingSphere r k
  have ho := isOrientationPreserving_shellMap c
  have hlow : ∀ q : UnitSphere 2 × Icc (0 : ℝ) 1, shellMap c q 2 ≤ 0 → (q.1 : E3) 2 ≤ 0 :=
    fun q h ↦ by
      rw [shellMap, planePoint_add_apply_two, PiLp.smul_apply, smul_eq_mul] at h
      exact nonpos_of_mul_nonpos_right h (Real.exp_pos _)
  refine ⟨⟨contMDiff_shellMap c, injective_shellMap c, fun q ↦ (ho q).bijective.1, ho,
      range_shellMap c, fun q hq ↦ ?_, fun e t ht ↦ ?_, fun p q γ hp hq h ↦ ?_⟩,
    rfl, S.hasAdaptedCollar_identityCylinder, S.hasAdaptedInCollar_identityCylinder,
    fun v hv ↦ by rw [mem_closedBall, dist_eq_norm]; exact hv.2, fun q hq ↦ ?_, fun y ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := S.mem_image_verticalGraph.1 hq
    obtain ⟨x, u⟩ := q
    have hm : (Subtype.val x : E3) = markDir ((DecoratedSurface.gradingSlots k).get i) :=
      (congrArg Subtype.val hi).symm.trans (markDir_eq _).symm
    show (planePoint c 0 + shellRadius u.1 • (Subtype.val x : E3)) 1 = 0 ∧
      0 < (planePoint c 0 + shellRadius u.1 • (Subtype.val x : E3)) 2
    rw [hm, centre_add_markDir]
    refine ⟨by simp, ?_⟩
    simp only [planePoint_two]
    refine mul_pos (Real.exp_pos _) ?_
    generalize (DecoratedSurface.gradingSlots k).get i = m
    fin_cases m <;> norm_num
  · rcases e with e | i
    · exact e.elim0
    obtain ⟨m, -, s, -, a, ha, hd⟩ := (mem_ribbons_shell r k c).1
      ⟨(S.strandBand i t, ⟨(S.strandBand i t).proj,
          (1 : ℝ) • S.verticalGraph.velocity (.inr i) t⟩, S.colour i),
        ⟨Sum.inr i, t, ht, 1, one_pos, rfl⟩, rfl⟩
    obtain ⟨b, hb, hs⟩ := exists_deriv_shellRadius (shellTime m s)
    have ht' : HasDerivAt (shellTime m) (markSign m) s := by
      unfold shellTime
      fin_cases m <;> simp [markSign]
      exacts [(hasDerivAt_id' s).const_sub 1, (hasDerivAt_id' s).const_sub 1, hasDerivAt_id' s]
    have hband := congrArg (fun d ↦ ((d : _ × TangentBundle (𝓡 3) E3 × _).1.2 : E3)) hd
    have hvel := congrArg (fun d ↦ ((d : _ × TangentBundle (𝓡 3) E3 × _).2.1.2 : E3)) hd
    simp only at hband hvel
    have hD : deriv (fun t ↦ planePoint c 0 + shellRadius (shellTime m t) • markDir m) s =
        (b * markSign m) • markDir m :=
      ((hs.comp s ht').smul_const (markDir m)).const_add (planePoint c 0) |>.deriv
    rw [hD] at hvel
    obtain ⟨κ, hκ, hmark⟩ := exists_markVector_eq m
    refine ⟨shellRadius (shellTime m s) * κ / (a * b),
      div_pos (mul_pos (Real.exp_pos _) hκ) (mul_pos ha hb), hband.trans ?_⟩
    rw [show differential (collarModel 2) (𝓡 3) (fun q : S.identityCylinder.Carrier ↦ shellMap c q)
        (S.identityCylinder.graph.curve (Sum.inr i) t)
        (S.identityCylinder.graph.velocity (Sum.inr i) t) =
      a • (b * markSign m) • markDir m from
      (congrArg _ (one_smul ℝ _).symm).trans hvel, hmark]
    have hsm : ∀ (x : ℝ) (v : E3), planeFraming (x • v) = x • planeFraming v := fun x v ↦ by
      ext j
      fin_cases j <;> simp [planeFraming]
    show shellRadius (shellTime m s) • κ • planeFraming (markSign m • markDir m) = _
    simp only [hsm, smul_smul]
    congr 1
    field_simp
  · refine (PantsShell.isPlanarIn_cylinderMap (a := 0) (b := 1) (by norm_num) k).2.2.2.2.2.2.2
      p q γ hp hq fun t ↦ ?_
    exact leftShell_two_nonpos _ (norm_eq_of_mem_sphere (γ t).1.1) (hlow _ (h t))
  · replace hq : shellRadius q.2.1 = 1 := (norm_shellMap_sub c q).symm.trans hq
    refine ⟨q.1, Eq.trans ?_ (S.identityBordism_outFace q.1).symm⟩
    refine Prod.ext rfl (Subtype.ext (le_antisymm q.2.2.2 (not_lt.1 fun hlt ↦ ?_)))
    have h1 := strictMono_of_deriv_pos deriv_shellLog_pos hlt
    replace h1 : shellLog q.2.1 < 0 := h1.trans_eq (show shellLog 1 = 0 by simp [shellLog])
    rw [shellRadius, Real.exp_eq_one_iff] at hq
    exact h1.ne hq
  · filter_upwards [eventually_halfLineCoord_lt y] with p hp
    have hu := halfLineCoord_nonneg p.2
    show planePoint c 0 + shellRadius (1 - collarProfile (halfLineCoord p.2)) • _ =
      planePoint c 0 + RadialCollar.radius (1 / 4) 1 _ • _
    rw [radius_neg (by linarith), collarProfile_of_le hp.le, shellRadius, shellLog,
      step_of_ge (by linarith [show halfLineCoord p.2 < 1 / 16 from hp])]
    congr 3
    ring
  · have hsub : shellSet c ∩ {v | v 2 ≤ 0} = (planePoint c 0 + ·) ''
        ({v : E3 | ‖v‖ ∈ Icc (1 / 4 : ℝ) 1} ∩ {v | v 2 ≤ 0}) := by
      ext v
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨v - planePoint c 0, ⟨h1, ?_⟩, add_sub_cancel _ _⟩
        show (v - planePoint c 0) 2 ≤ 0
        simpa using h2
      · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
        exact ⟨by simpa [shellSet] using h1,
          (planePoint_add_apply_two c w).trans_le h2⟩
    rw [hsub]
    exact (PantsShell.isSimplyConnected_lowerShell (by norm_num) (by
      norm_num)).isPathConnected.image
      (continuous_const.add continuous_id)

end Canon.RoundPants

end
