import Canon.Other.Proofs.Lemmas.Manifold.Open.Immersion
import Canon.Other.Proofs.Lemmas.Skein.Stated.HalfPlaneModels
import Canon.Other.Proofs.Lemmas.Skein.Stated.Insertion
import Canon.Other.Proofs.Lemmas.Skein.StatedIsotopy.Arc
import Canon.Other.Proofs.Lemmas.Skein.StatedIsotopy.Closed
import Canon.Other.Proofs.Lemmas.Skein.Stated.Relators

/-!
# A small arc with the higher end negative

In a stated skein algebra a small arc at a boundary edge with the higher end negative and the
lower one positive is the scalar `-u⁻⁵`. Over the half plane this follows from the exchange of
signs and the values of the cap and of the circle; a chart that fixes the half circle of radius
`1/2` carries this computation into every column.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Canon.Skein

/-- The plane shrunk into the disc of radius `2^(-1/2)`, fixing the circle of radius `1/2`. -/
def shrinkPlane (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  √(2 / (1 + 4 * ‖p‖ ^ 2)) • p

lemma shrinkFactor_pos (p : EuclideanSpace ℝ (Fin 2)) : 0 < √(2 / (1 + 4 * ‖p‖ ^ 2)) :=
  Real.sqrt_pos.2 (by positivity)

lemma contDiff_shrinkPlane : ContDiff ℝ ∞ shrinkPlane :=
  contDiff_iff_contDiffAt.2 fun p => ((contDiffAt_const.div
    (contDiffAt_const.add (contDiffAt_const.mul (contDiff_norm_sq ℝ).contDiffAt))
    (by positivity)).sqrt (ne_of_gt (div_pos two_pos (by positivity)))).smul contDiffAt_id

lemma norm_sq_shrinkPlane (p : EuclideanSpace ℝ (Fin 2)) :
    ‖shrinkPlane p‖ ^ 2 = 2 * ‖p‖ ^ 2 / (1 + 4 * ‖p‖ ^ 2) := by
  rw [shrinkPlane, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
  ring

lemma injective_shrinkPlane : Function.Injective shrinkPlane := fun p q e => by
  have h : ‖p‖ ^ 2 = ‖q‖ ^ 2 := by
    have h := congrArg (fun v => ‖v‖ ^ 2) e
    simp only [norm_sq_shrinkPlane] at h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    linarith
  rw [shrinkPlane, shrinkPlane, h] at e
  exact smul_right_injective _ (shrinkFactor_pos q).ne' e

/-- The derivative of the shrinking has positive determinant. -/
lemma cross_fderiv_shrinkPlane_pos (p : EuclideanSpace ℝ (Fin 2)) :
    0 < SmoothDisc.cross (fderiv ℝ shrinkPlane p (EuclideanSpace.single 0 1))
      (fderiv ℝ shrinkPlane p (EuclideanSpace.single 1 1)) := by
  have hden : (0 : ℝ) < 1 + 4 * ‖p‖ ^ 2 := by positivity
  have ha : HasDerivAt (fun x : ℝ => 2 / (1 + 4 * x)) (-(8 / (1 + 4 * ‖p‖ ^ 2) ^ 2)) (‖p‖ ^ 2) :=
    ((hasDerivAt_const (‖p‖ ^ 2) (2 : ℝ)).div (((hasDerivAt_id' _).const_mul 4).const_add 1)
      hden.ne').congr_deriv (by ring)
  have hs := ((ha.sqrt (by positivity)).comp_hasFDerivAt p
    (hasStrictFDerivAt_norm_sq p).hasFDerivAt).smul (hasFDerivAt_id p)
  have he : HasFDerivAt shrinkPlane _ p := hs
  rw [he.fderiv]
  generalize hρ : √(2 / (1 + 4 * ‖p‖ ^ 2)) = ρ
  have hρ0 : 0 < ρ := hρ ▸ shrinkFactor_pos p
  have hρ2 : ρ ^ 2 = 2 / (1 + 4 * ‖p‖ ^ 2) := hρ ▸ Real.sq_sqrt (by positivity)
  set k := -(8 / (1 + 4 * ‖p‖ ^ 2) ^ 2) / (2 * ρ) with hk
  simp only [SmoothDisc.cross, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, Function.comp_apply, id_eq, hρ, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
    smul_eq_mul, nsmul_eq_mul, starRingEnd_apply, star_trivial, Fin.isValue, Nat.cast_ofNat,
    one_mul, mul_one, mul_zero, one_ne_zero, zero_ne_one, ↓reduceIte, zero_add]
  have hkρ : ρ * k = -(4 / (1 + 4 * ‖p‖ ^ 2) ^ 2) := by
    rw [hk]
    field_simp
    ring
  have hn : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have key : ρ ^ 2 + 2 * (ρ * k) * ‖p‖ ^ 2 = 2 / (1 + 4 * ‖p‖ ^ 2) ^ 2 := by
    rw [hkρ, hρ2]
    field_simp
    ring
  have : 0 < ρ ^ 2 + 2 * (ρ * k) * (p 0 ^ 2 + p 1 ^ 2) := by
    rw [← hn, key]
    positivity
  linarith

/-- The shrinking as a map of the half plane in itself. -/
def shrinkHalf (p : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  ⟨shrinkPlane p.1, show 0 ≤ √_ * p.1 0 from mul_nonneg (Real.sqrt_nonneg _) p.2⟩

lemma isPositiveHalfPlaneChart_shrinkHalf :
    IsPositiveHalfPlaneChart (ManifoldOrientation.halfSpace 2) shrinkHalf := by
  have hc := contDiff_shrinkPlane
  have hd : ∀ p : EuclideanHalfSpace 2,
      differential (𝓡∂ 2) (𝓡∂ 2) shrinkHalf p = fderiv ℝ shrinkPlane p.1 := fun p => by
    have h : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) shrinkHalf p (fderiv ℝ shrinkPlane p.1) := by
      refine ⟨((hc.continuous.comp continuous_subtype_val).subtype_mk _).continuousAt, ?_⟩
      simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
        mfld_simps]
      refine (hc.differentiable (by simp) p.1).hasFDerivAt.hasFDerivWithinAt.congr'
        (fun x hx => ?_) ⟨p, rfl⟩
      obtain ⟨q, rfl⟩ := hx
      exact congrArg shrinkPlane (congrArg Subtype.val ((𝓡∂ 2).left_inv q))
    exact h.mfderiv
  have hframe : ∀ p : EuclideanSpace ℝ (Fin 2), IsPositiveFrame (euclideanOrientation 2) fun i =>
      fderiv ℝ shrinkPlane p
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ)) := fun p =>
    (isPositiveFrame_pair (g := fun j => fderiv ℝ shrinkPlane p (EuclideanSpace.single j (1 : ℝ)))
      rfl rfl).2 (cross_fderiv_shrinkPlane_pos p)
  refine ⟨?_, ?_, fun p => ?_⟩
  · have ho : Topology.IsOpenEmbedding shrinkPlane :=
      .of_continuous_injective_isOpenMap hc.continuous injective_shrinkPlane
        (isOpenMap_of_bijective_mfderiv (hc.contMDiff.of_le (by simp)) fun p => by
          rw [mfderiv_eq_fderiv]
          exact StatedCharacter.bijective_of_isPositiveFrame (hframe p))
    have hpre : shrinkPlane ⁻¹' {v | 0 ≤ v 0} = {v | 0 ≤ v 0} := by
      ext v
      show 0 ≤ √_ * v 0 ↔ 0 ≤ v 0
      exact mul_nonneg_iff_of_pos_left (shrinkFactor_pos v)
    refine ⟨(ho.isEmbedding.comp Topology.IsEmbedding.subtypeVal).codRestrict _
      fun p => (shrinkHalf p).2, ?_⟩
    rw [show range shrinkHalf = Subtype.val ⁻¹' range shrinkPlane by
      ext q
      refine ⟨fun ⟨p, hp⟩ => ⟨p.1, congrArg Subtype.val hp⟩, fun ⟨v, hv⟩ => ?_⟩
      have hm : v ∈ {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0} := by
        rw [← hpre]
        show 0 ≤ shrinkPlane v 0
        rw [hv]
        exact q.2
      exact ⟨⟨v, hm⟩, Subtype.ext hv⟩]
    exact ho.isOpen_range.preimage continuous_subtype_val
  · refine contMDiff_iff.2 ⟨(hc.continuous.comp continuous_subtype_val).subtype_mk _,
      fun a b => ?_⟩
    simp only [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq, mfld_simps]
    refine hc.contDiffOn.congr fun x hx => ?_
    obtain ⟨q, rfl⟩ := hx
    exact congrArg shrinkPlane (congrArg Subtype.val ((𝓡∂ 2).left_inv q))
  · rw [hd]
    exact hframe p.1

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : ManifoldOrientation (𝓡∂ 2) F}

namespace StatedSkeinAlgebra

variable {R : Type*} [CommRing R] {u : Rˣ} {α β : StatedTangle F}

omit [T2Space F] in
/-- The classes of isotopic tangles are equal. -/
lemma mk_congr {α β : StatedTangle F} (h : α.IsIsotopic β) : mk o u α = mk o u β := by
  unfold mk freeClass
  rw [show TangleClass.mk α = TangleClass.mk β from Quotient.sound h]

/-- A small arc with the higher end negative and the lower one positive is `-u⁻⁵`. -/
theorem mk_capExtension_reversed (h : IsCapExtension o (-1) 1 β α) :
    mk o u α = -(↑u⁻¹ : R) ^ 5 • mk o u β := by
  obtain ⟨ψ, c, r, hψ, hk, hgap, hα⟩ := h
  have hval : ∀ q : EuclideanHalfSpace 2, ∀ z : ℝ, z ∈ Ioo (c - r) (c + r) →
      ∃ p ∈ halfBox, column (ψ ∘ halfPlanePoint) c r p = (ψ (shrinkHalf q), z) := fun q z hz => by
    set v := (shrinkHalf q).1
    have hv : ‖v‖ ^ 2 < 1 := by
      rw [show v = shrinkPlane q.1 from rfl, norm_sq_shrinkPlane, div_lt_one (by positivity)]
      nlinarith [sq_nonneg ‖q.1‖]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hv
    refine ⟨modelPoint (v 0) (v 1) ((z - c) / r), ⟨(shrinkHalf q).2, modelPoint_mem_modelBox.2
      ⟨abs_lt.2 ⟨by nlinarith, by nlinarith⟩, abs_lt.2 ⟨by nlinarith, by nlinarith⟩, ?_⟩⟩,
      Prod.ext (congrArg ψ (Subtype.ext ?_)) ?_⟩
    · rw [abs_lt, lt_div_iff₀ hk.1, div_lt_iff₀ hk.1]
      constructor <;> linarith [hz.1, hz.2]
    · rw [val_halfPlanePoint (by exact (shrinkHalf q).2)]
      ext i
      fin_cases i <;> rfl
    · show c + r * ((z - c) / r) = z
      field_simp [hk.1.ne']
      ring
  have hz : shrinkHalf (halfPlanePoint 0) = halfPlanePoint 0 :=
    Subtype.ext (by
      rw [show (halfPlanePoint 0 : EuclideanHalfSpace 2) = ⟨0, le_rfl⟩ from
        Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp [halfPlanePoint])]
      simp [shrinkHalf, shrinkPlane])
  have hf : IsFreeColumn o (ψ ∘ shrinkHalf) c r β :=
    { chart := hψ.comp isPositiveHalfPlaneChart_shrinkHalf
      pos := hk.1
      low := hk.2.1
      high := hk.2.2.1
      free := fun q z hz => by
        obtain ⟨p, hp, e⟩ := hval q z hz
        rintro ⟨k, hk', e'⟩
        exact Set.disjoint_left.1 hk.2.2.2 ⟨k, hk', e'⟩ ⟨p, hp, e⟩
      gap := by rwa [Function.comp_apply, hz] }
  have hfix : ∀ p ∈ capModel ∩ halfBox,
      ((ψ ∘ shrinkHalf) ∘ halfPlanePoint) p = (ψ ∘ halfPlanePoint) p := by
    rintro p ⟨⟨hp, -⟩, h0, -⟩
    refine congrArg ψ (Subtype.ext ?_)
    show shrinkPlane (halfPlanePoint p).1 = (halfPlanePoint p).1
    have hn : ‖(halfPlanePoint p).1‖ ^ 2 = 1 / 4 := by
      rw [val_halfPlanePoint h0, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simpa using hp
    rw [shrinkPlane, hn]
    norm_num
  have hempty : (hf.insert (StatedTangle.empty _)).IsIsotopic β := by
    refine StatedTangle.isIsotopic_of_statedEnds_eq ?_ ?_
    · rw [hf.support_insert, StatedTangle.support_empty, image_empty, union_empty]
    · rw [hf.statedEnds_insert, StatedTangle.statedEnds_empty, image_empty, union_empty]
  have hcol : ∀ ε ε' : ℤˣ, AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r β.support β.statedEnds
      capModel {(capHighEnd, ε), (capLowEnd, ε')} (hf.insert (capStated ε ε')) := fun ε ε' => by
    have hh := hf.agreesInColumn_insert (cap_agrees ε ε')
    rw [show 2 * r * (1 / 2) + (c - r) = c by ring, show 2 * r * (1 / 2) = r by ring, image_empty,
      image_empty, union_empty, union_empty, ← Function.comp_assoc,
      Function.comp_id] at hh
    refine ⟨hh.1.trans ?_, hh.2.trans ?_⟩
    · congr 1
      refine image_congr fun p hp => ?_
      exact framedPoint_ext (Prod.ext (hfix p hp) rfl) rfl
    · congr 1
      refine image_congr fun q hq => ?_
      refine Prod.ext (Prod.ext (hfix q.1 ?_) rfl) rfl
      have hbox : StatedCharacter.capArc '' Icc 0 1 ⊆ capModel ∩ halfBox :=
        StatedCharacter.capModel_inter_halfBox.symm.subset
      rcases hq with rfl | rfl
      · exact hbox ⟨0, left_mem_Icc.2 zero_le_one, StatedCharacter.capArc_ends.1⟩
      · exact hbox ⟨1, right_mem_Icc.2 zero_le_one, StatedCharacter.capArc_ends.2⟩
  have hsame : α.IsIsotopic (hf.insert (capStated (-1) 1)) :=
    StatedTangle.isIsotopic_of_statedEnds_eq (hα.1.trans (hcol _ _).1.symm)
      (hα.2.trans (hcol _ _).2.symm)
  have hcap : IsCapExtension o 1 (-1) β (hf.insert (capStated 1 (-1))) :=
    ⟨ψ, c, r, hψ, hk, hgap, hcol _ _⟩
  have hturn : mk o u (hf.insert turnStated) =
      -((u : R) ^ 4 + (↑u⁻¹ : R) ^ 4) • mk o u β := by
    rw [mk_congr (hf.insert_isIsotopic turnStated_isIsotopic_smallCircle),
      mk_trivialLoop (hf.isStatedTrivialLoop_insert isStatedTrivialLoop_smallCircle),
      mk_congr hempty]
    congr 1
    rw [← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    ring
  rw [mk_congr hsame, ← mk_congr (hf.insert_isIsotopic (uStated_isIsotopic_capStated (-1) 1)),
    mk_boundaryTriple (hf.isBoundaryTriple_insert isBoundaryTriple_uStated),
    mk_congr (hf.insert_isIsotopic (uStated_isIsotopic_capStated 1 (-1))), mk_capExtension hcap,
    hturn, smul_smul, smul_smul, ← add_smul]
  congr 1
  ring

end StatedSkeinAlgebra

end Canon.Skein

end
