import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.GluingMap
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.CylinderDouble
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Reparam
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.UnitIso

/-!
# Absorbing the cylinder over an identity into the side over the target

If the collars of the bottom and top of a bordism with corners meet the collar of the side over
the target all along that collar, the cylinder over the identity of the target glued on at that
side can be absorbed, and on bottom and top the absorption is that of the identity cylinder into
the outgoing collars.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon.CornerBordism

open Canon.Manifold

variable {d : ℕ} {X Y : ClosedOrientedManifold d} {W W' : Bordism X Y} (M : CornerBordism W W')

/-- The gluing of the cylinder over the identity cylinder at the side over the target. -/
abbrev rightUnitGluing : CollarGluing (collarModel d) (Y.carrier × Icc (0 : ℝ) 1)
    M.carrier (refl Y.idCylinder).carrier :=
  M.hgluing (refl Y.idCylinder)

/-- The same gluing with the cylinder written with its last coordinate across the seam. -/
def rightUnitGluing₀ : CollarGluing (collarModel d) (Y.carrier × Icc (0 : ℝ) 1) M.carrier
    ((Y.carrier × Icc (0 : ℝ) 1) × Icc (0 : ℝ) 1) where
  collar₁ := M.outSide
  collar₂ := cylinderCollarBot (Y.carrier × Icc (0 : ℝ) 1)
  injective₁ := M.isOpenEmbedding_outSide.injective
  injective₂ := isOpenEmbedding_cylinderCollarBot.injective
  isLocalDiffeomorph₁ := M.isLocalDiffeomorph_outSide
  isLocalDiffeomorph₂ := isLocalDiffeomorph_cylinderCollarBot
  isClosed₁ := (isCompact_range (M.isOpenEmbedding_outSide.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed
  isClosed₂ := (isCompact_range (isOpenEmbedding_cylinderCollarBot.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed

/-- The diffeomorphism between the two descriptions of the gluing. -/
def rightUnitShuffle :
    (rightUnitGluing₀ M).Space ≃ₘ^∞⟮cornerModel d, cornerModel d⟯ (rightUnitGluing M).Space :=
  CollarGluing.congr (G := rightUnitGluing₀ M) (G' := rightUnitGluing M)
    (φ := Diffeomorph.refl (cornerModel d) M.carrier ∞)
    (ψ := shuffleDiffeomorph (𝓡 d) Y.carrier (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1))
    (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) (fun _ ↦ Eventually.of_forall fun _ ↦ rfl)

/-- The cylinder over the identity cylinder is glued onto the side over the target. -/
theorem isCylinderGluing_rightUnit :
    IsCylinderGluing (collarModel d) (cornerModel d) M.outSide
      (rightUnitShuffle M ∘ (rightUnitGluing₀ M).inl)
      (rightUnitShuffle M ∘ (rightUnitGluing₀ M).seam)
      (rightUnitShuffle M ∘ (rightUnitGluing₀ M).inr) :=
  ((rightUnitGluing₀ M).isCylinderGluing_inl rfl).map (rightUnitShuffle M)

/-- The diffeomorphism that absorbs the cylinder. -/
def rightUnitAbsorb :
    M.carrier ≃ₘ^∞⟮cornerModel d, cornerModel d⟯ (rightUnitGluing M).Space :=
  (isCylinderGluing_rightUnit M).absorbDiffeomorph

/-- Below height one along the side the absorption lands in the cylinder. -/
theorem rightUnitAbsorb_outSide_of_lt_one {y : Y.carrier × Icc (0 : ℝ) 1}
    {r : EuclideanHalfSpace 1} (hr : halfLineCoord r < 1) :
    rightUnitAbsorb M (M.outSide (y, r)) =
      (rightUnitGluing M).inr ((y.1, intervalFlip (intervalMk r)), y.2) :=
  (absorbMap_comp (c := (rightUnitGluing₀ M).collar₁) (rightUnitGluing₀ M).injective₁
    (rightUnitShuffle M) _).trans
    (congrArg (rightUnitShuffle M)
      ((rightUnitGluing₀ M).absorbMap_collar₁_of_lt_one rfl (y := y) hr))

/-- From height one on the absorption slides down the side. -/
theorem rightUnitAbsorb_outSide_of_one_le {y : Y.carrier × Icc (0 : ℝ) 1}
    {r : EuclideanHalfSpace 1} (hr : 1 ≤ halfLineCoord r) :
    rightUnitAbsorb M (M.outSide (y, r)) = (rightUnitGluing M).inl
      (M.outSide (y, halfLineMk (stretchDiffeomorph.symm (halfLineCoord r)))) :=
  (absorbMap_comp (c := (rightUnitGluing₀ M).collar₁) (rightUnitGluing₀ M).injective₁
    (rightUnitShuffle M) _).trans
    (congrArg (rightUnitShuffle M)
      ((rightUnitGluing₀ M).absorbMap_collar₁_of_one_le rfl (y := y) hr))

/-- Off the side up to height five the absorption is the inclusion. -/
theorem rightUnitAbsorb_of_notMem {a : M.carrier}
    (ha : a ∉ M.outSide '' {p | halfLineCoord p.2 ≤ 5}) :
    rightUnitAbsorb M a = (rightUnitGluing M).inl a :=
  (isCylinderGluing_rightUnit M).absorbMap_eq_left ha

/-- The absorption preserves orientations. -/
theorem isOrientationPreserving_rightUnitAbsorb :
    IsOrientationPreserving M.orientation (M.hcompOrientation (refl Y.idCylinder))
      (rightUnitAbsorb M) :=
  (isCylinderGluing_rightUnit M).isOrientationPreserving_absorbMap fun a ha ↦
    (rightUnitGluing M).preservesOrientationAt_inl
      (hc₁ := M.isOrientationPreserving_outSide)
      (hc₂ := (refl Y.idCylinder).isOrientationReversing_inSide) (w := a)
      fun ⟨y, hy⟩ ↦ ha y hy

/-- The identity cylinder glued onto the outgoing collar of a bordism. -/
abbrev outGluing (V : Bordism X Y) : CollarGluing (𝓡 d) Y.carrier V.carrier
    (Y.carrier × Icc (0 : ℝ) 1) :=
  V.gluing Y.idCylinder

/-- The two absorptions agree along a face whose collar meets the side all along the outgoing
collar. -/
theorem rightUnitAbsorb_face {V : Bordism X Y}
    (D : CollarGluing.FaceData (outGluing V) (rightUnitGluing M))
    (he : ∀ y s, (D.edge (y, s)).1 = y)
    (h₂ : ∀ y t s, D.face₂ ((y, t), s) = ((y, t), (D.edge (y, s)).2))
    (hcompat : ∀ p : Y.Collar, ∀ᶠ q : Y.Collar × EuclideanHalfSpace 1 in 𝓝 (p, 0),
      D.face₁ (V.outCollar q.1, q.2) = M.outSide (D.edge (q.1.1, q.2), q.1.2))
    (hfar : ∀ v, v ∉ range V.outCollar →
      D.face₁ (v, 0) ∉ M.outSide '' {p | halfLineCoord p.2 ≤ 5})
    (v : V.carrier) :
    ∀ᶠ p : V.Collar in 𝓝 (v, 0),
      rightUnitAbsorb M (D.face₁ p) =
        D.collar ((Bordism.Iso.rightUnit V).toDiffeomorph.symm p.1, p.2) := by
  have hw : 0 < D.width / 8 := by linarith [D.width_pos]
  by_cases hv : v ∈ range V.outCollar
  · obtain ⟨⟨y, r⟩, rfl⟩ := hv
    let T : EuclideanHalfSpace 1 → EuclideanHalfSpace 1 :=
      fun z ↦ halfLineMk (stretchDiffeomorph.symm (halfLineCoord z))
    have hT : Continuous fun q : Y.Collar × EuclideanHalfSpace 1 ↦ (((q.1.1, T q.1.2), q.2) :
        Y.Collar × EuclideanHalfSpace 1) := by
      have : Continuous T := continuous_halfLineMk.comp
        (stretchDiffeomorph.symm.continuous.comp continuous_halfLineCoord)
      fun_prop
    refine Eventually.filter_mono ((V.isOpenEmbedding_outCollar.prodMap
      IsOpenEmbedding.id).isOpenMap.nhds_le ((y, r), (0 : EuclideanHalfSpace 1)))
      (eventually_map.2 ?_)
    filter_upwards [hcompat (y, r), (hT.tendsto ((y, r), 0)).eventually (hcompat (y, T r)),
      Bordism.eventually_halfLineCoord_lt (y, r) hw] with q hq hq' hs
    obtain ⟨⟨y', r'⟩, s⟩ := q
    refine (congrArg (rightUnitAbsorb M) hq).trans ?_
    rcases lt_or_ge (halfLineCoord r') 1 with hr | hr
    · rw [rightUnitAbsorb_outSide_of_lt_one M hr, he]
      refine Eq.trans ?_ (congrArg (fun z ↦ D.collar (z, s))
        ((outGluing V).absorbMap_collar₁_of_lt_one rfl (y := y') hr)).symm
      exact ((D.collar_inr_of_le (b := (y', intervalFlip (intervalMk r'))) hs.le).trans
        (congrArg (rightUnitGluing M).inr (h₂ y' (intervalFlip (intervalMk r')) s))).symm
    · rw [rightUnitAbsorb_outSide_of_one_le M hr]
      refine Eq.trans ?_ (congrArg (fun z ↦ D.collar (z, s))
        ((outGluing V).absorbMap_collar₁_of_one_le rfl (y := y') hr)).symm
      exact ((D.collar_inl_of_le (a := V.outCollar (y', T r')) hs.le).trans
        (congrArg (rightUnitGluing M).inl hq')).symm
  · have hclosed : IsClosed (M.outSide '' {p | halfLineCoord p.2 ≤ 5}) :=
      ((((isCompact_univ (X := Y.carrier × Icc (0 : ℝ) 1)).prod
        ((isCompact_Icc (a := (0 : ℝ)) (b := 5)).image continuous_halfLineMk)).of_isClosed_subset
        (isClosed_le (continuous_halfLineCoord.comp continuous_snd) continuous_const)
        fun p hp ↦ ⟨mem_univ _, _, ⟨halfLineCoord_nonneg _, hp⟩, halfLineMk_coord _⟩).image
          M.isOpenEmbedding_outSide.continuous).isClosed
    have hclosed' : IsClosed (V.outCollar '' {p | halfLineCoord p.2 ≤ 5}) :=
      ((((isCompact_univ (X := Y.carrier)).prod
        ((isCompact_Icc (a := (0 : ℝ)) (b := 5)).image continuous_halfLineMk)).of_isClosed_subset
        (isClosed_le (continuous_halfLineCoord.comp continuous_snd) continuous_const)
        fun p hp ↦ ⟨mem_univ _, _, ⟨halfLineCoord_nonneg _, hp⟩, halfLineMk_coord _⟩).image
          V.isOpenEmbedding_outCollar.continuous).isClosed
    filter_upwards [(hclosed.isOpen_compl.preimage
        D.isLocalDiffeomorph_face₁.contMDiff.continuous).mem_nhds (hfar v hv),
      (hclosed'.isOpen_compl.preimage continuous_fst).mem_nhds
        (show (v, (0 : EuclideanHalfSpace 1)).1 ∈ (V.outCollar '' {p | halfLineCoord p.2 ≤ 5})ᶜ
          from fun h ↦ hv (image_subset_range _ _ h)),
      Bordism.eventually_halfLineCoord_lt v hw] with p hp hp' hs
    rw [rightUnitAbsorb_of_notMem M hp]
    have e : (Bordism.Iso.rightUnit V).toDiffeomorph.symm p.1 = (outGluing V).inl p.1 :=
      ((outGluing V).isCylinderGluing_inl rfl).absorbMap_eq_left hp'
    rw [e]
    exact (D.collar_inl_of_le hs.le).symm

/-- If bottom and top collars meet the side over the target all along the outgoing collars, the
unit diffeomorphisms at the target are natural at the bordism with corners. -/
theorem postcomp_rightUnit_of_compat
    (hbot : ∀ p : Y.Collar, ∀ᶠ q : Y.Collar × EuclideanHalfSpace 1 in 𝓝 (p, 0),
      M.botCollar (W.outCollar q.1, q.2) =
        M.outSide (cylinderCollarBot Y.carrier (q.1.1, q.2), q.1.2))
    (htop : ∀ p : Y.Collar, ∀ᶠ q : Y.Collar × EuclideanHalfSpace 1 in 𝓝 (p, 0),
      M.topCollar (W'.outCollar q.1, q.2) =
        M.outSide (cylinderCollarTop Y.carrier (q.1.1, q.2), q.1.2))
    (hbot' : ∀ w, w ∉ range W.outCollar →
      M.botCollar (w, 0) ∉ M.outSide '' {p | halfLineCoord p.2 ≤ 5})
    (htop' : ∀ w, w ∉ range W'.outCollar →
      M.topCollar (w, 0) ∉ M.outSide '' {p | halfLineCoord p.2 ≤ 5}) :
    IsEquivalent (M.postcomp (Bordism.Iso.rightUnit W').symm)
      ((M.hcomp (refl Y.idCylinder)).precomp (Bordism.Iso.rightUnit W).symm) := by
  refine ⟨rightUnitAbsorb M, isOrientationPreserving_rightUnitAbsorb M,
    rightUnitAbsorb_face M (botFace M (refl Y.idCylinder)) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      hbot hbot',
    fun q ↦ ?_, fun x ↦ Eventually.of_forall fun p ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := (Bordism.Iso.rightUnit W').toDiffeomorph.symm.surjective q
    have hc := (((Bordism.Iso.rightUnit W').toDiffeomorph.continuous.prodMap continuous_id).tendsto'
      ((Bordism.Iso.rightUnit W').toDiffeomorph.symm v, (0 : EuclideanHalfSpace 1)) (v, 0)
      (Prod.ext ((Bordism.Iso.rightUnit W').toDiffeomorph.apply_symm_apply v) rfl)).eventually
      (rightUnitAbsorb_face M (topFace M (refl Y.idCylinder)) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
        htop htop' v)
    exact hc.mono fun p hp ↦ hp.trans (congrArg (fun z ↦ (topFace M (refl Y.idCylinder)).collar
      (z, p.2)) ((Bordism.Iso.rightUnit W').toDiffeomorph.symm_apply_apply p.1))
  · exact rightUnitAbsorb_of_notMem M fun ⟨p', _, hp'⟩ ↦
      disjoint_left.1 M.disjoint_sides ⟨p, rfl⟩ ⟨p', hp'⟩
  · filter_upwards [Bordism.eventually_halfLineCoord_lt y (by norm_num : (0 : ℝ) < 1 / 16)]
      with p hp
    refine (rightUnitAbsorb_outSide_of_lt_one M (y := p.1) (r := p.2) (by linarith)).trans ?_
    refine congrArg (rightUnitGluing M).inr (Prod.ext (Prod.ext rfl ?_) rfl)
    refine congrArg intervalFlip (Subtype.ext ?_)
    rw [coe_intervalMk (by linarith)]
    exact (collarProfile_of_le hp.le).symm

end Canon.CornerBordism
