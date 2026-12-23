import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.GluingMap
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.CylinderDouble
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Reparam
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.UnitIso

/-!
# Absorbing the cylinder over an identity into a side

If the collars of the bottom and top of a bordism with corners meet the collar of the side over
the source all along that collar, the cylinder over the identity of the source glued on at that
side can be absorbed, and on bottom and top the absorption is that of the identity cylinder into
the incoming collars.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon.CornerBordism

open Canon.Manifold

variable {d : ℕ} {X Y : ClosedOrientedManifold d} {W W' : Bordism X Y} (M : CornerBordism W W')

/-- The gluing of the cylinder over the identity cylinder at the side over the source. -/
abbrev unitGluing : CollarGluing (collarModel d) (X.carrier × Icc (0 : ℝ) 1)
    (refl X.idCylinder).carrier M.carrier :=
  (refl X.idCylinder).hgluing M

/-- The same gluing with the cylinder written with its last coordinate across the seam. -/
def unitGluing₀ : CollarGluing (collarModel d) (X.carrier × Icc (0 : ℝ) 1)
    ((X.carrier × Icc (0 : ℝ) 1) × Icc (0 : ℝ) 1) M.carrier where
  collar₁ := cylinderCollarTop (X.carrier × Icc (0 : ℝ) 1)
  collar₂ := M.inSide
  injective₁ := cylinderCollarTop_injective
  injective₂ := M.isOpenEmbedding_inSide.injective
  isLocalDiffeomorph₁ := isLocalDiffeomorph_cylinderCollarTop
  isLocalDiffeomorph₂ := M.isLocalDiffeomorph_inSide
  isClosed₁ := (isCompact_range (isOpenEmbedding_cylinderCollarTop.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed
  isClosed₂ := (isCompact_range (M.isOpenEmbedding_inSide.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed

/-- The diffeomorphism between the two descriptions of the gluing. -/
def unitShuffle : (unitGluing₀ M).Space ≃ₘ^∞⟮cornerModel d, cornerModel d⟯ (unitGluing M).Space :=
  CollarGluing.congr (G := unitGluing₀ M) (G' := unitGluing M)
    (φ := shuffleDiffeomorph (𝓡 d) X.carrier (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1))
    (ψ := Diffeomorph.refl (cornerModel d) M.carrier ∞)
    (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) (fun _ ↦ Eventually.of_forall fun _ ↦ rfl)

/-- The cylinder over the identity cylinder is glued onto the side over the source. -/
theorem isCylinderGluing_unit :
    IsCylinderGluing (collarModel d) (cornerModel d) M.inSide (unitShuffle M ∘ (unitGluing₀ M).inr)
      (unitShuffle M ∘ fun q ↦ (unitGluing₀ M).seam (q.1, -q.2))
      (unitShuffle M ∘ fun p ↦ (unitGluing₀ M).inl (p.1, intervalFlip p.2)) :=
  ((unitGluing₀ M).isCylinderGluing_inr rfl).map (unitShuffle M)

/-- The diffeomorphism that absorbs the cylinder. -/
def unitAbsorb : M.carrier ≃ₘ^∞⟮cornerModel d, cornerModel d⟯ (unitGluing M).Space :=
  (isCylinderGluing_unit M).absorbDiffeomorph

/-- Below height one along the side the absorption lands in the cylinder. -/
theorem unitAbsorb_inSide_of_lt_one {x : X.carrier × Icc (0 : ℝ) 1} {r : EuclideanHalfSpace 1}
    (hr : halfLineCoord r < 1) :
    unitAbsorb M (M.inSide (x, r)) = (unitGluing M).inl ((x.1, intervalMk r), x.2) :=
  (absorbMap_comp (c := (unitGluing₀ M).collar₂) (unitGluing₀ M).injective₂
    (unitShuffle M) _).trans
    (congrArg (unitShuffle M) ((unitGluing₀ M).absorbMap_collar₂_of_lt_one rfl (y := x) hr))

/-- From height one on the absorption slides down the side. -/
theorem unitAbsorb_inSide_of_one_le {x : X.carrier × Icc (0 : ℝ) 1} {r : EuclideanHalfSpace 1}
    (hr : 1 ≤ halfLineCoord r) :
    unitAbsorb M (M.inSide (x, r)) = (unitGluing M).inr
      (M.inSide (x, halfLineMk (stretchDiffeomorph.symm (halfLineCoord r)))) :=
  (absorbMap_comp (c := (unitGluing₀ M).collar₂) (unitGluing₀ M).injective₂
    (unitShuffle M) _).trans
    (congrArg (unitShuffle M) ((unitGluing₀ M).absorbMap_collar₂_of_one_le rfl (y := x) hr))

/-- Off the side up to height five the absorption is the inclusion. -/
theorem unitAbsorb_of_notMem {a : M.carrier}
    (ha : a ∉ M.inSide '' {p | halfLineCoord p.2 ≤ 5}) :
    unitAbsorb M a = (unitGluing M).inr a :=
  (isCylinderGluing_unit M).absorbMap_eq_left ha

/-- The absorption preserves orientations. -/
theorem isOrientationPreserving_unitAbsorb :
    IsOrientationPreserving M.orientation ((refl X.idCylinder).hcompOrientation M)
      (unitAbsorb M) :=
  (isCylinderGluing_unit M).isOrientationPreserving_absorbMap fun a ha ↦
    (unitGluing M).preservesOrientationAt_inr
      (hc₁ := (refl X.idCylinder).isOrientationPreserving_outSide)
      (hc₂ := M.isOrientationReversing_inSide) (w := a) fun ⟨y, hy⟩ ↦ ha y hy

/-- The identity cylinder glued onto the incoming collar of a bordism. -/
abbrev inGluing (V : Bordism X Y) : CollarGluing (𝓡 d) X.carrier (X.carrier × Icc (0 : ℝ) 1)
    V.carrier :=
  X.idCylinder.gluing V

/-- The two absorptions agree along a face whose collar meets the side all along the incoming
collar. -/
theorem unitAbsorb_face {V : Bordism X Y}
    (D : CollarGluing.FaceData (inGluing V) (unitGluing M))
    (he : ∀ x s, (D.edge (x, s)).1 = x)
    (h₁ : ∀ x t s, D.face₁ ((x, t), s) = ((x, t), (D.edge (x, s)).2))
    (hcompat : ∀ p : X.Collar, ∀ᶠ q : X.Collar × EuclideanHalfSpace 1 in 𝓝 (p, 0),
      D.face₂ (V.inCollar q.1, q.2) = M.inSide (D.edge (q.1.1, q.2), q.1.2))
    (hfar : ∀ v, v ∉ range V.inCollar → D.face₂ (v, 0) ∉ M.inSide '' {p | halfLineCoord p.2 ≤ 5})
    (v : V.carrier) :
    ∀ᶠ p : V.Collar in 𝓝 (v, 0),
      unitAbsorb M (D.face₂ p) =
        D.collar ((Bordism.Iso.leftUnit V).toDiffeomorph.symm p.1, p.2) := by
  have hw : 0 < D.width / 8 := by linarith [D.width_pos]
  by_cases hv : v ∈ range V.inCollar
  · obtain ⟨⟨x, r⟩, rfl⟩ := hv
    let T : EuclideanHalfSpace 1 → EuclideanHalfSpace 1 :=
      fun z ↦ halfLineMk (stretchDiffeomorph.symm (halfLineCoord z))
    have hT : Continuous fun q : X.Collar × EuclideanHalfSpace 1 ↦ (((q.1.1, T q.1.2), q.2) :
        X.Collar × EuclideanHalfSpace 1) := by
      have : Continuous T := continuous_halfLineMk.comp
        (stretchDiffeomorph.symm.continuous.comp continuous_halfLineCoord)
      fun_prop
    refine Eventually.filter_mono ((V.isOpenEmbedding_inCollar.prodMap
      IsOpenEmbedding.id).isOpenMap.nhds_le ((x, r), (0 : EuclideanHalfSpace 1)))
      (eventually_map.2 ?_)
    filter_upwards [hcompat (x, r), (hT.tendsto ((x, r), 0)).eventually (hcompat (x, T r)),
      Bordism.eventually_halfLineCoord_lt (x, r) hw] with q hq hq' hs
    obtain ⟨⟨x', r'⟩, s⟩ := q
    refine (congrArg (unitAbsorb M) hq).trans ?_
    rcases lt_or_ge (halfLineCoord r') 1 with hr | hr
    · rw [unitAbsorb_inSide_of_lt_one M hr, he]
      refine Eq.trans ?_ (congrArg (fun z ↦ D.collar (z, s))
        ((inGluing V).absorbMap_collar₂_of_lt_one rfl (y := x') hr)).symm
      exact ((D.collar_inl_of_le (a := (x', intervalMk r')) hs.le).trans
        (congrArg (unitGluing M).inl (h₁ x' (intervalMk r') s))).symm
    · rw [unitAbsorb_inSide_of_one_le M hr]
      refine Eq.trans ?_ (congrArg (fun z ↦ D.collar (z, s))
        ((inGluing V).absorbMap_collar₂_of_one_le rfl (y := x') hr)).symm
      exact ((D.collar_inr_of_le (b := V.inCollar (x', T r')) hs.le).trans
        (congrArg (unitGluing M).inr hq')).symm
  · have hclosed : IsClosed (M.inSide '' {p | halfLineCoord p.2 ≤ 5}) :=
      ((((isCompact_univ (X := X.carrier × Icc (0 : ℝ) 1)).prod
        ((isCompact_Icc (a := (0 : ℝ)) (b := 5)).image continuous_halfLineMk)).of_isClosed_subset
        (isClosed_le (continuous_halfLineCoord.comp continuous_snd) continuous_const)
        fun p hp ↦ ⟨mem_univ _, _, ⟨halfLineCoord_nonneg _, hp⟩, halfLineMk_coord _⟩).image
          M.isOpenEmbedding_inSide.continuous).isClosed
    have hclosed' : IsClosed (V.inCollar '' {p | halfLineCoord p.2 ≤ 5}) :=
      ((((isCompact_univ (X := X.carrier)).prod
        ((isCompact_Icc (a := (0 : ℝ)) (b := 5)).image continuous_halfLineMk)).of_isClosed_subset
        (isClosed_le (continuous_halfLineCoord.comp continuous_snd) continuous_const)
        fun p hp ↦ ⟨mem_univ _, _, ⟨halfLineCoord_nonneg _, hp⟩, halfLineMk_coord _⟩).image
          V.isOpenEmbedding_inCollar.continuous).isClosed
    filter_upwards [(hclosed.isOpen_compl.preimage
        D.isLocalDiffeomorph_face₂.contMDiff.continuous).mem_nhds (hfar v hv),
      (hclosed'.isOpen_compl.preimage continuous_fst).mem_nhds
        (show (v, (0 : EuclideanHalfSpace 1)).1 ∈ (V.inCollar '' {p | halfLineCoord p.2 ≤ 5})ᶜ from
          fun h ↦ hv (image_subset_range _ _ h)),
      Bordism.eventually_halfLineCoord_lt v hw] with p hp hp' hs
    rw [unitAbsorb_of_notMem M hp]
    have e : (Bordism.Iso.leftUnit V).toDiffeomorph.symm p.1 = (inGluing V).inr p.1 :=
      ((inGluing V).isCylinderGluing_inr rfl).absorbMap_eq_left hp'
    rw [e]
    exact (D.collar_inr_of_le hs.le).symm

/-- If bottom and top collars meet the side over the source all along the incoming collars, the
unit diffeomorphisms are natural at the bordism with corners. -/
theorem postcomp_leftUnit_of_compat
    (hbot : ∀ p : X.Collar, ∀ᶠ q : X.Collar × EuclideanHalfSpace 1 in 𝓝 (p, 0),
      M.botCollar (W.inCollar q.1, q.2) =
        M.inSide (cylinderCollarBot X.carrier (q.1.1, q.2), q.1.2))
    (htop : ∀ p : X.Collar, ∀ᶠ q : X.Collar × EuclideanHalfSpace 1 in 𝓝 (p, 0),
      M.topCollar (W'.inCollar q.1, q.2) =
        M.inSide (cylinderCollarTop X.carrier (q.1.1, q.2), q.1.2))
    (hbot' : ∀ w, w ∉ range W.inCollar →
      M.botCollar (w, 0) ∉ M.inSide '' {p | halfLineCoord p.2 ≤ 5})
    (htop' : ∀ w, w ∉ range W'.inCollar →
      M.topCollar (w, 0) ∉ M.inSide '' {p | halfLineCoord p.2 ≤ 5}) :
    IsEquivalent (M.postcomp (Bordism.Iso.leftUnit W').symm)
      (((refl X.idCylinder).hcomp M).precomp (Bordism.Iso.leftUnit W).symm) := by
  refine ⟨unitAbsorb M, isOrientationPreserving_unitAbsorb M,
    unitAbsorb_face M (botFace (refl X.idCylinder) M) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hbot hbot',
    fun q ↦ ?_, fun x ↦ ?_, fun y ↦ Eventually.of_forall fun p ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := (Bordism.Iso.leftUnit W').toDiffeomorph.symm.surjective q
    have hc := (((Bordism.Iso.leftUnit W').toDiffeomorph.continuous.prodMap continuous_id).tendsto'
      ((Bordism.Iso.leftUnit W').toDiffeomorph.symm v, (0 : EuclideanHalfSpace 1)) (v, 0)
      (Prod.ext ((Bordism.Iso.leftUnit W').toDiffeomorph.apply_symm_apply v) rfl)).eventually
      (unitAbsorb_face M (topFace (refl X.idCylinder) M) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
        htop htop' v)
    exact hc.mono fun p hp ↦ hp.trans (congrArg (fun z ↦ (topFace (refl X.idCylinder) M).collar
      (z, p.2)) ((Bordism.Iso.leftUnit W').toDiffeomorph.symm_apply_apply p.1))
  · filter_upwards [Bordism.eventually_halfLineCoord_lt x (by norm_num : (0 : ℝ) < 1 / 16)]
      with p hp
    refine (unitAbsorb_inSide_of_lt_one M (x := p.1) (r := p.2) (by linarith)).trans ?_
    refine congrArg (unitGluing M).inl (Prod.ext (Prod.ext rfl (Subtype.ext ?_)) rfl)
    rw [coe_intervalMk (by linarith)]
    exact (collarProfile_of_le hp.le).symm
  · exact unitAbsorb_of_notMem M fun ⟨p', _, hp'⟩ ↦
      disjoint_left.1 M.disjoint_sides ⟨p', hp'⟩ ⟨p, rfl⟩

end Canon.CornerBordism
