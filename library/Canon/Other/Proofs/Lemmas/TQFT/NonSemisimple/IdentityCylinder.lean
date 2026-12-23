import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DisjointUnion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SegmentMeridian
import Canon.Other.Proofs.TQFT.NonSemisimple.CobordismCategory

/-!
# Identity cylinders

Over every decorated surface the product with the interval, with one vertical arc at each marked
point and the class pulled back along the projection, is an identity of the surface.

## Main results

* `Canon.DecoratedSurface.identityCylinder`;
* `Canon.DecoratedSurface.exists_isIdentity`.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace Canon.DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] (S : DecoratedSurface r)

/-- The product of the surface with the interval. -/
abbrev Tube : Type := S.surface.carrier × Icc (0 : ℝ) 1

/-- The framing of the arc at a point: its vector times its sign. -/
def strandVector (i : Fin S.numPoints) : EuclideanSpace ℝ (Fin 2) :=
  (if S.sign i then (1 : ℝ) else -1) • (S.point i).2

lemma strandVector_ne_zero (i : Fin S.numPoints) : S.strandVector i ≠ 0 :=
  smul_ne_zero (by split_ifs <;> norm_num) (S.vector_ne_zero i)

/-- The vertical arc at a point, downwards at a positive one, with its constant framing. -/
def strandBand (i : Fin S.numPoints) (t : ℝ) : TangentBundle (collarModel 2) S.Tube :=
  (equivTangentBundleProd (𝓡 2) S.surface.carrier (𝓡∂ 1) (Icc (0 : ℝ) 1)).symm
    (⟨(S.point i).proj, S.strandVector i⟩,
      Bundle.zeroSection (EuclideanSpace ℝ (Fin 1)) _ (segmentHeight (S.sign i) t))

lemma strandBand_proj (i : Fin S.numPoints) (t : ℝ) :
    (S.strandBand i t).proj = ((S.point i).proj, segmentHeight (S.sign i) t) := rfl

lemma strandBand_vector (i : Fin S.numPoints) (t : ℝ) :
    (S.strandBand i t).2 = (S.strandVector i, (0 : EuclideanSpace ℝ (Fin 1))) := rfl

lemma contMDiffOn_segmentHeight (down : Bool) :
    ContMDiffOn 𝓘(ℝ) (𝓡∂ 1) ∞ (segmentHeight down) (Icc 0 1) := by
  refine (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1)).comp
    (f := fun t : ℝ ↦ if down then 1 - t else t) ?_ ?_
  · cases down
    · exact contMDiffOn_id
    · exact (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn
  · intro t ht
    cases down <;> simp <;> constructor <;> linarith [ht.1, ht.2]

lemma contMDiffOn_strandBand (i : Fin S.numPoints) :
    ContMDiffOn 𝓘(ℝ) (collarModel 2).tangent ∞ (S.strandBand i) (Icc 0 1) :=
  (contMDiff_equivTangentBundleProd_symm (n := ∞)).comp_contMDiffOn
    (contMDiffOn_const.prodMk
      ((Bundle.contMDiff_zeroSection ℝ
        (TangentSpace (𝓡∂ 1) : Icc (0 : ℝ) 1 → Type _)).comp_contMDiffOn
          (contMDiffOn_segmentHeight _)))

lemma mfderivWithin_strandBand (i : Fin S.numPoints) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ w : EuclideanSpace ℝ (Fin 1), w ≠ 0 ∧
      (mfderivWithin 𝓘(ℝ) (collarModel 2) (fun u ↦ (S.strandBand i u).proj) (Icc 0 1) t (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = (0, w) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) t :=
    (uniqueDiffOn_Icc one_pos t ht).uniqueMDiffWithinAt
  have hh := (contMDiffOn_segmentHeight (S.sign i) t ht).mdifferentiableWithinAt (by simp)
  refine ⟨mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (segmentHeight (S.sign i)) (Icc 0 1) t (1 : ℝ),
    fun h0 ↦ ?_, ?_⟩
  · have hc := mfderiv_comp_mfderivWithin t
      (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero) hh hu
    have hd : mfderivWithin 𝓘(ℝ) 𝓘(ℝ) (fun u : ℝ ↦ if S.sign i then 1 - u else u) (Icc 0 1) t
        (1 : ℝ) = (if S.sign i then -1 else 1 : ℝ) := by
      rw [mfderivWithin_eq_fderivWithin]
      show fderivWithin ℝ (fun u : ℝ ↦ if S.sign i then 1 - u else u) (Icc 0 1) t (1 : ℝ) = _
      cases S.sign i <;> simp only [if_true, Bool.false_eq_true, if_false] <;>
        rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc one_pos t ht) (by fun_prop)] <;>
        simp [fderiv_eq_smul_deriv]
    rw [mfderivWithin_congr (f₁ := Subtype.val ∘ segmentHeight (S.sign i))
      (f := fun u : ℝ ↦ if S.sign i then 1 - u else u)
      (fun u hu' ↦ coe_segmentHeight _ hu') (coe_segmentHeight _ ht)] at hc
    have h1 := (DFunLike.congr_fun hc (1 : ℝ)).symm.trans hd
    have h2 : (0 : ℝ) = if S.sign i then -1 else 1 := (map_zero (mfderiv (𝓡∂ 1) 𝓘(ℝ)
      (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (segmentHeight (S.sign i) t))).symm.trans
        ((congrArg _ h0).symm.trans h1)
    revert h2
    cases S.sign i <;> simp
  · show mfderivWithin 𝓘(ℝ) (collarModel 2)
      (fun u ↦ ((S.point i).proj, segmentHeight (S.sign i) u)) (Icc 0 1) t (1 : ℝ) = _
    rw [mfderivWithin_prodMk (f := fun _ : ℝ ↦ (S.point i).proj) mdifferentiableWithinAt_const
      hh hu, mfderivWithin_const]
    rfl

/-- The two ends of the arcs as the incoming and the outgoing points: an arc at a positive point
ends at the incoming one. -/
def strandEnd :
    Fin S.numPoints × Fin 2 ≃ Fin S.numPoints ⊕ Fin S.numPoints where
  toFun p := if decide (p.2 = 1) = S.sign p.1 then Sum.inl p.1 else Sum.inr p.1
  invFun := Sum.elim (fun i ↦ (i, if S.sign i then 1 else 0))
    fun i ↦ (i, if S.sign i then 0 else 1)
  left_inv := by
    rintro ⟨i, b⟩
    fin_cases b <;> cases h : S.sign i <;> simp [h]
  right_inv := by
    rintro (i | i) <;> cases h : S.sign i <;> simp [h]

/-- The graph in the tube with one vertical arc at each marked point. -/
@[reducible]
def verticalGraph :
    EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) S.Tube where
  numLoops := 0
  numEdges := S.numPoints
  numCoupons := 0
  numEnds := S.numPoints + S.numPoints
  loop := Fin.elim0
  edge := S.strandBand
  coupon := Fin.elim0
  loopColour := Fin.elim0
  edgeColour := S.colour
  label := Fin.elim0
  endpoint := (S.strandEnd.trans finSumFinEquiv).trans (Equiv.emptySum _ _).symm
  isFramedLinkBand :=
    { smooth := Fin.rec0
      periodic := Fin.rec0
      independent := Fin.rec0
      injective := fun i ↦ i.elim0 }
  smooth_edge := S.contMDiffOn_strandBand
  independent_edge i t ht := by
    obtain ⟨w, hw, e⟩ := S.mfderivWithin_strandBand i ht
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
      ![mfderivWithin 𝓘(ℝ) (collarModel 2) (fun u ↦ (S.strandBand i u).proj) (Icc 0 1) t
        (1 : ℝ), _]
    rw [e, strandBand_vector]
    refine LinearIndependent.pair_iff.2 fun a b hab ↦ ?_
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    change a • (0 : EuclideanSpace ℝ (Fin 2)) + b • S.strandVector i = 0 at h1
    change a • w + b • (0 : EuclideanSpace ℝ (Fin 1)) = 0 at h2
    rw [smul_zero, zero_add] at h1
    rw [smul_zero, add_zero] at h2
    exact ⟨(smul_eq_zero.1 h2).resolve_right hw,
      (smul_eq_zero.1 h1).resolve_right (S.strandVector_ne_zero i)⟩
  smooth_coupon i := i.elim0
  immersed_coupon i := i.elim0
  injOn_edge := by
    rintro ⟨i, s⟩ hs ⟨j, t⟩ ht h
    obtain rfl : i = j := S.injective_point (congrArg Prod.fst h)
    have h' := congrArg (fun q : S.Tube ↦ (q.2 : ℝ)) h
    simp only [strandBand_proj, coe_segmentHeight _ hs, coe_segmentHeight _ ht] at h'
    refine Prod.ext rfl ?_
    show s = t
    revert h'
    cases S.sign i <;> simp
  injOn_coupon p := p.1.elim0
  loop_ne_edge i := i.elim0
  loop_notMem_coupon i := i.elim0
  edge_notMem_coupon _ _ _ i := i.elim0
  end_notMem_coupon _ _ _ _ i := i.elim0
  attached _ _ i := i.elim0

lemma mem_image_verticalGraph {p : S.Tube} : p ∈ S.verticalGraph.image ↔ p.1 ∈ S.points := by
  constructor
  · rintro (h | h)
    · obtain ⟨e, t, -, rfl⟩ := mem_iUnion.1 h
      rcases e with e | e
      · exact Fin.elim0 e
      · exact ⟨e, rfl⟩
    · exact Fin.elim0 (mem_iUnion.1 h).choose
  · rintro ⟨i, hi⟩
    let t : ℝ := if S.sign i then 1 - (p.2 : ℝ) else p.2
    have ht : t ∈ Icc (0 : ℝ) 1 := by
      show (if _ then _ else _) ∈ Icc (0 : ℝ) 1
      cases S.sign i <;> simp; (try constructor) <;> linarith [p.2.2.1, p.2.2.2]
    refine Or.inl (mem_iUnion.2 ⟨Sum.inr i, t, ht, Prod.ext hi (Subtype.ext ?_)⟩)
    show (segmentHeight (S.sign i) t : ℝ) = p.2
    rw [coe_segmentHeight _ ht]
    cases h : S.sign i <;> simp [t, h]

/-- The cylinder of the identity of the surface, as a bordism. -/
abbrev identityBordism : Bordism S.surface S.surface :=
  Bordism.cylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
    (isOrientationPreserving_id S.surface.orientation)

lemma identityBordism_inFace (x : S.surface.carrier) : S.identityBordism.inFace x = (x, 0) :=
  Manifold.cylinderCollarBot_zero x

lemma identityBordism_outFace (x : S.surface.carrier) : S.identityBordism.outFace x = (x, 1) :=
  Manifold.cylinderCollarTop_zero x

/-- An end of a vertical arc at a horizontal copy of the surface is a marked end there. -/
lemma isMarkedEnd_strand {face : S.surface.carrier → S.Tube} {a : Icc (0 : ℝ) 1}
    (hf : ∀ x, face x = (x, a)) (i : Fin S.numPoints) (b : Fin 2)
    (hb : segmentHeight (S.sign i) ((b : ℕ) : ℝ) = a) :
    IsMarkedEnd S.verticalGraph face (S.point i) (S.sign i) (S.colour i) i b := by
  have ht : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩
  have e : ∀ v, differential (𝓡 2) (collarModel 2) face (S.point i).proj v =
      ((v : EuclideanSpace ℝ (Fin 2)), (0 : EuclideanSpace ℝ (Fin 1))) := fun v ↦ by
    rw [show face = fun x ↦ (x, a) from funext hf]
    show mfderiv (𝓡 2) (collarModel 2) (fun x ↦ (x, a)) (S.point i).proj v = _
    rw [mfderiv_prod_left]
    rfl
  refine ⟨rfl, ?_, ?_, 1, one_pos, ?_⟩
  · rw [hf, ← hb]
    rfl
  · rintro ⟨v, hv⟩
    obtain ⟨w, hw, e'⟩ := S.mfderivWithin_strandBand i ht
    exact hw (congrArg Prod.snd (e'.symm.trans (hv.symm.trans (e v))))
  · rw [one_smul]
    exact (e _).symm

/-- The projection of the complement of the vertical graph. -/
def tubeProjection : C(↥S.verticalGraph.imageᶜ, S.Punctured) :=
  ⟨fun p ↦ ⟨(p.1 : S.Tube).1, fun h ↦ p.2 (S.mem_image_verticalGraph.2 h)⟩,
    (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩

lemma mapsTo_tubeProjection : MapsTo S.tubeProjection
    (Subtype.val ⁻¹' (S.identityBordism.inFace '' range S.basePoint ∪
      S.identityBordism.outFace '' range S.basePoint)) S.baseSet := by
  rintro p (⟨x, hx, e⟩ | ⟨x, hx, e⟩) <;> show (p.1 : S.Tube).1 ∈ range S.basePoint
  · rw [← e, identityBordism_inFace]
    exact hx
  · rw [← e, identityBordism_outFace]
    exact hx

lemma map_tubeProjection_face (f : C(S.Punctured, ↥S.verticalGraph.imageᶜ))
    (h : MapsTo f S.baseSet (Subtype.val ⁻¹' (S.identityBordism.inFace '' range S.basePoint ∪
      S.identityBordism.outFace '' range S.basePoint))) (hf : ∀ x, (f x).1.1 = x.1) :
    RelativeCohomologyOne.map f h
      (RelativeCohomologyOne.map S.tubeProjection S.mapsTo_tubeProjection S.omega) = S.omega := by
  rw [RelativeCohomologyOne.map_map, RelativeCohomologyOne.map_congr
    (g := ContinuousMap.id S.Punctured) (ContinuousMap.ext fun x ↦ Subtype.ext (hf x)) _
    (mapsTo_id _), RelativeCohomologyOne.map_id]

/-- The cylinder over a decorated surface with its vertical arcs, of weight zero. -/
@[reducible]
def identityCylinder : DecoratedCobordism S S where
  bordism := S.identityBordism
  weight := 0
  graph := S.verticalGraph
  endEquiv := finSumFinEquiv.symm
  isMarkedEnd i b e h := by
    have he : finSumFinEquiv.symm e = S.strandEnd (i, b) := by
      rw [Equiv.symm_apply_eq]
      exact (Sum.inr.inj h).symm
    rw [he]
    show Sum.elim _ _ (if decide (b = 1) = S.sign i then Sum.inl i else Sum.inr i)
    have hflip : decide (b = 0) = !decide (b = 1) := by fin_cases b <;> rfl
    by_cases hb : decide (b = 1) = S.sign i
    · rw [if_pos hb]
      refine ⟨S.isMarkedEnd_strand (a := 0) S.identityBordism_inFace i b (Subtype.ext ?_), hb⟩
      rw [coe_segmentHeight _ ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩, ← hb]
      fin_cases b <;> simp
    · rw [if_neg hb]
      have hb' : decide (b = 0) = S.sign i := by
        rw [hflip]
        revert hb
        cases decide (b = 1) <;> cases S.sign i <;> simp
      refine ⟨S.isMarkedEnd_strand (a := 1) S.identityBordism_outFace i b (Subtype.ext ?_), hb'⟩
      rw [coe_segmentHeight _ ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩, ← hb']
      fin_cases b <;> simp
  image_inter_boundary := by
    ext p
    constructor
    · rintro ⟨hp, hb⟩
      have hp := S.mem_image_verticalGraph.1 hp
      rw [S.identityBordism.boundary_eq] at hb
      rcases hb with ⟨⟨x, a⟩, ha, rfl⟩ | ⟨⟨x, a⟩, ha, rfl⟩ <;> obtain rfl : a = 0 := ha
      · refine Or.inl ⟨x, ?_, rfl⟩
        rwa [show S.identityBordism.inCollar (x, 0) = (x, 0) from
          S.identityBordism_inFace x] at hp
      · refine Or.inr ⟨x, ?_, rfl⟩
        rwa [show S.identityBordism.outCollar (x, 0) = (x, 1) from
          S.identityBordism_outFace x] at hp
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨S.mem_image_verticalGraph.2 (by rwa [identityBordism_inFace]),
          S.identityBordism.inFace_mem_boundary x⟩
      · exact ⟨S.mem_image_verticalGraph.2 (by rwa [identityBordism_outFace]),
          S.identityBordism.outFace_mem_boundary x⟩
  omega := RelativeCohomologyOne.map S.tubeProjection S.mapsTo_tubeProjection S.omega
  omega_inFace f h hf := S.map_tubeProjection_face f h fun x ↦
    congrArg Prod.fst ((hf x).trans (S.identityBordism_inFace x))
  omega_outFace f h hf := S.map_tubeProjection_face f h fun x ↦
    congrArg Prod.fst ((hf x).trans (S.identityBordism_outFace x))
  omega_meridian e γ hγ := by
    rcases e with e | i
    · exact Fin.elim0 e
    obtain ⟨γ', hγ', hcl⟩ := IsMeridianLoop.exists_isPointMeridian
      (P := S.points) (p := (S.point i).proj) (down := S.sign i)
      (fun x ↦ S.mem_image_verticalGraph) (fun t _ ↦ S.strandBand_proj i t) hγ
      S.tubeProjection fun _ ↦ rfl
    have h1 := ((RelativeCohomologyOne.toHomologyHom_map S.tubeProjection S.mapsTo_tubeProjection
      S.omega (loopHomologyClass γ)).trans (congrArg _
        ((singularHomologyMap_loopHomologyClass S.tubeProjection γ).trans hcl))).trans
          (map_zsmul (RelativeCohomologyOne.toHomologyHom S.omega) _ _)
    exact (congrArg (UnrolledWeightModule.weightDegree · (S.colour i)) h1).mpr
      (S.omega_meridian i γ' hγ')
  admissible x hx := by
    exfalso
    have : ConnectedSpace (Icc (0 : ℝ) 1) :=
      isConnected_iff_connectedSpace.1 (isConnected_Icc zero_le_one)
    refine disjoint_left.1 hx ?_ ⟨x.1, rfl⟩
    exact (isPreconnected_range (f := fun t : Icc (0 : ℝ) 1 ↦ (x.1, t))
      (continuous_const.prodMk continuous_id)).subset_connectedComponent ⟨x.2, rfl⟩
      ⟨0, (S.identityBordism_inFace x.1).symm⟩

/-- The identity map carries the decorations. -/
theorem carriesDecorations_refl :
    DecoratedCobordism.CarriesDecorations (S := S) (T := S) (Diffeomorph.refl _ _ _) := by
  refine ⟨image_id _, fun p ↦ ⟨p, rfl, rfl, rfl, 1, one_pos, ?_⟩, image_id _, fun g h hg ↦ ?_⟩
  · rw [one_smul, differential, show ⇑(Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) = id from rfl,
      mfderiv_id]
    rfl
  · obtain rfl : g = ContinuousMap.id _ := ContinuousMap.ext fun y ↦ Subtype.ext (hg y)
    exact RelativeCohomologyOne.map_id _

/-- The cylinder over a decorated surface is an identity of it. -/
theorem isIdentity_identityCylinder : S.identityCylinder.IsIdentity := by
  refine ⟨S.carriesDecorations_refl, Diffeomorph.refl _ _ _,
    ⟨rfl, rfl, rfl, isOrientationPreserving_id _, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_⟩,
    S.tubeProjection, S.mapsTo_tubeProjection, fun _ ↦ rfl, rfl⟩
  · ext p
    exact ⟨fun ⟨q, hq, e⟩ ↦ e ▸ S.mem_image_verticalGraph.1 hq,
      fun hp ↦ ⟨p, S.mem_image_verticalGraph.2 hp, rfl⟩⟩
  · rintro (e | i) t - p hp
    · exact Fin.elim0 e
    obtain rfl : i = p := S.injective_point hp
    refine ⟨1, one_pos, ?_⟩
    rw [one_smul, differential, show ⇑(Diffeomorph.refl (collarModel 2)
      S.identityBordism.carrier ∞) = id from rfl, mfderiv_id]
    rfl

/-- Every decorated surface has an identity. -/
theorem exists_isIdentity : ∃ I : DecoratedCobordism S S, I.IsIdentity :=
  ⟨S.identityCylinder, S.isIdentity_identityCylinder⟩

end Canon.DecoratedSurface

end
