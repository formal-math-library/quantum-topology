import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.InteriorRelationCongr
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.MappingCylinderComp
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureCongr
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureVertical

/-!
# Mapping cylinders with signature zero

A diffeomorphism relative to the boundary pulls interior classes back, and the relation of its
mapping cylinder is the graph of that pullback. When it matches the Lagrangians, composing with
the cylinder with signature zero reparametrises and leaves the signatures as they are.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {X Y : ClosedOrientedManifold 1}

namespace Bordism.Iso

variable {W W' : Bordism X Y}

theorem map_mem_interiorCohomology (φ : Iso W W') (v : W'.interiorCohomology) :
    RealFirstCohomology.map ⟨φ.toDiffeomorph, φ.toDiffeomorph.continuous⟩ v ∈
      W.interiorCohomology := by
  rw [Bordism.mem_interiorCohomology, RealFirstCohomology.map_map]
  refine RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap ?_ ?_ <;>
    rw [map_zero, RealFirstCohomology.map_map]
  · rw [show ((⟨φ.toDiffeomorph, φ.toDiffeomorph.continuous⟩ : C(W.carrier, W'.carrier)).comp
        W.boundaryInclusion).comp inlMap = W'.boundaryInclusion.comp inlMap from
        ContinuousMap.ext fun x ↦ (φ.inCollar_eq x).self_of_nhds, ← RealFirstCohomology.map_map,
      show RealFirstCohomology.map W'.boundaryInclusion v.1 = 0 from v.2, map_zero]
  · rw [show ((⟨φ.toDiffeomorph, φ.toDiffeomorph.continuous⟩ : C(W.carrier, W'.carrier)).comp
        W.boundaryInclusion).comp inrMap = W'.boundaryInclusion.comp inrMap from
        ContinuousMap.ext fun y ↦ (φ.outCollar_eq y).self_of_nhds, ← RealFirstCohomology.map_map,
      show RealFirstCohomology.map W'.boundaryInclusion v.1 = 0 from v.2, map_zero]

/-- The pullback of interior classes. -/
def interiorMap (φ : Iso W W') : W'.interiorCohomology →ₗ[ℝ] W.interiorCohomology :=
  ((RealFirstCohomology.map ⟨φ.toDiffeomorph, φ.toDiffeomorph.continuous⟩).comp
    W'.interiorCohomology.subtype).codRestrict _ φ.map_mem_interiorCohomology

theorem interiorMap_symm_interiorMap (φ : Iso W W') (u : W.interiorCohomology) :
    φ.interiorMap (φ.symm.interiorMap u) = u := by
  refine Subtype.ext ?_
  show RealFirstCohomology.map _ (RealFirstCohomology.map _ u.1) = u.1
  rw [RealFirstCohomology.map_map]
  exact (congrArg (fun f ↦ RealFirstCohomology.map f u.1) (ContinuousMap.ext fun w ↦
    φ.toDiffeomorph.symm_apply_apply w)).trans (RealFirstCohomology.map_id_apply _)

theorem symm_interiorMap_interiorMap (φ : Iso W W') (v : W'.interiorCohomology) :
    φ.symm.interiorMap (φ.interiorMap v) = v := by
  refine Subtype.ext ?_
  show RealFirstCohomology.map _ (RealFirstCohomology.map _ v.1) = v.1
  rw [RealFirstCohomology.map_map]
  exact (congrArg (fun f ↦ RealFirstCohomology.map f v.1) (ContinuousMap.ext fun w ↦
    φ.toDiffeomorph.apply_symm_apply w)).trans (RealFirstCohomology.map_id_apply _)

end Bordism.Iso

namespace CornerBordism

variable {W₀ W W' W₁ : Bordism X Y}

/-- Reparametrising the top reparametrises the top classes of the relation. -/
theorem mem_interiorRelation_postcomp (M : CornerBordism W W') (ψ : Bordism.Iso W' W₁)
    {p : W.interiorCohomology × W₁.interiorCohomology} :
    p ∈ (M.postcomp ψ).interiorRelation ↔ (p.1, ψ.interiorMap p.2) ∈ M.interiorRelation := by
  rw [mem_interiorRelation, mem_interiorRelation]
  have e : (M.postcomp ψ).topInclusion.comp
      ⟨ψ.toDiffeomorph, ψ.toDiffeomorph.continuous⟩ = M.topInclusion :=
    ContinuousMap.ext fun w ↦
      congrArg (fun w ↦ M.topCollar (w, 0)) (ψ.toDiffeomorph.symm_apply_apply w)
  refine exists_congr fun z ↦ and_congr_right fun hz ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_,
    fun h ↦ ?_⟩
  · show _ = RealFirstCohomology.map _ p.2.1
    rw [← h, RealFirstCohomology.map_map]
    exact (congrArg (fun f ↦ RealFirstCohomology.map f z) e).symm
  · refine congrArg Subtype.val (?_ : (⟨_, (M.postcomp ψ).map_topInclusion_mem hz⟩ :
      W₁.interiorCohomology) = p.2)
    rw [← ψ.symm_interiorMap_interiorMap p.2, ← ψ.symm_interiorMap_interiorMap ⟨_, _⟩]
    refine congrArg _ (Subtype.ext ?_)
    show RealFirstCohomology.map _ (RealFirstCohomology.map _ z) = _
    rw [RealFirstCohomology.map_map, ← h]
    exact congrArg (fun f ↦ RealFirstCohomology.map f z) e

/-- The relation of a mapping cylinder is the graph of the pullback. -/
theorem mem_interiorRelation_mappingCylinder (φ : Bordism.Iso W W')
    {p : W.interiorCohomology × W'.interiorCohomology} :
    p ∈ (mappingCylinder_o φ).interiorRelation ↔ p.1 = φ.interiorMap p.2 :=
  (mem_interiorRelation_postcomp (refl W) φ).trans mem_interiorRelation_refl

/-- Equivalences with maps of components compose. -/
theorem IsEquivalentVia.trans {M M' M'' : CornerBordism W W'} {f g}
    (h : IsEquivalentVia M M' f) (h' : IsEquivalentVia M' M'' g) :
    IsEquivalentVia M M'' (g ∘ f) := by
  obtain ⟨φ, hφ, hb, ht, hi, ho, hn⟩ := h
  obtain ⟨ψ, hψ, hb', ht', hi', ho', hn'⟩ := h'
  refine ⟨φ.trans ψ, hψ.comp hφ (ψ.mdifferentiable (by simp)) (φ.mdifferentiable (by simp)),
    fun w ↦ ?_, fun w ↦ ?_, fun x ↦ ?_, fun y ↦ ?_,
    fun p ↦ (hn' (φ p)).trans (congrArg g (hn p))⟩
  · filter_upwards [hb w, hb' w] with p hp hp'
    simp_all
  · filter_upwards [ht w, ht' w] with p hp hp'
    simp_all
  · filter_upwards [hi x, hi' x] with p hp hp'
    simp_all
  · filter_upwards [ho y, ho' y] with p hp hp'
    simp_all

/-- A mapping cylinder below reparametrises the bottom, each component going to itself. -/
theorem isEquivalentVia_mappingCylinder_vcomp (φ : Bordism.Iso W₀ W) (M : CornerBordism W W') :
    IsEquivalentVia (M.precomp φ) ((mappingCylinder_o φ).vcomp M)
      ((mappingCylinder_o φ).vgluing M).continuous_inr.connectedComponentsMap := by
  have h : Manifold.CollarGluing.IsReparam ((refl W₀).vgluing (M.precomp φ))
      (((refl W₀).postcomp φ).vgluing M) φ.toDiffeomorph :=
    ⟨fun p ↦ congrArg (fun w ↦ (refl W₀).topCollar (w, p.2))
      (φ.toDiffeomorph.symm_apply_apply p.1).symm, fun _ ↦ rfl⟩
  let D : ((refl W₀).vcomp (M.precomp φ)).carrier ≃ₘ^∞⟮cornerModel 1, cornerModel 1⟯
      ((mappingCylinder_o φ).vcomp M).carrier := h.diffeomorph
  have e : IsEquivalentVia ((refl W₀).vcomp (M.precomp φ)) ((mappingCylinder_o φ).vcomp M)
      D.continuous.connectedComponentsMap := by
    refine ⟨D, h.isOrientationPreserving_diffeomorph
        (a₁ := (refl W₀).isOrientationPreserving_vgluing₁ (M.precomp φ))
        (a₂ := (refl W₀).isOrientationReversing_vgluing₂ (M.precomp φ))
        (b₁ := ((refl W₀).postcomp φ).isOrientationPreserving_vgluing₁ M)
        (b₂ := ((refl W₀).postcomp φ).isOrientationReversing_vgluing₂ M),
      fun w ↦ Eventually.of_forall fun _ ↦ rfl, fun w ↦ Eventually.of_forall fun _ ↦ rfl,
      fun a ↦ ?_, fun a ↦ ?_, fun _ ↦ rfl⟩
    · exact ((X.cylinderDouble.continuous.prodMap continuous_id).tendsto'
        (a, (0 : EuclideanHalfSpace 1)) (X.cylinderDouble a, 0) rfl).eventually
        ((inFace (refl W₀) (M.precomp φ)).eventually_collar_eq (inFace ((refl W₀).postcomp φ) M)
          (F := h.diffeomorph) (φ := id) (ψ := id) (fun _ ↦ rfl) (fun _ ↦ rfl)
          (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) _)
    · exact ((Y.cylinderDouble.continuous.prodMap continuous_id).tendsto'
        (a, (0 : EuclideanHalfSpace 1)) (Y.cylinderDouble a, 0) rfl).eventually
        ((outFace (refl W₀) (M.precomp φ)).eventually_collar_eq (outFace ((refl W₀).postcomp φ) M)
          (F := h.diffeomorph) (φ := id) (ψ := id) (fun _ ↦ rfl) (fun _ ↦ rfl)
          (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) _)
  have heq : ((mappingCylinder_o φ).vgluing M).continuous_inr.connectedComponentsMap =
      D.continuous.connectedComponentsMap ∘
        ((refl W₀).vgluing (M.precomp φ)).continuous_inr.connectedComponentsMap :=
    funext fun a ↦ by
      obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe a
      rfl
  rw [heq]
  exact (isEquivalentVia_refl_vcomp (M.precomp φ)).trans e

end CornerBordism

namespace SignatureCornerBordism

variable {A B B' C : SignatureBordism X Y}

/-- A diffeomorphism relative to the boundary matches the Lagrangians. -/
def MatchesLagrangians (A B : SignatureBordism X Y) (φ : Bordism.Iso A.bordism B.bordism) :
    Prop :=
  ∀ v, φ.interiorMap v ∈ A.lagrangian ↔ v ∈ B.lagrangian

theorem MatchesLagrangians.symm {φ : Bordism.Iso A.bordism B.bordism}
    (h : MatchesLagrangians A B φ) : MatchesLagrangians B A φ.symm := fun u ↦ by
  rw [← h, φ.interiorMap_symm_interiorMap]

/-- The bottom reparametrised, with the same signatures. -/
def precomp (φ : Bordism.Iso A.bordism B.bordism) (M : SignatureCornerBordism B C) :
    SignatureCornerBordism A C :=
  ⟨M.bordism.precomp φ, M.signature⟩

/-- The top reparametrised, with the same signatures. -/
def postcomp (M : SignatureCornerBordism A B) (φ : Bordism.Iso B.bordism C.bordism) :
    SignatureCornerBordism A C :=
  ⟨M.bordism.postcomp φ, M.signature⟩

theorem cylinder_refl (A : SignatureBordism X Y) :
    cylinder (A := A) (B := A) (Bordism.Iso.refl A.bordism) = idCylinder A :=
  rfl

/-- Reparametrised tops pull matching Lagrangians back to the same classes. -/
theorem relationPreimage_postcomp (N : CornerBordism A.bordism B.bordism)
    {φ : Bordism.Iso B.bordism C.bordism} (hφ : MatchesLagrangians B C φ) :
    relationPreimage (V := A.bordism.interiorCohomology) (W := C.bordism.interiorCohomology)
        (N.postcomp φ).interiorRelation C.lagrangian =
      relationPreimage (V := A.bordism.interiorCohomology) (W := B.bordism.interiorCohomology)
        N.interiorRelation B.lagrangian := by
  ext u
  simp only [mem_relationPreimage]
  constructor
  · rintro ⟨v, hv, h⟩
    exact ⟨_, (hφ v).2 hv, (CornerBordism.mem_interiorRelation_postcomp N φ).1 h⟩
  · rintro ⟨v, hv, h⟩
    refine ⟨φ.symm.interiorMap v,
      (hφ _).1 (by rwa [φ.interiorMap_symm_interiorMap]),
      (CornerBordism.mem_interiorRelation_postcomp N φ).2 ?_⟩
    rwa [φ.interiorMap_symm_interiorMap]

/-- Reparametrising the top respects equivalence. -/
theorem postcomp_congr {M M' : SignatureCornerBordism A B}
    (φ : Bordism.Iso B.bordism C.bordism) (h : IsEquivalent M M') :
    IsEquivalent (M.postcomp φ) (M'.postcomp φ) := by
  obtain ⟨F, hF, hb, ht, hi, ho, hn⟩ := h
  exact ⟨F, hF, hb, fun w ↦
    ((φ.toDiffeomorph.symm.continuous.prodMap continuous_id).tendsto'
      (w, (0 : EuclideanHalfSpace 1)) (φ.toDiffeomorph.symm w, 0) rfl).eventually
      (ht (φ.toDiffeomorph.symm w)), hi, ho, hn⟩

/-- Reparametrising the top of the second factor reparametrises the composite. -/
theorem vcomp_postcomp (M : SignatureCornerBordism A B) (N : SignatureCornerBordism B B')
    {φ : Bordism.Iso B'.bordism C.bordism} (hφ : MatchesLagrangians B' C φ) :
    IsEquivalent (M.vcomp (N.postcomp φ)) ((M.vcomp N).postcomp φ) := by
  let F : (M.bordism.vcomp (N.bordism.postcomp φ)).carrier ≃ₘ^∞⟮cornerModel 1, cornerModel 1⟯
      ((M.bordism.vcomp N.bordism).postcomp φ).carrier :=
    Diffeomorph.refl (cornerModel 1) (M.bordism.vgluing N.bordism).Space ∞
  refine ⟨F, isOrientationPreserving_id _, fun _ ↦ .rfl, fun _ ↦ .rfl,
    fun a ↦ ?_, fun a ↦ ?_, fun p ↦ ?_⟩
  · exact ((X.cylinderDouble.continuous.prodMap continuous_id).tendsto'
      (a, (0 : EuclideanHalfSpace 1)) (X.cylinderDouble a, 0) rfl).eventually
      ((CornerBordism.inFace M.bordism (N.bordism.postcomp φ)).eventually_collar_eq
        (CornerBordism.inFace M.bordism N.bordism) (F := id) (φ := id) (ψ := id) (fun _ ↦ rfl)
        (fun _ ↦ rfl) (fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
        (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) _)
  · exact ((Y.cylinderDouble.continuous.prodMap continuous_id).tendsto'
      (a, (0 : EuclideanHalfSpace 1)) (Y.cylinderDouble a, 0) rfl).eventually
      ((CornerBordism.outFace M.bordism (N.bordism.postcomp φ)).eventually_collar_eq
        (CornerBordism.outFace M.bordism N.bordism) (F := id) (φ := id) (ψ := id) (fun _ ↦ rfl)
        (fun _ ↦ rfl) (fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
        (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) _)
  · refine congrArg₂ (· - ·) rfl ?_
    unfold gluingDefect
    dsimp only [postcomp]
    rw [relationPreimage_postcomp N.bordism hφ]
    rfl

/-- A cylinder above reparametrises the top and keeps the signatures. -/
theorem vcomp_cylinder (M : SignatureCornerBordism A B) {φ : Bordism.Iso B.bordism C.bordism}
    (hφ : MatchesLagrangians B C φ) : IsEquivalent (M.vcomp (cylinder φ)) (M.postcomp φ) :=
  (vcomp_postcomp M (idCylinder B) hφ).trans (postcomp_congr φ (vcomp_idCylinder M).symm)

/-- A cylinder below reparametrises the bottom and keeps the signatures. -/
theorem cylinder_vcomp {φ : Bordism.Iso A.bordism B.bordism} (hφ : MatchesLagrangians A B φ)
    (M : SignatureCornerBordism B C) : IsEquivalent ((cylinder φ).vcomp M) (M.precomp φ) := by
  refine IsEquivalent.symm
    (isEquivalent_of_via (CornerBordism.isEquivalentVia_mappingCylinder_vcomp φ M.bordism)
      fun c ↦ ?_)
  change ConnectedComponents M.bordism.carrier at c
  let G := (CornerBordism.mappingCylinder_o φ).vgluing M.bordism
  have hi : Function.Injective G.continuous_inr.connectedComponentsMap := by
    obtain ⟨F, -, -, -, -, -, h⟩ :=
      CornerBordism.isEquivalentVia_mappingCylinder_vcomp φ M.bordism
    intro a b e
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
    exact (connectedComponentsEquiv F.toHomeomorph).injective ((h a).trans (e.trans (h b).symm))
  have hL : relationImage (V := A.bordism.interiorCohomology) (W := B.bordism.interiorCohomology)
      (CornerBordism.mappingCylinder_o φ).interiorRelation A.lagrangian = B.lagrangian := by
    ext v
    simp only [mem_relationImage]
    constructor
    · rintro ⟨u, hu, h⟩
      exact (hφ v).1 ((CornerBordism.mem_interiorRelation_mappingCylinder φ).1 h ▸ hu)
    · exact fun hv ↦ ⟨φ.interiorMap v, (hφ v).2 hv,
        (CornerBordism.mem_interiorRelation_mappingCylinder φ).2 rfl⟩
  have hd : ∀ d, gluingDefect (CornerBordism.mappingCylinder_o φ) M.bordism d = 0 := fun d ↦ by
    rw [gluingDefect, hL]
    exact maslovIndex_self B.bordism.interiorCupForm_isAlt _ _
  have hs : {a | G.continuous_inr.connectedComponentsMap a =
      G.continuous_inr.connectedComponentsMap c} = {c} :=
    Set.ext fun a ↦ ⟨fun h ↦ hi h, fun h ↦ congrArg _ h⟩
  show ((∑ᶠ a ∈ {a | G.continuous_inl.connectedComponentsMap a =
      G.continuous_inr.connectedComponentsMap c}, (0 : ℤ)) +
    ∑ᶠ b ∈ {b | G.continuous_inr.connectedComponentsMap b =
      G.continuous_inr.connectedComponentsMap c}, M.signature b) -
      gluingDefect (CornerBordism.mappingCylinder_o φ) M.bordism _ = M.signature c
  rw [hd, finsum_mem_zero, hs, finsum_mem_singleton, zero_add, sub_zero]

end SignatureCornerBordism

end Canon

end
