import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.CubeVariation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.Basic

/-!
# Exterior variations and sphere cuts glued along collars

Collar gluings of exterior variations of two halves are exterior variations, by the map that is
the given one on each half. So sphere cuts glued on either side to one cobordism are sphere cuts.

## Main results

* `Canon.DecoratedCobordism.IsExteriorVariation.exists_glued`
* `Canon.DecoratedCobordism.IsSphereCut.glued_left`, `exists_glued_left`
* `Canon.DecoratedCobordism.IsSphereCut.glued_right`, `exists_glued_right`
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

open Canon.Manifold
open Skein (RibbonPicture)

variable {r : ℕ} [r.AtLeastTwo] {S T U : DecoratedSurface r}

/-- Pictures are pushed along two maps as along their composite when both are differentiable at
the ribbons. -/
lemma map_map_at {A B W : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) A]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) B]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
    {P : RibbonPicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) A}
    {g : A → B} {f : B → W}
    (hv : ∀ d ∈ P.ribbons, d.direction.proj = d.framed.proj)
    (hg : ∀ d ∈ P.ribbons, MDifferentiableAt (collarModel 2) (collarModel 2) g d.framed.proj)
    (hf : ∀ d ∈ P.ribbons, MDifferentiableAt (collarModel 2) (collarModel 2) f (g d.framed.proj)) :
    ((P.map g : RibbonPicture _ _ (collarModel 2) B).map f :
      RibbonPicture _ _ (collarModel 2) W) = P.map (f ∘ g) := by
  have key : ∀ a : TangentBundle (collarModel 2) A,
      MDifferentiableAt (collarModel 2) (collarModel 2) g a.proj →
      MDifferentiableAt (collarModel 2) (collarModel 2) f (g a.proj) →
      tangentMap (collarModel 2) (collarModel 2) f
          (tangentMap (collarModel 2) (collarModel 2) g a) =
        tangentMap (collarModel 2) (collarModel 2) (f ∘ g) a := fun a ha hb ↦
    (tangentMap_comp_at a hb ha).symm
  refine Prod.ext ?_ ?_
  · simp only [RibbonPicture.map, RibbonPicture.ribbons, image_image]
    refine image_congr fun d hd ↦ ?_
    exact Prod.ext (key _ (hg d hd) (hf d hd))
      (Prod.ext (key _ ((hv d hd).symm ▸ hg d hd) ((hv d hd).symm ▸ hf d hd)) rfl)
  · simp only [RibbonPicture.map, RibbonPicture.coupons, image_image]
    rfl

namespace IsExteriorVariation

variable {M₁ M₁' : DecoratedCobordism S T} {M₂ M₂' : DecoratedCobordism T U}
  {e₁ : M₁'.Carrier → M₁.Carrier} {e₂ : M₂'.Carrier → M₂.Carrier}
  {B₁ : Set M₁'.Carrier} {B₂ : Set M₂'.Carrier} {C C' : DecoratedCobordism S U}
  {φ : (M₁.bordism.comp M₂.bordism).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ C.Carrier}
  {φ' : (M₁'.bordism.comp M₂'.bordism).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ C'.Carrier}
  (h₁ : IsExteriorVariation M₁ M₁' e₁ B₁) (h₂ : IsExteriorVariation M₂ M₂' e₂ B₂)

/-- The boundary relation of a collar gluing is the composite of those of the halves. -/
private lemma boundaryRelation_eq (hg : IsCollarGluing M₁ M₂ C φ) :
    C.bordism.boundaryRelation =
      relationComp M₁.bordism.boundaryRelation M₂.bordism.boundaryRelation := by
  rw [← Bordism.boundaryRelation_comp]
  exact (Bordism.boundaryRelation_eq_of_homeomorph (W := M₁.bordism.comp M₂.bordism)
    φ.toHomeomorph (fun x ↦ (hg.inCollar (x, 0)).symm) fun z ↦ (hg.outCollar (z, 0)).symm).symm

include h₁ h₂

/-- Collar gluings of exterior variations of two halves are exterior variations, by a map that is
the given one on each half. -/
theorem exists_glued (hg : IsCollarGluing M₁ M₂ C φ) (hg' : IsCollarGluing M₁' M₂' C' φ') :
    ∃ E : C'.Carrier → C.Carrier,
      IsExteriorVariation C C' E ((φ' ∘ (M₁'.bordism.gluing M₂'.bordism).inl) '' B₁ ∪
        (φ' ∘ (M₁'.bordism.gluing M₂'.bordism).inr) '' B₂) ∧
      (∀ p, E ((φ' ∘ (M₁'.bordism.gluing M₂'.bordism).inl) p) =
        (φ ∘ (M₁.bordism.gluing M₂.bordism).inl) (e₁ p)) ∧
      ∀ q, E ((φ' ∘ (M₁'.bordism.gluing M₂'.bordism).inr) q) =
        (φ ∘ (M₁.bordism.gluing M₂.bordism).inr) (e₂ q) := by
  classical
  set j₁ := φ ∘ (M₁.bordism.gluing M₂.bordism).inl
  set j₂ := φ ∘ (M₁.bordism.gluing M₂.bordism).inr
  set Γ := M₁'.bordism.gluing M₂'.bordism
  set Δ := M₁.bordism.gluing M₂.bordism
  set j₁' := φ' ∘ Γ.inl
  set j₂' := φ' ∘ Γ.inr
  have hc₁ := IsCollarGluing.contMDiff_left (M₁ := M₁) (M₂ := M₂) φ
  have hc₂ := IsCollarGluing.contMDiff_right (M₁ := M₁) (M₂ := M₂) φ
  have hc₁' := IsCollarGluing.contMDiff_left (M₁ := M₁') (M₂ := M₂') φ'
  have hc₂' := IsCollarGluing.contMDiff_right (M₁ := M₁') (M₂ := M₂') φ'
  have hi₁ : Injective j₁ := φ.injective.comp Δ.inl_injective
  have hi₂ : Injective j₂ := φ.injective.comp Δ.inr_injective
  have hi₁' : Injective j₁' := φ'.injective.comp Γ.inl_injective
  have hi₂' : Injective j₂' := φ'.injective.comp Γ.inr_injective
  have hu := IsCollarGluing.range_union (M₁ := M₁) (M₂ := M₂) φ
  have hu' := IsCollarGluing.range_union (M₁ := M₁') (M₂ := M₂') φ'
  have hn := IsCollarGluing.range_inter (M₁ := M₁) (M₂ := M₂) φ
  have hn' := IsCollarGluing.range_inter (M₁ := M₁') (M₂ := M₂') φ'
  have hf : ∀ y, j₁ (M₁.bordism.outFace y) = j₂ (M₂.bordism.inFace y) :=
    fun y ↦ congrArg φ (Δ.inl_collar_zero y)
  have hf' : ∀ y, j₁' (M₁'.bordism.outFace y) = j₂' (M₂'.bordism.inFace y) :=
    fun y ↦ congrArg φ' (Γ.inl_collar_zero y)
  have hseam' : ∀ {p q}, j₁' p = j₂' q →
      ∃ y, p = M₁'.bordism.outFace y ∧ q = M₂'.bordism.inFace y :=
    fun {_ _} e ↦ eq_faces_of_eq hi₁' hi₂' hn' hf' e
  have hcov : ∀ w, w ∉ range j₁' → ∃ q, j₂' q = w := fun w hw ↦
    (hu'.ge (mem_univ w)).resolve_left hw
  let E : C'.Carrier → C.Carrier := fun w ↦
    if hw : w ∈ range j₁' then j₁ (e₁ hw.choose) else j₂ (e₂ (hcov w hw).choose)
  have hE₁ : ∀ p, E (j₁' p) = j₁ (e₁ p) := fun p ↦ by
    have hw : j₁' p ∈ range j₁' := mem_range_self p
    simp only [E, dif_pos hw]
    rw [hi₁' hw.choose_spec]
  have hE₂ : ∀ q, E (j₂' q) = j₂ (e₂ q) := fun q ↦ by
    by_cases hw : j₂' q ∈ range j₁'
    · obtain ⟨p, hp⟩ := hw
      obtain ⟨y, rfl, rfl⟩ := hseam' hp
      rw [← hp, hE₁, (h₁.outFace y).2, (h₂.inFace y).2, hf]
    · simp only [E, dif_neg hw]
      rw [hi₂' (hcov _ hw).choose_spec]
  set J := j₁' '' B₁ ∪ j₂' '' B₂
  have hJ₁ : ∀ p, j₁' p ∈ J ↔ p ∈ B₁ := fun p ↦ ⟨by
    rintro (⟨p', hp', e⟩ | ⟨q, hq, e⟩)
    · exact hi₁' e ▸ hp'
    · obtain ⟨y, -, rfl⟩ := hseam' e.symm
      exact ((h₂.inFace y).1 hq).elim, fun hp ↦ Or.inl ⟨p, hp, rfl⟩⟩
  have hJ₂ : ∀ q, j₂' q ∈ J ↔ q ∈ B₂ := fun q ↦ ⟨by
    rintro (⟨p, hp, e⟩ | ⟨q', hq', e⟩)
    · obtain ⟨y, rfl, -⟩ := hseam' e
      exact ((h₁.outFace y).1 hp).elim
    · exact hi₂' e ▸ hq', fun hq ↦ Or.inr ⟨q, hq, rfl⟩⟩
  have hJc : IsClosed J :=
    ((hc₁'.continuous.isClosedEmbedding hi₁').isClosedMap _ h₁.isClosed).union
      ((hc₂'.continuous.isClosedEmbedding hi₂').isClosedMap _ h₂.isClosed)
  have hmid : ∀ y, IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ E
      (φ' (Γ.seam (y, (0 : ℝ)))) := fun y ↦ by
    obtain ⟨ε₁, hε₁, -, ho⟩ := h₁.exists_collar
    obtain ⟨ε₂, hε₂, hi, -⟩ := h₂.exists_collar
    refine ((Γ.isLocalDiffeomorph_seam (y, 0)).comp (K := collarModel 2) (P := C'.Carrier)
      (φ'.isLocalDiffeomorph _)).of_comp_right (h := E) ?_
    refine ((Δ.isLocalDiffeomorph_seam (y, 0)).comp (K := collarModel 2) (P := C.Carrier)
      (φ.isLocalDiffeomorph _)).congr_of_eventuallyEq ?_
    have hm : {q : T.surface.carrier × ℝ | |q.2| < min ε₁ ε₂} ∈ 𝓝 (y, (0 : ℝ)) :=
      (isOpen_lt continuous_snd.abs continuous_const).mem_nhds
        (by simpa using lt_min hε₁ hε₂)
    filter_upwards [hm] with q hq
    obtain ⟨hq₁, hq₂⟩ : |q.2| < ε₁ ∧ |q.2| < ε₂ := by simpa [lt_min_iff] using hq
    set z := halfLineMk |q.2|
    have hz : halfLineCoord z = |q.2| := by simp [z]
    rcases abs_choice q.2 with habs | habs
    · have hs : ∀ (A : DecoratedCobordism S T) (A' : DecoratedCobordism T U),
          (A.bordism.gluing A'.bordism).seam q =
            (A.bordism.gluing A'.bordism).inr (A'.bordism.inCollar (q.1, z)) := fun A A' ↦ by
        refine Eq.trans ?_ ((A.bordism.gluing A'.bordism).inr_collar₂ q.1 z).symm
        rw [hz, habs]
      show E (φ' (Γ.seam q)) = φ (Δ.seam q)
      rw [show φ' (Γ.seam q) = j₂' (M₂'.bordism.inCollar (q.1, z)) from
        congrArg φ' (hs M₁' M₂'), hE₂, (hi (q.1, z) (hz.trans_lt hq₂)).2]
      exact congrArg φ (hs M₁ M₂).symm
    · have hs : ∀ (A : DecoratedCobordism S T) (A' : DecoratedCobordism T U),
          (A.bordism.gluing A'.bordism).seam q =
            (A.bordism.gluing A'.bordism).inl (A.bordism.outCollar (q.1, z)) := fun A A' ↦ by
        refine Eq.trans ?_ ((A.bordism.gluing A'.bordism).inl_collar₁ q.1 z).symm
        rw [hz, habs, neg_neg]
      show E (φ' (Γ.seam q)) = φ (Δ.seam q)
      rw [show φ' (Γ.seam q) = j₁' (M₁'.bordism.outCollar (q.1, z)) from
        congrArg φ' (hs M₁' M₂'), hE₁, (ho (q.1, z) (hz.trans_lt hq₁)).2]
      exact congrArg φ (hs M₁ M₂).symm
  -- off the seam the map is a composite of local diffeomorphisms
  have hloc : ∀ w ∉ J, IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ E w := fun w hw ↦ by
    have hbd₁ : ∀ p ∉ B₁, p ∈ Γ.away₁ → e₁ p ∈ Δ.away₁ := fun p hp hpa ⟨y, hy⟩ ↦ by
      have hb : p ∈ M₁'.bordism.inBoundary ∪ M₁'.bordism.outBoundary := by
        have hb' : M₁.bordism.outFace y = e₁ p := hy
        have := ((h₁.isLocalDiffeomorphAt p hp).isBoundaryPoint_iff (by simp)).2
          (hb' ▸ M₁.bordism.outFace_mem_boundary y)
        obtain ⟨⟨x, t⟩, ht, e⟩ | ⟨⟨x, t⟩, ht, e⟩ := M₁'.bordism.boundary_eq.subset this <;>
          cases ht
        · exact Or.inl ⟨x, e⟩
        · exact Or.inr ⟨x, e⟩
      rcases hb with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact M₁.bordism.inFace_ne_outFace x y ((h₁.inFace x).2.symm.trans hy.symm)
      · exact hpa ⟨x, rfl⟩
    have hbd₂ : ∀ q ∉ B₂, q ∈ Γ.away₂ → e₂ q ∈ Δ.away₂ := fun q hq hqa ⟨y, hy⟩ ↦ by
      have hb : q ∈ M₂'.bordism.inBoundary ∪ M₂'.bordism.outBoundary := by
        have hb' : M₂.bordism.inFace y = e₂ q := hy
        have := ((h₂.isLocalDiffeomorphAt q hq).isBoundaryPoint_iff (by simp)).2
          (hb' ▸ M₂.bordism.inFace_mem_boundary y)
        obtain ⟨⟨x, t⟩, ht, e⟩ | ⟨⟨x, t⟩, ht, e⟩ := M₂'.bordism.boundary_eq.subset this <;>
          cases ht
        · exact Or.inl ⟨x, e⟩
        · exact Or.inr ⟨x, e⟩
      rcases hb with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact hqa ⟨x, rfl⟩
      · exact M₂.bordism.inFace_ne_outFace y x (hy.trans (h₂.outFace x).2)
    rcases hu'.ge (mem_univ w) with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · by_cases hpa : p ∈ Γ.away₁
      · have hp := fun h ↦ hw ((hJ₁ p).2 h)
        refine ((Γ.isLocalDiffeomorphAt_inl hpa).comp (K := collarModel 2) (P := C'.Carrier)
          (φ'.isLocalDiffeomorph _)).of_comp_right ?_
        show IsLocalDiffeomorphAt _ _ _ (E ∘ j₁') p
        rw [show E ∘ j₁' = j₁ ∘ e₁ from funext hE₁]
        exact (h₁.isLocalDiffeomorphAt p hp).comp (K := collarModel 2) (P := C.Carrier)
          ((Δ.isLocalDiffeomorphAt_inl (hbd₁ p hp hpa)).comp (K := collarModel 2) (P := C.Carrier)
            (φ.isLocalDiffeomorph _))
      · obtain ⟨y, rfl⟩ := not_not.1 hpa
        convert hmid y using 1
        refine congrArg φ' ?_
        rw [Γ.inl_collar₁, halfLineCoord_zero, neg_zero]
    · by_cases hqa : q ∈ Γ.away₂
      · have hq := fun h ↦ hw ((hJ₂ q).2 h)
        refine ((Γ.isLocalDiffeomorphAt_inr hqa).comp (K := collarModel 2) (P := C'.Carrier)
          (φ'.isLocalDiffeomorph _)).of_comp_right ?_
        show IsLocalDiffeomorphAt _ _ _ (E ∘ j₂') q
        rw [show E ∘ j₂' = j₂ ∘ e₂ from funext hE₂]
        exact (h₂.isLocalDiffeomorphAt q hq).comp (K := collarModel 2) (P := C.Carrier)
          ((Δ.isLocalDiffeomorphAt_inr (hbd₂ q hq hqa)).comp (K := collarModel 2) (P := C.Carrier)
            (φ.isLocalDiffeomorph _))
      · obtain ⟨y, rfl⟩ := not_not.1 hqa
        convert hmid y using 1
        refine congrArg φ' ?_
        rw [Γ.inr_collar₂, halfLineCoord_zero]
  refine ⟨E, ?_, hE₁, hE₂⟩
  refine
    { isClosed := hJc
      weight := ?_
      boundaryRelation := by
        rw [boundaryRelation_eq hg, boundaryRelation_eq hg', h₁.boundaryRelation,
          h₂.boundaryRelation]
      exists_collar := ?_
      isLocalDiffeomorphAt := hloc
      positive := fun w hw ↦ ?_
      image_compl := eq_univ_of_forall fun w ↦ ?_
      picture := ?_
      exists_class := ?_ }
  · rw [hg'.weight, hg.weight, h₁.weight, h₂.weight, Bordism.pushLagrangian_eq,
      Bordism.pushLagrangian_eq, Bordism.pullLagrangian_eq, Bordism.pullLagrangian_eq,
      h₁.boundaryRelation, h₂.boundaryRelation]
  · obtain ⟨ε₁, hε₁, hi, -⟩ := h₁.exists_collar
    obtain ⟨ε₂, hε₂, -, ho⟩ := h₂.exists_collar
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · obtain ⟨hqB, hqe⟩ := hi q (hq.trans_le (min_le_left _ _))
      rw [hg'.inCollar, hg.inCollar]
      exact ⟨fun h ↦ hqB ((hJ₁ _).1 h), (hE₁ _).trans (congrArg j₁ hqe)⟩
    · obtain ⟨hqB, hqe⟩ := ho q (hq.trans_le (min_le_right _ _))
      rw [hg'.outCollar, hg.outCollar]
      exact ⟨fun h ↦ hqB ((hJ₂ _).1 h), (hE₂ _).trans (congrArg j₂ hqe)⟩
  · rcases hu'.ge (mem_univ w) with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · have hp := fun h ↦ hw ((hJ₁ p).2 h)
      refine PreservesOrientationAt.of_comp_right (hg'.isOrientationPreserving_left p) ?_
        ((hloc _ hw).mdifferentiableAt (by simp)) (hc₁'.mdifferentiableAt (by simp))
      rw [show E ∘ (φ' ∘ Γ.inl) = j₁ ∘ e₁ from funext hE₁]
      exact PreservesOrientationAt.comp (hg.isOrientationPreserving_left _) (h₁.positive p hp)
        (hc₁.mdifferentiableAt (by simp))
        ((h₁.isLocalDiffeomorphAt p hp).mdifferentiableAt (by simp))
    · have hq := fun h ↦ hw ((hJ₂ q).2 h)
      refine PreservesOrientationAt.of_comp_right (hg'.isOrientationPreserving_right q) ?_
        ((hloc _ hw).mdifferentiableAt (by simp)) (hc₂'.mdifferentiableAt (by simp))
      rw [show E ∘ (φ' ∘ Γ.inr) = j₂ ∘ e₂ from funext hE₂]
      exact PreservesOrientationAt.comp (hg.isOrientationPreserving_right _) (h₂.positive q hq)
        (hc₂.mdifferentiableAt (by simp))
        ((h₂.isLocalDiffeomorphAt q hq).mdifferentiableAt (by simp))
  · rcases hu.ge (mem_univ w) with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · obtain ⟨p', hp', rfl⟩ := h₁.image_compl.ge (mem_univ p)
      exact ⟨j₁' p', fun h ↦ hp' ((hJ₁ _).1 h), hE₁ p'⟩
    · obtain ⟨q', hq', rfl⟩ := h₂.image_compl.ge (mem_univ q)
      exact ⟨j₂' q', fun h ↦ hq' ((hJ₂ _).1 h), hE₂ q'⟩
  · rw [hg'.ofGraph_eq, hg.ofGraph_eq, RibbonPicture.restrict_union, RibbonPicture.map_union,
      RibbonPicture.restrict_map, RibbonPicture.restrict_map,
      show (φ' ∘ Γ.inl) ⁻¹' Jᶜ = B₁ᶜ from Set.ext fun p ↦ not_congr (hJ₁ p),
      show (φ' ∘ Γ.inr) ⁻¹' Jᶜ = B₂ᶜ from Set.ext fun q ↦ not_congr (hJ₂ q)]
    refine congrArg₂ RibbonPicture.union ?_ ?_
    · rw [map_map_at (P := (RibbonPicture.ofGraph M₁'.graph).restrict B₁ᶜ)
        (fun d hd ↦ RibbonPicture.proj_direction_ofGraph _ d hd.1)
        (fun d _ ↦ hc₁'.mdifferentiableAt (by simp))
        (fun d hd ↦ (hloc _ fun h ↦ hd.2 ((hJ₁ _).1 h)).mdifferentiableAt (by simp)),
        show E ∘ (φ' ∘ Γ.inl) = j₁ ∘ e₁ from funext hE₁,
        ← map_map_at (P := (RibbonPicture.ofGraph M₁'.graph).restrict B₁ᶜ)
          (fun d hd ↦ RibbonPicture.proj_direction_ofGraph _ d hd.1)
          (fun d hd ↦ (h₁.isLocalDiffeomorphAt _ hd.2).mdifferentiableAt (by simp))
          (fun d _ ↦ hc₁.mdifferentiableAt (by simp)), h₁.picture]
    · rw [map_map_at (P := (RibbonPicture.ofGraph M₂'.graph).restrict B₂ᶜ)
        (fun d hd ↦ RibbonPicture.proj_direction_ofGraph _ d hd.1)
        (fun d _ ↦ hc₂'.mdifferentiableAt (by simp))
        (fun d hd ↦ (hloc _ fun h ↦ hd.2 ((hJ₂ _).1 h)).mdifferentiableAt (by simp)),
        show E ∘ (φ' ∘ Γ.inr) = j₂ ∘ e₂ from funext hE₂,
        ← map_map_at (P := (RibbonPicture.ofGraph M₂'.graph).restrict B₂ᶜ)
          (fun d hd ↦ RibbonPicture.proj_direction_ofGraph _ d hd.1)
          (fun d hd ↦ (h₂.isLocalDiffeomorphAt _ hd.2).mdifferentiableAt (by simp))
          (fun d _ ↦ hc₂.mdifferentiableAt (by simp)), h₂.picture]
  obtain ⟨c, ⟨g₁, hg₁, hg₁j, hc₁c⟩, ⟨g₂, hg₂, hg₂j, hc₂c⟩, hcω⟩ := hg.exists_class
  obtain ⟨c', ⟨g₁', hg₁', hg₁j', hc₁c'⟩, ⟨g₂', hg₂', hg₂j', hc₂c'⟩, hcω'⟩ := hg'.exists_class
  set G := C'.graph.image ∪ J
  set G₁ := M₁'.graph.image ∪ B₁
  set G₂ := M₂'.graph.image ∪ B₂
  obtain ⟨f₁, hf₁, i₁, hi₁b, hf₁e, hi₁v, hω₁⟩ := h₁.exists_class
  obtain ⟨f₂, hf₂, i₂, hi₂b, hf₂e, hi₂v, hω₂⟩ := h₂.exists_class
  have hG : G = j₁' '' G₁ ∪ j₂' '' G₂ := by
    simp only [G, G₁, G₂, J, hg'.image, image_union]
    exact union_union_union_comm _ _ _ _
  have hG₁ : ∀ p, j₁' p ∈ G ↔ p ∈ G₁ := fun p ↦ by
    refine or_congr ?_ (hJ₁ p)
    rw [hg'.image]
    exact apply_left_mem_iff hi₁' hi₂' hn' hf'
  have hG₂ : ∀ q, j₂' q ∈ G ↔ q ∈ G₂ := fun q ↦ by
    refine or_congr ?_ (hJ₂ q)
    rw [hg'.image]
    exact apply_right_mem_iff hi₁' hi₂' hn' hf'
  have hEG : ∀ w ∉ G, E w ∉ C.graph.image := fun w hw ↦ by
    rcases hu'.ge (mem_univ w) with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · rw [hE₁, hg.image, apply_left_mem_iff hi₁ hi₂ hn hf]
      exact (hf₁e ⟨p, fun h ↦ hw ((hG₁ p).2 h)⟩) ▸ (f₁ _).2
    · rw [hE₂, hg.image, apply_right_mem_iff hi₁ hi₂ hn hf]
      exact (hf₂e ⟨q, fun h ↦ hw ((hG₂ q).2 h)⟩) ▸ (f₂ _).2
  let F : C(↥Gᶜ, C.Complement) :=
    ⟨fun w ↦ ⟨E w.1, hEG w.1 w.2⟩, (continuous_iff_continuousAt.2 fun w : ↥Gᶜ ↦
      (hloc w.1 fun h ↦ w.2 (Or.inr h)).contMDiffAt.continuousAt.comp
        continuous_subtype_val.continuousAt).subtype_mk _⟩
  let I : C(↥Gᶜ, C'.Complement) :=
    ⟨fun w ↦ ⟨w.1, fun h ↦ w.2 (Or.inl h)⟩, continuous_subtype_val.subtype_mk _⟩
  have hEi : ∀ x, E (C'.bordism.inFace x) = C.bordism.inFace x := fun x ↦ by
    show E (C'.bordism.inCollar (x, 0)) = C.bordism.inCollar (x, 0)
    rw [hg'.inCollar, hg.inCollar]
    exact (hE₁ _).trans (congrArg j₁ (h₁.inFace x).2)
  have hEo : ∀ z, E (C'.bordism.outFace z) = C.bordism.outFace z := fun z ↦ by
    show E (C'.bordism.outCollar (z, 0)) = C.bordism.outCollar (z, 0)
    rw [hg'.outCollar, hg.outCollar]
    exact (hE₂ _).trans (congrArg j₂ (h₂.outFace z).2)
  have hFb : MapsTo F (Subtype.val ⁻¹' C'.basePoints) (Subtype.val ⁻¹' C.basePoints) := by
    rintro w (⟨x, hx, e⟩ | ⟨z, hz, e⟩)
    · exact Or.inl ⟨x, hx, ((hEi x).symm.trans (congrArg E e) :)⟩
    · exact Or.inr ⟨z, hz, ((hEo z).symm.trans (congrArg E e) :)⟩
  have hFc : MapsTo F
      (Subtype.val ⁻¹' (C'.basePoints ∪ j₁' '' (M₁'.bordism.outFace '' range T.basePoint)))
      (Subtype.val ⁻¹' (C.basePoints ∪ j₁ '' (M₁.bordism.outFace '' range T.basePoint))) := by
    rintro w (hw | ⟨_, ⟨y, hy, rfl⟩, e⟩)
    · exact Or.inl (hFb hw)
    · refine Or.inr ⟨_, ⟨y, hy, rfl⟩, ?_⟩
      show _ = E w.1
      rw [← e, hE₁, (h₁.outFace y).2]
  have hIc : MapsTo I
      (Subtype.val ⁻¹' (C'.basePoints ∪ j₁' '' (M₁'.bordism.outFace '' range T.basePoint)))
      (Subtype.val ⁻¹' (C'.basePoints ∪ j₁' '' (M₁'.bordism.outFace '' range T.basePoint))) :=
    fun _ h ↦ h
  have key : RelativeCohomologyOne.map F hFc c = RelativeCohomologyOne.map I hIc c' := by
    let k₁ : C(↥G₁ᶜ, ↥Gᶜ) := ⟨fun p ↦ ⟨j₁' p.1, fun h ↦ p.2 ((hG₁ _).1 h)⟩,
      (hc₁'.continuous.comp continuous_subtype_val).subtype_mk _⟩
    let k₂ : C(↥G₂ᶜ, ↥Gᶜ) := ⟨fun q ↦ ⟨j₂' q.1, fun h ↦ q.2 ((hG₂ _).1 h)⟩,
      (hc₂'.continuous.comp continuous_subtype_val).subtype_mk _⟩
    refine eq_of_restrict_halves_off hc₁'.continuous hi₁' hc₂'.continuous hi₂' hu' hn' hf'
      (fun x ↦ (hg'.inCollar (x, 0)).symm) (fun z ↦ (hg'.outCollar (z, 0)).symm)
      (G := G) (G₁ := G₁) (G₂ := G₂)
      (C'.graph.isCompact_image.isClosed.union hJc)
      hG (fun y ↦ (or_iff_left (h₁.outFace y).1).trans (M₁'.outFace_mem_image_iff y))
      (fun y ↦ (or_iff_left (h₂.inFace y).1).trans (M₂'.inFace_mem_image_iff y))
      _ _ k₁ (fun _ ↦ rfl) ?_ k₂ (fun _ ↦ rfl) ?_ ?_ ?_
    · rintro p (⟨x, hx, e⟩ | ⟨z, hz, e⟩)
      · exact Or.inl (Or.inl ⟨x, hx, (hg'.inCollar (x, 0)).trans (congrArg j₁' e)⟩)
      · exact Or.inr ⟨_, ⟨z, hz, e⟩, rfl⟩
    · rintro q (⟨x, hx, e⟩ | ⟨z, hz, e⟩)
      · exact Or.inr ⟨_, ⟨x, hx, rfl⟩, (hf' x).trans (congrArg j₂' e)⟩
      · exact Or.inl (Or.inr ⟨z, hz, (hg'.outCollar (z, 0)).trans (congrArg j₂' e)⟩)
    · have a : F.comp k₁ = g₁.comp f₁ := ContinuousMap.ext fun p ↦ Subtype.ext <|
        (hE₁ p.1).trans ((congrArg j₁ (hf₁e p)).symm.trans (hg₁j (f₁ p)).symm)
      have b : I.comp k₁ = g₁'.comp i₁ := ContinuousMap.ext fun p ↦ Subtype.ext <|
        ((hg₁j' _).trans (congrArg j₁' (hi₁v p))).symm
      refine (RelativeCohomologyOne.map_map _ _ _ _ _).trans
        (Eq.trans ?_ (RelativeCohomologyOne.map_map _ _ _ _ _).symm)
      simp only [a, b]
      rw [← RelativeCohomologyOne.map_map f₁ hf₁ g₁ hg₁,
        ← RelativeCohomologyOne.map_map i₁ hi₁b g₁' hg₁', hc₁c, hc₁c']
      exact hω₁
    · have a : F.comp k₂ = g₂.comp f₂ := ContinuousMap.ext fun q ↦ Subtype.ext <|
        (hE₂ q.1).trans ((congrArg j₂ (hf₂e q)).symm.trans (hg₂j (f₂ q)).symm)
      have b : I.comp k₂ = g₂'.comp i₂ := ContinuousMap.ext fun q ↦ Subtype.ext <|
        ((hg₂j' _).trans (congrArg j₂' (hi₂v q))).symm
      refine (RelativeCohomologyOne.map_map _ _ _ _ _).trans
        (Eq.trans ?_ (RelativeCohomologyOne.map_map _ _ _ _ _).symm)
      simp only [a, b]
      rw [← RelativeCohomologyOne.map_map f₂ hf₂ g₂ hg₂,
        ← RelativeCohomologyOne.map_map i₂ hi₂b g₂' hg₂', hc₂c, hc₂c']
      exact hω₂
  refine ⟨F, hFb, I, fun _ h ↦ h, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  rw [← hcω, ← hcω']
  refine (RelativeCohomologyOne.map_map _ _ _ _ _).trans
    (Eq.trans ?_ (RelativeCohomologyOne.map_map _ _ _ _ _).symm)
  let hsub : MapsTo (ContinuousMap.id ↥Gᶜ) (Subtype.val ⁻¹' C'.basePoints)
      (Subtype.val ⁻¹' (C'.basePoints ∪ j₁' '' (M₁'.bordism.outFace '' range T.basePoint))) :=
    fun _ h ↦ Or.inl h
  exact ((RelativeCohomologyOne.map_map _ hsub F hFc c).symm.trans
    (congrArg (RelativeCohomologyOne.map _ hsub) key)).trans
      (RelativeCohomologyOne.map_map _ hsub I hIc c')

end IsExteriorVariation


namespace IsSphereCut

open Skein (SpacePicture IsPositiveEmbedding)
open Metric

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {V : DecoratedSurface r} {t : List (TangleEnd (UnrolledWeightModule r))}
  {x : Fin t.length → ℝ}
  {P₁ P₂ : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
  {M M' : DecoratedCobordism S T} {φ₁ φ₂ : E3 → M'.Carrier} {e : M'.Carrier → M.Carrier}
  (h : IsSphereCut M M' φ₁ φ₂ e t x P₁ P₂)
include h

/-- A cut carried by injective maps into cobordisms that they make an exterior variation and that
agree with it elsewhere. -/
private theorem transport {C C' : DecoratedCobordism U V} {E : C'.Carrier → C.Carrier}
    {j : M.Carrier → C.Carrier} {j' : M'.Carrier → C'.Carrier} (hj : Injective j)
    (hj' : Injective j') (hjs : ContMDiff (collarModel 2) (collarModel 2) ∞ j')
    (hjo : IsOrientationPreserving M'.bordism.orientation C'.bordism.orientation j')
    (hE : ∀ p, E (j' p) = j (e p))
    (hx : IsExteriorVariation C C' E (j' '' (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1)))
    (hrest : ∀ (χ : E3 → M'.Carrier), IsPositiveEmbedding M'.bordism.orientation χ →
      ∀ K : Set E3, (RibbonPicture.ofGraph C'.graph).restrict (j' '' (χ '' K)) =
        (((RibbonPicture.ofGraph M'.graph).restrict (χ '' K)).map j' :
          RibbonPicture _ _ (collarModel 2) C'.Carrier))
    (hfar : ∀ p q, E p = E q → p ∉ j' '' (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1) →
      q ∉ j' '' (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1) →
      p = q ∨ p ∈ range j' ∧ q ∈ range j') :
    IsSphereCut C C' (j' ∘ φ₁) (j' ∘ φ₂) E t x P₁ P₂ where
  exterior := by rwa [image_comp, image_comp, ← image_union]
  chart₁ := h.chart₁.comp hjs hj' hjo
  chart₂ := h.chart₂.comp hjs hj' hjo
  disjoint := by
    rw [image_comp, image_comp]
    exact disjoint_image_of_injective hj' h.disjoint
  cap := h.cap
  center_mem := h.center_mem
  star := h.star
  ball₁ := by
    rw [image_comp, hrest φ₁ h.chart₁, h.ball₁, RibbonPicture.map_map _
      (h.chart₁.2.1.mdifferentiable (by simp)) (hjs.mdifferentiable (by simp))]
  ball₂ := by
    rw [image_comp, hrest φ₂ h.chart₂, h.ball₂, RibbonPicture.map_map _
      (h.chart₂.2.1.mdifferentiable (by simp)) (hjs.mdifferentiable (by simp))]
  turn v hv := by
    show E (j' (φ₁ v)) = E (j' (φ₂ (sphereTurn v)))
    rw [hE, hE, h.turn v hv]
  eq_iff p hp q hq hpq := by
    rw [image_comp, image_comp, ← image_union] at hp hq
    rcases hfar p q hpq hp hq with hh | ⟨⟨a, rfl⟩, b, rfl⟩
    · exact Or.inl hh
    rw [hE, hE] at hpq
    refine (h.eq_iff a (fun ha ↦ hp ⟨a, ha, rfl⟩) b (fun hb ↦ hq ⟨b, hb, rfl⟩) (hj hpq)).imp
      (congrArg j') ?_
    rintro ⟨v, hv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨v, hv, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨v, hv, Or.inr ⟨rfl, rfl⟩⟩

/-- Collar gluings of the two sides of a cut with one cobordism after them form a cut, by a
map that is the given one on the first halves and the identity on the second. -/
theorem glued_left {N : DecoratedCobordism T U} {C C' : DecoratedCobordism S U}
    {α : (M.bordism.comp N.bordism).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ C.Carrier}
    {α' : (M'.bordism.comp N.bordism).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ C'.Carrier}
    (g : IsCollarGluing M N C α) (g' : IsCollarGluing M' N C' α') :
    ∃ E : C'.Carrier → C.Carrier,
      IsSphereCut C C' ((α' ∘ (M'.bordism.gluing N.bordism).inl) ∘ φ₁)
        ((α' ∘ (M'.bordism.gluing N.bordism).inl) ∘ φ₂) E t x P₁ P₂ ∧
      (∀ p, E ((α' ∘ (M'.bordism.gluing N.bordism).inl) p) =
        (α ∘ (M.bordism.gluing N.bordism).inl) (e p)) ∧
      ∀ q, E ((α' ∘ (M'.bordism.gluing N.bordism).inr) q) =
        (α ∘ (M.bordism.gluing N.bordism).inr) q := by
  obtain ⟨E, hE, hE₁, hE₂⟩ := h.exterior.exists_glued (IsExteriorVariation.refl N) g g'
  rw [image_empty, union_empty] at hE
  set j := α ∘ (M.bordism.gluing N.bordism).inl
  set k := α ∘ (M.bordism.gluing N.bordism).inr
  set j' := α' ∘ (M'.bordism.gluing N.bordism).inl
  set k' := α' ∘ (M'.bordism.gluing N.bordism).inr
  have hj : Injective j := α.injective.comp (M.bordism.gluing N.bordism).inl_injective
  have hk : Injective k := α.injective.comp (M.bordism.gluing N.bordism).inr_injective
  have hj' : Injective j' := α'.injective.comp (M'.bordism.gluing N.bordism).inl_injective
  have hk' : Injective k' := α'.injective.comp (M'.bordism.gluing N.bordism).inr_injective
  have hseam : ∀ {p q}, j p = k q → ∃ y, p = M.bordism.outFace y ∧ q = N.bordism.inFace y :=
    fun {_ _} e ↦ eq_faces_of_eq hj hk (IsCollarGluing.range_inter α)
      (fun y ↦ congrArg α ((M.bordism.gluing N.bordism).inl_collar_zero y)) e
  have hseam' : ∀ {p q}, j' p = k' q → ∃ y, p = M'.bordism.outFace y ∧ q = N.bordism.inFace y :=
    fun {_ _} e ↦ eq_faces_of_eq hj' hk' (IsCollarGluing.range_inter α')
      (fun y ↦ congrArg α' ((M'.bordism.gluing N.bordism).inl_collar_zero y)) e
  -- a point of the first half with the image of one of the second lies on the seam
  have hcross : ∀ a, j' a ∉ j' '' (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1) → ∀ b,
      j (e a) = k b → j' a = k' b := fun a ha b hab ↦ by
    obtain ⟨y, hy, rfl⟩ := hseam hab
    have haB := fun hh ↦ ha ⟨a, hh, rfl⟩
    have hb := ((h.exterior.isLocalDiffeomorphAt a haB).isBoundaryPoint_iff (by simp)).2
      (hy ▸ M.bordism.outFace_mem_boundary y)
    obtain ⟨⟨x', s⟩, hs, rfl⟩ | ⟨⟨x', s⟩, hs, rfl⟩ := M'.bordism.boundary_eq.subset hb <;>
      cases hs
    · exact absurd ((h.exterior.inFace x').2.symm.trans hy) (M.bordism.inFace_ne_outFace x' y)
    · obtain rfl : x' = y := congrArg Prod.fst (M.bordism.isOpenEmbedding_outCollar.injective
        ((h.exterior.outFace x').2.symm.trans hy))
      exact congrArg α' ((M'.bordism.gluing N.bordism).inl_collar_zero x')
  refine ⟨E, h.transport (U := S) (V := U) hj hj' (IsCollarGluing.contMDiff_left α')
      g'.isOrientationPreserving_left hE₁ hE (fun χ hχ K ↦ ?_) (fun p q hpq hp hq ↦ ?_),
    hE₁, hE₂⟩
  · rw [g'.ofGraph_eq, RibbonPicture.restrict_union, RibbonPicture.restrict_map (f := j'),
      hj'.preimage_image, RibbonPicture.restrict_eq_empty
        (P := (RibbonPicture.ofGraph N.graph).map k') (disjoint_left.2 ?_)]
    · simp [RibbonPicture.union, RibbonPicture.ribbons, RibbonPicture.coupons]
    rintro _ hw ⟨_, ⟨z, -, rfl⟩, hz⟩
    rw [RibbonPicture.points_map] at hw
    obtain ⟨b, -, rfl⟩ := hw
    obtain ⟨y, hy, -⟩ := hseam' hz
    exact IsCubeFamily.notMem_boundary hχ z (hy ▸ M'.bordism.outFace_mem_boundary y)
  · rcases (IsCollarGluing.range_union α').ge (mem_univ p) with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases (IsCollarGluing.range_union α').ge (mem_univ q) with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inr ⟨⟨a, rfl⟩, b, rfl⟩
    · rw [hE₁, hE₂] at hpq
      exact Or.inl (hcross a hp b hpq)
    · rw [hE₁, hE₂] at hpq
      exact Or.inl (hcross b hq a hpq.symm).symm
    · rw [hE₂, hE₂] at hpq
      exact Or.inl (congrArg k' (hk hpq))

/-- Glued to one cobordism with an adapted incoming collar a cut is again a cut, with the same
pictures in the balls. -/
theorem exists_glued_left {N : DecoratedCobordism T U} (h₀ : M.HasAdaptedCollar)
    (h₀' : M'.HasAdaptedCollar) (hN : N.HasAdaptedInCollar) :
    ∃ (C C' : DecoratedCobordism S U) (χ₁ χ₂ : E3 → C'.Carrier) (E : C'.Carrier → C.Carrier),
      IsSphereCut C C' χ₁ χ₂ E t x P₁ P₂ ∧ IsComposite M N C ∧ IsComposite M' N C' ∧
      (M.HasAdaptedInCollar → C.HasAdaptedInCollar) ∧
      (M'.HasAdaptedInCollar → C'.HasAdaptedInCollar) := by
  obtain ⟨C, α, g⟩ := exists_isCollarGluing M N h₀ hN
  obtain ⟨C', α', g'⟩ := exists_isCollarGluing M' N h₀' hN
  obtain ⟨E, hE, -⟩ := h.glued_left g g'
  exact ⟨C, C', _, _, E, hE,
    ⟨M, N, C, isDiffeomorphic_refl _, isDiffeomorphic_refl _, isDiffeomorphic_refl _, g.isGluing⟩,
    ⟨M', N, C', isDiffeomorphic_refl _, isDiffeomorphic_refl _, isDiffeomorphic_refl _,
      g'.isGluing⟩, g.hasAdaptedInCollar, g'.hasAdaptedInCollar⟩

/-- Collar gluings of one cobordism with the two sides of a cut after it form a cut, by a map
that is the identity on the first halves and the given one on the second. -/
theorem glued_right {W : DecoratedCobordism U S} {C C' : DecoratedCobordism U T}
    {α : (W.bordism.comp M.bordism).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ C.Carrier}
    {α' : (W.bordism.comp M'.bordism).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ C'.Carrier}
    (g : IsCollarGluing W M C α) (g' : IsCollarGluing W M' C' α') :
    ∃ E : C'.Carrier → C.Carrier,
      IsSphereCut C C' ((α' ∘ (W.bordism.gluing M'.bordism).inr) ∘ φ₁)
        ((α' ∘ (W.bordism.gluing M'.bordism).inr) ∘ φ₂) E t x P₁ P₂ ∧
      (∀ p, E ((α' ∘ (W.bordism.gluing M'.bordism).inl) p) =
        (α ∘ (W.bordism.gluing M.bordism).inl) p) ∧
      ∀ q, E ((α' ∘ (W.bordism.gluing M'.bordism).inr) q) =
        (α ∘ (W.bordism.gluing M.bordism).inr) (e q) := by
  obtain ⟨E, hE, hE₁, hE₂⟩ := (IsExteriorVariation.refl W).exists_glued h.exterior g g'
  rw [image_empty, empty_union] at hE
  set j := α ∘ (W.bordism.gluing M.bordism).inr
  set k := α ∘ (W.bordism.gluing M.bordism).inl
  set j' := α' ∘ (W.bordism.gluing M'.bordism).inr
  set k' := α' ∘ (W.bordism.gluing M'.bordism).inl
  have hj : Injective j := α.injective.comp (W.bordism.gluing M.bordism).inr_injective
  have hk : Injective k := α.injective.comp (W.bordism.gluing M.bordism).inl_injective
  have hj' : Injective j' := α'.injective.comp (W.bordism.gluing M'.bordism).inr_injective
  have hk' : Injective k' := α'.injective.comp (W.bordism.gluing M'.bordism).inl_injective
  have hseam : ∀ {p q}, k q = j p → ∃ y, q = W.bordism.outFace y ∧ p = M.bordism.inFace y :=
    fun {_ _} e ↦ eq_faces_of_eq hk hj (IsCollarGluing.range_inter α)
      (fun y ↦ congrArg α ((W.bordism.gluing M.bordism).inl_collar_zero y)) e
  have hseam' : ∀ {p q}, k' q = j' p → ∃ y, q = W.bordism.outFace y ∧ p = M'.bordism.inFace y :=
    fun {_ _} e ↦ eq_faces_of_eq hk' hj' (IsCollarGluing.range_inter α')
      (fun y ↦ congrArg α' ((W.bordism.gluing M'.bordism).inl_collar_zero y)) e
  -- a point of the second half with the image of one of the first lies on the seam
  have hcross : ∀ a, j' a ∉ j' '' (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1) → ∀ b,
      k b = j (e a) → k' b = j' a := fun a ha b hab ↦ by
    obtain ⟨y, rfl, hy⟩ := hseam hab
    have haB := fun hh ↦ ha ⟨a, hh, rfl⟩
    have hb := ((h.exterior.isLocalDiffeomorphAt a haB).isBoundaryPoint_iff (by simp)).2
      (hy ▸ M.bordism.inFace_mem_boundary y)
    obtain ⟨⟨x', s⟩, hs, rfl⟩ | ⟨⟨x', s⟩, hs, rfl⟩ := M'.bordism.boundary_eq.subset hb <;>
      cases hs
    · obtain rfl : x' = y := congrArg Prod.fst (M.bordism.isOpenEmbedding_inCollar.injective
        ((h.exterior.inFace x').2.symm.trans hy))
      exact congrArg α' ((W.bordism.gluing M'.bordism).inl_collar_zero x')
    · exact absurd ((h.exterior.outFace x').2.symm.trans hy).symm
        (M.bordism.inFace_ne_outFace y x')
  refine ⟨E, h.transport (U := U) (V := T) hj hj' (IsCollarGluing.contMDiff_right α')
      g'.isOrientationPreserving_right hE₂ hE (fun χ hχ K ↦ ?_) (fun p q hpq hp hq ↦ ?_),
    hE₁, hE₂⟩
  · rw [g'.ofGraph_eq, RibbonPicture.restrict_union, RibbonPicture.restrict_map (f := j'),
      hj'.preimage_image, RibbonPicture.restrict_eq_empty
        (P := (RibbonPicture.ofGraph W.graph).map k') (disjoint_left.2 ?_)]
    · simp [RibbonPicture.union, RibbonPicture.ribbons, RibbonPicture.coupons]
    rintro _ hw ⟨_, ⟨z, -, rfl⟩, hz⟩
    rw [RibbonPicture.points_map] at hw
    obtain ⟨b, -, rfl⟩ := hw
    obtain ⟨y, -, hy⟩ := hseam' hz.symm
    exact IsCubeFamily.notMem_boundary hχ z (hy ▸ M'.bordism.inFace_mem_boundary y)
  · rcases (IsCollarGluing.range_union α').ge (mem_univ p) with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases (IsCollarGluing.range_union α').ge (mem_univ q) with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [hE₁, hE₁] at hpq
      exact Or.inl (congrArg k' (hk hpq))
    · rw [hE₁, hE₂] at hpq
      exact Or.inl (hcross b hq a hpq)
    · rw [hE₁, hE₂] at hpq
      exact Or.inl (hcross a hp b hpq.symm).symm
    · exact Or.inr ⟨⟨a, rfl⟩, b, rfl⟩

/-- Glued to one cobordism with an adapted outgoing collar a cut is again a cut, with the same
pictures in the balls. -/
theorem exists_glued_right {W : DecoratedCobordism U S} (hW : W.HasAdaptedCollar)
    (h₀ : M.HasAdaptedInCollar) (h₀' : M'.HasAdaptedInCollar) :
    ∃ (C C' : DecoratedCobordism U T) (χ₁ χ₂ : E3 → C'.Carrier) (E : C'.Carrier → C.Carrier),
      IsSphereCut C C' χ₁ χ₂ E t x P₁ P₂ ∧ IsComposite W M C ∧ IsComposite W M' C' := by
  obtain ⟨C, α, g⟩ := exists_isCollarGluing W M hW h₀
  obtain ⟨C', α', g'⟩ := exists_isCollarGluing W M' hW h₀'
  obtain ⟨E, hE, -⟩ := h.glued_right g g'
  exact ⟨C, C', _, _, E, hE,
    ⟨W, M, C, isDiffeomorphic_refl _, isDiffeomorphic_refl _, isDiffeomorphic_refl _, g.isGluing⟩,
    ⟨W, M', C', isDiffeomorphic_refl _, isDiffeomorphic_refl _, isDiffeomorphic_refl _,
      g'.isGluing⟩⟩

end IsSphereCut

end Canon.DecoratedCobordism

end
