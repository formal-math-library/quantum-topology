import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Substitution.Triples
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.ClosedValue
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.CubeVariation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Unique
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Maps

/-!
# Substitution in decorated cobordisms

Decorated cobordisms that agree outside the cube of a chart and show diagrams there depend
linearly on the evaluations of the diagrams: the values when they are closed, the vectors when
they are states and the induced maps in general. Composites with tests and states are again such
families; in a closed one only the component that holds the cube changes, where substitution in a
manifold applies.

## Main results

* `Canon.DecoratedCobordism.IsCubeFamily.sum_mul_eq_zero`
* `Canon.IsStatePairing.sum_smul_vector_eq_zero`
* `Canon.IsStatePairing.sum_smul_map_eq_zero`
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff

namespace Canon

open Skein (RibbonPicture SpacePicture ShowsInCube IsPositiveEmbedding closedBox)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

namespace DecoratedCobordism

variable {C : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)} {m : ℕ}
  {Y : Fin m → ColouredTriple r} {ι : ∀ l, (Y l).manifold.carrier → C.Carrier}

/-- The picture of a piece goes onto the part of the picture in its component. -/
theorem IsComponentDecomposition.map_ofGraph_eq (D : C.IsComponentDecomposition Y ι) (l : Fin m) :
    ((RibbonPicture.ofGraph (Y l).graph).map (ι l) :
      RibbonPicture _ _ (collarModel 2) C.Carrier) =
        (RibbonPicture.ofGraph C.graph).restrict (range (ι l)) := by
  have hid : ∀ A : RibbonPicture (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) (collarModel 2) C.Carrier, A.map id = A := fun A ↦ by
    simp [RibbonPicture.map, RibbonPicture.ribbons, RibbonPicture.coupons, tangentMap_id]
  refine Prod.ext ?_ ?_
  · have hu : (RibbonPicture.ofGraph (Y l).graph).restrict univ =
        RibbonPicture.ofGraph (Y l).graph := by
      simp [RibbonPicture.restrict, RibbonPicture.ribbons, RibbonPicture.coupons]
    show RibbonPicture.ribbons _ = RibbonPicture.ribbons _
    rw [← hid ((RibbonPicture.ofGraph C.graph).restrict _), ← hu,
      EmbeddedRibbonGraph.ribbons_map_restrict_ofGraph,
      EmbeddedRibbonGraph.ribbons_map_restrict_ofGraph, D.strandsAlong_eq]
  · have hc : ∀ (T : EmbeddedRibbonGraph (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r)) (𝓡 3) (Y l).manifold.carrier),
        ((RibbonPicture.ofGraph T).map (ι l) :
          RibbonPicture _ _ (collarModel 2) C.Carrier).coupons =
            Prod.swap '' T.couponsAlong (ι l) := fun T ↦ by
      simp only [RibbonPicture.map, RibbonPicture.coupons, RibbonPicture.ofGraph,
        EmbeddedRibbonGraph.couponsAlong, ← range_comp]
      rfl
    show RibbonPicture.coupons _ = RibbonPicture.coupons _
    rw [hc, D.couponsAlong_eq]
    refine Set.ext fun c ↦ ⟨?_, ?_⟩
    · rintro ⟨q, ⟨⟨a, rfl⟩, hp⟩, rfl⟩
      exact ⟨⟨a, rfl⟩, ⟨0, left_mem_Icc.2 zero_le_one⟩, hp _⟩
    · rintro ⟨⟨a, rfl⟩, p, hp⟩
      refine ⟨_, ⟨⟨a, rfl⟩, fun q ↦ ?_⟩, rfl⟩
      exact (C.graph.coupon_apply_mem_iff (D.isClopen_range l) a q.2).2
        ((C.graph.coupon_apply_mem_iff (D.isClopen_range l) a p.2).1 hp)

variable {C' : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
  {Ψ : C'.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ C.Carrier} {K : Set C.Carrier}

/-- A variation of a closed cobordism has a decomposition on the manifolds of one of this. -/
theorem IsVariation.exists_isComponentDecomposition (h : C.IsVariation C' Ψ K)
    (D : C.IsComponentDecomposition Y ι) :
    ∃ (G : ∀ l, EmbeddedRibbonGraph (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r)) (𝓡 3) (Y l).manifold.carrier)
      (hG : ∀ l, (G l).numEnds = 0)
      (η : ∀ l, singularHomology 1 ↥(G l).imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      C'.IsComponentDecomposition (fun l ↦ ⟨(Y l).manifold, G l, hG l, η l⟩)
        fun l ↦ Ψ.symm ∘ ι l := by
  have hd : ∀ l, IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ (Ψ.symm ∘ ι l) := fun l y ↦
    (D.isLocalDiffeomorph l y).comp (K := collarModel 2) (P := C'.Carrier)
      (Ψ.symm.isLocalDiffeomorph _)
  have ho : ∀ l, IsOrientationPreserving (Y l).manifold.orientation C'.bordism.orientation
      (Ψ.symm ∘ ι l) := fun l ↦
    h.isOrientationPreserving.symm_diffeomorph.comp (D.isOrientationPreserving l)
      (Ψ.symm.mdifferentiable (by simp)) ((D.isLocalDiffeomorph l).mdifferentiable (by simp))
  exact C'.exists_isComponentDecomposition_of_pieces (A := fun l ↦ (Y l).manifold)
    (e := fun l ↦ Ψ.symm ∘ ι l) D.connectedSpace hd ho (Ψ.symm.bijective.comp D.2.2.2.1)

variable {G : ∀ l, EmbeddedRibbonGraph (UnrolledWeightModule r)
    (CouponColour (UnrolledWeightModule r)) (𝓡 3) (Y l).manifold.carrier}
  {hG : ∀ l, (G l).numEnds = 0}
  {η : ∀ l, singularHomology 1 ↥(G l).imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

/-- Outside what pulls back from the set of variation a piece of the variation has the picture of
the piece it varies. -/
theorem IsVariation.piece_picture (h : C.IsVariation C' Ψ K)
    (D : C.IsComponentDecomposition Y ι)
    (D' : C'.IsComponentDecomposition (fun l ↦ ⟨(Y l).manifold, G l, hG l, η l⟩)
      fun l ↦ Ψ.symm ∘ ι l) (l : Fin m) :
    (RibbonPicture.ofGraph (G l)).restrict (ι l ⁻¹' K)ᶜ =
      (RibbonPicture.ofGraph (Y l).graph).restrict (ι l ⁻¹' K)ᶜ := by
  refine RibbonPicture.eq_of_map_eq (I := 𝓡 3) (J := collarModel 2) (D.injective l).injOn
    (fun y _ ↦ D.injective_mfderiv l y) (subset_univ _) (subset_univ _)
    (fun e he ↦ RibbonPicture.proj_direction_ofGraph (G l) e he.1)
    (fun e he ↦ RibbonPicture.proj_direction_ofGraph (Y l).graph e he.1) ?_
  have hG' : ((RibbonPicture.ofGraph (G l)).map (ι l) :
      RibbonPicture _ _ (collarModel 2) C.Carrier) =
        ((RibbonPicture.ofGraph C'.graph).map Ψ).restrict (range (ι l)) := by
    rw [RibbonPicture.restrict_map, show Ψ ⁻¹' range (ι l) = range (Ψ.symm ∘ ι l) by
        rw [range_comp]
        exact (Ψ.toEquiv.image_symm_eq_preimage _).symm,
      ← D'.map_ofGraph_eq l, RibbonPicture.map_map _
        ((D'.isLocalDiffeomorph l).mdifferentiable (by simp)) (Ψ.mdifferentiable (by simp))]
    exact congrArg (RibbonPicture.map · _) (funext fun y ↦ (Ψ.apply_symm_apply _).symm)
  have hswap : ∀ A : RibbonPicture (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) (collarModel 2) C.Carrier,
      (A.restrict (range (ι l))).restrict Kᶜ = (A.restrict Kᶜ).restrict (range (ι l)) := fun A ↦
    Prod.ext (Set.ext fun e ↦ ⟨fun ⟨⟨a, b⟩, c⟩ ↦ ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ ↦ ⟨⟨a, b⟩, c⟩⟩)
      (Set.ext fun e ↦ ⟨fun ⟨⟨a, b⟩, c⟩ ↦ ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ ↦ ⟨⟨a, b⟩, c⟩⟩)
  rw [← preimage_compl, ← RibbonPicture.restrict_map, ← RibbonPicture.restrict_map, hG',
    D.map_ofGraph_eq l, hswap, hswap, h.picture]

/-- Outside the set of variation the class of a piece is that of the piece it varies. -/
theorem IsVariation.piece_agreesOutside (h : C.IsVariation C' Ψ K)
    (D : C.IsComponentDecomposition Y ι)
    (D' : C'.IsComponentDecomposition (fun l ↦ ⟨(Y l).manifold, G l, hG l, η l⟩)
      fun l ↦ Ψ.symm ∘ ι l) (l : Fin m) :
    (Y l).AgreesOutside (G l) (η l) (ι l ⁻¹' K) := by
  obtain ⟨-, -, -, -, -, -, -, hcl⟩ := id D
  obtain ⟨-, -, -, -, -, -, -, hcl'⟩ := id D'
  obtain ⟨jY, hjY, hY⟩ := hcl l
  obtain ⟨jG, hjG, hη⟩ := hcl' l
  obtain ⟨f, hf, j, hj, hfΨ, hjv, hω⟩ := h.exists_class
  have himg : ∀ p ∈ ((Y l).graph.image ∪ ι l ⁻¹' K)ᶜ, p ∉ (G l).image := fun p hp hpG ↦ by
    have := (D'.apply_mem_image_iff l p).2 hpG
    have hK : Ψ (Ψ.symm (ι l p)) ∉ K := by
      rw [Ψ.apply_symm_apply]
      exact fun hk ↦ hp (Or.inr hk)
    replace this : Ψ (Ψ.symm (ι l p)) ∈ C.graph.image := (h.apply_mem_image_iff hK).2 this
    rw [Ψ.apply_symm_apply] at this
    exact hp (Or.inl ((D.apply_mem_image_iff l p).1 this))
  let a : C(↥((Y l).graph.image ∪ ι l ⁻¹' K)ᶜ, ↥(Y l).graph.imageᶜ) :=
    ⟨fun p ↦ ⟨p.1, fun hp ↦ p.2 (Or.inl hp)⟩, continuous_subtype_val.subtype_mk _⟩
  let b : C(↥((Y l).graph.image ∪ ι l ⁻¹' K)ᶜ, ↥(G l).imageᶜ) :=
    ⟨fun p ↦ ⟨p.1, himg p.1 p.2⟩, continuous_subtype_val.subtype_mk _⟩
  let k : C(↥((Y l).graph.image ∪ ι l ⁻¹' K)ᶜ, ↥(C.graph.image ∪ K)ᶜ) :=
    ⟨fun p ↦ ⟨ι l p.1, fun hp ↦ hp.elim
      (fun hp ↦ p.2 (Or.inl ((D.apply_mem_image_iff l p.1).1 hp))) fun hp ↦ p.2 (Or.inr hp)⟩,
      ((D.isLocalDiffeomorph l).contMDiff.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have ea : jY.comp a = j.comp k := ContinuousMap.ext fun p ↦ Subtype.ext
    ((hjY (a p)).trans (hjv (k p)).symm)
  have eb : jG.comp b = f.comp k := ContinuousMap.ext fun p ↦ Subtype.ext
    (Ψ.injective (((congrArg Ψ (hjG (b p))).trans (Ψ.apply_symm_apply _)).trans (hfΨ (k p)).symm))
  refine ⟨a, b, fun _ ↦ rfl, fun _ ↦ rfl, fun z ↦ ?_⟩
  show η l (singularHomologyMap 1 b z) = (Y l).omega (singularHomologyMap 1 a z)
  rw [show η l (singularHomologyMap 1 b z) = _ from hη _, hY, ← singularHomologyMap_comp,
    ← singularHomologyMap_comp, ea, eb, singularHomologyMap_comp, singularHomologyMap_comp]
  exact (RelativeCohomologyOne.toHomologyHom_map f hf _ _).symm.trans
    ((congrArg (fun c ↦ RelativeCohomologyOne.toHomologyHom c (singularHomologyMap 1 k z)) hω).trans
      (RelativeCohomologyOne.toHomologyHom_map j hj _ _))

/-- A piece off the set of variation is the piece it varies. -/
theorem IsVariation.piece_isDiffeomorphic (h : C.IsVariation C' Ψ K)
    (D : C.IsComponentDecomposition Y ι)
    (D' : C'.IsComponentDecomposition (fun l ↦ ⟨(Y l).manifold, G l, hG l, η l⟩)
      fun l ↦ Ψ.symm ∘ ι l) {l : Fin m} (hl : Disjoint (range (ι l)) K) :
    ColouredTriple.IsDiffeomorphic ⟨(Y l).manifold, G l, hG l, η l⟩ (Y l) := by
  have hK : ι l ⁻¹' K = ∅ :=
    eq_empty_of_forall_notMem fun y hy ↦ disjoint_left.1 hl ⟨y, rfl⟩ hy
  have hpic : RibbonPicture.ofGraph (G l) = RibbonPicture.ofGraph (Y l).graph := by
    simpa [hK, RibbonPicture.restrict, RibbonPicture.ribbons, RibbonPicture.coupons]
      using h.piece_picture D D' l
  obtain ⟨a, b, ha, hb, hab⟩ := h.piece_agreesOutside D D' l
  have himg : (G l).image = (Y l).graph.image := by
    rw [← RibbonPicture.points_ofGraph, hpic, RibbonPicture.points_ofGraph]
  refine ⟨Diffeomorph.refl _ _ _, isOrientationPreserving_id _, ?_, ?_⟩
  · refine EmbeddedRibbonGraph.isCarriedBy_id_of_strandsAlong_eq ?_ ?_
    · rw [EmbeddedRibbonGraph.strandsAlong_id_eq_ribbons,
        EmbeddedRibbonGraph.strandsAlong_id_eq_ribbons, hpic]
    · apply Set.image_injective.2 Prod.swap_injective
      rw [EmbeddedRibbonGraph.couponsAlong_id_eq_coupons,
        EmbeddedRibbonGraph.couponsAlong_id_eq_coupons, hpic]
  let g : C(↥(G l).imageᶜ, ↥(Y l).graph.imageᶜ) :=
    ⟨fun p ↦ ⟨p.1, fun hy ↦ p.2 (himg.symm.subset hy)⟩, continuous_subtype_val.subtype_mk _⟩
  let k : C(↥(G l).imageᶜ, ↥((Y l).graph.image ∪ ι l ⁻¹' K)ᶜ) :=
    ⟨fun p ↦ ⟨p.1, fun hy ↦ hy.elim (fun hy ↦ p.2 (himg.symm.subset hy))
        fun hy ↦ notMem_empty _ (hK.subset hy)⟩, continuous_subtype_val.subtype_mk _⟩
  refine ⟨g, fun _ ↦ rfl, fun z ↦ ?_⟩
  show (Y l).omega (singularHomologyMap 1 g z) = η l z
  rw [show g = a.comp k from ContinuousMap.ext fun p ↦ Subtype.ext (ha (k p)).symm,
    singularHomologyMap_comp, ← hab, ← singularHomologyMap_comp,
    show b.comp k = ContinuousMap.id _ from ContinuousMap.ext fun p ↦ Subtype.ext (hb (k p)),
    singularHomologyMap_id]

/-- A family in a cube of a closed decorated cobordism has the linear relations of the invariants
of the pieces that hold the cube. -/
theorem IsCubeFamily.sum_mul_eq_zero_of_component
    (hE : ∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier → X.IsAdmissible →
      ∃! x, X.IsExtendedCGPInvariant x)
    (hI : ∀ (X Y : ColouredTriple r) (x : ℂ), X.IsDiffeomorphic Y → X.IsExtendedCGPInvariant x →
      Y.IsExtendedCGPInvariant x)
    {s t : List (TangleEnd (UnrolledWeightModule r))} {n : ℕ}
    {d : Fin n → SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t}
    {δ : ℝ} {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ}
    {P : Fin n → SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    {C' : Fin n → DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
    {Ψ : ∀ i, (C' i).Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ C.Carrier} {φ : E3 → C.Carrier}
    (h : IsCubeFamily C C' Ψ φ d δ x x' P) (D : C.IsComponentDecomposition Y ι) (l₀ : Fin m)
    (hl₀ : φ 0 ∈ range (ι l₀)) (a z : Fin n → ℂ) (hz : ∀ i, (C' i).IsZValue (z i))
    (hsum : ∀ {φ₀ : E3 → (Y l₀).manifold.carrier}
      (G : Fin n → EmbeddedRibbonGraph (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r)) (𝓡 3) (Y l₀).manifold.carrier)
      (hG : ∀ i, (G i).numEnds = 0)
      (η : ∀ i, singularHomology 1 ↥(G i).imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      IsPositiveEmbedding (Y l₀).manifold.orientation φ₀ → (∀ w, ι l₀ (φ₀ w) = φ w) →
      (∀ i, ShowsInCube φ₀ (G i) (d i) δ x x' (P i)) →
      (∀ i, (RibbonPicture.ofGraph (G i)).restrict (φ₀ '' closedBox)ᶜ =
        (RibbonPicture.ofGraph (Y l₀).graph).restrict (φ₀ '' closedBox)ᶜ) →
      (∀ i, (Y l₀).AgreesOutside (G i) (η i) (φ₀ '' closedBox)) →
      ∀ v : Fin n → ℂ, (∀ i, ColouredTriple.IsExtendedCGPInvariant
        ⟨(Y l₀).manifold, G i, hG i, η i⟩ (v i)) → ∑ i, a i * v i = 0) :
    ∑ i, a i * z i = 0 := by
  classical
  choose G hG η D' using fun i ↦ (h.isVariation i).exists_isComponentDecomposition D
  choose u hu using fun l ↦ (hE (Y l) (D.connectedSpace l) (D.isAdmissible l)).exists
  choose v hv using fun i l ↦ (hE ⟨(Y l).manifold, G i l, hG i l, η i l⟩
    ((D' i).connectedSpace l) ((D' i).isAdmissible l)).exists
  -- the component of the cube
  have hφl : range φ ⊆ range (ι l₀) :=
    (isPreconnected_range h.isPositiveEmbedding.1.continuous).subset_isClopen
      (D.isClopen_range l₀) ⟨φ 0, ⟨0, rfl⟩, hl₀⟩
  choose φ₀ hφ₀ using fun w ↦ hφl ⟨w, rfl⟩
  have hφ₀c : Continuous φ₀ := (D.isOpenEmbedding l₀).isEmbedding.continuous_iff.2
    (h.isPositiveEmbedding.1.continuous.congr fun w ↦ (hφ₀ w).symm)
  have hιφ : ι l₀ ∘ φ₀ = φ := funext hφ₀
  have hφ₀s : ContMDiff (𝓡 3) (𝓡 3) ∞ φ₀ := fun w ↦
    (D.isLocalDiffeomorph l₀ (φ₀ w)).contMDiffAt_of_comp_o hφ₀c.continuousAt
      (hιφ ▸ h.isPositiveEmbedding.2.1 w)
  have hinj : Injective φ₀ := fun p q e ↦ h.isPositiveEmbedding.1.injective <| by
    rw [← hφ₀, ← hφ₀, e]
  have hpos : IsPositiveEmbedding (Y l₀).manifold.orientation φ₀ :=
    Skein.isPositiveEmbedding_of_isOrientationPreserving hφ₀s hinj fun w ↦
      PreservesOrientationAt.of_comp_left (g := ι l₀) (D.isOrientationPreserving l₀ (φ₀ w))
        (hιφ.symm ▸ h.isPositiveEmbedding.isOrientationPreserving w)
        ((D.isLocalDiffeomorph l₀).mdifferentiable (by simp) _)
        (hφ₀s.mdifferentiable (by simp) w)
  set K := φ '' closedBox
  have hK₀ : ι l₀ ⁻¹' K = φ₀ '' closedBox := by
    rw [show K = ι l₀ '' (φ₀ '' closedBox) by rw [← image_comp, hιφ],
      (D.injective l₀).preimage_image]
  have hoff : ∀ l, l ≠ l₀ → ∀ i, v i l = u l := fun l hl i ↦ by
    refine (hE (Y l) (D.connectedSpace l) (D.isAdmissible l)).unique
      (hI _ _ _ ((h.isVariation i).piece_isDiffeomorphic D (D' i) ?_) (hv i l)) (hu l)
    refine disjoint_left.2 ?_
    rintro _ ⟨y, rfl⟩ ⟨w, -, hw⟩
    obtain ⟨y', hy'⟩ := hφl ⟨w, rfl⟩
    exact hl (D.eq_of_apply_eq (hw.symm.trans hy'.symm))
  have hsum : ∑ i, a i * v i l₀ = 0 := by
    refine hsum (fun i ↦ G i l₀) (fun i ↦ hG i l₀) (fun i ↦ η i l₀) hpos hφ₀ (fun i ↦ ?_)
      (fun i ↦ hK₀ ▸ (h.isVariation i).piece_picture D (D' i) l₀)
      (fun i ↦ hK₀ ▸ (h.isVariation i).piece_agreesOutside D (D' i) l₀) _ fun i ↦ hv i l₀
    have hs := h.shows i
    rw [← hιφ, ← comp_assoc] at hs
    exact hs.of_map hinj (hφ₀s.mdifferentiable (by simp))
      ((D' i).injective l₀) (((D' i).isLocalDiffeomorph l₀).mdifferentiable (by simp))
      ((D' i).injective_mfderiv l₀) Subset.rfl ((D' i).map_ofGraph_eq l₀)
  -- the values
  set c := cgpDelta r ^ C.weight * cgpEta r ^ m *
    cgpLambda r ^ (∑ l, (bettiNumber ℚ 1 (Y l).manifold.carrier).toNat) *
      ∏ l ∈ Finset.univ.erase l₀, u l
  have hval : ∀ i, z i = c * v i l₀ := fun i ↦ by
    rw [(DecoratedCobordism.existsUnique_isZValue hE hI (C' i)).unique (hz i)
      ⟨m, _, _, v i, D' i, hv i, rfl⟩, (h.isVariation i).weight,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ l₀),
      Finset.prod_congr rfl fun l hl ↦ hoff l (Finset.ne_of_mem_erase hl) i]
    ring
  simp only [hval, mul_left_comm _ c, ← Finset.mul_sum, hsum, mul_zero]

end DecoratedCobordism

variable
  (hread : ∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier → X.IsCompatible →
    ∃ (L : SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → E3)
      (ψ : SphereThree → X.manifold.carrier)
      (σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier) (G : SpaceRibbonGraph r)
      (g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ ∧ X.IsReadBy L ψ G g)
  (hE : ∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier → X.IsAdmissible →
    ∃! x, X.IsExtendedCGPInvariant x)
  (hI : ∀ (X Y : ColouredTriple r) (x : ℂ), X.IsDiffeomorphic Y → X.IsExtendedCGPInvariant x →
    Y.IsExtendedCGPInvariant x)

variable {S T : DecoratedSurface r} {s t : List (TangleEnd (UnrolledWeightModule r))} {n : ℕ}
  {d : Fin n → SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t}
  {δ : ℝ} {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ}
  {P : Fin n → SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}

include hread hE hI in
/-- **Substitution in closed decorated cobordisms.** -/
theorem DecoratedCobordism.IsCubeFamily.sum_mul_eq_zero
    {C : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
    {C' : Fin n → DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
    {Ψ : ∀ i, (C' i).Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ C.Carrier} {φ : E3 → C.Carrier}
    (h : DecoratedCobordism.IsCubeFamily C C' Ψ φ d δ x x' P) (hδ : 0 < δ)
    (hP : ∃ e ∈ s ++ t, Projective e.1) (a z : Fin n → ℂ) (hz : ∀ i, (C' i).IsZValue (z i))
    (hd : ∑ i, a i • (d i).eval id (fun _ _ f ↦ f) = 0) : ∑ i, a i * z i = 0 := by
  obtain ⟨m, Y, ι, D, -⟩ := C.exists_isComponentDecomposition
  obtain ⟨l₀, y₀, hy₀⟩ := D.exists_apply_eq (φ 0)
  refine h.sum_mul_eq_zero_of_component hE hI D l₀ ⟨y₀, hy₀⟩ a z hz
    fun {φ₀} G hG η hpos _ hshow hpic hag v hv ↦ ?_
  refine ColouredTriple.sum_mul_eq_zero_of_substitution hread hE (Y l₀) G hG η hpos d hδ
    (x := x) (x' := x') (P := P) hshow (fun i j ↦ (hpic i).trans (hpic j).symm) (fun i j ↦ ?_) hP
    a v hv hd
  obtain ⟨ai, bi, hai, hbi, hi⟩ := hag i
  obtain ⟨aj, bj, haj, hbj, hj⟩ := hag j
  have himg : ∀ p ∉ φ₀ '' closedBox, p ∈ (G i).image ↔ p ∈ (Y l₀).graph.image := fun p hp ↦ by
    have := Set.ext_iff.1 (EmbeddedRibbonGraph.image_inter_eq_of_restrict_eq (hpic i)) p
    exact ⟨fun hm ↦ (this.1 ⟨hm, hp⟩).1, fun hm ↦ (this.2 ⟨hm, hp⟩).1⟩
  let q : C(↥((G i).image ∪ φ₀ '' closedBox)ᶜ, ↥((Y l₀).graph.image ∪ φ₀ '' closedBox)ᶜ) :=
    ⟨fun p ↦ ⟨p.1, fun hp ↦ hp.elim (fun hp ↦ p.2 (Or.inl
      ((himg p.1 fun hk ↦ p.2 (Or.inr hk)).2 hp))) fun hk ↦ p.2 (Or.inr hk)⟩,
      continuous_subtype_val.subtype_mk _⟩
  refine ⟨bi.comp q, bj.comp q, fun p ↦ hbi _, fun p ↦ hbj _, fun w ↦ ?_⟩
  show η j _ = η i _
  rw [singularHomologyMap_comp, singularHomologyMap_comp, hi, hj,
    show ai = aj from ContinuousMap.ext fun p ↦ Subtype.ext ((hai p).trans (haj p).symm)]

namespace IsStatePairing

variable {Q : StatePairing r} (hQ : IsStatePairing Q)

include hread hE hI hQ in
/-- **Substitution in states.** States with adapted collars that vary one state in a cube have
vectors with the linear relations of the evaluations of the diagrams they show there. -/
theorem sum_smul_vector_eq_zero {M₀ : DecoratedCobordism (DecoratedSurface.empty r) S}
    {M : Fin n → DecoratedCobordism (DecoratedSurface.empty r) S}
    {ψ : ∀ i, (M i).Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M₀.Carrier} {φ : E3 → M₀.Carrier}
    (h : DecoratedCobordism.IsCubeFamily M₀ M ψ φ d δ x x' P) (hδ : 0 < δ)
    (hP : ∃ e ∈ s ++ t, Projective e.1) (h₀ : M₀.HasAdaptedCollar)
    (hM : ∀ i, (M i).HasAdaptedCollar) (a : Fin n → ℂ)
    (hd : ∑ i, a i • (d i).eval id (fun _ _ f ↦ f) = 0) :
    ∑ i, a i • universalSpace.vector (Q S) (M i) = 0 := by
  refine universalSpace.ext_evaluate fun N ↦ ?_
  simp only [map_sum, map_smul, map_zero, universalSpace.evaluate_vector, smul_eq_mul]
  obtain ⟨N₀, hN, -, hN₀⟩ := N.exists_adaptedCollars
  obtain ⟨C₀, C, Ψ, χ, hC, hcomp, -, -⟩ := h.exists_glued_left h₀ hM hN₀
  exact hC.sum_mul_eq_zero hread hE hI hδ hP a _ (fun i ↦ (hQ S N (M i)).2 (C i)
    ((hcomp i).of_isDiffeomorphic (DecoratedCobordism.isDiffeomorphic_refl _) hN.symm
      (DecoratedCobordism.isDiffeomorphic_refl _))) hd

include hread hE hI hQ in
/-- **Substitution in induced maps.** Cobordisms with adapted collars that vary one cobordism in a
cube induce maps with the linear relations of the evaluations of the diagrams they show there. -/
theorem sum_smul_map_eq_zero {M₀ : DecoratedCobordism S T} {M : Fin n → DecoratedCobordism S T}
    {ψ : ∀ i, (M i).Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M₀.Carrier} {φ : E3 → M₀.Carrier}
    (h : DecoratedCobordism.IsCubeFamily M₀ M ψ φ d δ x x' P) (hδ : 0 < δ)
    (hP : ∃ e ∈ s ++ t, Projective e.1) (h₀ : M₀.HasAdaptedCollar) (h₀' : M₀.HasAdaptedInCollar)
    (hM : ∀ i, (M i).HasAdaptedCollar) (hM' : ∀ i, (M i).HasAdaptedInCollar) (a : Fin n → ℂ)
    (hd : ∑ i, a i • (d i).eval id (fun _ _ f ↦ f) = 0)
    {f : Fin n → decoratedStateSpace Q S →ₗ[ℂ] decoratedStateSpace Q T}
    (hf : ∀ i, IsStateSpaceMap Q (M i) (f i)) : ∑ i, a i • f i = 0 := by
  refine LinearMap.ext_on_range universalSpace.span_vector fun W ↦ ?_
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply]
  choose U hU using fun i ↦ (hf i W).1
  simp only [fun i ↦ (hf i W).2 (U i) (hU i)]
  refine universalSpace.ext_evaluate fun N ↦ ?_
  simp only [map_sum, map_smul, map_zero, universalSpace.evaluate_vector, smul_eq_mul]
  obtain ⟨N₀, hN, -, hN₀⟩ := N.exists_adaptedCollars
  obtain ⟨W₀, hW, hW₀, -⟩ := W.exists_adaptedCollars
  obtain ⟨L₀, L, χ, φ', hL, hcomp, hL₀, hLi⟩ := h.exists_glued_left h₀ hM hN₀
  obtain ⟨C₀, C, Ψ, φ'', hC, hcomp'⟩ :=
    hL.exists_glued_right hW₀ (hL₀ h₀') fun i ↦ hLi i (hM' i)
  have hN' : ∀ i, DecoratedCobordism.IsComposite (M i) N (L i) := fun i ↦
    (hcomp i).of_isDiffeomorphic (DecoratedCobordism.isDiffeomorphic_refl _) hN.symm
      (DecoratedCobordism.isDiffeomorphic_refl _)
  have hval : ∀ i, Q T N (U i) = Q S (L i) W := fun i ↦
    apply_composite hQ (DecoratedCobordism.existsUnique_isZValue hE hI)
      (fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ ↦ DecoratedCobordism.IsComposite.isDiffeomorphic_assoc
        (fun h h' ↦ DecoratedCobordism.IsComposite.isDiffeomorphic h h') h₁ h₂ h₃ h₄) (hU i) (hN' i)
  simp only [hval]
  exact hC.sum_mul_eq_zero hread hE hI hδ hP a _ (fun i ↦ (hQ S (L i) W).2 (C i)
    ((hcomp' i).of_isDiffeomorphic hW.symm (DecoratedCobordism.isDiffeomorphic_refl _)
      (DecoratedCobordism.isDiffeomorphic_refl _))) hd

end IsStatePairing

end Canon

end
