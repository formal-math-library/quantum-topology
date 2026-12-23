import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DegreeShiftCalculus
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.StateMaps
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.ShiftGlued
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.ActsAs
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.ShiftValue

/-!
# A degree shift above a cut identity

If the identity of a surface is cut by a sphere that separates what lies below and what has
degree zero above from the rest, a shift by that degree is, beside any surface and after closing by
any test, the shift along the crossing function of the cut sphere. So where the values of closed
manifolds shifted across such spheres are `q` times the values, the shift multiplies every state
by `q`.

## Main results

* `Canon.DecoratedCobordism.IsSphereCut.vector_degreeShift_eq_smul`
* `Canon.IsStatePairing.vector_degreeShift_const_of_relabel`
-/

noncomputable section

open Set Function Metric
open scoped Real Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface
open Skein (RibbonPicture SpacePicture)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {t : List (TangleEnd (UnrolledWeightModule r))}
  {x : Fin t.length → ℝ}
  {P₁ P₂ : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}

section Crossing

variable {S T U V : DecoratedSurface r} {M M' : DecoratedCobordism S T}
  {X X' : DecoratedCobordism U V} {φ₁ φ₂ : E3 → M'.Carrier} {e : M'.Carrier → M.Carrier}
  {j : M.Carrier → X.Carrier} {j' : M'.Carrier → X'.Carrier} {E : X'.Carrier → X.Carrier}
  {L : C(X'.Carrier, ℝ)} {F : C(X.Carrier, {z : ℂ // z ≠ 0})}

/-- The crossing function of a cut in a larger cobordism restricts to one of the cut. -/
private theorem DecoratedCobordism.IsSphereCut.crossing_restrict (hj : Continuous j)
    (hj' : Continuous j') (hinj : Injective j') (hE : ∀ p, E (j' p) = j (e p))
    (hF : ∀ p ∉ (j' ∘ φ₁) '' closedBall 0 1 ∪ (j' ∘ φ₂) '' closedBall 0 1,
      (F (E p) : ℂ) = Complex.exp (2 * π * Complex.I * L p))
    (hL₀ : ∀ p, p ∉ (j' ∘ φ₁) '' closedBall 0 4 → p ∉ (j' ∘ φ₂) '' closedBall 0 4 → L p = 0) :
    (∀ p ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1,
      ((F.comp ⟨j, hj⟩) (e p) : ℂ) =
        Complex.exp (2 * π * Complex.I * (L.comp ⟨j', hj'⟩) p)) ∧
    ∀ p, p ∉ φ₁ '' closedBall 0 4 → p ∉ φ₂ '' closedBall 0 4 → (L.comp ⟨j', hj'⟩) p = 0 := by
  refine ⟨fun p hp ↦ ?_, fun p h₁ h₂ ↦ hL₀ _ ?_ ?_⟩
  · show (F (j (e p)) : ℂ) = Complex.exp (2 * π * Complex.I * L (j' p))
    rw [← hE]
    exact hF _ fun h ↦ hp (h.imp (fun ⟨v, hv, he⟩ ↦ ⟨v, hv, hinj he⟩)
      fun ⟨v, hv, he⟩ ↦ ⟨v, hv, hinj he⟩)
  · exact fun ⟨v, hv, he⟩ ↦ h₁ ⟨v, hv, hinj he⟩
  · exact fun ⟨v, hv, he⟩ ↦ h₂ ⟨v, hv, hinj he⟩

/-- On a part that meets the image of the cut cobordism only in faces the crossing function is
one. -/
private theorem DecoratedCobordism.IsSphereCut.crossing_one
    (h : IsSphereCut M M' φ₁ φ₂ e t x P₁ P₂)
    (hF : ∀ p ∉ (j' ∘ φ₁) '' closedBall 0 1 ∪ (j' ∘ φ₂) '' closedBall 0 1,
      (F (E p) : ℂ) = Complex.exp (2 * π * Complex.I * L p))
    (hL₀ : ∀ p, p ∉ (j' ∘ φ₁) '' closedBall 0 4 → p ∉ (j' ∘ φ₂) '' closedBall 0 4 → L p = 0)
    {w : X'.Carrier} (hw : ∀ p, j' p = w → p ∈ (collarModel 2).boundary M'.Carrier) :
    (F (E w) : ℂ) = 1 := by
  have hmiss : ∀ {χ : E3 → M'.Carrier},
      Skein.IsPositiveEmbedding M'.bordism.orientation χ → ∀ v, j' (χ v) ≠ w := fun hχ v hv ↦
    IsCubeFamily.notMem_boundary hχ v (hw _ hv)
  rw [hF w (by rintro (⟨v, -, hv⟩ | ⟨v, -, hv⟩)
               exacts [hmiss h.chart₁ v hv, hmiss h.chart₂ v hv]),
    hL₀ w (fun ⟨v, _, hv⟩ ↦ hmiss h.chart₁ v hv) fun ⟨v, _, hv⟩ ↦ hmiss h.chart₂ v hv]
  simp

end Crossing

open Classical in
/-- **The shift above a cut identity.** If every closed manifold shifted across a sphere with
these pictures in the balls has `q` times its value, a shift by a degree that is zero above the
side of the first ball and `β` above the other multiplies the states by `q`. -/
theorem DecoratedCobordism.IsSphereCut.vector_degreeShift_eq_smul (hr : ¬ 4 ∣ r)
    {P : StatePairing r} (hP : IsStatePairing P) {β q : ℂ}
    (hval : ∀ {C C' : DecoratedCobordism (empty r) (empty r)} {φ₁ φ₂ : E3 → C'.Carrier}
      {e : C'.Carrier → C.Carrier}, C.IsSphereCut C' φ₁ φ₂ e t x P₁ P₂ →
      ∀ {L : C(C'.Carrier, ℝ)} {F : C(C.Carrier, {z : ℂ // z ≠ 0})},
      (∀ p ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1,
        (F (e p) : ℂ) = Complex.exp (2 * π * Complex.I * L p)) →
      (∀ v ∈ closedBall (0 : E3) 4, L (φ₁ v) = crossingStep ‖v‖ - 1) →
      (∀ w ∈ closedBall (0 : E3) 4, L (φ₂ w) = crossingStep (4 / max ‖w‖ 1)) →
      (∀ p, p ∉ φ₁ '' closedBall 0 4 → p ∉ φ₂ '' closedBall 0 4 → L p = 0) →
      ∀ {hin hout hadm} (z z' : ℂ), C.IsZValue z →
        (C.shiftAlong F (CircleWinding.turnDegree (-β)) hin hout hadm).IsZValue z' → z' = q * z)
    {S : DecoratedSurface r} {K' : DecoratedCobordism S S} {φ₁ φ₂ : E3 → K'.Carrier}
    {e : K'.Carrier → S.identityCylinder.Carrier}
    (h : IsSphereCut S.identityCylinder K' φ₁ φ₂ e t x P₁ P₂) (hK' : K'.HasAdaptedCollar)
    (hK'i : K'.HasAdaptedInCollar) {O : Set K'.Carrier} (hO : IsClopen O)
    (hin : ∀ y, K'.bordism.inFace y ∈ O) (h₁ : φ₁ '' closedBall 0 4 ⊆ O)
    (h₂ : Disjoint (φ₂ '' closedBall 0 4) O)
    {ϕ : Fin S.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hϕ : ∀ y, S.componentDegree ϕ y =
      if K'.bordism.outFace y ∈ O then 0 else QuotientAddGroup.mk β)
    {B : DecoratedSurface r} (W : DecoratedCobordism (empty r) (B.disjointUnion S)) :
    universalSpace.vector (P (B.disjointUnion S)) (W.degreeShift (Fin.append 0 ϕ)) =
      q • universalSpace.vector (P (B.disjointUnion S)) W := by
  have hI := ColouredTriple.IsExtendedCGPInvariant.of_isDiffeomorphic (r := r) hr
  have hZ := existsUnique_isZValue (ColouredTriple.existsUnique_isExtendedCGPInvariant hr) hI
  refine universalSpace.ext_evaluate fun N ↦ ?_
  simp only [map_smul, universalSpace.evaluate_vector, smul_eq_mul]
  obtain ⟨N₀, hN, -, hN₀⟩ := N.exists_adaptedCollars
  obtain ⟨W₀, hW, hW₀, -⟩ := W.exists_adaptedCollars
  set χ := CircleWinding.turnDegree (-β)
  set J := B.identityCylinder.disjointSum S.identityCylinder
  set J' := B.identityCylinder.disjointSum K'
  have hJ : IsSphereCut J J' (Sum.inr ∘ φ₁) (Sum.inr ∘ φ₂) (Sum.map id e) t x P₁ P₂ :=
    h.disjointSum_left B.identityCylinder
  -- the cut glued to the test and to the state
  obtain ⟨A, α, gA⟩ := exists_isCollarGluing J N₀
    (B.hasAdaptedCollar_identityCylinder.disjointSum S.hasAdaptedCollar_identityCylinder) hN₀
  obtain ⟨A', α', gA'⟩ := exists_isCollarGluing J' N₀
    (B.hasAdaptedCollar_identityCylinder.disjointSum hK') hN₀
  obtain ⟨E, hE, hEj, hEk⟩ := hJ.glued_left gA gA'
  obtain ⟨C, γ, gC⟩ := exists_isCollarGluing W₀ A hW₀ (gA.hasAdaptedInCollar
    (B.hasAdaptedInCollar_identityCylinder.disjointSum S.hasAdaptedInCollar_identityCylinder))
  obtain ⟨C', γ', gC'⟩ := exists_isCollarGluing W₀ A' hW₀ (gA'.hasAdaptedInCollar
    (B.hasAdaptedInCollar_identityCylinder.disjointSum hK'i))
  obtain ⟨E₂, hE₂, hE₂j, hE₂k⟩ := hE.glued_right gC gC'
  set jA := α ∘ (J.bordism.gluing N₀.bordism).inl
  set kA := α ∘ (J.bordism.gluing N₀.bordism).inr
  set jA' := α' ∘ (J'.bordism.gluing N₀.bordism).inl
  set kA' := α' ∘ (J'.bordism.gluing N₀.bordism).inr
  set jC := γ ∘ (W₀.bordism.gluing A.bordism).inl
  set kC := γ ∘ (W₀.bordism.gluing A.bordism).inr
  set jC' := γ' ∘ (W₀.bordism.gluing A'.bordism).inl
  set kC' := γ' ∘ (W₀.bordism.gluing A'.bordism).inr
  obtain ⟨L, F, hF, hL₁, hL₂, hL₀⟩ := hE₂.exists_crossing
  -- its crossing function on the middle piece, and one on the outer ones
  have hkC : Continuous kC := (IsCollarGluing.contMDiff_right γ).continuous
  have hjA : Continuous jA := (IsCollarGluing.contMDiff_left α).continuous
  have hkC' : Continuous kC' := (IsCollarGluing.contMDiff_right γ').continuous
  have hjA' : Continuous jA' := (IsCollarGluing.contMDiff_left α').continuous
  obtain ⟨hFA, hL₀A⟩ := IsSphereCut.crossing_restrict hkC hkC'
    (γ'.injective.comp (W₀.bordism.gluing A'.bordism).inr_injective) hE₂k hF hL₀
  obtain ⟨hFJ, hL₀J⟩ := IsSphereCut.crossing_restrict hjA hjA'
    (α'.injective.comp (J'.bordism.gluing N₀.bordism).inl_injective) hEj hFA hL₀A
  have hW1 : ∀ p, (F (jC p) : ℂ) = 1 := fun p ↦ by
    rw [← hE₂j]
    refine hE.crossing_one hF hL₀ fun a ha ↦ ?_
    obtain ⟨y, -, rfl⟩ := eq_faces_of_eq
      (γ'.injective.comp (W₀.bordism.gluing A'.bordism).inl_injective)
      (γ'.injective.comp (W₀.bordism.gluing A'.bordism).inr_injective)
      (IsCollarGluing.range_inter γ')
      (fun y ↦ congrArg γ' ((W₀.bordism.gluing A'.bordism).inl_collar_zero y)) ha.symm
    exact A'.bordism.inFace_mem_boundary y
  have hN1 : ∀ q, ((F.comp ⟨kC, hkC⟩) (kA q) : ℂ) = 1 := fun q ↦ by
    rw [← hEk]
    refine hJ.crossing_one hFA hL₀A fun a ha ↦ ?_
    obtain ⟨y, rfl, -⟩ := eq_faces_of_eq
      (α'.injective.comp (J'.bordism.gluing N₀.bordism).inl_injective)
      (α'.injective.comp (J'.bordism.gluing N₀.bordism).inr_injective)
      (IsCollarGluing.range_inter α')
      (fun y ↦ congrArg α' ((J'.bordism.gluing N₀.bordism).inl_collar_zero y)) ha
    exact J'.bordism.outFace_mem_boundary y
  -- the shift of the middle piece is the shift along it
  set Φ : Fin (B.disjointUnion S).numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
    Fin.append 0 ϕ
  let O' : Set J'.Carrier := range Sum.inl ∪ Sum.inr '' O
  have hO' : IsClopen O' :=
    IsClopen.union (s := (range Sum.inl : Set J'.Carrier)) ⟨isClosed_range_inl, isOpen_range_inl⟩
      ⟨Topology.IsClosedEmbedding.inr.isClosedMap _ hO.1, isOpenMap_inr _ hO.2⟩
  have hin' : ∀ y, J'.bordism.inFace y ∈ O' := fun
    | Sum.inl y => Or.inl ⟨_, rfl⟩
    | Sum.inr y => Or.inr ⟨_, hin y, rfl⟩
  have hΦ : ∀ y, (B.disjointUnion S).componentDegree Φ y =
      if J'.bordism.outFace y ∈ O' then 0 else QuotientAddGroup.mk β := fun
    | Sum.inl y => by
      rw [componentDegree_disjointUnion_inl, componentDegree_zero]
      exact (if_pos (Or.inl ⟨_, rfl⟩)).symm
    | Sum.inr y => by
      rw [componentDegree_disjointUnion_inr, hϕ]
      refine if_congr ⟨fun hy ↦ Or.inr ⟨_, hy, rfl⟩, ?_⟩ rfl rfl
      rintro (⟨z, hz⟩ | ⟨z, hz, he⟩)
      · exact absurd hz Sum.inl_ne_inr
      · exact (show z = K'.bordism.outFace y from Sum.inr_injective he) ▸ hz
  have hLJ₁ : ∀ v ∈ closedBall (0 : E3) 4,
      ((L.comp ⟨kC', hkC'⟩).comp ⟨jA', hjA'⟩) (Sum.inr (φ₁ v)) = crossingStep ‖v‖ - 1 := hL₁
  have hLJ₂ : ∀ w ∈ closedBall (0 : E3) 4,
      ((L.comp ⟨kC', hkC'⟩).comp ⟨jA', hjA'⟩) (Sum.inr (φ₂ w)) =
        crossingStep (4 / max ‖w‖ 1) := hL₂
  have hω := hJ.omega_degreeShift hFJ hLJ₁ hLJ₂ hL₀J hO' hin'
    (by rintro _ ⟨v, hv, rfl⟩; exact Or.inr ⟨_, h₁ ⟨v, hv, rfl⟩, rfl⟩)
    (disjoint_left.2 (by
      rintro _ ⟨v, hv, rfl⟩ (⟨z, hz⟩ | ⟨z, hz, he⟩)
      · exact Sum.inl_ne_inr hz
      · exact disjoint_left.1 h₂ ⟨v, hv, rfl⟩ (Sum.inr_injective he ▸ hz))) β
    (ϕ := Φ) fun y ↦ by convert hΦ y
  have hcr := hJ.crossing_boundary hL₀J
  have hFin : ∀ y, (((F.comp ⟨kC, hkC⟩).comp ⟨jA, hjA⟩) (J.bordism.inFace y) : ℂ) = 1 := fun y ↦ by
    rw [← (hJ.exterior.inFace y).2, hFJ _ (hJ.exterior.inFace y).1, hcr.1 y]
    simp
  have hFout : ∀ y, (((F.comp ⟨kC, hkC⟩).comp ⟨jA, hjA⟩) (J.bordism.outFace y) : ℂ) = 1 :=
    fun y ↦ by
      rw [← (hJ.exterior.outFace y).2, hFJ _ (hJ.exterior.outFace y).1, hcr.2 y]
      simp
  obtain ⟨ha₁, eJ⟩ := J.exists_shiftAlong_eq_degreeShift hFin hFout hω
  obtain ⟨hi₂, ho₂, ha₂, eN⟩ := N₀.exists_shiftAlong_eq_self
    (F := (F.comp ⟨kC, hkC⟩).comp ⟨kA, (IsCollarGluing.contMDiff_right α).continuous⟩) χ hN1
  obtain ⟨hiA, hoA, haA, hgA⟩ :=
    gA.exists_isGluing_shiftAlong (F.comp ⟨kC, hkC⟩) χ hFin hFout ha₁ hi₂ ho₂ ha₂
  rw [eJ, eN] at hgA
  obtain ⟨hi₀, ho₀, ha₀, eW⟩ := W₀.exists_shiftAlong_eq_self
    (F := F.comp ⟨jC, (IsCollarGluing.contMDiff_left γ).continuous⟩) χ hW1
  obtain ⟨hiC, hoC, haC, hgC⟩ :=
    gC.exists_isGluing_shiftAlong F χ hi₀ ho₀ ha₀ hiA hoA haA
  rw [eW] at hgC
  -- the two closings
  have hglue : ∀ {R R' R'' : DecoratedSurface r} {M : DecoratedCobordism R R'}
      {M₂ : DecoratedCobordism R' R''} {K}, IsGluing M M₂ K → IsComposite M M₂ K :=
    fun {_ _ _ M M₂ K} g ↦ ⟨M, M₂, K, isDiffeomorphic_refl _, isDiffeomorphic_refl _,
      isDiffeomorphic_refl _, g⟩
  have hclose : ∀ {G : DecoratedCobordism (B.disjointUnion S) (B.disjointUnion S)} {Y A C},
      IsComposite W G Y → IsComposite G N₀ A → IsComposite W₀ A C →
      C.IsZValue (P (B.disjointUnion S) N Y) := fun {G Y A C} hY hA' hC' ↦ by
    rw [IsStatePairing.apply_composite hP hZ
      (fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ ↦ IsComposite.isDiffeomorphic_assoc
        (fun h h' ↦ IsComposite.isDiffeomorphic h h') h₁ h₂ h₃ h₄) hY
      (hA'.of_isDiffeomorphic (isDiffeomorphic_refl _) hN.symm (isDiffeomorphic_refl _))]
    exact (hP _ A W).2 C
      (hC'.of_isDiffeomorphic hW.symm (isDiffeomorphic_refl _) (isDiffeomorphic_refl _))
  have hWJ : IsComposite W J W :=
    (isComposite_identityCylinder W).of_isDiffeomorphic (isDiffeomorphic_refl _)
      (isDisjointUnion_identityCylinder B S).isDiffeomorphic_disjointSum (isDiffeomorphic_refl _)
  exact hval hE₂ hF hL₁ hL₂ hL₀ _ _ (hclose hWJ (hglue gA.isGluing) (hglue gC.isGluing))
    (hclose (hWJ.degreeShift Φ) (hglue hgA) (hglue hgC))

/-- A relabelling carries the action of the shifts by one degree above a surface, beside any
other, to the relabelled surface. -/
theorem IsStatePairing.vector_degreeShift_const_of_relabel {P : StatePairing r}
    (hU : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T) (N : DecoratedCobordism T U)
      K K', IsComposite M N K → IsComposite M N K' → K.IsDiffeomorphic K')
    (hP : IsStatePairing P)
    (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z)
    {S S' : DecoratedSurface r} (L : Relabelling S S') {b : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {q : ℂ}
    (h : ∀ (B : DecoratedSurface r) (W : DecoratedCobordism (empty r) (B.disjointUnion S)),
      universalSpace.vector (P (B.disjointUnion S)) (W.degreeShift (Fin.append 0 fun _ ↦ b)) =
        q • universalSpace.vector (P (B.disjointUnion S)) W)
    (B : DecoratedSurface r) (W : DecoratedCobordism (empty r) (B.disjointUnion S')) :
    universalSpace.vector (P (B.disjointUnion S')) (W.degreeShift (Fin.append 0 fun _ ↦ b)) =
      q • universalSpace.vector (P (B.disjointUnion S')) W := by
  set L' : Relabelling (B.disjointUnion S) (B.disjointUnion S') :=
    (Relabelling.sumComm B S).trans ((L.sumRight B).trans (Relabelling.sumComm S' B))
  obtain ⟨e, he⟩ := hP.exists_linearEquiv_relabel hU hZ L'
  set W' := W.relabel L'.symm
  have hW : (W'.relabel L').IsDiffeomorphic W :=
    (isDiffeomorphic_relabel_relabel W L'.symm L').trans
      (isDiffeomorphic_relabel_of_eq W _ fun x ↦ L'.toDiffeomorph.apply_symm_apply x)
  have hshift := W'.isDiffeomorphic_degreeShift_relabel L'
    (ϕ := Fin.append 0 fun _ ↦ b) (ψ := Fin.append 0 fun _ ↦ b) fun y ↦ by
      rcases y with y | y
      · show (B.disjointUnion S').componentDegree _ (Sum.inl y) = _
        rw [componentDegree_disjointUnion_inl, componentDegree_disjointUnion_inl]
      · show (B.disjointUnion S').componentDegree _ (Sum.inr (L.toDiffeomorph y)) = _
        rw [componentDegree_disjointUnion_inr, componentDegree_disjointUnion_inr]
        rfl
  refine (hP.vector_eq_of_isDiffeomorphic hZ (hW.degreeShift _)).symm.trans
    ((hP.vector_eq_of_isDiffeomorphic hZ hshift).symm.trans ?_)
  rw [← he, h, map_smul, he]
  exact congrArg (q • ·) (hP.vector_eq_of_isDiffeomorphic hZ hW)

end Canon

end
