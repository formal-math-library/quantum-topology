import Canon.Other.Proofs.Lemmas.Skein.StatedClosed.AlgebraMap
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPiece
import Canon.Other.Proofs.Lemmas.Skein.Stated.Lift
import Canon.Other.Proofs.Manifold.Surface.Marked

/-!
# The stated skein algebra of a surface without boundary

Every tangle without arcs is a framed link in the thickening. On a surface without boundary every
stated tangle is of this kind, no boundary relation occurs, and the stated skein algebra at `u` is
the skein algebra at `A = u²`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

section Lift

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

variable (F) in
/-- The retraction of `F × ℝ` to the thickening, used at heights in `(0, 1)`. -/
def heightLift : F × ℝ → F × openUnitInterval := Prod.map id Torus.toHeight

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The retraction is inverse to the inclusion at heights in `(0, 1)`. -/
lemma heightIncl_heightLift {x : F × ℝ} (hx : x.2 ∈ Ioo (0 : ℝ) 1) :
    heightIncl F (heightLift F x) = x :=
  Prod.ext rfl (Torus.coe_toHeight hx)

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The heights in `(0, 1)` form an open set. -/
lemma isOpen_setOf_height_mem : IsOpen {x : F × ℝ | x.2 ∈ Ioo (0 : ℝ) 1} :=
  isOpen_Ioo.preimage continuous_snd

/-- The retraction is smooth at heights in `(0, 1)`. -/
lemma contMDiffAt_heightLift {x : F × ℝ} (hx : x.2 ∈ Ioo (0 : ℝ) 1) :
    ContMDiffAt thickeningModel ((𝓡∂ 2).prod 𝓘(ℝ)) ∞ (heightLift F) x := by
  refine contMDiffAt_fst.prodMk ?_
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  exact contMDiffAt_snd.congr_of_eventuallyEq
    (eventually_of_mem (isOpen_setOf_height_mem.mem_nhds hx) fun y hy => Torus.coe_toHeight hy)

variable [IsManifold (𝓡∂ 2) ∞ F]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A framed point at a height in `(0, 1)` comes from the thickening. -/
lemma tangentMap_heightIncl_lift {q : FramedPoint F} (hq : q.height ∈ Ioo (0 : ℝ) 1) :
    tangentMap ((𝓡∂ 2).prod 𝓘(ℝ)) thickeningModel (heightIncl F)
      (tangentMap thickeningModel ((𝓡∂ 2).prod 𝓘(ℝ)) (heightLift F) q) = q := by
  rw [← tangentMap_comp_at q (contMDiff_heightIncl.mdifferentiableAt (by simp))
    ((contMDiffAt_heightLift hq).mdifferentiableAt (by simp))]
  have he : heightIncl F ∘ heightLift F =ᶠ[𝓝 q.proj] id :=
    eventually_of_mem (isOpen_setOf_height_mem.mem_nhds hq) fun y hy => heightIncl_heightLift hy
  refine Bundle.TotalSpace.ext he.self_of_nhds (heq_of_eq ?_)
  show mfderiv thickeningModel thickeningModel (heightIncl F ∘ heightLift F) q.proj q.2 = q.2
  rw [he.mfderiv_eq, mfderiv_id]
  rfl

/-- Smooth curves of framed points at heights in `(0, 1)` lift smoothly to the thickening. -/
lemma contMDiff_tangentMap_heightLift {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {γ : E' → FramedPoint F} (hγ : ContMDiff 𝓘(ℝ, E') thickeningModel.tangent ∞ γ)
    (hh : ∀ p, (γ p).height ∈ Ioo (0 : ℝ) 1) :
    ContMDiff 𝓘(ℝ, E') ((𝓡∂ 2).prod 𝓘(ℝ)).tangent ∞
      fun p => tangentMap thickeningModel ((𝓡∂ 2).prod 𝓘(ℝ)) (heightLift F) (γ p) := by
  set U := {x : F × ℝ | x.2 ∈ Ioo (0 : ℝ) 1}
  have hs : ContMDiffOn thickeningModel ((𝓡∂ 2).prod 𝓘(ℝ)) ∞ (heightLift F) U :=
    fun x hx => (contMDiffAt_heightLift hx).contMDiffWithinAt
  refine ((hs.contMDiffOn_tangentMapWithin le_rfl
    isOpen_setOf_height_mem.uniqueMDiffOn).comp_contMDiff hγ fun p => hh p).congr fun p => ?_
  exact (tangentMapWithin_eq_tangentMap (isOpen_setOf_height_mem.uniqueMDiffWithinAt (hh p))
    ((contMDiffAt_heightLift (hh p)).mdifferentiableAt (by simp))).symm

/-- The lifts of a family of loops of tangles form a framed link band. -/
lemma isFramedLinkBand_lift {n : ℕ} {b : Fin n → ℝ → FramedPoint F} (hb : IsFramedLinkBand b)
    (hh : ∀ i t, (b i t).height ∈ Ioo (0 : ℝ) 1) :
    IsFramedLinkBand fun i t =>
      tangentMap thickeningModel ((𝓡∂ 2).prod 𝓘(ℝ)) (heightLift F) (b i t) := by
  refine IsFramedLinkBand.of_map (fun i => contMDiff_tangentMap_heightLift (hb.smooth i) (hh i))
    contMDiff_heightIncl heightIncl_injective injective_mfderiv_heightIncl ?_
  simp only [tangentMap_heightIncl_lift (hh _ _)]
  exact hb

/-- The link of the loops of a tangle. -/
def Tangle.loopsLink (α : Tangle F) :
    FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (F × openUnitInterval) :=
  ⟨α.numLoops, fun i t => tangentMap thickeningModel ((𝓡∂ 2).prod 𝓘(ℝ)) (heightLift F) (α.loop i t),
    isFramedLinkBand_lift α.isTangleBand.loops α.isTangleBand.loop_height⟩

/-- A tangle without arcs is the tangle of the link of its loops. -/
lemma Tangle.isClosedLinkOf_loopsLink {α : Tangle F} (h : α.numArcs = 0) :
    α.IsClosedLinkOf α.loopsLink :=
  ⟨h, Equiv.refl _, fun i t =>
    (tangentMap_heightIncl_lift (α.isTangleBand.loop_height i t)).symm⟩

/-- Isotopic tangles have isotopic links of loops. -/
lemma StatedTangle.IsotopyStep.isIsotopic_loopsLink {α β : StatedTangle F}
    (h : α.IsotopyStep β) : α.toTangle.loopsLink.IsIsotopic β.toTangle.loopsLink := by
  obtain ⟨-, -, ⟨e, r, Φ, Ψ, hΦ, -, hb, h0, -, h1, -⟩, -⟩ := h
  refine .rel _ _ ⟨e, r, fun i p =>
    tangentMap thickeningModel ((𝓡∂ 2).prod 𝓘(ℝ)) (heightLift F) (Φ i p),
    fun i => contMDiff_tangentMap_heightLift (hΦ i) fun p => (hb p.1).loop_height i p.2,
    fun s => isFramedLinkBand_lift (hb s).loops (hb s).loop_height, fun i t => ?_, fun i t => ?_⟩
  · exact congrArg _ (h0 i t)
  · exact congrArg _ (h1 i t)

/-- A tangle of a link has, as link of its loops, a link isotopic to it. -/
lemma Tangle.IsClosedLinkOf.isIsotopic_loopsLink {α : Tangle F}
    {L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (F × openUnitInterval)} (h : α.IsClosedLinkOf L) :
    L.IsIsotopic α.loopsLink := by
  obtain ⟨-, e, he⟩ := h
  refine FramedLink.isIsotopic_of_band_eq e fun i => funext fun t =>
    injective_tangentMap heightIncl_injective injective_mfderiv_heightIncl ?_
  exact (tangentMap_heightIncl_lift (α.isTangleBand.loop_height (e i) t)).trans (he i t)

/-- On a surface without boundary tangles have no arcs. -/
lemma Tangle.numArcs_eq_zero_of_isInteriorPoint (hF : ∀ x : F, (𝓡∂ 2).IsInteriorPoint x)
    (α : Tangle F) : α.numArcs = 0 := by
  by_contra h
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hF _)
    (α.isTangleBand.end_boundary ⟨0, Nat.pos_of_ne_zero h⟩ false)

end Lift

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] (o : ManifoldOrientation (𝓡∂ 2) F) {R : Type*} [CommRing R] (u : Rˣ)

/-- The framed points of the link of the loops are those of the tangle. -/
lemma Tangle.support_loopsLink {α : Tangle F} (h : α.numArcs = 0) :
    α.loopsLink.support =
      tangentMap ((𝓡∂ 2).prod 𝓘(ℝ)) thickeningModel (heightIncl F) ⁻¹' α.support := by
  rw [(Tangle.isClosedLinkOf_loopsLink h).support_eq,
    preimage_image_eq _ (injective_tangentMap heightIncl_injective injective_mfderiv_heightIncl)]

open StatedClosed in
/-- A column over the interior is the cube of a ball in the thickening, and agreement in it gives
agreement of the links of loops in the ball. -/
theorem exists_agreesWith_of_isColumn {ψ : EuclideanSpace ℝ (Fin 2) → F} {c r : ℝ}
    {K : Set (FramedPoint F)} (hψ : IsPositivePlaneChart o ψ)
    (hc : IsColumn (ψ ∘ planePoint) modelBox c r K) :
    ∃ φ, IsPositiveEmbedding (thickeningOrientation o) φ ∧ ∀ (α : StatedTangle F) S,
      (S = crossingModel ∨ S = smoothingModelA ∨ S = smoothingModelB ∨ S = unknotModel ∨ S = ∅) →
      α.numArcs = 0 → α.support = K ∪ columnPiece (ψ ∘ planePoint) c r (S ∩ modelBox) →
        AgreesWith φ (tangentMap ((𝓡∂ 2).prod 𝓘(ℝ)) thickeningModel (heightIncl F) ⁻¹' K) S
          α.toTangle.loopsLink := by
  obtain ⟨hr, h0, h1, hd⟩ := hc
  set incl := tangentMap ((𝓡∂ 2).prod 𝓘(ℝ)) thickeningModel (heightIncl F)
  refine ⟨columnEmbedding ψ c r, (isPositiveEmbedding_columnEmbedding hψ hr h0 h1).1,
    fun α S hS hα hsup => ⟨?_, ?_⟩⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨k, hk, rfl⟩ ⟨p, hp, he⟩
    refine Set.disjoint_left.1 hd ⟨incl k, hk, rfl⟩ ⟨!₂[p 0, p 1, squeeze (p 2)], ?_, ?_⟩
    · intro i
      fin_cases i
      exacts [hp 0, hp 1, abs_squeeze_lt _]
    · show column (ψ ∘ planePoint) c r _ = heightIncl F k.proj
      rw [← he]
      exact Prod.ext rfl (coe_snd_columnEmbedding (ψ := ψ) hr h0 h1 p).symm
  · rw [Tangle.support_loopsLink hα, hsup, preimage_union]
    refine congrArg _ ?_
    have hinj := injective_tangentMap (heightIncl_injective (F := F)) injective_mfderiv_heightIncl
    rw [← preimage_image_eq (localPiece (columnEmbedding ψ c r) S) hinj, localPiece, columnPiece,
      image_image]
    refine congrArg _ (image_congr fun p hp => ?_)
    have h := tangentMap_heightIncl_columnEmbedding (δ := 1) hψ hr h0 h1
      (by simpa using abs_lt_quarter_of_mem_model hS hp.1)
    rw [show (fun v => ψ ((1 : ℝ) • v)) = ψ from funext fun v => by rw [one_smul],
      show (fun q => columnEmbedding ψ c r ((1 : ℝ) • q)) = columnEmbedding ψ c r from
        funext fun q => by rw [one_smul], mul_one] at h
    exact h.symm

/-- A stated Kauffman triple of tangles without arcs gives a Kauffman triple of their links. -/
lemma IsStatedKauffmanTriple.isKauffmanTriple_loopsLink {α αA αB : StatedTangle F}
    (h : IsStatedKauffmanTriple o α αA αB) (h₀ : α.numArcs = 0) (hA : αA.numArcs = 0)
    (hB : αB.numArcs = 0) :
    IsKauffmanTriple (thickeningOrientation o) α.toTangle.loopsLink αA.toTangle.loopsLink
      αB.toTangle.loopsLink := by
  obtain ⟨ψ, c, r, K, E, hψ, hc, ha, haA, haB⟩ := h
  obtain ⟨φ, hφ, hagree⟩ := exists_agreesWith_of_isColumn o hψ hc
  exact ⟨φ, _, hφ, hagree α _ (.inl rfl) h₀ ha.1, hagree αA _ (.inr (.inl rfl)) hA haA.1,
    hagree αB _ (.inr (.inr (.inl rfl))) hB haB.1⟩

/-- A trivial loop added to a tangle without arcs is a trivial circle added to its link. -/
lemma IsStatedTrivialLoop.isTrivialCircleExtension_loopsLink {α β : StatedTangle F}
    (h : IsStatedTrivialLoop o β α) (hβ : β.numArcs = 0) (hα : α.numArcs = 0) :
    IsTrivialCircleExtension (thickeningOrientation o) β.toTangle.loopsLink
      α.toTangle.loopsLink := by
  obtain ⟨ψ, c, r, hψ, hc, ha⟩ := h
  obtain ⟨φ, hφ, hagree⟩ := exists_agreesWith_of_isColumn o hψ hc
  refine ⟨φ, hφ, ?_⟩
  rw [Tangle.support_loopsLink hβ]
  exact hagree α _ (.inr (.inr (.inr (.inl rfl)))) hα ha.1

variable [T2Space F]

/-- The skein algebra of an oriented surface without boundary at `A = u²` is its stated skein
algebra at `u`: a link goes to its tangle. -/
theorem exists_algEquiv_skeinAlgebra_stated (hF : ∀ x : F, (𝓡∂ 2).IsInteriorPoint x) :
    ∃ θ : SkeinAlgebra o R (u ^ 2) ≃ₐ[R] StatedSkeinAlgebra o u,
      ∀ (L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (F × openUnitInterval)) (α : StatedTangle F),
        α.toTangle.IsClosedLinkOf L →
          θ (SkeinAlgebra.mk o R (u ^ 2) L) = StatedSkeinAlgebra.mk o u α := by
  obtain ⟨θ, hθ⟩ := exists_algHom_skeinAlgebra_stated o u
  have h0 : ∀ α : StatedTangle F, α.numArcs = 0 :=
    fun α => α.toTangle.numArcs_eq_zero_of_isInteriorPoint hF
  have hcl : ∀ α : StatedTangle F, α.toTangle.IsClosedLinkOf α.toTangle.loopsLink :=
    fun α => Tangle.isClosedLinkOf_loopsLink (h0 α)
  have hne : ∀ {α : StatedTangle F} {ψ : EuclideanHalfSpace 2 → F} {c r : ℝ}
      {K : Set (FramedPoint F)} {E : Set ((F × ℝ) × ℤˣ)} {S : Set (EuclideanSpace ℝ (Fin 3))}
      {e : Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)}, e.Nonempty →
      ¬ AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E S e α := by
    intro α ψ c r K E S e he h
    have := h.2
    rw [StatedTangle.statedEnds_eq_empty (h0 α)] at this
    exact ((he.image _).mono (this.symm ▸ subset_union_right)).ne_empty rfl
  let v : StatedTangle F → SkeinAlgebra o R (u ^ 2) :=
    fun α => SkeinAlgebra.mk o R (u ^ 2) α.toTangle.loopsLink
  have hv : ∀ L (α : StatedTangle F), α.toTangle.IsClosedLinkOf L →
      v α = SkeinAlgebra.mk o R (u ^ 2) L :=
    fun L α h => (SkeinAlgebra.mk_eq_of_isIsotopic o R _ h.isIsotopic_loopsLink).symm
  obtain ⟨η, hη, -⟩ := StatedSkeinAlgebra.existsUnique_algHom (o := o) (u := u) v
    (fun α β h => SkeinAlgebra.mk_eq_of_isIsotopic o R _ h.isIsotopic_loopsLink)
    ((hv _ (StatedTangle.empty F) ⟨rfl, Equiv.refl _, fun i => i.elim0⟩).trans
      (SkeinAlgebra.one_eq_mk o R _).symm)
    (fun α β => (hv _ _ (StatedTangle.isClosedLinkOf_stack (hcl α) (hcl β))).trans
      (SkeinAlgebra.mk_mul_mk o R _ _ _).symm)
    (fun α αA αB h => SkeinModule.mk_kauffmanTriple
      (h.isKauffmanTriple_loopsLink o (h0 α) (h0 αA) (h0 αB)))
    (fun β α h => SkeinModule.mk_trivialCircleExtension
      (h.isTrivialCircleExtension_loopsLink o (h0 β) (h0 α)))
    (fun β α h => by
      obtain ⟨ψ, c, r, -, -, -, ha⟩ := h
      exact (hne (insert_nonempty _ _) ha).elim)
    (fun ε β α h => by
      obtain ⟨ψ, c, r, -, -, -, ha⟩ := h
      exact (hne (insert_nonempty _ _) ha).elim)
    (fun α α' β h => by
      obtain ⟨ψ, c, r, K, E, -, -, -, ha, -, -⟩ := h
      exact (hne (insert_nonempty _ _) ha).elim)
  refine ⟨AlgEquiv.ofAlgHom θ η ?_ ?_, hθ⟩
  · refine StatedSkeinAlgebra.algHom_ext fun α => ?_
    rw [AlgHom.comp_apply, hη, AlgHom.id_apply]
    exact hθ _ α (hcl α)
  · refine AlgHom.toLinearMap_injective (SkeinModule.hom_ext fun L => ?_)
    show η (θ (SkeinAlgebra.mk o R (u ^ 2) L)) = SkeinAlgebra.mk o R (u ^ 2) L
    obtain ⟨L', hi, hL'⟩ := L.exists_isIsotopic_interior
    obtain ⟨α, hα⟩ := Tangle.exists_isClosedLinkOf_of_interior L' fun i t => hF _
    rw [SkeinAlgebra.mk_eq_of_isIsotopic o R _ hi, hθ _ ⟨α, fun _ => 1⟩ hα, hη]
    exact hv _ _ hα

omit [T2Space F] in
/-- For a marked surface without boundary the skein algebra of the punctured surface at `A = u²`
is its stated skein algebra at `u`. -/
theorem exists_algEquiv_skeinAlgebra_stated_of_boundary_eq_empty (S : MarkedSurface)
    (hS : S.boundary = ∅) (u : Rˣ) :
    Nonempty (SkeinAlgebra S.puncturedOrientation R (u ^ 2) ≃ₐ[R]
      StatedSkeinAlgebra S.puncturedOrientation u) := by
  obtain ⟨θ, -⟩ := exists_algEquiv_skeinAlgebra_stated S.puncturedOrientation u fun x => by
    rw [ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val]
    refine ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint (x : S.carrier)).resolve_right fun h => ?_
    exact Set.eq_empty_iff_forall_notMem.1 hS _ h
  exact ⟨θ⟩

end Canon.Skein

end
