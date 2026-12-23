import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelationEnds
import Canon.Other.Proofs.Lemmas.TQFT.WeightedCylinder
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.FundamentalChainGlue
import Canon.Other.Proofs.TQFT.CornerBordism.InteriorCohomology

/-!
# The interior form of a composite

The form of a surface with boundary can be computed on a relative fundamental chain with
representatives that vanish on the boundary circles. So on classes that vanish on the middle
circles the form of a composite is the sum of the forms of the two pieces.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Bordism

open FiniteGauge (inInclusion outInclusion)

variable {X Y Z : ClosedOrientedManifold 1} (W : Bordism X Y) (V : Bordism Y Z)

theorem range_boundaryInclusion :
    range W.boundaryInclusion = (collarModel 1).boundary W.carrier := by
  rw [W.boundary_eq]
  ext w
  constructor
  · rintro ⟨x | y, rfl⟩
    · exact Or.inl ⟨(x, 0), rfl, rfl⟩
    · exact Or.inr ⟨(y, 0), rfl, rfl⟩
  · rintro (⟨⟨x, s⟩, hs, rfl⟩ | ⟨⟨y, s⟩, hs, rfl⟩)
    · obtain rfl : s = 0 := hs
      exact ⟨Sum.inl x, rfl⟩
    · obtain rfl : s = 0 := hs
      exact ⟨Sum.inr y, rfl⟩

/-- The form is computed on any relative fundamental chain, by any representatives of which the
first vanishes on the boundary circles. -/
theorem interiorCupForm_eq_evalChain_of_isFundamentalCycle {c : singularChains W.carrier 2}
    (hc : IsFundamentalCycle W.orientation c) {u v : W.interiorCohomology}
    {a b : SingularSimplex W.carrier 1 → ℝ}
    (ha : (u : RealFirstCohomology W.carrier).IsRepresentedBy a)
    (hb : (v : RealFirstCohomology W.carrier).IsRepresentedBy b)
    (na : ∀ σ : SingularSimplex W.carrier 1, range σ ⊆ range W.boundaryInclusion → a σ = 0) :
    W.interiorCupForm u v = evalChain (realCupCochain a b) c := by
  have hbd : singularBoundary W.carrier 1 c ∈ chainsWithin (range W.boundaryInclusion) 1 := by
    rw [W.range_boundaryInclusion]
    exact hc.1
  have hsub : range W.boundaryInclusion ⊆ (W.away 1)ᶜ :=
    range_subset_iff.2 fun z ↦ notMem_compl_iff.2 ⟨(z, 0), by simp, rfl⟩
  rw [W.interiorCupForm_eq_evalChain (W.isClassAway_of_isFundamentalCycle hc)
    (W.isRepresentedBy_interiorCochain u) (W.isRepresentedBy_interiorCochain v)
    (W.isCollarNull_interiorCochain u)]
  exact evalChain_cup_congr_of_null hbd (W.isRepresentedBy_interiorCochain u) ha
    (W.isRepresentedBy_interiorCochain v) hb na
    fun σ hσ ↦ W.isCollarNull_interiorCochain v σ (hσ.trans hsub)

/-- The inclusion of the first piece into a composite. -/
def compLeft : C(W.carrier, (W.comp V).carrier) :=
  ⟨(W.gluing V).inl, (W.gluing V).continuous_inl⟩

/-- The inclusion of the second piece into a composite. -/
def compRight : C(V.carrier, (W.comp V).carrier) :=
  ⟨(W.gluing V).inr, (W.gluing V).continuous_inr⟩

theorem compLeft_outInclusion :
    (W.compLeft V).comp (outInclusion W) = (W.compRight V).comp (inInclusion V) :=
  ContinuousMap.ext fun y ↦ (W.gluing V).inl_collar_zero y

/-- The incoming, middle and outgoing circles in a composite. -/
def circlesInclusion : C((X.carrier ⊕ Y.carrier) ⊕ Z.carrier, (W.comp V).carrier) :=
  ⟨Sum.elim ((W.compLeft V).comp W.boundaryInclusion) ((W.compRight V).comp (outInclusion V)),
    ((W.compLeft V).comp W.boundaryInclusion).continuous.sumElim
      ((W.compRight V).comp (outInclusion V)).continuous⟩

theorem isEmbedding_circlesInclusion : IsEmbedding (W.circlesInclusion V) := by
  refine ((W.circlesInclusion V).continuous.isClosedEmbedding
    (Function.Injective.sumElim ?_ ?_ ?_)).isEmbedding
  · exact (W.gluing V).inl_injective.comp (fun a b h ↦
      (Prod.ext_iff.1 (W.isOpenEmbedding_collars.injective h)).1)
  · exact (W.gluing V).inr_injective.comp
      (V.isOpenEmbedding_outCollar.injective.comp fun a b h ↦ (Prod.ext_iff.1 h).1)
  · intro a z h
    exact (W.gluing V).inr_ne_inl (b := outInclusion V z)
      (fun ⟨y, hy⟩ ↦ disjoint_left.1 V.disjoint_collars ⟨_, hy⟩ ⟨(z, 0), rfl⟩) h.symm

theorem exists_circlesNull {u : RealFirstCohomology (W.comp V).carrier}
    (hW : RealFirstCohomology.map (W.compLeft V) u ∈ W.interiorCohomology)
    (hV : RealFirstCohomology.map (W.compRight V) u ∈ V.interiorCohomology) :
    ∃ a, u.IsRepresentedBy a ∧ ∀ σ : SingularSimplex (W.comp V).carrier 1,
      range σ ⊆ range (W.circlesInclusion V) → a σ = 0 := by
  refine exists_isRepresentedBy_null (W.isEmbedding_circlesInclusion V)
    (RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap ?_ ?_) <;>
    rw [map_zero, RealFirstCohomology.map_map]
  · rw [show (W.circlesInclusion V).comp inlMap = (W.compLeft V).comp W.boundaryInclusion from rfl,
      ← RealFirstCohomology.map_map]
    exact hW
  · rw [show (W.circlesInclusion V).comp inrMap =
      ((W.compRight V).comp V.boundaryInclusion).comp inrMap from rfl,
      ← RealFirstCohomology.map_map, ← RealFirstCohomology.map_map,
      show RealFirstCohomology.map V.boundaryInclusion _ = 0 from hV, map_zero]

/-- On classes that vanish on the middle circles the form of a composite is the sum of the forms
of the pieces. -/
theorem interiorCupForm_comp {u v : (W.comp V).interiorCohomology} {p q : W.interiorCohomology}
    {p' q' : V.interiorCohomology}
    (hp : RealFirstCohomology.map (W.compLeft V) u.1 = p.1)
    (hq : RealFirstCohomology.map (W.compLeft V) v.1 = q.1)
    (hp' : RealFirstCohomology.map (W.compRight V) u.1 = p'.1)
    (hq' : RealFirstCohomology.map (W.compRight V) v.1 = q'.1) :
    (W.comp V).interiorCupForm u v = W.interiorCupForm p q + V.interiorCupForm p' q' := by
  obtain ⟨a, ha, na⟩ := W.exists_circlesNull V (hp ▸ p.2) (hp' ▸ p'.2)
  obtain ⟨b, hb⟩ := exists_cochain_eq_cycleClass v.1
  obtain ⟨zX, hX⟩ := exists_isFundamentalCycle (m := 0) X.orientation
  obtain ⟨zY, hY⟩ := exists_isFundamentalCycle (m := 0) Y.orientation
  obtain ⟨zZ, hZ⟩ := exists_isFundamentalCycle (m := 0) Z.orientation
  obtain ⟨c, hc, hcb⟩ := W.exists_isFundamentalCycle_boundary_eq_zsmul hX hY
  obtain ⟨c', hc', hcb'⟩ := V.exists_isFundamentalCycle_boundary_eq_zsmul hY hZ
  obtain ⟨hC, -⟩ := W.isFundamentalCycle_comp_zsmul V hX hZ hc hcb hc' hcb'
  have hA : range (W.comp V).boundaryInclusion ⊆ range (W.circlesInclusion V) := by
    rintro _ ⟨x | z, rfl⟩
    · exact ⟨Sum.inl (Sum.inl x), rfl⟩
    · exact ⟨Sum.inr z, rfl⟩
  rw [(W.comp V).interiorCupForm_eq_evalChain_of_isFundamentalCycle hC ha hb
      (fun σ hσ ↦ na σ (hσ.trans hA)), map_add, evalChain_cup_pushChain, evalChain_cup_pushChain,
    W.interiorCupForm_eq_evalChain_of_isFundamentalCycle hc (u := p) (v := q)
      (a := fun σ ↦ a ((W.compLeft V).comp σ)) (b := fun σ ↦ b ((W.compLeft V).comp σ))
      (hp ▸ RealFirstCohomology.IsRepresentedBy.map ha (W.compLeft V))
      (hq ▸ RealFirstCohomology.IsRepresentedBy.map hb (W.compLeft V)) fun σ hσ ↦ na _ ?_,
    V.interiorCupForm_eq_evalChain_of_isFundamentalCycle hc' (u := p') (v := q')
      (a := fun σ ↦ a ((W.compRight V).comp σ)) (b := fun σ ↦ b ((W.compRight V).comp σ))
      (hp' ▸ RealFirstCohomology.IsRepresentedBy.map ha (W.compRight V))
      (hq' ▸ RealFirstCohomology.IsRepresentedBy.map hb (W.compRight V)) fun σ hσ ↦ na _ ?_]
  · rfl
  · rintro _ ⟨t, rfl⟩
    obtain ⟨y | z, hy⟩ := hσ ⟨t, rfl⟩
    · refine ⟨Sum.inl (Sum.inr y), ?_⟩
      exact ((W.gluing V).inl_collar_zero y).trans (congrArg (W.gluing V).inr hy)
    · exact ⟨Sum.inr z, congrArg (W.gluing V).inr hy⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨z, hz⟩ := hσ ⟨t, rfl⟩
    exact ⟨Sum.inl z, congrArg (W.gluing V).inl hz⟩

end Canon.Bordism

end
