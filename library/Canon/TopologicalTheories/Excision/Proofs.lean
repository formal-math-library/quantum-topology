/-
Excision along tori for twisted singular instanton homology: proof.
-/
import Canon.TopologicalTheories.Excision.Statements
import Canon.Lemmas.GaugeAnalysis.ExcisionInducedMap
import Canon.Lemmas.FurtherProofs.Excision.ChainMap
import Canon.Lemmas.FurtherProofs.Excision.ExistsGood
import Canon.Lemmas.FurtherProofs.Excision.MatchedFields
import Canon.Lemmas.FurtherProofs.Excision.Perturbation
import Canon.Lemmas.FurtherProofs.Excision.Proofs.Composite
import Canon.Lemmas.FurtherProofs.Excision.Proofs.MatchedExists
import Canon.Lemmas.FurtherProofs.Excision.StandardData

/-!
# Excision along tori: proof

## Main result

* `FarTopology.Excision.torusExcision_twisted_proved`
-/

open CategoryTheory GaugeAnalysis.Excision

noncomputable section

namespace FarTopology.Excision

variable {X X' : TwistedLink} {D : TorusExcision X X'} {a : TwistedFloerData X (dualClasses D.tori)}
  {a' : TwistedFloerData X' (dualClasses D.symm.tori)} {S : D.StandardCobordism}

/-- If the two counts in turn are the identity on cycles up to boundaries, then so are the induced
maps. -/
private theorem inducedMap_comp_inducedMap
    {E : CobordismData a a' S.left S.right S.surface S.curve (dualClasses S.slices)}
    {S' : D.symm.StandardCobordism}
    {E' : CobordismData a' a S'.left S'.right S'.surface S'.curve (dualClasses S'.slices)}
    (hE : CobordismData.IsChainMap E.chainMap) (hE' : CobordismData.IsChainMap E'.chainMap)
    (h : ∀ x, a.differential x = 0 → ∃ y, E'.chainMap (E.chainMap x) = x + a.differential y) :
    E.inducedMap ≫ E'.inducedMap = 𝟙 a.homology := by
  refine AddCommGrpCat.hom_ext (QuotientAddGroup.addMonoidHom_ext _ (AddMonoidHom.ext fun z => ?_))
  show E'.inducedMap.hom (E.inducedMap.hom (QuotientAddGroup.mk z)) = QuotientAddGroup.mk z
  rw [inducedMap_apply (le_comap_of_isChainMap hE), inducedMap_apply (le_comap_of_isChainMap hE')]
  obtain ⟨y, hy⟩ := h z z.2
  refine (QuotientAddGroup.eq.2 (AddSubgroup.mem_addSubgroupOf.2 ?_)).symm
  exact ⟨y, eq_neg_add_of_add_eq hy.symm⟩

/-- **Floer excision along tori for twisted singular instanton homology.**

Route: the maps of the cobordisms (Section 5.2 of the paper) exist by
`FarTopology.Excision.CobordismData.exists_isGood_withTerms` and
`FarTopology.Excision.isChainMap_of_isGood`.  The map of the composite (Proposition 5.4) is
`FurtherProofs.Orbifold.Join.IsJoin.sum_mul_sub_mem_range_boundary`.  The composite is cut along
three-tori, whose complex has one generator (Lemma 5.3):
`FurtherProofs.Orbifold.TorusRing.exists_isRingSymmetry`.  The product of a torus and an annulus
is exchanged for two products with discs (Proposition 5.5) in
`FurtherProofs.Orbifold.Join.IsJoin.sub_mem_range_boundary` and
`FurtherProofs.Orbifold.Join.IsCollared.sub_mem_range_boundary`.  Then the cobordism is a product,
which induces the identity: `FurtherProofs.Orbifold.IsDivision.sub_mem_range_boundary`.
Departures: instantons are counted over orbifolds, modulo the automorphisms which the classes of the
tori allow.  There is no alternating trace for one three-torus; two of them bound the annulus, on
which there is one solution (`FurtherProofs.Orbifold.TorusRing.exists_isOrbitCount_annulus`).  The
number of solutions on the product with a disc is shown to be one only up to its sign, which cancels
for two discs. -/
theorem torusExcision_twisted_proved {X X' : TwistedLink} (D : TorusExcision X X')
    (h : D.IsNonIntegralAway) :
    (∃ (a : TwistedFloerData X (dualClasses D.tori))
        (a' : TwistedFloerData X' (dualClasses D.symm.tori)),
        D.IsAdapted a ∧ D.symm.IsAdapted a' ∧ D.IsTransported a a' ∧
          (∃ (W : D.StandardCobordism)
              (E : CobordismData a a' W.left W.right W.surface W.curve (dualClasses W.slices)),
            W.IsProductField E.complexField a ∧ E.IsGood 1) ∧
          ∃ (W' : D.symm.StandardCobordism)
              (E' : CobordismData a' a W'.left W'.right W'.surface W'.curve
                (dualClasses W'.slices)),
            W'.IsProductField E'.complexField a' ∧ E'.IsGood 1) ∧
      ∀ (a : TwistedFloerData X (dualClasses D.tori))
        (a' : TwistedFloerData X' (dualClasses D.symm.tori)),
        D.IsAdapted a → D.symm.IsAdapted a' → D.IsTransported a a' →
          ∀ (W : D.StandardCobordism)
            (E : CobordismData a a' W.left W.right W.surface W.curve (dualClasses W.slices))
            (W' : D.symm.StandardCobordism)
            (E' : CobordismData a' a W'.left W'.right W'.surface W'.curve (dualClasses W'.slices)),
            W.IsProductField E.complexField a → E.IsGood 1 →
              W'.IsProductField E'.complexField a' → E'.IsGood 1 →
                CobordismData.IsChainMap E.chainMap ∧ CobordismData.IsChainMap E'.chainMap ∧
                E.inducedMap ≫ E'.inducedMap = 𝟙 a.homology ∧
                E'.inducedMap ≫ E.inducedMap = 𝟙 a'.homology := by
  refine ⟨?_, fun a a' _ _ hm W E W' E' hJ hg hJ' hg' => ?_⟩
  · obtain ⟨p, p', g, g', ξ, ξ', hp, hp', hc, hc', hm⟩ := D.exists_isMatched
    obtain ⟨S⟩ := D.nonempty_standardCobordism
    obtain ⟨S'⟩ := D.symm.nonempty_standardCobordism
    obtain ⟨F, hF, hF'⟩ := S.exists_frame hp hp' hm
    obtain ⟨G, hG, hG'⟩ := S'.exists_frame hp' hp hm.symm
    obtain ⟨π, hi, hg, hf⟩ := exists_perturbation h p hp g
    obtain ⟨π', hi', hg', hf'⟩ := exists_perturbation h.symm p' hp' g'
    let a : TwistedFloerData X (dualClasses D.tori) := ⟨p, hp, g, ⟨π, hi⟩, hg, hf, ξ⟩
    let a' : TwistedFloerData X' (dualClasses D.symm.tori) :=
      ⟨p', hp', g', ⟨π', hi'⟩, hg', hf', ξ'⟩
    let E := F.toData (a := a) (a' := a') (hF hc)
    let E' := G.toData (D := D.symm) (a := a') (a' := a) (hG hc')
    obtain ⟨l, r, hl, hr, hE⟩ := E.exists_isGood_withTerms h
    obtain ⟨l', r', hl', hr', hE'⟩ := E'.exists_isGood_withTerms h.symm
    exact ⟨a, a', hm.isFlatNear.isPositiveNormal D.isCollarPair,
      hm.isFlatNear'.isPositiveNormal D.isCollarPair', hm.isCarriedField,
      ⟨S, E.withTerms l r hl hr, hF', hE⟩, S', E'.withTerms l' r' hl' hr', hG', hE'⟩
  · have hc := isChainMap_of_isGood h E hg
    have hc' := isChainMap_of_isGood h.symm E' hg'
    exact ⟨hc, hc', inducedMap_comp_inducedMap hc hc' fun _ =>
      exists_chainMap_chainMap_eq_add h hm E E' hJ hJ' hg hg',
      inducedMap_comp_inducedMap (D := D.symm) hc' hc fun _ =>
        exists_chainMap_chainMap_eq_add h.symm hm.symm E' E hJ' hJ hg' hg⟩

end FarTopology.Excision
