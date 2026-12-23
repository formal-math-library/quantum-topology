import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Glued
import Canon.Models.RankOneGluedTori

noncomputable section

namespace GluedSanity

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonomialGluing
  AlgebraicGeometry.PositiveSpace RankOneGluedTori

/-- `chart_genericPoint_specializes` applied: the image of the generic point of the seed's torus
specializes to the image of every point of the mutated torus. -/
example (y : T) : xLoci.chart cB (genericPoint _) ⤳ xLoci.chart cT y :=
  xLoci.chart_genericPoint_specializes cT y

/-- `isIntegral_glued` applied: the glued scheme of the hand model is integral. -/
example : IsIntegral xLoci.glued := inferInstance

/-- `irreducibleSpace_glued` applied: the images of the two charts of the hand model meet (a
disjoint union of the two tori, a reading without gluing, fails). -/
theorem range_chart_inter_nonempty :
    (Set.range (xLoci.chart cB) ∩ Set.range (xLoci.chart cT)).Nonempty :=
  nonempty_preirreducible_inter (xLoci.chart cB).opensRange.2 (xLoci.chart cT).opensRange.2
    ⟨_, genericPoint (torusScheme ℤ ℤ), rfl⟩ ⟨_, genericPoint (torusScheme ℤ ℤ), rfl⟩

/-- `isReduced_glued` applied: every section of the glued scheme that is nilpotent is zero. -/
theorem eq_zero_of_isNilpotent (U : xLoci.glued.Opens) (s : Γ(xLoci.glued, U))
    (hs : IsNilpotent s) : s = 0 :=
  hs.eq_zero

/-- The gluing of the hand model along `xLoci`. -/
abbrev Gx : rankOneX.GluedScheme base := xLoci.gluedScheme

/-- `gluedScheme_toScheme` applied: the scheme of `Gx` is the glued scheme of `xLoci`. -/
example : Gx.toScheme = xLoci.glued := xLoci.gluedScheme_toScheme

/-- `gluedScheme_chart` applied at the mutated chart. -/
example : Gx.chart cT = xLoci.chart cT := xLoci.gluedScheme_chart cT

/-- The chart-compatible isomorphism from the new gluing to the monomial gluing of the model. -/
abbrev isoX : Gx.toScheme ≅ rankOneMonomial.gluedScheme.toScheme :=
  GluedScheme.iso Gx rankOneMonomial.gluedScheme

/-- A function on `X*`: the character `X` of the base torus, through the isomorphism to the
monomial gluing. -/
def funX : xLoci.glued.functionField :=
  isoX.hom.functionFieldPullback.hom chiZ

/-- On the seed's chart, `funX` is `X`. -/
theorem equiv_chart_cB_funX :
    latticeTorus.functionFieldEquiv ℤ ((xLoci.chart cB).functionFieldPullback.hom funX) =
      chiQ 1 := by
  have h : xLoci.chart cB ≫ isoX.hom = rankOneMonomial.chart cB :=
    GluedScheme.chart_iso_hom Gx rankOneMonomial.gluedScheme cB
  have : IsOpenImmersion isoX.hom := IsOpenImmersion.of_isIso _
  have h1 := (@GluedComparison.functionFieldPullback_comp_apply _ _ _ _ _ _ (xLoci.chart cB)
    isoX.hom _ this chiZ).symm.trans (@functionFieldPullback_congr_apply _ _ _ _ _ _
      (@IsOpenImmersion.comp _ _ _ (xLoci.chart cB) isoX.hom (xLoci.isOpenImmersion_chart cB) this)
      (IsOpenImmersion.of_isIso (rankOneMonomial.chart cB)) h chiZ)
  refine (congrArg (latticeTorus.functionFieldEquiv ℤ) h1).trans ?_
  refine (monomialMap_functionFieldPullback (AddEquiv.refl ℤ) chiZ).trans ?_
  refine (congrArg (fun e => e (latticeTorus.functionFieldEquiv ℤ chiZ))
    (MonomialGluing.monomialPullback_refl (Λ := ℤ))).trans ?_
  exact equiv_chiZ

/-- `chart_functionFieldPullback` applied, a value computed: the function that is `X` on the
seed's chart is `X⁻¹` on the mutated chart. -/
theorem equiv_chart_cT_funX :
    latticeTorus.functionFieldEquiv ℤ ((xLoci.chart cT).functionFieldPullback.hom funX) =
      chiQ (-1) := by
  rw [xLoci.chart_functionFieldPullback cB cT funX]
  have h :=
    (latticeTorus.functionFieldEquiv ℤ).injective (equiv_chart_cB_funX.trans equiv_chiZ.symm)
  rw [h]
  exact transitionFunctionField_cB_cT

/-- `pullback_chart` applied: the clause of the gluing `Gx` at `funX`, the mutated chart's value
read as the transition of the seed chart's value `X`. -/
theorem pullback_chart_funX :
    latticeTorus.functionFieldEquiv ℤ ((Gx.chart cT).functionFieldPullback.hom funX) =
      (rankOneX.ψ.map (cT.2 ≫ Groupoid.inv cB.2)).pullback (chiQ 1) := by
  rw [← equiv_chart_cB_funX]
  exact Gx.pullback_chart cB cT funX

/-- The two charts of the glued scheme differ: they pull `funX` back to `X⁻¹` and to `X` (a gluing
of the two tori by the identity fails). -/
theorem chart_cT_ne_chart_cB : xLoci.chart cT ≠ xLoci.chart cB := by
  intro h
  exact chiQ_one_ne (equiv_chart_cB_funX.symm.trans
    ((congrArg (latticeTorus.functionFieldEquiv ℤ)
      (@functionFieldPullback_congr_apply _ _ _ _ _ _ (xLoci.isOpenImmersion_chart cT)
        (xLoci.isOpenImmersion_chart cB) h funX)).symm.trans equiv_chart_cT_funX))

/-- `maximal` applied at the inversion on the whole torus: the mutated chart is the seed's chart
after `x ↦ x⁻¹`. -/
theorem maximal_σ : topT.ι ≫ xLoci.chart cT = σTop ≫ xLoci.chart cB :=
  xLoci.maximal cB cT topT σTop isCompatible_σTop

/-- The `maximal` clause does not hold at the identity: the mutated chart is not the seed's chart
on the whole torus (a reading of the clause with `φ = ι` fails). -/
theorem not_maximal_id : topT.ι ≫ xLoci.chart cT ≠ topT.ι ≫ xLoci.chart cB := by
  intro h
  have k : (torusScheme ℤ (rankOneX.ψ.obj cT.1).Λ).topIso.inv ≫ topT.ι = 𝟙 _ :=
    Scheme.toIso_inv_ι _
  have e1 : xLoci.chart cT =
      ((torusScheme ℤ (rankOneX.ψ.obj cT.1).Λ).topIso.inv ≫ topT.ι) ≫ xLoci.chart cT := by
    rw [k, Category.id_comp]
  have e2 : ((torusScheme ℤ (rankOneX.ψ.obj cT.1).Λ).topIso.inv ≫ topT.ι) ≫ xLoci.chart cB =
      xLoci.chart cB :=
    (congrArg (fun f => f ≫ xLoci.chart cB) k).trans (Category.id_comp (xLoci.chart cB))
  exact chart_cT_ne_chart_cB (e1.trans ((Category.assoc _ _ _).trans
    ((congrArg _ h).trans ((Category.assoc _ _ _).symm.trans e2))))

/-- `isCompatible_of_toRationalMap_eq` applied at the inversion on the whole torus, whose rational
map is the transition's. -/
theorem isCompatible_σTop' : IsCompatible cB cT topT.ι σTop :=
  isCompatible_of_toRationalMap_eq cB cT topT σTop
    (toRationalMap_eq_transitionRationalMap cB cT topT σTop isCompatible_σTop)

/-- `isCompatible_of_toRationalMap_eq` applied against the inclusion: the rational map of the
identity of the whole torus is not the transition's (a reading of the transition as the identity
of `𝔾_m` fails). -/
theorem toRationalMap_ι_ne :
    (⟨topT, OpenImmersionLocus.dense_of_nonempty topT,
      (topT.ι : topT.toScheme ⟶ torusScheme ℤ (rankOneX.ψ.obj cB.1).Λ)⟩ :
        (torusScheme ℤ (rankOneX.ψ.obj cT.1).Λ).PartialMap _).toRationalMap ≠
      transitionRationalMap cB cT := by
  intro h
  have i1 := toT cT topT.ι
  have hc := @isCompatible_of_toRationalMap_eq rankOneX base cB cT topT _ topT.ι i1 h
  have e : transitionFunctionField cB cT chiZ = chiZ := RingHom.injective _ (hc chiZ).symm
  exact chiQ_one_ne (equiv_chiZ.symm.trans
    ((congrArg (latticeTorus.functionFieldEquiv ℤ) e).symm.trans transitionFunctionField_cB_cT))

/-- `GluedScheme.nonempty_transitionDomain` applied: the monomial gluing of the model makes every
gluing open non-empty. -/
theorem nonempty_domains (c d : Σ α : rankOneX.G, α ⟶ base) :
    Nonempty (transitionDomain c d) :=
  rankOneMonomial.gluedScheme.nonempty_transitionDomain c d

/-- `transitionLociOfNonempty` applied: the loci of the model built from `transitionDomain` and
`transitionOn`. -/
def yLoci : rankOneX.TransitionLoci base := transitionLociOfNonempty nonempty_domains

/-- The gluing open of `yLoci` from the mutated chart to the seed's chart is the whole torus (the
inversion is an open immersion on it), computed. -/
theorem yLoci_domain_cB_cT : yLoci.domain cB cT = ⊤ :=
  top_le_iff.1 (le_transitionDomain cB cT topT σTop isCompatible_σTop)

/-- The transition of `yLoci` from the mutated chart to the seed's chart is not the inclusion of
its domain (a reading of the transition as the identity of `𝔾_m` fails). -/
theorem yLoci_map_ne_ι : yLoci.map cB cT ≠ (yLoci.domain cB cT).ι := by
  intro h
  have i1 := toT cT (yLoci.domain cB cT).ι
  have i2 := toT cB (yLoci.map cB cT)
  have hc : IsCompat cB cT (yLoci.domain cB cT).ι (yLoci.map cB cT) := yLoci.isCompatible_map cB cT
  have e : transitionFunctionField cB cT chiZ = chiZ :=
    RingHom.injective _ ((hc chiZ).symm.trans
      (@MonomialGluing.functionFieldPullback_congr_apply _ _ _ _ _ _ i2 i1 h chiZ))
  exact chiQ_one_ne (equiv_chiZ.symm.trans
    ((congrArg (latticeTorus.functionFieldEquiv ℤ) e).symm.trans transitionFunctionField_cB_cT))

/-- `gluedSchemeOfNonempty` applied: the gluing of the model along `transitionDomain`. -/
abbrev Gy : rankOneX.GluedScheme base := gluedSchemeOfNonempty nonempty_domains

/-- The gluing `Gy` is the gluing of `yLoci`. -/
example : Gy = yLoci.gluedScheme := rfl

/-- The two charts of `Gy` differ (read through the chart-compatible isomorphism with `Gx`). -/
theorem Gy_chart_ne : Gy.chart cT ≠ Gy.chart cB := by
  intro h
  apply chart_cT_ne_chart_cB
  have e₁ := GluedScheme.chart_iso_hom Gy Gx cT
  have e₂ := GluedScheme.chart_iso_hom Gy Gx cB
  rw [h] at e₁
  exact e₁.symm.trans e₂

/-- `nonempty_gluedScheme_iff` applied: the model has a gluing, so every gluing open is non-empty,
and back. -/
example : Nonempty (rankOneX.GluedScheme base) :=
  nonempty_gluedScheme_iff.2 nonempty_domains

end GluedSanity
