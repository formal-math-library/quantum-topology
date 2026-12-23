import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Existence
import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Pentagon
import Canon.Models.RankOneGluedTori

noncomputable section

namespace GluedEverySanity

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonomialGluing
  AlgebraicGeometry.PositiveSpace RankOneGluedTori

/-- `fromSpecStalk_genericPoint` applied at `𝔾_m = Spec ℤ[ℤ]`. -/
example : (torusScheme ℤ ℤ).fromSpecStalk (genericPoint _) =
    Spec.map (CommRingCat.ofHom (algebraMap (AddMonoidAlgebra ℤ ℤ)
      (torusScheme ℤ ℤ).functionField)) :=
  fromSpecStalk_genericPoint ℤ

/-- `BirationalLocus.apply_genericPoint` applied: the transition of the model from the mutated
chart to the seed's chart sends the generic point of `𝔾_m` to the generic point. -/
theorem transition_genericPoint
    (hx : genericPoint _ ∈ (transitionRationalMap cB cT).toPartialMap.domain) :
    (transitionRationalMap cB cT).toPartialMap.hom ⟨genericPoint _, hx⟩ =
      genericPoint (torusScheme ℤ (rankOneX.ψ.obj cB.1).Λ) :=
  BirationalLocus.apply_genericPoint _ _ (fromFunctionField_toPartialMap cB cT) hx

/-- `BirationalLocus.exists_comp_eq_ι` applied: around the generic point, the transition of the
model followed by the transition back is the inclusion. -/
theorem exists_comp_eq_ι_model :
    ∃ (U : (torusScheme ℤ (rankOneX.ψ.obj cT.1).Λ).Opens)
      (hU : U ≤ (transitionRationalMap cB cT).toPartialMap.domain)
      (k : U.toScheme ⟶ (transitionRationalMap cT cB).toPartialMap.domain.toScheme),
      genericPoint _ ∈ U ∧
      k ≫ (transitionRationalMap cT cB).toPartialMap.domain.ι =
        Scheme.homOfLE _ hU ≫ (transitionRationalMap cB cT).toPartialMap.hom ∧
      k ≫ (transitionRationalMap cT cB).toPartialMap.hom = U.ι :=
  BirationalLocus.exists_comp_eq_ι _ _ _ (fromFunctionField_toPartialMap cB cT)
    (comp_fromFunctionField_toPartialMap cB cT)

/-- `BirationalLocus.exists_isOpenImmersion` applied: with the loci of both directions, the
transition of the model is an open immersion on an open that holds the generic point. -/
theorem exists_isOpenImmersion_model :
    ∃ (A : (torusScheme ℤ (rankOneX.ψ.obj cT.1).Λ).Opens)
      (hA : A ≤ (transitionRationalMap cB cT).toPartialMap.domain),
      genericPoint _ ∈ A ∧ IsOpenImmersion
        (Scheme.homOfLE _ hA ≫ (transitionRationalMap cB cT).toPartialMap.hom) := by
  obtain ⟨U₁, hU₁, k₁, hη₁, hk₁, hk₁'⟩ := exists_comp_eq_ι_model
  obtain ⟨U₂, hU₂, k₂, hζ₂, hk₂, hk₂'⟩ :=
    BirationalLocus.exists_comp_eq_ι _ _ _ (fromFunctionField_toPartialMap cT cB)
      (comp_fromFunctionField_toPartialMap cT cB)
  refine BirationalLocus.exists_isOpenImmersion _ _ U₁ hU₁ k₁ hk₁ hk₁' U₂ hU₂ k₂ hk₂ hk₂' _ hη₁ ?_
  rw [hk₁]
  change (transitionRationalMap cB cT).toPartialMap.hom (Scheme.homOfLE _ hU₁ ⟨_, hη₁⟩) ∈ U₂
  rw [Scheme.homOfLE_apply', transition_genericPoint]
  exact hζ₂

/-- `BirationalLocus.exists_isOpenImmersion_of_generic` applied at the two transitions of the
model (the inversion of `𝔾_m` and its inverse). -/
example : ∃ (A : (torusScheme ℤ (rankOneX.ψ.obj cT.1).Λ).Opens)
    (hA : A ≤ (transitionRationalMap cB cT).toPartialMap.domain), Nonempty A ∧
    IsOpenImmersion (Scheme.homOfLE _ hA ≫ (transitionRationalMap cB cT).toPartialMap.hom) :=
  BirationalLocus.exists_isOpenImmersion_of_generic _ _ _ _
    (fromFunctionField_toPartialMap cB cT) (fromFunctionField_toPartialMap cT cB)
    (comp_fromFunctionField_toPartialMap cB cT) (comp_fromFunctionField_toPartialMap cT cB)

/-- `exists_isOpenImmersion_transition` applied at the model, the other direction. -/
example : ∃ (A : (torusScheme ℤ (rankOneX.ψ.obj cB.1).Λ).Opens)
    (hA : A ≤ (transitionRationalMap cT cB).toPartialMap.domain), Nonempty A ∧
    IsOpenImmersion (Scheme.homOfLE _ hA ≫ (transitionRationalMap cT cB).toPartialMap.hom) :=
  exists_isOpenImmersion_transition cT cB

/-- `nonempty_transitionDomain` applied at the model: the gluing open from the mutated chart to the
seed's chart, whose transition is the inversion, not the identity. -/
example : Nonempty (transitionDomain cB cT) := nonempty_transitionDomain cB cT

/-- The transition of the model from the mutated chart is not the identity on function fields: the
instance above is not the degenerate one. -/
example : transitionFunctionField cB cT chiZ ≠ chiZ := fun e =>
  chiQ_one_ne (equiv_chiZ.symm.trans
    ((congrArg (latticeTorus.functionFieldEquiv ℤ) e).symm.trans transitionFunctionField_cB_cT))

/-- `nonempty_transitionDomain` applied at the cluster `X`-space of the `A₂` seed: the gluing open
from the chart of the step transformation (mutation, then the exchange of the two directions) to
the base chart. -/
example : Nonempty (transitionDomain (X := ClusterEnsemble.LatticeSeed.xPositiveSpace
    ClusterEnsemble.A2Pentagon.lattice) (α₀ := ClusterEnsemble.A2Pentagon.base)
    ⟨_, 𝟙 ClusterEnsemble.A2Pentagon.base⟩
    ⟨_, ClusterEnsemble.A2Pentagon.stepHom⟩) :=
  nonempty_transitionDomain _ _

/-- `nonempty_transitionDomain` applied at the cluster `A`-space of the `A₂` seed. -/
example : Nonempty (transitionDomain (X := ClusterEnsemble.LatticeSeed.aPositiveSpace
    ClusterEnsemble.A2Pentagon.lattice) (α₀ := ClusterEnsemble.A2Pentagon.base)
    ⟨_, ClusterEnsemble.A2Pentagon.stepHom⟩
    ⟨_, 𝟙 ClusterEnsemble.A2Pentagon.base⟩) :=
  nonempty_transitionDomain _ _

/-- `nonempty_gluedScheme` applied: the cluster `X`-space of the `A₂` seed has a gluing. -/
example : Nonempty ((ClusterEnsemble.LatticeSeed.xPositiveSpace
    ClusterEnsemble.A2Pentagon.lattice).GluedScheme ClusterEnsemble.A2Pentagon.base) :=
  nonempty_gluedScheme

/-- `gluedScheme` applied at the `A₂` seed: a term of the standing type of the cluster
`X`-scheme (Fock–Goncharov, pdf p. 10). -/
example : (ClusterEnsemble.LatticeSeed.xPositiveSpace ClusterEnsemble.A2Pentagon.lattice).GluedScheme
    ⟨⟨⟨ClusterEnsemble.A2Pentagon.lattice⟩⟩, rfl⟩ :=
  gluedScheme _ _

/-- `gluedScheme` applied at the `A₂` seed: a term of the standing type of the cluster
`A`-scheme. -/
example : (ClusterEnsemble.LatticeSeed.aPositiveSpace ClusterEnsemble.A2Pentagon.lattice).GluedScheme
    ⟨⟨⟨ClusterEnsemble.A2Pentagon.lattice⟩⟩, rfl⟩ :=
  gluedScheme _ _

/-- The scheme `X*` of the model, glued by `gluedScheme`. -/
abbrev Gm : rankOneX.GluedScheme base := gluedScheme rankOneX base

/-- The inversion `σ` of `𝔾_m` is not the identity: it pulls `X` back by the transition, to `X⁻¹`.
-/
theorem σ_ne_id : σ ≠ 𝟙 T := by
  intro h
  have e : transitionFunctionField cB cT chiZ = chiZ :=
    RingHom.injective _ ((isCompatible_σ chiZ).symm.trans
      (@MonomialGluing.functionFieldPullback_congr_apply _ _ _ _ _ _ isOpenImmersion_σ
        isOpenImmersion_id h chiZ))
  exact chiQ_one_ne (equiv_chiZ.symm.trans
    ((congrArg (latticeTorus.functionFieldEquiv ℤ) e).symm.trans transitionFunctionField_cB_cT))

/-- The clause `maximal` of `Gm` at the inversion on the whole torus: the mutated chart of `X*` is
the seed's chart after `x ↦ x⁻¹`. -/
theorem Gm_maximal_σ : topT.ι ≫ Gm.chart cT = σTop ≫ Gm.chart cB :=
  Gm.maximal cB cT topT σTop isCompatible_σTop

/-- In `Gm` the mutated chart is not the seed's chart on the whole torus (a gluing of the two tori
by the identity fails). -/
theorem Gm_not_maximal_id : topT.ι ≫ Gm.chart cT ≠ topT.ι ≫ Gm.chart cB := by
  intro h
  have k : topT.ι ≫ Gm.chart cB = (topT.ι ≫ σ) ≫ Gm.chart cB := h.symm.trans Gm_maximal_σ
  have k2 : topT.ι = topT.ι ≫ σ := (cancel_mono (Gm.chart cB)).1 k
  have e : (torusScheme ℤ (rankOneX.ψ.obj cT.1).Λ).topIso.inv ≫ topT.ι = 𝟙 _ :=
    Scheme.toIso_inv_ι _
  have k3 := (congrArg (fun f => (torusScheme ℤ (rankOneX.ψ.obj cT.1).Λ).topIso.inv ≫ f)
    k2).trans (Category.assoc _ _ _).symm
  exact σ_ne_id ((Category.id_comp σ).symm.trans
    ((congrArg (fun f => f ≫ σ) e).symm.trans (k3.symm.trans e)))

/-- The two charts of `Gm` differ. -/
theorem Gm_chart_ne : Gm.chart cT ≠ Gm.chart cB := fun h =>
  Gm_not_maximal_id (congrArg (fun f => topT.ι ≫ f) h)

/-- `gluedScheme` of the model and its hand gluing along the whole tori are isomorphic compatibly
with the charts. -/
example : Gm.chart cT ≫ (GluedScheme.iso Gm xLoci.gluedScheme).hom = xLoci.chart cT :=
  GluedScheme.chart_iso_hom Gm xLoci.gluedScheme cT

end GluedEverySanity
