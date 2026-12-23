import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Uniqueness

noncomputable section

namespace MonomialUniquenessSanity

open CategoryTheory AlgebraicGeometry MonomialGluing AlgebraicGeometry.PositiveSpace
open ClusterEnsemble LatticeSeed

/-- The rank-one seed: `I = Fin 1`, `I₀ = ∅`, `ε = 0`, `d = 1`. -/
def r1 : Seed (Fin 1) where
  frozen := ∅
  ε := 0
  ε_int _ _ _ := ⟨0, by rw [Matrix.zero_apply, Int.cast_zero]⟩
  d := ![1]
  d_pos := by decide
  gcd_d _ := by decide
  skew _ _ := by rw [Matrix.zero_apply, Matrix.zero_apply, zero_div, zero_div, neg_zero]

/-- The lattice seed of `r1`. -/
abbrev R : LatticeSeed (Fin 1) (Fin 1 → ℤ) := r1.toLatticeSeed

theorem hR : (0 : Fin 1) ∉ R.frozen := Set.notMem_empty 0

/-- The mutation `μ_0 : R → μ_0 R`. -/
abbrev e0 : R.ClusterStep (R.mutate 0 hR) := ClusterStep.mutate 0 hR

/-- The object of `R` in `G_{|R|}`. -/
def baseR : (xPositiveSpace R).G := ⟨⟨⟨R⟩⟩, rfl⟩

/-- The object of `μ_0 R` in `G_{|R|}`. -/
def mutObj : (xPositiveSpace R).G :=
  ⟨⟨⟨R.mutate 0 hR⟩⟩, Quotient.sound (Zigzag.of_inv ((CategoryTheory.Quotient.functor _).map
    ((Quiver.FreeGroupoid.of _).map e0)))⟩

/-- The class of `μ_0 : R → μ_0 R` in `G_{|R|}`. -/
def mutHom : baseR ⟶ mutObj :=
  ObjectProperty.homMk ((CategoryTheory.Quotient.functor _).map ((Quiver.FreeGroupoid.of _).map e0))

/-- The monomial transitions of `X_{|R|}` into the object of `R`. -/
abbrev M : (xPositiveSpace R).MonomialTransitions baseR := xMonomialTransitionsOfRankOne R

/-- The chart of the base `(R, 𝟙)`. -/
abbrev cBase : Σ α : (xPositiveSpace R).G, α ⟶ baseR := ⟨baseR, 𝟙 baseR⟩

/-- The chart of the mutated seed `(μ_0 R, μ_0⁻¹)`. -/
abbrev cMut : Σ α : (xPositiveSpace R).G, α ⟶ baseR := ⟨mutObj, Groupoid.inv mutHom⟩

/-- The character lattice `Λ = ℤ¹` of the seed torus of `R`. -/
abbrev L : Type := ((xPositiveSpace R).ψ.obj baseR).Λ

/-- The seed torus `Spec ℤ[Λ]` of `R`. -/
abbrev T : Scheme.{0} := torusScheme ℤ L

/-- The inversion `σ : X^v ↦ X^{-v}` of the seed torus. -/
def σ : T ⟶ T := monomialMap (AddEquiv.neg L)

/-- The inversion is an isomorphism. -/
instance isIso_σ : IsIso σ := isIso_monomialMap _

/-- The charts of `xClusterSchemeOfRankOne R` followed by `σ` are isomorphisms. -/
theorem isIso_chart_σ (c : Σ α : (xPositiveSpace R).G, α ⟶ baseR) : IsIso (M.chart c ≫ σ) :=
  IsIso.comp_isIso' (M.isIso_chart c) isIso_σ

/-- A second gluing of `X_{|R|}` at `R`: the torus `T`, the chart of `(α, f)` being the chart of
`xClusterSchemeOfRankOne R` followed by `σ`. All clauses of a gluing hold. -/
def twisted : (xPositiveSpace R).GluedScheme baseR where
  toScheme := T
  chart c := M.chart c ≫ σ
  isOpenImmersion c := by
    have := isIso_chart_σ c
    infer_instance
  iSup_opensRange := by
    have := isIso_chart_σ cBase
    refine eq_top_iff.2 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨cBase,
      (inv (M.chart cBase ≫ σ)) x, ?_⟩
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
    rfl
  pullback_chart c d F := by
    have := M.isIso_chart c
    have := M.isIso_chart d
    rw [functionFieldPullback_comp_apply, functionFieldPullback_comp_apply]
    exact M.pullback_chart c d _
  maximal c d U _ φ _ hφ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ)
      (M.gluedScheme.maximal c d U φ hφ)).trans (Category.assoc _ _ _))

/-- `twisted` is a term of the type `(xPositiveSpace R).GluedScheme _`. -/
example : (xPositiveSpace R).GluedScheme ⟨⟨⟨R⟩⟩, rfl⟩ := twisted

/-- The character `X^v` of `Λ`, in `ℚ(Λ)`. -/
abbrev chiR (v : L) : (torusScheme ℚ L).functionField :=
  algebraMap (AddMonoidAlgebra ℚ L) _ (AddMonoidAlgebra.single v 1)

/-- `X^v ≠ X^w` in `ℚ(Λ)` for `v ≠ w`. -/
theorem chiR_ne {v w : L} (h : v ≠ w) : chiR v ≠ chiR w := by
  classical
  intro hc
  have h' := IsFractionRing.injective (AddMonoidAlgebra ℚ L) _ hc
  have h5 := congrArg (fun p : AddMonoidAlgebra ℚ L => p.coeff v) h'
  simp only [AddMonoidAlgebra.coeff_single] at h5
  simp only [Finsupp.single_apply, if_neg (Ne.symm h)] at h5
  norm_num at h5

/-- `σ` pulls the character `X^v` back to `X^{-v}`, read on `ℚ(Λ)`. -/
theorem σ_pullback (v : L) :
    latticeTorus.functionFieldEquiv L (σ.functionFieldPullback.hom
      (algebraMap _ _ (AddMonoidAlgebra.single v (1 : ℤ)))) = chiR (-v) := by
  unfold σ
  rw [monomialMap_functionFieldPullback, functionFieldEquiv_algebraMap,
    latticeTorus.monomialPullback_algebraMap]
  congr 1
  simp only [AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.map_single,
    AddMonoidAlgebra.domCongr_single, AddEquiv.neg_apply]
  norm_num

/-- The vector `(1) ∈ Λ = ℤ¹`. -/
abbrev one : L := (fun _ => 1 : Fin 1 → ℤ)

/-- `(1) ≠ -(1)` in `ℤ¹`. -/
theorem one_ne_neg : one ≠ -one := by
  intro he
  have h0 : (1 : ℤ) = -1 := congrFun he 0
  norm_num at h0

/-- The inversion is not the identity of the seed torus. -/
theorem σ_ne_id : σ ≠ 𝟙 T := by
  intro h
  have h1 := σ_pullback one
  rw [functionFieldPullback_congr_apply h, functionFieldPullback_id_apply,
    functionFieldEquiv_algebraMap] at h1
  refine chiR_ne one_ne_neg (Eq.trans ?_ h1)
  simp only [AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.map_single]
  norm_num

/-- The two gluings differ as data: their base charts are different maps. So the type
`(xPositiveSpace R).GluedScheme _` has more than one term, and ⸤the⸥ scheme `X*` can only be meant
up to isomorphism (a reading of the gluing type as a single scheme with fixed charts fails). -/
theorem twisted_chart_ne : twisted.chart cBase ≠ (xClusterSchemeOfRankOne R).chart cBase := by
  have : Epi (M.chart cBase) := @IsIso.epi_of_iso _ _ _ _ _ (M.isIso_chart cBase)
  intro h
  apply σ_ne_id
  have h' : M.chart cBase ≫ σ = M.chart cBase ≫ 𝟙 T := h.trans (Category.comp_id _).symm
  exact (cancel_epi (M.chart cBase)).1 h'

/-- The comparison isomorphism from `xClusterSchemeOfRankOne R` to `twisted` is computed: it is
`σ`, not the identity, although both schemes are the torus `T` (a comparison that ignores the
charts, or goes through the wrong chart, fails). -/
theorem gluedSchemeIso_twisted : (M.gluedSchemeIso twisted).hom = σ :=
  (M.gluedSchemeIso_unique twisted cBase σ rfl).symm

/-- The same, through the rank-one declaration `xClusterSchemeIsoOfRankOne`. -/
theorem xClusterSchemeIsoOfRankOne_twisted : (xClusterSchemeIsoOfRankOne R twisted).hom = σ :=
  gluedSchemeIso_twisted

/-- The comparison isomorphism is not the identity on `twisted`. -/
theorem xClusterSchemeIsoOfRankOne_twisted_ne : (xClusterSchemeIsoOfRankOne R twisted).hom ≠ 𝟙 T :=
  xClusterSchemeIsoOfRankOne_twisted ▸ σ_ne_id

/-- The comparison of `xClusterSchemeOfRankOne R` with itself is the identity. -/
theorem xClusterSchemeIsoOfRankOne_self :
    (xClusterSchemeIsoOfRankOne R (xClusterSchemeOfRankOne R)).hom = 𝟙 _ :=
  ((M.gluedSchemeIso_unique (xClusterSchemeOfRankOne R) cMut (𝟙 _)
    (Category.comp_id _))).symm

/-- At the chart of the mutated seed `μ_0 R`, the comparison with `twisted` carries the chart of
`xClusterSchemeOfRankOne R` to that of `twisted` (compatibility at a chart other than the base). -/
theorem xClusterSchemeIsoOfRankOne_chart_mut :
    (xClusterSchemeOfRankOne R).chart cMut ≫ (xClusterSchemeIsoOfRankOne R twisted).hom =
      twisted.chart cMut :=
  xClusterSchemeIsoOfRankOne_chart R twisted cMut

/-- The lattice isomorphism that `xMonomialTransitionsOfRankOne R` takes by choice at the base
chart is pinned: it is the identity of `Λ`, since the transition of `𝟙` is the identity and a
monomial map determines its lattice isomorphism. -/
theorem M_equiv_base : M.equiv cBase = AddEquiv.refl _ := by
  apply monomialPullback_injective
  rw [← M.pullback_eq cBase, MonomialGluing.monomialPullback_refl]
  exact (congrArg PositiveBirationalIso.pullback ((xPositiveSpace R).ψ.map_id baseR)).trans rfl

/-- Pdf p. 4, on gluing the seed tori along the transition maps: here, for every gluing
of `X_{|R|}`, the chart of the mutated seed is onto the whole scheme (an isomorphism). -/
theorem isIso_chart_mut (G : (xPositiveSpace R).GluedScheme baseR) : IsIso (G.chart cMut) :=
  M.isIso_gluedChart G cMut

end MonomialUniquenessSanity
