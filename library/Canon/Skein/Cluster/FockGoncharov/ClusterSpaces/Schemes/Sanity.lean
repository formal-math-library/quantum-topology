import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Schemes

noncomputable section

namespace ClusterSchemesSanity

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.PositiveSpace ClusterEnsemble
  ClusterEnsemble.LatticeSeed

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

/-- `μ₀ R`. -/
abbrev R1 : LatticeSeed (Fin 1) (Fin 1 → ℤ) := R.mutate 0 hR

/-- `e'_0 = -e_0`: the mutation at `0` flips the basis vector. -/
theorem R1_basis (i : Fin 1) : R1.basis i = -R.basis i := by
  rw [mutate_basis_apply, if_pos (Subsingleton.elim i 0), Subsingleton.elim i 0]

/-- The seed isomorphism `σ = 1 : μ₀ R → R` (the form is `0` on both sides up to sign). -/
def flipIso : R1.Iso R where
  σ := 1
  frozen_iff _ := Iff.rfl
  d_eq _ := rfl
  form_eq a b := by
    rw [R1_basis, R1_basis]
    simp
    rfl

/-- The loop `σ ∘ μ₀ : R → R`. -/
abbrev flip : R.ClusterTransformation R :=
  (Quiver.Path.nil.cons (ClusterStep.mutate (s := R) 0 hR)).cons (ClusterStep.iso flipIso)

/-- The object of `R` in `G_{|R|}`. -/
def baseR : ClusterModularGroupoid.Component R :=
  ⟨⟨⟨R⟩⟩, rfl⟩

/-- The class of the loop `σ ∘ μ₀` in `G_{|R|}`. -/
def flipHom : baseR ⟶ baseR :=
  ObjectProperty.homMk ((CategoryTheory.Quotient.functor _).map
    (composePath ((Quiver.FreeGroupoid.of _).mapPath flip)))

open scoped Classical in
/-- Rank one: where defined, the X-mutation `μ₀` fixes the point (`x(e'_0) = x(-e_0)`). -/
theorem xMap_mutate_rankOne (K : Type) [CommRing K] (x : (Fin 1 → ℤ) →+ Additive Kˣ) :
    (ClusterStep.mutate (s := R) 0 hR).xMap K x = none ∨
      (ClusterStep.mutate (s := R) 0 hR).xMap K x = some x := by
  simp only [ClusterStep.xMap]
  split_ifs with hx
  · right
    refine congrArg some (AddMonoidHom.ext <| LinearMap.congr_fun
      (f := (R.xMutation 0 hR x hx).toIntLinearMap) (g := x.toIntLinearMap)
      ((R.mutate 0 hR).basis.ext fun i => ?_))
    apply Additive.toMul.injective
    simp only [LatticeSeed.xMutation, AddMonoidHom.coe_toIntLinearMap,
      LinearMap.toAddMonoidHom_coe, Module.Basis.constr_basis, toMul_ofMul]
    rw [if_pos (Subsingleton.elim i 0), Subsingleton.elim i 0, mutate_basis_apply, if_pos rfl,
      map_neg, toMul_neg]
  · left
    rfl

/-- `ψ_X` does not send the class of `σ ∘ μ₀` to `𝟙`: at the generic point it would fix the
point, but it sends `X^{e₀}` to `X^{-e₀}`, and `e₀ ≠ -e₀`. -/
theorem xPositiveSpace_map_flipHom_ne_id : (xPositiveSpace R).ψ.map flipHom ≠ 𝟙 _ := by
  intro h
  have hid : (RingHom.id (torusScheme ℚ R.xPositive.Λ).functionField).comp
      flip.xPathIso.pullback.toRingHom = RingHom.id _ :=
    RingHom.ext fun z => congrArg (fun g => PositiveBirationalIso.pullback g z) h
  have hg := ClusterTransformation.toriMap_fst_pointOf (s := R) (RingHom.id _) flip
  rw [hid] at hg
  have e0 : (flip.toriMap (torusScheme ℚ R.xPositive.Λ).functionField).1
      (R.xPoint (RingHom.id _)) =
      ((ClusterStep.mutate (s := R) 0 hR).xMap _ (R.xPoint (RingHom.id _))).bind
        ((ClusterStep.iso flipIso).xMap _) := rfl
  rw [e0] at hg
  rcases xMap_mutate_rankOne _ (R.xPoint (RingHom.id _)) with h1 | h1 <;> rw [h1] at hg
  · cases hg
  rw [Option.bind_some] at hg
  simp only [ClusterStep.xMap, Option.some.injEq] at hg
  have hv := congrArg (fun y => (y (R.basis 0)).toMul) hg
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
    Module.Basis.equiv_apply] at hv
  have hs : flipIso.σ.symm 0 = 0 := Subsingleton.elim _ _
  rw [hs, R1_basis] at hv
  have e : ∀ w, ((R.xPoint (RingHom.id _) w).toMul :
      (torusScheme ℚ R.xPositive.Λ).functionField) =
      algebraMap (AddMonoidAlgebra ℚ R.xPositive.Λ) _ (AddMonoidAlgebra.single w 1) :=
    fun _ => rfl
  have h3 := congrArg Units.val hv
  rw [e, e] at h3
  have h5 := congrFun ((AddMonoidAlgebra.single_left_inj one_ne_zero).1
    (IsFractionRing.injective (AddMonoidAlgebra ℚ R.xPositive.Λ) _ h3)) 0
  have hb : R.basis = Pi.basisFun ℤ (Fin 1) := rfl
  simp [hb] at h5

/-- The closed X-term of the rank-one seed, glued along the transition domains. -/
abbrev xStar : (xPositiveSpace R).GluedScheme baseR := xClusterSchemeGluedOfRankOne R

/-- The standing rank-one gluing (monomial transitions), for comparison. -/
abbrev xStarMonomial : (xPositiveSpace R).GluedScheme baseR := xClusterSchemeOfRankOne R

/-- The chart of `(R, 𝟙)`. -/
abbrev cB : Σ α : (xPositiveSpace R).G, α ⟶ baseR := ⟨baseR, 𝟙 baseR⟩

/-- Rank one, `nonempty_transitionDomain_rankOne`: the transition domain from the chart of
`(R, σ ∘ μ₀)` to that of `(R, 𝟙)` is non-empty. -/
theorem nonempty_transitionDomain_flip :
    Nonempty (transitionDomain cB ⟨baseR, flipHom⟩) :=
  nonempty_transitionDomain_rankOne R cB ⟨baseR, flipHom⟩

/-- Rank one, `nonempty_xClusterScheme_iff` read from left to right at the standing gluing: every
transition domain of `X_{|R|}` is non-empty. -/
theorem rankOne_transitionDomains_nonempty :
    ∀ c d : Σ α : (xPositiveSpace R).G, α ⟶ baseR, Nonempty (transitionDomain c d) :=
  (nonempty_xClusterScheme_iff R).1 ⟨xStarMonomial⟩

/-- Rank one, agreement through the comparison of gluings (`xClusterSchemeIso`): the chart of each
`(α, f)` of the glued X-term goes to the chart of `(α, f)` of the standing monomial gluing. -/
theorem rankOne_agreement_chart (c : Σ α : (xPositiveSpace R).G, α ⟶ baseR) :
    xStar.chart c ≫ (xClusterSchemeIso R xStar xStarMonomial).hom = xStarMonomial.chart c :=
  GluedScheme.chart_iso_hom xStar xStarMonomial c

/-- Rank one, `xClusterSchemeOfNonempty_existsUnique`: the morphism of the comparison is the only
chart-compatible morphism from the glued X-term to the standing gluing. -/
theorem rankOne_agreement_unique :
    ∃! f : xStar.toScheme ⟶ xStarMonomial.toScheme,
      ∀ c, xStar.chart c ≫ f = xStarMonomial.chart c :=
  xClusterSchemeOfNonempty_existsUnique R (nonempty_transitionDomain_rankOne R) xStarMonomial

/-- The comparison with the standing gluing is an isomorphism whose inverse is the comparison the
other way (the two gluings are the same scheme up to a unique chart-compatible isomorphism). -/
theorem rankOne_agreement_inv :
    (xClusterSchemeIso R xStar xStarMonomial).inv =
      (xClusterSchemeIso R xStarMonomial xStar).hom :=
  GluedScheme.eq_iso_hom xStarMonomial xStar _ fun c => by
    rw [← rankOne_agreement_chart c, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The charts of `(R, 𝟙)` and `(R, σ ∘ μ₀)` of the glued X-term differ: the tori are not glued
along the identity. A reading that glued every torus to every other by the identity (so that
`X*` were a single torus with all charts equal) fails here. -/
theorem xStar_chart_flipHom_ne : xStar.chart ⟨baseR, flipHom⟩ ≠ xStar.chart cB := fun h =>
  xPositiveSpace_map_flipHom_ne_id (xStar.map_eq_id_of_chart_eq flipHom h)

/-- The class of `σ ∘ μ₀` acts on the glued X-term non-trivially. -/
theorem xStar_action_flipHom_ne_id : (xStar.action flipHom).hom ≠ 𝟙 _ := fun h =>
  xPositiveSpace_map_flipHom_ne_id (xStar.map_eq_id_of_action_hom_eq_id flipHom h)

/-- The action of `σ ∘ μ₀` on the glued X-term carries the chart of `(R, 𝟙)` to the chart of
`(R, σ ∘ μ₀)`, which is another chart. -/
theorem xStar_chart_action_flipHom :
    xStar.chart cB ≫ (xStar.action flipHom).hom ≠ xStar.chart cB := by
  rw [xStar.chart_action flipHom cB]
  intro h
  have e : (⟨baseR, 𝟙 baseR ≫ flipHom⟩ : Σ α : (xPositiveSpace R).G, α ⟶ baseR) =
      ⟨baseR, flipHom⟩ :=
    Sigma.ext rfl (heq_of_eq (Category.id_comp flipHom))
  rw [e] at h
  exact xStar_chart_flipHom_ne h

/-- The comparison with the standing gluing intertwines the two actions of `σ ∘ μ₀`. -/
theorem rankOne_agreement_action :
    (xClusterSchemeIso R xStar xStarMonomial).hom ≫ (xStarMonomial.action flipHom).hom =
      (xStar.action flipHom).hom ≫ (xClusterSchemeIso R xStar xStarMonomial).hom :=
  xStar.hom_ext fun c => by
    have h1 := rankOne_agreement_chart c
    have h2 := xStarMonomial.chart_action flipHom c
    have h3 := xStar.chart_action_assoc flipHom c (xClusterSchemeIso R xStar xStarMonomial).hom
    have h4 := rankOne_agreement_chart ⟨c.1, c.2 ≫ flipHom⟩
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (xStarMonomial.action flipHom).hom) h1).trans
        (h2.trans (h4.symm.trans h3.symm)))

section UnderNonempty

variable
  (hX : ∀ c d : Σ α : (xPositiveSpace A2Pentagon.lattice).G, α ⟶ A2Pentagon.base,
    Nonempty (transitionDomain c d))
  (hA : ∀ c d : Σ α : (aPositiveSpace A2Pentagon.lattice).G, α ⟶ A2Pentagon.base,
    Nonempty (transitionDomain c d))

/-- On the `A₂` seed: the class `stepHom` of `σ₁₀ ∘ μ₁` acts on the glued `X*` with exact order
five (Corollary 2.18, pdf p. 24, on the periodicity of the `A₂` mutation sequence). -/
theorem a2_xStar_order_five :
    let G : (xPositiveSpace A2Pentagon.lattice).GluedScheme A2Pentagon.base :=
      xClusterSchemeOfNonempty A2Pentagon.lattice hX
    (G.action A2Pentagon.stepHom).hom ≠ 𝟙 _ ∧
      (G.action A2Pentagon.stepHom).hom ≫ (G.action A2Pentagon.stepHom).hom ≠ 𝟙 _ ∧
      (G.action A2Pentagon.stepHom).hom ≫ (G.action A2Pentagon.stepHom).hom ≫
        (G.action A2Pentagon.stepHom).hom ≫ (G.action A2Pentagon.stepHom).hom ≫
        (G.action A2Pentagon.stepHom).hom = 𝟙 _ :=
  let h := A2Pentagon.xAction_stepHom_order_five (xClusterSchemeOfNonempty A2Pentagon.lattice hX)
  ⟨h.1, h.2.1, h.2.2.2.2⟩

/-- On the `A₂` seed: `stepHom` acts on the glued `A*` non-trivially, with fifth power the identity
(Proposition 1.8, pdf p. 9). -/
theorem a2_aStar_pentagon :
    let G : (aPositiveSpace A2Pentagon.lattice).GluedScheme A2Pentagon.base :=
      aClusterSchemeOfNonempty A2Pentagon.lattice hA
    (G.action A2Pentagon.stepHom).hom ≠ 𝟙 _ ∧
      (G.action A2Pentagon.stepHom).hom ≫ (G.action A2Pentagon.stepHom).hom ≫
        (G.action A2Pentagon.stepHom).hom ≫ (G.action A2Pentagon.stepHom).hom ≫
        (G.action A2Pentagon.stepHom).hom = 𝟙 _ :=
  A2Pentagon.aAction_stepHom (aClusterSchemeOfNonempty A2Pentagon.lattice hA)

/-- On the `A₂` seed: the glued `A*` is ⸤the⸥ A-scheme, uniquely comparable with any other. -/
theorem a2_aStar_unique
    (G : (aPositiveSpace A2Pentagon.lattice).GluedScheme ⟨⟨⟨A2Pentagon.lattice⟩⟩, rfl⟩) :
    ∃! f : GluedScheme.toScheme (aClusterSchemeOfNonempty A2Pentagon.lattice hA) ⟶
        GluedScheme.toScheme G,
      ∀ c, GluedScheme.chart (aClusterSchemeOfNonempty A2Pentagon.lattice hA) c ≫ f =
        GluedScheme.chart G c :=
  aClusterSchemeOfNonempty_existsUnique A2Pentagon.lattice hA G

include hA in
/-- On the `A₂` seed: the A-scheme exists, read back from the hypothesis. -/
theorem a2_aStar_nonempty :
    Nonempty ((aPositiveSpace A2Pentagon.lattice).GluedScheme ⟨⟨⟨A2Pentagon.lattice⟩⟩, rfl⟩) :=
  (nonempty_aClusterScheme_iff A2Pentagon.lattice).2 hA

end UnderNonempty

section UnderGlue

variable (h : ∀ (X : PositiveSpace.{0}) (α₀ : X.G) (c d : Σ α : X.G, α ⟶ α₀),
  Nonempty (transitionDomain c d))

/-- Rank one: the term of the hypothesis `glue`, made from `h`, is the X-term glued here. -/
theorem glue_rankOne :
    xClusterSchemeOf (glueOfNonempty h) R = xClusterSchemeOfNonempty R (h _ _) :=
  xClusterSchemeOf_glueOfNonempty h R

/-- The A-term read through `glueOfNonempty` at the `A₂` seed is the glued A-term. -/
theorem glue_a2 :
    aClusterSchemeOf (glueOfNonempty h) A2Pentagon.lattice =
      aClusterSchemeOfNonempty A2Pentagon.lattice (h _ _) :=
  aClusterSchemeOf_glueOfNonempty h A2Pentagon.lattice

/-- Rank one: the class of `σ ∘ μ₀` acts non-trivially on the X-term of `glueOfNonempty h`. -/
theorem glue_rankOne_action_ne_id :
    (GluedScheme.action (X := xPositiveSpace R) (glueOfNonempty h (xPositiveSpace R) baseR)
      flipHom).hom ≠ 𝟙 _ := fun e =>
  xPositiveSpace_map_flipHom_ne_id
    (GluedScheme.map_eq_id_of_action_hom_eq_id (glueOfNonempty h (xPositiveSpace R) baseR)
      flipHom e)

end UnderGlue

end ClusterSchemesSanity
