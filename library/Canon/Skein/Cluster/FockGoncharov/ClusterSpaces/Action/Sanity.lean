import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Action

noncomputable section

namespace ClusterSchemeActionSanity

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

open scoped Classical in
/-- Rank one: where defined, the A-mutation `μ₀` is `a(f'_0) = 2 / a(f_0)` (`A⁺ = A⁻ = 1`), the
factor `2` given as a unit `u` of value `1 + 1`. -/
theorem aMap_mutate_rankOne (K : Type) [CommRing K] (a : R.quasidualLattice →+ Additive Kˣ) :
    (ClusterStep.mutate (s := R) 0 hR).aMap K a = none ∨
      ∃ (b : (R.mutate 0 hR).quasidualLattice →+ Additive Kˣ) (u : Kˣ),
        (ClusterStep.mutate (s := R) 0 hR).aMap K a = some b ∧ (u : K) = 1 + 1 ∧
        (b ((R.mutate 0 hR).quasidualBasis 0)).toMul = (a (R.quasidualBasis 0)).toMul⁻¹ * u := by
  simp only [ClusterStep.aMap]
  split_ifs with ha
  · right
    have h0 : R.toSeed.exchangeExponent 0 (Seed.integral_row hR) 0 = 0 := exchangeExponent_self_eq_zero R 0 hR
    refine ⟨_, ha.unit, rfl, ?_, ?_⟩
    · rw [IsUnit.unit_spec]
      simp only [Seed.aPlus, Seed.aMinus, Fin.prod_univ_one, h0, neg_zero, Int.toNat_zero,
        pow_zero, Units.val_one]
    · simp only [LatticeSeed.aMutation, LinearMap.toAddMonoidHom_coe,
        Module.Basis.constr_basis, toMul_ofMul]
      exact if_pos trivial
  · left
    rfl

/-- The loop `σ ∘ μ₀` taken twice. -/
abbrev flip2 : R.ClusterTransformation R := flip.comp flip

/-- The iso step `σ` on X-points: `x ↦ x ∘ (e_0 ↦ e'_0 = -e_0)`. -/
theorem iso_xMap (K : Type) [CommRing K] (z : (Fin 1 → ℤ) →+ Additive Kˣ) :
    (ClusterStep.iso flipIso).xMap K z =
      some (z.comp (R.basis.equiv R1.basis flipIso.σ.symm).toLinearMap.toAddMonoidHom) :=
  rfl

/-- The iso step `σ` on A-points: `a ↦ a ∘ (f_0 ↦ f'_0)`. -/
theorem iso_aMap (K : Type) [CommRing K] (z : R1.quasidualLattice →+ Additive Kˣ) :
    (ClusterStep.iso flipIso).aMap K z = some (z.comp (R.quasidualBasis.equiv R1.quasidualBasis
      flipIso.σ.symm).toLinearMap.toAddMonoidHom) :=
  rfl

/-- Rank one: `(σ ∘ μ₀)²` is trivial on the seed X-tori (`X ↦ X⁻¹ ↦ X`) and on the seed A-tori
(`A ↦ 2 / A ↦ 2 / (2 / A) = A`). -/
theorem flip2_isTrivial : flip2.IsTrivial := by
  intro K _
  have hLv : ∀ v, (R.basis.equiv R1.basis flipIso.σ.symm) v = -v := by
    have hL : (R.basis.equiv R1.basis flipIso.σ.symm).toLinearMap = -LinearMap.id :=
      R.basis.ext fun i => by
        rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply,
          Subsingleton.elim (flipIso.σ.symm i) i, R1_basis]
        rfl
    exact fun v => LinearMap.congr_fun hL v
  refine ⟨fun x y h => ?_, fun a b h => ?_⟩
  · have e0 : (flip2.toriMap K).1 x = ((((ClusterStep.mutate (s := R) 0 hR).xMap K x).bind
        ((ClusterStep.iso flipIso).xMap K)).bind ((ClusterStep.mutate (s := R) 0 hR).xMap K)).bind
        ((ClusterStep.iso flipIso).xMap K) := rfl
    rw [e0] at h
    rcases xMap_mutate_rankOne K x with h1 | h1 <;> rw [h1] at h
    · cases h
    rw [Option.bind_some, iso_xMap, Option.bind_some] at h
    rcases xMap_mutate_rankOne K
      (x.comp (R.basis.equiv R1.basis flipIso.σ.symm).toLinearMap.toAddMonoidHom) with h2 | h2 <;>
      rw [h2] at h
    · cases h
    rw [Option.bind_some, iso_xMap, Option.some.injEq] at h
    subst h
    refine AddMonoidHom.ext fun v => ?_
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, hLv,
      neg_neg]
  · have e0 : (flip2.toriMap K).2 a = ((((ClusterStep.mutate (s := R) 0 hR).aMap K a).bind
        ((ClusterStep.iso flipIso).aMap K)).bind ((ClusterStep.mutate (s := R) 0 hR).aMap K)).bind
        ((ClusterStep.iso flipIso).aMap K) := rfl
    rw [e0] at h
    rcases aMap_mutate_rankOne K a with h1 | ⟨a1, u1, h1, hu1, hv1⟩ <;> rw [h1] at h
    · cases h
    rw [Option.bind_some, iso_aMap, Option.bind_some] at h
    rcases aMap_mutate_rankOne K (a1.comp (R.quasidualBasis.equiv R1.quasidualBasis
      flipIso.σ.symm).toLinearMap.toAddMonoidHom) with h2 | ⟨a2, u2, h2, hu2, hv2⟩ <;>
      rw [h2] at h
    · cases h
    rw [Option.bind_some, iso_aMap, Option.some.injEq] at h
    subst h
    have hu : u2 = u1 := Units.ext (hu2.trans hu1.symm)
    refine AddMonoidHom.ext <| LinearMap.congr_fun
      (f := (a2.comp (R.quasidualBasis.equiv R1.quasidualBasis
        flipIso.σ.symm).toLinearMap.toAddMonoidHom).toIntLinearMap)
      (g := a.toIntLinearMap) (R.quasidualBasis.ext fun i => ?_)
    apply Additive.toMul.injective
    simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, Module.Basis.equiv_apply]
    rw [Subsingleton.elim (flipIso.σ.symm i) 0, Subsingleton.elim i 0, hv2]
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      Module.Basis.equiv_apply]
    rw [Subsingleton.elim (flipIso.σ.symm 0) 0, hv1, hu, mul_inv_rev, inv_inv, mul_comm u1⁻¹,
      mul_assoc, inv_mul_cancel, mul_one]

/-- In `G_{|R|}` the square of the class of `σ ∘ μ₀` is `𝟙`. -/
theorem flipHom_comp_flipHom : flipHom ≫ flipHom = 𝟙 baseR := by
  refine ObjectProperty.hom_ext _ ?_
  have h := (CategoryTheory.Quotient.sound _ (TrivialHomRel.of _ flip2_isTrivial)).trans
    (CategoryTheory.Functor.map_id _ _)
  simp only [flip2, Prefunctor.mapPath_comp, composePath_comp, Functor.map_comp] at h
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom]
  exact h

/-- The class of `σ ∘ μ₀` is not `𝟙` in `G_{|R|}`. -/
theorem flipHom_ne_id : flipHom ≠ 𝟙 baseR := fun h =>
  xPositiveSpace_map_flipHom_ne_id
    ((congrArg (xPositiveSpace R).ψ.map h).trans ((xPositiveSpace R).ψ.map_id _))

/-- The standing rank-one gluing `X*` of `X_{|R|}` (all its transitions are monomial). -/
abbrev xStarR : (xPositiveSpace R).GluedScheme baseR := xClusterSchemeOfRankOne R

/-- The chart of `(R, 𝟙)`. -/
abbrev cB : Σ α : (xPositiveSpace R).G, α ⟶ baseR := ⟨baseR, 𝟙 baseR⟩

/-- The class of `σ ∘ μ₀` acts on the rank-one `X*` non-trivially (`action_hom_eq_id_iff` read
at a loop that `ψ_X` does not send to `𝟙`). A reading of the re-indexing that left the charts
where they are (`rebase G g = G`) would make every action the identity and fail here. -/
theorem action_flipHom_ne_id : (xStarR.action flipHom).hom ≠ 𝟙 _ := fun h =>
  xPositiveSpace_map_flipHom_ne_id (xStarR.map_eq_id_of_action_hom_eq_id flipHom h)

/-- The same through the equivalence: the action is `𝟙` iff `ψ_X` of the loop is; both fail. -/
theorem action_flipHom_iff :
    ¬ (xStarR.action flipHom).hom = 𝟙 _ ∧ ¬ (xPositiveSpace R).ψ.map flipHom = 𝟙 _ :=
  ⟨fun h => xPositiveSpace_map_flipHom_ne_id ((xStarR.action_hom_eq_id_iff flipHom).1 h),
    xPositiveSpace_map_flipHom_ne_id⟩

/-- The action of `σ ∘ μ₀` carries the chart of `(R, 𝟙)` to the chart of `(R, σ ∘ μ₀)`. -/
theorem chart_action_flipHom :
    xStarR.chart cB ≫ (xStarR.action flipHom).hom = xStarR.chart ⟨baseR, 𝟙 baseR ≫ flipHom⟩ :=
  xStarR.chart_action flipHom cB

/-- The charts of `(R, 𝟙)` and `(R, σ ∘ μ₀)` of the rank-one `X*` differ: the action moves the
torus of `R` within `X*`. -/
theorem chart_flipHom_ne : xStarR.chart ⟨baseR, flipHom⟩ ≠ xStarR.chart cB := fun h =>
  xPositiveSpace_map_flipHom_ne_id (xStarR.map_eq_id_of_chart_eq flipHom h)

/-- The action is the only endomorphism of `X*` carrying each chart of `(α, f)` to that of
`(α, f ≫ σ ∘ μ₀)`. -/
theorem eq_action_flipHom (h : xStarR.toScheme ⟶ xStarR.toScheme)
    (hc : ∀ c : Σ α : (xPositiveSpace R).G, α ⟶ baseR,
      xStarR.chart c ≫ h = xStarR.chart ⟨c.1, c.2 ≫ flipHom⟩) :
    h = (xStarR.action flipHom).hom :=
  xStarR.eq_action_hom flipHom h hc

/-- Functoriality at the loop `σ ∘ μ₀` taken twice. -/
theorem action_flipHom_comp :
    (xStarR.action (flipHom ≫ flipHom)).hom =
      (xStarR.action flipHom).hom ≫ (xStarR.action flipHom).hom :=
  xStarR.action_comp flipHom flipHom

/-- The action of `σ ∘ μ₀` on the rank-one `X*` has order exactly two: it is not the identity,
its square is (functoriality at `(σ ∘ μ₀)² = 𝟙`). A reading in which loops did not act
would fail the first half. -/
theorem action_flipHom_order_two :
    (xStarR.action flipHom).hom ≠ 𝟙 _ ∧
      (xStarR.action flipHom).hom ≫ (xStarR.action flipHom).hom = 𝟙 _ :=
  ⟨action_flipHom_ne_id, (xStarR.action_comp _ _).symm.trans
    ((congrArg (fun k => (xStarR.action k).hom) flipHom_comp_flipHom).trans
      (congrArg Iso.hom xStarR.action_id))⟩

/-- The identity loop acts on the rank-one `X*` as the identity. -/
theorem action_id_rankOne : xStarR.action (𝟙 baseR) = Iso.refl _ :=
  xStarR.action_id

section UnderGlue

variable (glue : ∀ (X : PositiveSpace.{0}) (α₀ : X.G), X.GluedScheme α₀)

/-- Rank one: the term `xClusterSchemeOf glue R` is the standing rank-one gluing up to a unique
chart-compatible isomorphism (with any other term, through the comparison of gluings). -/
theorem xClusterSchemeOf_rankOne :
    ∃! h : GluedScheme.toScheme (xClusterSchemeOf glue R) ⟶ xStarR.toScheme,
      ∀ c, GluedScheme.chart (xClusterSchemeOf glue R) c ≫ h = xStarR.chart c :=
  xClusterSchemeOf_existsUnique glue R xStarR

/-- Rank one: the class of `σ ∘ μ₀` acts non-trivially on the term `xClusterSchemeOf glue R`
too: the action does not depend on the gluing chosen. -/
theorem xClusterSchemeOf_action_flipHom_ne_id :
    (GluedScheme.action (X := xPositiveSpace R) (xClusterSchemeOf glue R) flipHom).hom ≠ 𝟙 _ :=
  fun h => xPositiveSpace_map_flipHom_ne_id
    (GluedScheme.map_eq_id_of_action_hom_eq_id (xClusterSchemeOf glue R) flipHom h)

/-- On the `A₂` seed: the class `stepHom` of `σ₁₀ ∘ μ₁` acts on `X* = xClusterSchemeOf glue` with
exact order five (Corollary 2.18, pdf p. 24). -/
theorem a2_xStar_order_five :
    let G : (xPositiveSpace A2Pentagon.lattice).GluedScheme A2Pentagon.base :=
      xClusterSchemeOf glue A2Pentagon.lattice
    (G.action A2Pentagon.stepHom).hom ≠ 𝟙 _ ∧
      (G.action A2Pentagon.stepHom).hom ≫ (G.action A2Pentagon.stepHom).hom ≫
        (G.action A2Pentagon.stepHom).hom ≫ (G.action A2Pentagon.stepHom).hom ≫
        (G.action A2Pentagon.stepHom).hom = 𝟙 _ :=
  let h := A2Pentagon.xAction_stepHom_order_five (xClusterSchemeOf glue A2Pentagon.lattice)
  ⟨h.1, h.2.2.2.2⟩

/-- On the `A₂` seed: `stepHom` acts on `A* = aClusterSchemeOf glue` non-trivially, with fifth
power the identity (Proposition 1.8, pdf p. 9). -/
theorem a2_aStar_pentagon :
    let G : (aPositiveSpace A2Pentagon.lattice).GluedScheme A2Pentagon.base :=
      aClusterSchemeOf glue A2Pentagon.lattice
    (G.action A2Pentagon.stepHom).hom ≠ 𝟙 _ ∧
      (G.action A2Pentagon.stepHom).hom ≫ (G.action A2Pentagon.stepHom).hom ≫
        (G.action A2Pentagon.stepHom).hom ≫ (G.action A2Pentagon.stepHom).hom ≫
        (G.action A2Pentagon.stepHom).hom = 𝟙 _ :=
  A2Pentagon.aAction_stepHom (aClusterSchemeOf glue A2Pentagon.lattice)

/-- The A-term and the X-term are gluings of different positive spaces (`A_{|i|}`, `X_{|i|}`)
at the object of the seed: their types are `(aPositiveSpace s).GluedScheme _` and
`(xPositiveSpace s).GluedScheme _`. -/
example : (aPositiveSpace A2Pentagon.lattice).GluedScheme ⟨⟨⟨A2Pentagon.lattice⟩⟩, rfl⟩ :=
  aClusterSchemeOf glue A2Pentagon.lattice

end UnderGlue

end ClusterSchemeActionSanity
