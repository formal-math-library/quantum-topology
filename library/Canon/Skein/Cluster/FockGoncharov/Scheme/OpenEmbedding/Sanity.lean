import Canon.Skein.Cluster.FockGoncharov.Scheme.OpenEmbedding

noncomputable section

namespace SchemeOpenEmbeddingSanity

open CategoryTheory AlgebraicGeometry

/-- The ring `ℤ[x^±] = ℤ[ℤ]` of Laurent polynomials with integer coefficients. -/
abbrev LaurentZ : Type := AddMonoidAlgebra ℤ ℤ

/-- The rank-one positive torus `𝔾_m`, of character lattice `ℤ`. -/
abbrev gmTorus : PositiveTorus where
  Λ := ℤ

/-- The tautological positive space of `𝔾_m` over the one-object groupoid (trivial fundamental
group, one chart). -/
abbrev gmSpace : PositiveSpace.{0} :=
  PositiveSpace.tautological (SingleObj PUnit.{1}) gmTorus

/-- The one object of the coordinate groupoid of `gmSpace`. -/
abbrev base : gmSpace.G := SingleObj.star PUnit.{1}

/-- `K(H)` is the fraction field of `ℤ[x^±]` (the function field of an affine integral scheme). -/
instance : IsFractionRing LaurentZ (torusScheme ℤ ℤ).functionField :=
  functionField_isFractionRing_of_affine (.of LaurentZ)

/-- The scheme `Z = Spec K(H)` of the function field of the chart `H = Spec ℤ[x^±]`. -/
abbrev genericScheme : Scheme.{0} := Spec (torusScheme ℤ ℤ).functionField

/-- The morphism `Spec K(H) ⟶ H` of the inclusion `ℤ[x^±] → K(H)`. -/
abbrev genericMap : genericScheme ⟶ torusScheme ℤ ℤ :=
  Spec.map (CommRingCat.ofHom (algebraMap LaurentZ (torusScheme ℤ ℤ).functionField))

/-- `Spec K(H) ⟶ H` is flat: `K(H)` is a localisation of `ℤ[x^±]`. -/
instance flat_genericMap : Flat genericMap :=
  Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat _ (nonZeroDivisors LaurentZ)))

/-- `Spec K(H) ⟶ H` is a monomorphism: `ℤ[x^±] → K(H)` is an epimorphism of rings. -/
instance mono_genericMap : Mono genericMap :=
  @Spec.map_mono_of_epi _ _ _
    (IsLocalization.epi (nonZeroDivisors LaurentZ) (torusScheme ℤ ℤ).functionField)

/-- The family `Spec K(H) ⟶ H`, one morphism for each chart `c` of `gmSpace`. -/
abbrev genericFamily :
    ∀ c : Σ α : gmSpace.G, α ⟶ base, genericScheme ⟶ torusScheme ℤ (gmSpace.ψ.obj c.1).Λ :=
  fun _ => genericMap

/-- Each member of `genericFamily` is flat. -/
instance flat_genericFamily (c : Σ α : gmSpace.G, α ⟶ base) : Flat (genericFamily c) :=
  flat_genericMap

/-- Each member of `genericFamily` is a monomorphism. -/
instance mono_genericFamily (c : Σ α : gmSpace.G, α ⟶ base) : Mono (genericFamily c) :=
  mono_genericMap

/-- The family `𝟙 H`, one morphism for each chart `c` of `gmSpace`. -/
abbrev idFamily :
    ∀ c : Σ α : gmSpace.G, α ⟶ base, torusScheme ℤ ℤ ⟶ torusScheme ℤ (gmSpace.ψ.obj c.1).Λ :=
  fun _ => 𝟙 (torusScheme ℤ ℤ)

/-- Each member of `idFamily` is an open immersion. -/
instance isOpenImmersion_idFamily (c : Σ α : gmSpace.G, α ⟶ base) :
    IsOpenImmersion (idFamily c) :=
  inferInstanceAs (IsOpenImmersion (𝟙 (torusScheme ℤ ℤ)))

/-- Every point of the image of `Spec K(H) ⟶ H` is the generic point `(0)` of `H`. -/
theorem asIdeal_eq_bot_of_mem_range (y : torusScheme ℤ ℤ) (hy : y ∈ Set.range genericMap) :
    (y : PrimeSpectrum LaurentZ).asIdeal = ⊥ := by
  obtain ⟨x, rfl⟩ := hy
  let x' : PrimeSpectrum (torusScheme ℤ ℤ).functionField := x
  have hx' : x'.asIdeal = ⊥ := @Ideal.eq_bot_of_prime _ _ x'.asIdeal x'.isPrime
  change Ideal.comap (algebraMap LaurentZ (torusScheme ℤ ℤ).functionField) x'.asIdeal = ⊥
  rw [hx', ← RingHom.ker_eq_comap_bot]
  exact (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective _ _)

/-- Not an open embedding: `Spec K(H) ⟶ H` is not an open immersion, since its image is the
generic point alone, and every non-empty basic open `D(r)` of `H = Spec ℤ[x^±]` holds a non-zero
prime. -/
theorem not_isOpenImmersion_genericMap : ¬ IsOpenImmersion genericMap := by
  intro h
  have hU := IsOpenImmersion.isOpen_range genericMap
  have hx : genericMap (genericPoint genericScheme) ∈ Set.range genericMap := ⟨_, rfl⟩
  obtain ⟨_, ⟨r, rfl⟩, hxr, hrU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx hU
  have hr : r ≠ 0 := by
    rintro rfl
    exact (PrimeSpectrum.mem_basicOpen _ _).mp hxr (Ideal.zero_mem _)
  obtain ⟨q, hq, hrq⟩ := latticeTorus.exists_prime_ne_bot_not_mem r hr
  exact hq (asIdeal_eq_bot_of_mem_range q (hrU ((PrimeSpectrum.mem_basicOpen _ _).mpr hrq)))

/-- The family `Spec K(H) ⟶ H`, one for each chart, satisfies the standing predicate
`IsCompatibleEmbedding` (the only transition is the identity). -/
theorem isCompatibleEmbedding_genericFamily :
    gmSpace.IsCompatibleEmbedding (α₀ := base) genericFamily :=
  fun _ _ F => congrArg genericMap.flatFunctionFieldPullback.hom
    ((latticeTorus.functionFieldEquiv ℤ).symm_apply_apply F).symm

/-- Separation: a family that satisfies `IsCompatibleEmbedding` and whose members are not open
immersions, so it fails the printed clause ⸢regular open embedding⸣. -/
theorem isCompatibleEmbedding_and_not_isOpenImmersion :
    gmSpace.IsCompatibleEmbedding (α₀ := base) genericFamily ∧
      ∀ c, ¬ IsOpenImmersion (genericFamily c) :=
  ⟨isCompatibleEmbedding_genericFamily, fun _ => not_isOpenImmersion_genericMap⟩

/-- The family `𝟙 H` of open embeddings meets the printed equation on function fields, hence, by
`PositiveSpace.isCompatibleEmbedding_iff_of_isOpenImmersion`, the standing predicate. -/
theorem isCompatibleEmbedding_idFamily :
    gmSpace.IsCompatibleEmbedding (α₀ := base) idFamily :=
  (PositiveSpace.isCompatibleEmbedding_iff_of_isOpenImmersion gmSpace idFamily).mpr
    fun _ _ F => congrArg (Scheme.Hom.functionFieldPullback (𝟙 (torusScheme ℤ ℤ))).hom
      ((latticeTorus.functionFieldEquiv ℤ).symm_apply_apply F).symm

/-- The chart isomorphisms are related by the transitions, at every positive space:
`σ_d⁻¹ ∘ σ_c` is the transition `ψ_{f_d ≫ f_c⁻¹}` read on `K(Spec ℤ[Λ])`. A reading with the
pullback of `ψ_f` in place of its inverse fails this. -/
theorem chartFunctionFieldEquiv_symm_apply (X : PositiveSpace.{0}) (α₀ : X.G)
    (c d : Σ α : X.G, α ⟶ α₀) (F : (torusScheme ℤ (X.ψ.obj c.1).Λ).functionField) :
    (X.chartFunctionFieldEquiv α₀ d).symm (X.chartFunctionFieldEquiv α₀ c F) =
      (latticeTorus.functionFieldEquiv _).symm
        ((X.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback (latticeTorus.functionFieldEquiv _ F)) := by
  apply (X.chartFunctionFieldEquiv α₀ d).injective
  rw [RingEquiv.apply_symm_apply]
  change _ = (latticeTorus.functionFieldEquiv _).symm ((X.ψ.map d.2).pullback.symm
    (latticeTorus.functionFieldEquiv _ ((latticeTorus.functionFieldEquiv _).symm
      ((X.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback (latticeTorus.functionFieldEquiv _ F)))))
  rw [RingEquiv.apply_symm_apply, X.ψ.map_comp]
  change _ = (latticeTorus.functionFieldEquiv _).symm ((X.ψ.map d.2).pullback.symm
    ((X.ψ.map d.2).pullback ((X.ψ.map (Groupoid.inv c.2)).pullback
      (latticeTorus.functionFieldEquiv _ F))))
  rw [RingEquiv.symm_apply_apply, Groupoid.inv_eq_inv, Functor.map_inv, ← Groupoid.inv_eq_inv]
  rfl

/-- At the base chart `(α₀, 𝟙)` the chart isomorphism is the identity of `K(H_α₀)`. -/
theorem chartFunctionFieldEquiv_base (X : PositiveSpace.{0}) (α₀ : X.G)
    (F : (torusScheme ℤ (X.ψ.obj α₀).Λ).functionField) :
    X.chartFunctionFieldEquiv α₀ ⟨α₀, 𝟙 α₀⟩ F = F := by
  change (latticeTorus.functionFieldEquiv _).symm ((X.ψ.map (𝟙 α₀)).pullback.symm
    (latticeTorus.functionFieldEquiv _ F)) = F
  rw [X.ψ.map_id]
  exact (latticeTorus.functionFieldEquiv _).symm_apply_apply F

/-- At `gmSpace`, the module's `Spec K(H_α₀) ⟶ H_α` is `genericMap`, the morphism of the inclusion
`ℤ[x^±] → K(H)`. -/
theorem genericEmbedding_gmSpace (c : Σ α : gmSpace.G, α ⟶ base) :
    gmSpace.genericEmbedding base c = genericMap := by
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r => ?_))
  exact (latticeTorus.functionFieldEquiv ℤ).symm_apply_apply _

/-- At `gmSpace`, the module's general theorems give again the separation: the family is compatible
and no member is an open immersion. -/
theorem gmSpace_genericEmbedding_separates :
    @PositiveSpace.IsCompatibleEmbedding gmSpace base _ _ (gmSpace.genericEmbedding base)
        (gmSpace.flat_genericEmbedding base) (gmSpace.mono_genericEmbedding base) ∧
      ∀ c, ¬ IsOpenImmersion (gmSpace.genericEmbedding base c) :=
  ⟨gmSpace.isCompatibleEmbedding_genericEmbedding base,
    gmSpace.not_isOpenImmersion_genericEmbedding base⟩

namespace InvModel

/-- The chaotic groupoid on `α`: exactly one morphism between any two objects. -/
def Chaotic (α : Type) : Type := α

/-- The groupoid structure of `Chaotic α`. -/
instance (α : Type) : Groupoid (Chaotic α) where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv _ := ()
  inv_comp _ := rfl
  comp_inv _ := rfl

/-- An element of `α` as an object of `Chaotic α`. -/
def Chaotic.of {α : Type} (a : α) : Chaotic α := a

/-- The unique morphism `a ⟶ b` of `Chaotic α`. -/
def Chaotic.hom {α : Type} (a b : Chaotic α) : a ⟶ b := ()

/-- A chaotic groupoid on a non-empty type is connected. -/
instance (α : Type) [Nonempty α] : IsConnected (Chaotic α) :=
  IsConnected.of_induct (j₀ := Chaotic.of (Classical.arbitrary α)) fun _ h0 h j =>
    (h (Chaotic.hom _ j)).1 h0

/-- `𝔾_m` as an object of the groupoid of positive birational isomorphisms. -/
abbrev gmB : PositiveTorus.Birational := gmTorus

/-- The inversion `x ↦ x⁻¹` of `𝔾_m` (`X^v ↦ X^{-v}`). -/
def gmInversion : gmB ⟶ gmB :=
  PositiveTorus.monomialIso (H₁ := gmTorus) (H₂ := gmTorus) (AddEquiv.neg ℤ)

/-- The inversion of `𝔾_m` is an involution on function fields. -/
theorem gmInversion_pullback_pullback (F : (torusScheme ℚ ℤ).functionField) :
    gmInversion.pullback (gmInversion.pullback F) = F := by
  change latticeTorus.monomialPullback (AddEquiv.neg ℤ)
    (latticeTorus.monomialPullback (AddEquiv.neg ℤ) F) = F
  rw [← RingEquiv.trans_apply, latticeTorus.monomialPullback,
    ← IsFractionRing.ringEquivOfRingEquiv_comp]
  have h : (AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.neg ℤ)).toRingEquiv.trans
      (AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.neg ℤ)).toRingEquiv = RingEquiv.refl _ := by
    ext x : 1
    exact (AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.neg ℤ)).symm_apply_apply x
  rw [h, IsFractionRing.ringEquivOfRingEquiv_refl]
  rfl

/-- The transitions: `𝟙` within a chart, else the inversion. -/
def transition : (a b : Bool) → (gmB ⟶ gmB)
  | true, true => 𝟙 gmB
  | false, false => 𝟙 gmB
  | _, _ => gmInversion

/-- The transitions compose. -/
theorem transition_comp (a b c : Bool) :
    transition a b ≫ transition b c = transition a c := by
  refine PositiveBirationalIso.ext (RingEquiv.ext fun F => ?_)
  cases a <;> cases b <;> cases c
  all_goals
    try exact gmInversion_pullback_pullback F
  all_goals rfl

/-- Two charts `𝔾_m` related by the inversion `x ↦ x⁻¹`. -/
def invSpace : PositiveSpace.{0} where
  G := Chaotic Bool
  ψ :=
    { obj := fun _ => gmB
      map := fun {a b} _ => transition a b
      map_id := by rintro (_ | _) <;> rfl
      map_comp := fun {a b c} _ _ => (transition_comp a b c).symm }

/-- The base chart `false`. -/
abbrev invBase : invSpace.G := Chaotic.of false

/-- The other chart `true`, with its morphism to the base chart. -/
abbrev otherChart : Σ α : invSpace.G, α ⟶ invBase := ⟨Chaotic.of true, Chaotic.hom _ _⟩

/-- The base chart `false`, with its morphism to itself. -/
abbrev baseChart : Σ α : invSpace.G, α ⟶ invBase := ⟨Chaotic.of false, Chaotic.hom _ _⟩

/-- `K(Spec ℤ[ℤ]) ≃ ℚ(x)` is the identity on Laurent polynomials with integer coefficients. -/
theorem functionFieldEquiv_algebraMap (r : LaurentZ) :
    latticeTorus.functionFieldEquiv ℤ (algebraMap LaurentZ (torusScheme ℤ ℤ).functionField r) =
      algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
        (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) r) := by
  let _ : Algebra LaurentZ (torusScheme ℚ ℤ).functionField :=
    ((algebraMap (AddMonoidAlgebra ℚ ℤ) _).comp
      (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ))).toAlgebra
  unfold latticeTorus.functionFieldEquiv
  exact AlgEquiv.commutes _ r

/-- A value computed: the chart isomorphism `K(H_true) ≃ K(H_false)` sends the coordinate `x` to
`x⁻¹` (the transition enters; the identity would send `x` to `x`). -/
theorem chartFunctionFieldEquiv_otherChart_x :
    invSpace.chartFunctionFieldEquiv invBase otherChart
        (algebraMap LaurentZ (torusScheme ℤ ℤ).functionField (AddMonoidAlgebra.single 1 1)) =
      algebraMap LaurentZ (torusScheme ℤ ℤ).functionField (AddMonoidAlgebra.single (-1) 1) := by
  change (latticeTorus.functionFieldEquiv ℤ).symm (gmInversion.pullback.symm
    (latticeTorus.functionFieldEquiv ℤ (algebraMap _ _ (AddMonoidAlgebra.single 1 1)))) = _
  rw [RingEquiv.symm_apply_eq, functionFieldEquiv_algebraMap, functionFieldEquiv_algebraMap,
    RingEquiv.symm_apply_eq]
  change _ = latticeTorus.monomialPullback (AddEquiv.neg ℤ) _
  rw [latticeTorus.monomialPullback_algebraMap]
  congr 1
  rw [AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.map_single, AddMonoidAlgebra.map_single,
    AddMonoidAlgebra.domCongr_single]
  exact congrArg₂ _ (neg_neg (1 : ℤ)).symm rfl

/-- The transitions enter the family: the morphisms `Spec K(H) ⟶ H` at the two charts differ
(the coordinate `x` pulls back to `x⁻¹` at one chart, to `x` at the other). -/
theorem genericEmbedding_otherChart_ne_baseChart :
    invSpace.genericEmbedding invBase otherChart ≠
      invSpace.genericEmbedding invBase baseChart := by
  intro h
  have h1 := congrArg (fun φ => φ.hom (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ)))
    (Spec.map_injective h)
  change invSpace.chartFunctionFieldEquiv invBase otherChart
      (algebraMap LaurentZ (torusScheme ℤ ℤ).functionField (AddMonoidAlgebra.single 1 1)) =
    invSpace.chartFunctionFieldEquiv invBase baseChart
      (algebraMap LaurentZ (torusScheme ℤ ℤ).functionField (AddMonoidAlgebra.single 1 1)) at h1
  have h2 : invSpace.chartFunctionFieldEquiv invBase baseChart
      (algebraMap LaurentZ (torusScheme ℤ ℤ).functionField (AddMonoidAlgebra.single 1 1)) =
      algebraMap LaurentZ (torusScheme ℤ ℤ).functionField (AddMonoidAlgebra.single 1 1) :=
    (latticeTorus.functionFieldEquiv ℤ).symm_apply_apply _
  rw [chartFunctionFieldEquiv_otherChart_x, h2] at h1
  have h3 := IsFractionRing.injective LaurentZ (torusScheme ℤ ℤ).functionField h1
  have h4 := AddMonoidAlgebra.single_left_injective (one_ne_zero (α := ℤ)) h3
  exact absurd h4 (by decide)

/-- At the two-chart model, with a non-identity transition, the module's family is compatible and no
member is an open immersion. -/
theorem invSpace_genericEmbedding_separates :
    @PositiveSpace.IsCompatibleEmbedding invSpace invBase _ _ (invSpace.genericEmbedding invBase)
        (invSpace.flat_genericEmbedding invBase) (invSpace.mono_genericEmbedding invBase) ∧
      ∀ c, ¬ IsOpenImmersion (invSpace.genericEmbedding invBase c) :=
  ⟨invSpace.isCompatibleEmbedding_genericEmbedding invBase,
    invSpace.not_isOpenImmersion_genericEmbedding invBase⟩

end InvModel

end SchemeOpenEmbeddingSanity
