import Canon.StandardForms.SkeinBaseChange.InducedMap
import Canon.StandardForms.SkeinBaseChange.Recolour.Sanity
import Canon.Skein.Module.RibbonCoefficients.Sanity
import Canon.Lemmas.FurtherNotions.Recolour.InducedMap

/-!
# Tests for the induced map of skein modules

* There is at most one induced map.
* The identity functor induces the identification `k ⊗ Sk = Sk`.
* The zero map is not induced where a class is not zero.
* On a manifold without points, or of a dimension other than three, every functor induces a
  bijective map.
* Extension of scalars induces a surjective map in every manifold.
* A pointed category with two twists, one of them not ribbon: the identity functor induces no map.
* The composite of two functors induces the composite of the maps.
-/

namespace StandardForms.SkeinBaseChange.InducedMapTests

open CategoryTheory MonoidalCategory TensorProduct RibbonSkein
open scoped Manifold ContDiff

universe u

variable {k : Type*} [CommRing k] {K : Type*} [CommRing K] [Algebra k K]
  {V : Type*} [Category V] [MonoidalCategory V] [RightRigidCategory V] [BraidedCategory V]
  [Preadditive V] [Linear k V] [MonoidalPreadditive V] [MonoidalLinear k V]
  {W : Type*} [Category W] [MonoidalCategory W] [RightRigidCategory W] [BraidedCategory W]
  [Preadditive W] [Linear K W] [MonoidalPreadditive W] [MonoidalLinear K W]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {o : Manifold.Orientation J M}

/-- At most one linear map is induced by a functor. -/
theorem isInducedMap_unique (Φ : V ⥤ W) [Φ.Monoidal] (θ : 𝟭 V ≅ 𝟭 V) (θ' : 𝟭 W ≅ 𝟭 W)
    {φ ψ : K ⊗[k] skeinModule k θ o →ₗ[K] skeinModule K θ' o}
    (hφ : IsInducedMap Φ θ θ' φ) (hψ : IsInducedMap Φ θ θ' ψ) : φ = ψ := by
  refine LinearMap.ext fun z => ?_
  have h : ∀ y : skeinModule k θ o, φ (1 ⊗ₜ y) = ψ (1 ⊗ₜ y) := by
    intro y
    have hy : y ∈ Submodule.span k (Set.range (skeinModule.mk k θ (o := o))) := by
      rw [skeinModule.span_range_mk]
      trivial
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨T, rfl⟩ := hy
      obtain ⟨T', hT⟩ := RecolourTests.exists_isRecolouring Φ T
      rw [hφ T T' hT, hψ T T' hT]
    | zero => simp
    | add y z _ _ hy hz => simp only [tmul_add, map_add, hy, hz]
    | smul c y _ hy =>
      rw [← smul_tmul, Algebra.smul_def, mul_one,
        show (algebraMap k K c) ⊗ₜ[k] y = algebraMap k K c • ((1 : K) ⊗ₜ[k] y) by
          rw [smul_tmul', smul_eq_mul, mul_one],
        map_smul, map_smul, hy]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    rw [show a ⊗ₜ[k] x = a • ((1 : K) ⊗ₜ[k] x) by rw [smul_tmul', smul_eq_mul, mul_one],
      map_smul, map_smul, h]
  | add z w hz hw => rw [map_add, map_add, hz, hw]

/-- The identity functor induces the identification of `k ⊗ Sk` with `Sk`, which sends
`a ⊗ [T]` to `a • [T]`. -/
theorem isInducedMap_id (θ : 𝟭 V ≅ 𝟭 V) :
    IsInducedMap (K := k) (𝟭 V) θ θ
      ((TensorProduct.lid k (skeinModule k θ o)).toLinearMap) := fun T T' h => by
  obtain rfl := (RecolourTests.isRecolouring_id_iff T T').1 h
  simp

/-- For a pointed category over `ℤ/2`, where the class of the empty graph is not zero, the zero
map is not induced by the identity functor. -/
theorem not_isInducedMap_zero {G : Type u} [AddCommGroup G] {b : TensorCat.Bicharacter G (ZMod 2)}
    (θ : 𝟭 (TensorCat.Pointed b) ≅ 𝟭 (TensorCat.Pointed b)) :
    ¬ IsInducedMap (o := o) (K := ZMod 2) (k := ZMod 2) (𝟭 (TensorCat.Pointed b)) θ θ 0 :=
  fun h => by
    obtain ⟨ψ, hψ⟩ := RibbonCoefficientsSanity.exists_linearMap_mk_void_eq_one θ o
    have h0 := h (RibbonGraphB.InManifold.void o) _
      ((RecolourTests.isRecolouring_id_iff _ _).2 rfl)
    rw [LinearMap.zero_apply] at h0
    rw [← h0, map_zero] at hψ
    exact zero_ne_one hψ

/-- On a manifold without points every monoidal functor and every extension of scalars induce a
map, and it is bijective: both modules are free on the class of the empty graph. -/
theorem exists_isInducedMap_of_isEmpty [IsEmpty M] (Φ : V ⥤ W) [Φ.Monoidal] (θ : 𝟭 V ≅ 𝟭 V)
    (θ' : 𝟭 W ≅ 𝟭 W) :
    ∃ φ : K ⊗[k] skeinModule k θ o →ₗ[K] skeinModule K θ' o,
      IsInducedMap Φ θ θ' φ ∧ Function.Bijective φ := by
  let e := skeinModule.equivOfIsEmpty k θ o
  let e' := skeinModule.equivOfIsEmpty K θ' o
  let f : K ⊗[k] skeinModule k θ o →ₗ[K] K ⊗[k] k := e.toLinearMap.baseChange K
  refine ⟨e'.symm.toLinearMap ∘ₗ (AlgebraTensorModule.rid k K K).toLinearMap ∘ₗ f,
    fun T T' _ => e'.injective ?_, ?_⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, f,
      LinearMap.baseChange_tmul]
    rw [skeinModule.equivOfIsEmpty_mk, skeinModule.equivOfIsEmpty_mk,
      AlgebraTensorModule.rid_tmul, one_smul]
  · exact e'.symm.bijective.comp ((AlgebraTensorModule.rid k K K).bijective.comp
      (LinearEquiv.baseChange k K _ _ e).bijective)

/-- **Example.** Where the dimension is not three, every monoidal functor and every extension of
scalars induce a map, and it is bijective: both modules are free on the class of the empty graph. -/
theorem exists_isInducedMap_of_finrank_ne (hE : Module.finrank ℝ E ≠ 3) (Φ : V ⥤ W) [Φ.Monoidal]
    (θ : 𝟭 V ≅ 𝟭 V) (θ' : 𝟭 W ≅ 𝟭 W) :
    ∃ φ : K ⊗[k] skeinModule k θ o →ₗ[K] skeinModule K θ' o,
      IsInducedMap Φ θ θ' φ ∧ Function.Bijective φ := by
  let e := skeinModule.equivOfFinrankNe k θ (o := o) hE
  let e' := skeinModule.equivOfFinrankNe K θ' (o := o) hE
  let f : K ⊗[k] skeinModule k θ o →ₗ[K] K ⊗[k] k := e.toLinearMap.baseChange K
  refine ⟨e'.symm.toLinearMap ∘ₗ (AlgebraTensorModule.rid k K K).toLinearMap ∘ₗ f,
    fun T T' _ => e'.injective ?_, ?_⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, f,
      LinearMap.baseChange_tmul]
    rw [skeinModule.equivOfFinrankNe_mk, skeinModule.equivOfFinrankNe_mk,
      AlgebraTensorModule.rid_tmul, one_smul]
  · exact e'.symm.bijective.comp ((AlgebraTensorModule.rid k K K).bijective.comp
      (LinearEquiv.baseChange k K _ _ e).bijective)

/-- **Example: extension of scalars.** Let `V` be a ribbon category linear over `K`, and so over
`k`, its scalars acting through `k → K`.  In every manifold the identity functor of `V` induces a
map from the skein module over `k`, with scalars extended to `K`, onto the one over `K`. -/
theorem exists_isInducedMap_restrictScalars [Linear K V] [MonoidalLinear K V]
    (h : ∀ (a : k) {X Y : V} (f : X ⟶ Y), algebraMap k K a • f = a • f) (θ : 𝟭 V ≅ 𝟭 V) :
    ∃ φ : K ⊗[k] skeinModule k θ o →ₗ[K] skeinModule K θ o,
      IsInducedMap (𝟭 V) θ θ φ ∧ Function.Surjective φ := by
  let _ : Module k (skeinModule K θ o) := Module.compHom _ (algebraMap k K)
  have _ : IsScalarTower k K (skeinModule K θ o) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let f : skeinModule k θ o →ₗ[k] skeinModule K θ o :=
    skeinModule.lift k θ (skeinModule.mk K θ) (fun _ _ => skeinModule.mk_eq_of_isotopic)
      fun n c T β X Y D ⟨h₁, h₂, h₃, h₄, h₅⟩ => by
        refine skeinModule.sum_smul_mk_eq_zero (c := fun i => algebraMap k K (c i)) (β := β)
          (D := D) ⟨h₁, h₂, h₃, h₄, ?_⟩
        simpa only [h] using h₅
  have hf (T : RibbonGraphB.InManifold V o) :
      f.liftBaseChange K (1 ⊗ₜ skeinModule.mk k θ T) = skeinModule.mk K θ T := by
    rw [LinearMap.liftBaseChange_tmul, one_smul]
    exact skeinModule.lift_mk _ _ _ T
  refine ⟨f.liftBaseChange K, fun T T' hT => ?_, LinearMap.range_eq_top.1 (top_unique ?_)⟩
  · obtain rfl := (RecolourTests.isRecolouring_id_iff T T').1 hT
    exact hf _
  · rw [← skeinModule.span_range_mk, Submodule.span_le]
    rintro _ ⟨T, rfl⟩
    exact ⟨_, hf T⟩

open TensorCat TensorCat.Pointed RibbonCoefficientsSanity RibbonGraphB in
/-- **The twist has to be kept.** For the trivial twist of the pointed category of the trivial
bicharacter on `ℤ` the unknot of space is the empty graph, for the twist with the scalars `2 ^ n` it
is no multiple of it. So the identity functor induces no map from the one to the other. -/
theorem not_isInducedMap_powTwist
    (φ : ℚ ⊗[ℚ] skeinModule ℚ (autOfUnits (b := trivialBicharacter ℚ ℤ) fun _ => 1)
      spaceManifoldOrientation →ₗ[ℚ] skeinModule ℚ powTwist spaceManifoldOrientation) :
    ¬ IsInducedMap (𝟭 _) (autOfUnits fun _ => 1) powTwist φ := fun h => by
  have hr : IsRibbon (autOfUnits (b := trivialBicharacter ℚ ℤ) fun _ => 1) :=
    (isRibbon_autOfUnits_iff _).2 ⟨(isTwist_autOfUnits_iff _).2 fun _ _ => by
      simp [trivialBicharacter], fun _ => rfl⟩
  have h1 := mk_unknot (k := ℚ) hr ⟨1⟩ 1 (hom_ext (by
    rw [eval_unknotDiagram]
    change (1 : ℚ) * (1 * (1 * 1)) = 1 * 1
    norm_num))
  have hu := h _ _ ((RecolourTests.isRecolouring_id_iff (unknot ⟨1⟩) _).2 rfl)
  rw [h1, one_smul, h _ _ ((RecolourTests.isRecolouring_id_iff emptyGraph _).2 rfl)] at hu
  exact mk_unknot_powTwist_ne 1 (hu.symm.trans (one_smul _ _).symm)

/-- **Composition.** If `Φ` and `Ψ` induce `φ` and `ψ`, then `Φ ⋙ Ψ` induces the composite of the
two, with the scalars extended in two steps. -/
theorem isInducedMap_comp {L : Type*} [CommRing L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] {U : Type*} [Category U] [MonoidalCategory U] [RightRigidCategory U]
    [BraidedCategory U] [Preadditive U] [Linear L U] [MonoidalPreadditive U] [MonoidalLinear L U]
    {Φ : V ⥤ W} [Φ.Monoidal] {Ψ : W ⥤ U} [Ψ.Monoidal] {θ : 𝟭 V ≅ 𝟭 V} {θ' : 𝟭 W ≅ 𝟭 W}
    {θ'' : 𝟭 U ≅ 𝟭 U} {φ : K ⊗[k] skeinModule k θ o →ₗ[K] skeinModule K θ' o}
    {ψ : L ⊗[K] skeinModule K θ' o →ₗ[L] skeinModule L θ'' o}
    (hφ : IsInducedMap Φ θ θ' φ) (hψ : IsInducedMap Ψ θ' θ'' ψ) :
    IsInducedMap (Φ ⋙ Ψ) θ θ'' (ψ ∘ₗ φ.baseChange L ∘ₗ
      (AlgebraTensorModule.cancelBaseChange k K L L (skeinModule k θ o)).symm.toLinearMap) :=
  FurtherNotions.Recolour.isInducedMap_comp hφ hψ

end StandardForms.SkeinBaseChange.InducedMapTests
