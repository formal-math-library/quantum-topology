import Canon.Bordism.CircleCategory
import Canon.CategoryTheory.Bicategory.Linear.ClosedValue.Sanity
import Canon.CategoryTheory.Bicategory.Linear.PseudomonoidCategory.Sanity
import Canon.Lemmas.Bordism.TorusSum
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.Links3.Bordism.ClosedTwoBordism
import Canon.Lemmas.Manifold.Orientation.CircleProdSphere
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.SphereNeg
import Canon.Lemmas.ShortProofs.TuraevViro.ConstantTheory.UnitSimples
import Canon.Lemmas.ShortProofs.TuraevViro.ConstantTheory.VectorSpaces
import Canon.Lemmas.TensorCat.Conformed
import Canon.Lemmas.TensorCat.FusionCoeffValues
import Canon.Lemmas.TensorCat.UnitFactor.SimpleUnit
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.FurtherNotions.CirclePseudomonoid.Sanity
import Canon.ReshetikhinTuraev.ExtendedTheory
import Canon.ReshetikhinTuraev.Invariant.Sanity
import Canon.ReshetikhinTuraev.StateSpace.Sanity
import Canon.TensorCat.GaussSum.Sanity
import Canon.TensorCat.ToricCode.Sanity

/-!
# Tests for the oriented extended Reshetikhin–Turaev theory

* The category is the braided category of the circle, its twist is balanced, and the theory
  determines it up to ribbon equivalence.
* A scalar twist other than the identity is not that of a theory, a category that is not modular
  has none, and `D` is a square root of the dimension equal to the Gauss sum, so determined.
* The vectors of the sphere form a line, those of the torus have as dimension the number of
  simple objects, and those of a closed surface of genus `g` have the dimension of the state
  space.
* The number of a connected closed 3-manifold is the surgery invariant of the manifold with the
  opposite orientation: `D⁻¹` for the 3-sphere and `1` for `S¹ × S²`.
* The semion category is modular with the Gauss sums `1 + i` and `1 - i`, so it has an anomaly and
  no oriented theory, whichever square root of its dimension is chosen.
* The constant theory has the state spaces and the closed values of the category of vector spaces,
  and neither the circle category nor the state spaces of the toric code.
-/

namespace ReshetikhinTuraev.ExtendedTheorySanity

open CategoryTheory Bicategory MonoidalCategory BordismB
open scoped Manifold ContDiff

universe w v u v' u'

section

variable {k : Type w} [Field k]
  {V : FinSemisimpleLinCat.DeligneSymMonBicat.{w, v', u'} k}
  {Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}
  {A : Type u'} [Category.{v'} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A] [RightRigidCategory A] {θ : 𝟭 A ≅ 𝟭 A} {D : k}
  {P : BalancedPseudomonoid (BordismBicat 1)}

/-! ### The circle -/

/-- The category of the theory is the braided category of the circle. -/
theorem isBraidedCircleCategory (hP : FurtherNotions.IsCirclePseudomonoid P)
    (h : IsExtendedTheory A θ D Z) : BordismBicat.IsBraidedCircleCategory V Z A := by
  obtain ⟨-, E, -, -, hE, -⟩ := h.2.1.2 P hP
  exact ⟨P, E, FurtherNotions.isCirclePseudomonoid_iff.1 hP, hE⟩

/-- The twist of the theory is balanced. -/
theorem twist_tensor (hP : FurtherNotions.IsCirclePseudomonoid P)
    (h : IsExtendedTheory A θ D Z) (X Y : A) :
    θ.hom.app (X ⊗ Y) = (β_ X Y).hom ≫ (β_ Y X).hom ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y) :=
  FinSemisimpleLinCat.PseudomonoidCategorySanity.app_tensor_of_isBalancedCategoryOfImage V
    (h.2.1.2 P hP) X Y

omit [RightRigidCategory A] in
/-- Multiplication by a scalar other than one is not the twist of the circle category. -/
theorem not_hasCircleCategory_smulAut [MonoidalPreadditive A] [MonoidalLinear k A]
    (h1 : 𝟙 (𝟙_ A) ≠ 0) {u : kˣ} (hu : u ≠ 1) :
    ¬ HasCircleCategory A (TensorCat.smulAut k A u) Z := fun ⟨⟨P, hP⟩, h⟩ =>
  FinSemisimpleLinCat.PseudomonoidCategorySanity.not_isBalancedCategoryOfImage_smulAut V h1 hu
    (h P hP)

/-- Two categories with the same theory are ribbon equivalent. -/
theorem isRibbonEquivalent {A' : Type u'} [Category.{v'} A'] [Preadditive A'] [Linear k A']
    [MonoidalCategory A'] [BraidedCategory A'] [RightRigidCategory A'] {θ' : 𝟭 A' ≅ 𝟭 A'}
    {D' : k} (hP : FurtherNotions.IsCirclePseudomonoid P) (h : IsExtendedTheory A θ D Z)
    (h' : IsExtendedTheory A' θ' D' Z) : TensorCat.IsRibbonEquivalent k θ' θ :=
  FinSemisimpleLinCat.PseudomonoidCategorySanity.isRibbonEquivalent_of_isBalancedCategoryOfImage V
    h'.1.1.1.2 (h.2.1.2 P hP) (h'.2.1.2 P hP)

/-! ### The anomaly -/

/-- A category that is not modular has no theory. -/
theorem not_isExtendedTheory_of_not_isModular (hA : ¬ TensorCat.IsModular k θ) :
    ¬ IsExtendedTheory A θ D Z :=
  fun h => hA h.1.1

/-- A root of another number than the dimension gives no theory. -/
theorem not_isExtendedTheory_of_sq_ne (hD : D ^ 2 ≠ TensorCat.premodularDim k θ) :
    ¬ IsExtendedTheory A θ D Z :=
  fun h => hD h.1.2.1

/-- A category with a Gauss sum that is not the chosen root has no theory for this root. -/
theorem not_isExtendedTheory_of_gaussSum_ne {s : ℤˣ} (hD : TensorCat.gaussSum k θ s ≠ D) :
    ¬ IsExtendedTheory A θ D Z :=
  fun h => hD (h.1.2.2 s)

/-- The root of a theory is determined. -/
theorem root_eq {D' : k} (h : IsExtendedTheory A θ D Z)
    (h' : IsExtendedTheory A θ D' Z) : D = D' :=
  (h.1.2.2 1).symm.trans (h'.1.2.2 1)

/-! ### Surfaces -/

/-- The vectors of a connected closed surface of genus `g` have the dimension of the state space
of genus `g`. -/
theorem finrank_surface [Limits.HasFiniteBiproducts A] [Finite (TensorCat.SimpleClass A)]
    (h : IsExtendedTheory A θ D Z)
    (f : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)) {g : ℕ}
    (hf : Surface.IsOfType f.carrier g 0 0) :
    Module.finrank k (emptyGenerator Z ⟶ surfaceImage Z f) =
      Module.finrank k (stateSpace k A g) := by
  obtain ⟨_, _, hs⟩ := h.2.2.1
  obtain ⟨e⟩ := hs f g hf
  exact e.finrank_eq

/-- The theory gives the sphere a line. -/
theorem finrank_sphere (h : IsExtendedTheory A θ D Z) :
    Module.finrank k (emptyGenerator Z ⟶ surfaceImage Z (sphere 1)) = 1 := by
  obtain ⟨_, _, -⟩ := h.2.2.1
  have := h.1.1.1.1
  rw [finrank_surface h (sphere 1) (g := 0) (Surface.isOfType_of_homeomorph_standard
    (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm))]
  exact finrank_stateSpace_zero

/-- The theory gives the torus a space whose dimension is the number of simple objects of `A`. -/
theorem finrank_torus [IsAlgClosed k] (h : IsExtendedTheory A θ D Z) :
    Module.finrank k (emptyGenerator Z ⟶ surfaceImage Z CircleWitness.torusBordism) =
      TensorCat.rank A := by
  obtain ⟨_, _, -⟩ := h.2.2.1
  have := h.1.1.1.1
  rw [finrank_surface h CircleWitness.torusBordism (g := 1) Surface.isOfType_torusOverHalfSpace]
  exact finrank_stateSpace_one

/-! ### Closed 3-manifolds -/

section Closed

variable {W : TwoBordism (cylinder (ClosedOrientedManifold.empty 1))
    (cylinder (ClosedOrientedManifold.empty 1))}

/-- The number of a connected closed 3-manifold `X` is the surgery invariant of `-X`. -/
theorem isClosedValue_of_isInvariant (h : HasSurgeryValues θ D Z) {E H X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [ConnectedSpace X]
    {o : Manifold.Orientation I X} (hW : Published3.IsClosedTwoBordism W o) {z : k}
    (hz : IsInvariant k θ D X (-o) z) :
    FinSemisimpleLinCat.IsClosedValue Z.toPseudofunctor (TwoBordism.Class.mk W) z := by
  obtain ⟨-, -, ψ, hψ⟩ := hW
  have : ConnectedSpace W.carrier := ψ.symm.surjective.connectedSpace ψ.symm.continuous
  exact h _ W rfl this z (hz.of_diffeomorphic
    ⟨ψ.symm, Manifold.Orientation.preserves_neg_neg_iff.2 hψ.diffeomorph_symm⟩ (by simp))

/-- The number of the 3-sphere is `D⁻¹`. -/
theorem isClosedValue_sphere [IsAlgClosed k] (h : IsExtendedTheory A θ D Z)
    (hW : Published3.IsClosedTwoBordism W (Manifold.sphereOrientation 3)) :
    FinSemisimpleLinCat.IsClosedValue Z.toPseudofunctor (TwoBordism.Class.mk W) D⁻¹ := by
  have := h.1.1.1.1
  have := connectedSpace_sphere_three
  exact isClosedValue_of_isInvariant h.2.2.2 hW
    ((isInvariant_sphere k θ D h.1.1 isSimpleObject_of_simple_of_isAlgClosed
      h.1.2.1).of_diffeomorphic (Manifold.Orientation.diffeomorphic_neg_sphere (by norm_num) _)
        (by simp))

/-- The number of `S¹ × S²` is `1`. -/
theorem isClosedValue_circle_prod_sphere [IsAlgClosed k] (h : IsExtendedTheory A θ D Z)
    {o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hW : Published3.IsClosedTwoBordism W o) :
    FinSemisimpleLinCat.IsClosedValue Z.toPseudofunctor (TwoBordism.Class.mk W) 1 := by
  have := h.1.1.1.1
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    refine Subtype.connectedSpace (isConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hD : D ≠ 0 := fun h0 => premodularDim_ne_zero_of_isModular k h.1.1 (by
    rw [← h.1.2.1, h0, zero_pow two_ne_zero])
  exact isClosedValue_of_isInvariant h.2.2.2 hW (isInvariant_circle_prod_sphere k θ D h.1.1
    isSimpleObject_of_simple_of_isAlgClosed h.1.2.1 hD _)

/-- The surgery formula gives a connected closed 3-manifold one number, whichever surgery it is
computed with, and diffeomorphic manifolds the same one: the number of the theory. -/
theorem invariant_unique (h : IsExtendedTheory A θ D Z)
    {W' : TwoBordism (cylinder (ClosedOrientedManifold.empty 1))
    (cylinder (ClosedOrientedManifold.empty 1))}
    (hW : TwoBordism.Class.mk W = TwoBordism.Class.mk W') [ConnectedSpace W.carrier]
    [ConnectedSpace W'.carrier] {z z' : k} (hz : IsInvariant k θ D W.carrier (-W.orientation) z)
    (hz' : IsInvariant k θ D W'.carrier (-W'.orientation) z') : z = z' :=
  (FinSemisimpleLinCat.existsUnique_isClosedValue_unit V Z _).unique
    (h.2.2.2 _ W hW inferInstance z hz) (h.2.2.2 _ W' rfl inferInstance z' hz')

end Closed

end

/-! ### The semion, a modular category with an anomaly -/

open TensorCat (VecG) in
/-- The two Gauss sums of the semion category are `1 + i` and `1 - i`. -/
theorem gaussSum_semion :
    TensorCat.gaussSum ℂ (VecG.twist VecG.semion) 1 = 1 + Complex.I ∧
      TensorCat.gaussSum ℂ (VecG.twist VecG.semion) (-1) = 1 - Complex.I := by
  have hu : (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, VecG.genTwo} := by decide
  have hs (s : ℤˣ) := (TensorCat.GaussSumSanity.gaussSum_vecG VecG.semion s).2
  simp [hs, hu, Finset.sum_pair VecG.one_ne_genTwo, VecG.semion_braid, VecG.one_ne_genTwo,
    VecG.imagUnit, sub_eq_add_neg]

open TensorCat (VecG) in
/-- **Non-example.** The semion category is modular, but no homomorphism is its oriented theory,
for neither square root of its dimension. -/
theorem isModular_semion_and_not_isExtendedTheory :
    TensorCat.IsModular ℂ (VecG.twist VecG.semion) ∧
      ∀ (V : FinSemisimpleLinCat.DeligneSymMonBicat ℂ)
        (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat) (D : ℂ),
        ¬ IsExtendedTheory _ (VecG.twist VecG.semion) D Z := by
  refine ⟨VecG.isModular_semion, fun V Z D h => ?_⟩
  have h1 := (gaussSum_semion.1.symm.trans (h.1.2.2 1)).trans
    ((h.1.2.2 (-1)).symm.trans gaussSum_semion.2)
  have h2 := congrArg Complex.im h1
  norm_num at h2

/-! ### The toric code, the Drinfeld centre of `Vec_{ℤ/2}` -/

/-- The centre of the category of `ℤ/2`-graded vector spaces: the toric code. -/
abbrev ToricCentre :=
  TensorCat.DrinfeldCenter
    (TensorCat.VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))

/-- The twist of the toric code. -/
noncomputable abbrev toricTwist : 𝟭 ToricCentre ≅ 𝟭 ToricCentre :=
  TensorCat.pivotalTwist ToricCentre PivotalCategoryB.pivotalIso
    PivotalCategoryB.pivotalIso_naturality

/-- The toric code is anomaly-free with the root `2` of its dimension `4`. -/
theorem hasTrivialAnomaly_toricCentre : HasTrivialAnomaly ℂ toricTwist 2 := by
  obtain ⟨hm, hd, hp, hn, -⟩ :=
    TensorCat.ToricCodeSanity.drinfeldCenter_isModular_pivotalTwist
  exact ⟨hm, by rw [hd]; norm_num, fun s => by
    obtain rfl | rfl := Int.units_eq_one_or s
    exacts [hp, hn]⟩

/-- The other square root `-2` of the dimension has no theory. -/
theorem not_hasTrivialAnomaly_toricCentre_neg : ¬ HasTrivialAnomaly ℂ toricTwist (-2) :=
  fun h => by
    obtain ⟨-, -, -, hn, -⟩ := TensorCat.ToricCodeSanity.drinfeldCenter_isModular_pivotalTwist
    exact absurd (hn.symm.trans (h.2.2 (-1))) (by norm_num)

/-- The toric code has two simple objects which are not isomorphic. -/
theorem exists_simple_toricCentre :
    ∃ (X Y : ToricCentre) (_ : Simple X) (_ : Simple Y), IsEmpty (X ≅ Y) := by
  obtain ⟨X, hX, huniq, -⟩ := TensorCat.ToricCodeSanity.drinfeldCenter_exists_anyons_modular_data
  refine ⟨X (0, 0), X (1, 0), hX _, hX _, ⟨fun φ => ?_⟩⟩
  exact absurd ((huniq (X (0, 0)) (hX _)).unique ⟨Iso.refl _⟩ ⟨φ⟩) (by decide)

/-! ### The constant theory, with the values of the category of vector spaces -/

section Constant

open ShortProofs.TuraevViroConstant
open BordismPresentation.DeligneUnit (one smul_id_one_bijective sumStructure)

/-- The constant theory: its value is the unit category on every closed 1-manifold, and the
identity on every surface and every 3-manifold. -/
noncomputable abbrev constantTheory (k : Type) [Field k] [IsAlgClosed k] :
    SymmetricMonoidalHomomorphism (BordismBicat 1) (sumStructure.{0, 1} k).toSymMonBicat :=
  constHom k (BordismBicat 1)

variable (k : Type) [Field k] [IsAlgClosed k]

/-- The vectors of a closed surface in the constant theory form a line. -/
theorem nonempty_vectors_constantTheory
    (f : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)) :
    Nonempty ((emptyGenerator (constantTheory k) ⟶ surfaceImage (constantTheory k) f) ≃ₗ[k] k) :=
  ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 (one.{0, 1} k)))
    (smul_id_one_bijective.{0, 1} k)).symm⟩

/-- The number of a closed 3-manifold in the constant theory is `1`. -/
theorem isClosedValue_constantTheory_iff
    (η : 𝟙 (BordismBicat 1).monoidal.tensorUnit.unit ⟶
      𝟙 (BordismBicat 1).monoidal.tensorUnit.unit) (z : k) :
    FinSemisimpleLinCat.IsClosedValue (constantTheory k).toPseudofunctor η z ↔ z = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := h (one.{0, 1} k)
    refine (smul_id_one_bijective.{0, 1} k).1 (h1.symm.trans ?_)
    exact (one_smul k (𝟙 (one.{0, 1} k))).symm
  · rintro rfl x
    exact (one_smul k (𝟙 _)).symm

/-- The state spaces of the category of vector spaces are lines. -/
theorem nonempty_equiv_stateSpace [Limits.HasFiniteBiproducts (FGModuleCat.{0} k)]
    [Finite (TensorCat.SimpleClass (FGModuleCat.{0} k))] (g : ℕ) :
    Nonempty (k ≃ₗ[k] stateSpace k (FGModuleCat.{0} k) g) := by
  have : TensorCat.IsFusion k (FGModuleCat.{0} k) := TensorCat.fgModuleCat_isFusion
  have h := finrank_stateSpace_of_isPointed (k := k) (C := FGModuleCat.{0} k) (fun X hX =>
    (exists_exactPairing_isIso_iff X).2 ((TensorCat.fgModuleCat_exists_tensorInverse_iff X).2
      ((TensorCat.fgModuleCat_simple_iff_finrank_eq_one X).1 hX))) g
  rw [TensorCat.rank_fgModuleCat, one_pow] at h
  have := Module.finite_of_finrank_eq_succ h
  exact ⟨LinearEquiv.ofFinrankEq _ _ ((Module.finrank_self k).trans h.symm)⟩

/-- The constant theory has the state spaces of the category of vector spaces. -/
theorem hasStateSpaces_constantTheory : HasStateSpaces (FGModuleCat.{0} k) (constantTheory k) := by
  have : TensorCat.IsFusion k (FGModuleCat.{0} k) := TensorCat.fgModuleCat_isFusion
  have := TensorCat.IsLocallyFinite.hasFiniteBiproducts k (FGModuleCat.{0} k)
  have := TensorCat.SimpleClass.finite_of_isFiniteAbelian k (FGModuleCat.{0} k)
  refine ⟨inferInstance, inferInstance, fun f g _ => ?_⟩
  obtain ⟨e⟩ := nonempty_vectors_constantTheory k f
  obtain ⟨e'⟩ := nonempty_equiv_stateSpace k g
  exact ⟨e.trans e'⟩

/-- The numbers of closed 3-manifolds in the constant theory are the surgery invariants of the
category of vector spaces with the root `1`. -/
theorem hasSurgeryValues_constantTheory :
    HasSurgeryValues (Iso.refl (𝟭 (FGModuleCat.{0} k))) 1 (constantTheory k) :=
  fun η _ _ _ z hz => (isClosedValue_constantTheory_iff k η z).2
    ((isInvariant_fgModuleCat_one_iff k).1 hz).1

/-- **Example.** The constant theory is the Reshetikhin–Turaev theory of the category of
finite-dimensional vector spaces, with the trivial twist and the root `1` of its dimension. -/
theorem isExtendedTheory_constantTheory :
    IsExtendedTheory (FGModuleCat.{0} k) (Iso.refl _) 1 (constantTheory k) :=
  ⟨⟨isModular_fgModuleCat_refl k, by rw [premodularDim_fgModuleCat_refl, one_pow],
      TensorCat.fgModuleCat_gaussSum_refl k⟩,
    ⟨FurtherNotions.CirclePseudomonoidSanity.exists_isCirclePseudomonoid.imp fun _ h => h.1,
      fun P _ => isBalancedCategoryOfImage_constHom k P⟩,
    hasStateSpaces_constantTheory k, hasSurgeryValues_constantTheory k⟩

/-- They are not its surgery invariants with the root `-1`, where the 3-sphere has `-1`. -/
theorem not_hasSurgeryValues_constantTheory_neg_one :
    ¬ HasSurgeryValues (Iso.refl (𝟭 (FGModuleCat.{0} ℂ))) (-1) (constantTheory ℂ) := fun h => by
  have : IsEmpty (cylinder (ClosedOrientedManifold.empty 1)).carrier := isEmpty_cylinder_carrier _
  have := connectedSpace_sphere_three
  obtain ⟨W, hW⟩ := Published3.exists_isClosedTwoBordism
    (cylinder (ClosedOrientedManifold.empty 1)) (cylinder (ClosedOrientedManifold.empty 1))
    (Manifold.sphereOrientation 3)
  have h3 := isInvariant_sphere ℂ (Iso.refl (𝟭 (FGModuleCat.{0} ℂ))) (-1)
    (isModular_fgModuleCat_refl ℂ) (isSimpleObject_fgModuleCat_of_simple ℂ)
    (by rw [premodularDim_fgModuleCat_refl]; norm_num)
  have h1 := (isClosedValue_constantTheory_iff ℂ _ _).1 (isClosedValue_of_isInvariant h hW
    (h3.of_diffeomorphic (Manifold.Orientation.diffeomorphic_neg_sphere (by norm_num) _) (by simp)))
  norm_num at h1

/-- The category of the circle in the constant theory is not the toric code. -/
theorem not_hasCircleCategory_toricCentre :
    ¬ HasCircleCategory ToricCentre toricTwist (constantTheory ℂ) := by
  rintro ⟨⟨P, hP⟩, h⟩
  obtain ⟨-, E, hE, -, -⟩ := h P hP
  obtain ⟨X, Y, _, _, hXY⟩ := exists_simple_toricCentre
  obtain ⟨φ⟩ := @nonempty_iso_of_equivalence_unitCat.{0, 1} ℂ _ _ _ _ E hE X Y _ _
  exact hXY.false φ

/-- The vectors of surfaces in the constant theory are not the state spaces of the toric code. -/
theorem not_hasStateSpaces_toricCentre : ¬ HasStateSpaces ToricCentre (constantTheory ℂ) := by
  rintro ⟨_, _, h⟩
  obtain ⟨e⟩ := h CircleWitness.torusBordism 1 Surface.isOfType_torusOverHalfSpace
  obtain ⟨e'⟩ := nonempty_vectors_constantTheory ℂ CircleWitness.torusBordism
  have h1 := (e.symm.trans e').finrank_eq
  have : TensorCat.IsFusion ℂ ToricCentre := hasTrivialAnomaly_toricCentre.1.1.1
  rw [finrank_stateSpace_one, Module.finrank_self, TensorCat.rank] at h1
  obtain ⟨X, Y, _, _, hXY⟩ := exists_simple_toricCentre
  have := (Nat.card_eq_one_iff_unique.1 h1).1
  exact hXY.elim ((TensorCat.SimpleClass.mk_eq_mk_iff X Y).1 (Subsingleton.elim _ _)).some

/-- **Non-example.** The constant theory is not the theory of the toric code. -/
theorem not_isExtendedTheory_toricCentre :
    ¬ IsExtendedTheory ToricCentre toricTwist 2 (constantTheory ℂ) :=
  fun h => not_hasStateSpaces_toricCentre h.2.2.1

/-- **Non-example.** Nor is it the theory of the category of vector spaces with the root `-1`. -/
theorem not_isExtendedTheory_neg_one :
    ¬ IsExtendedTheory (FGModuleCat.{0} ℂ) (Iso.refl _) (-1) (constantTheory ℂ) :=
  fun h => not_hasSurgeryValues_constantTheory_neg_one h.2.2.2

end Constant

end ReshetikhinTuraev.ExtendedTheorySanity
