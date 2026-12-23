import Canon.Lemmas.ComplementaryLemmas.DerivedAction.VectorSpaces
import Canon.Lemmas.MainEquivalence.FieldPoints.Retracts
import Canon.Lemmas.PrTensor.ModuleOverBase
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.DerivedCoproducts
import Canon.RepresentationTheory.GeometricLanglands.SpectralDecomposition.Shearing
import Canon.RepresentationTheory.QuantumGroup.LusztigForm.FrobeniusBialgebra
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

universe w u v u' v' x

noncomputable section

open CategoryTheory Limits MonoidalCategory ZeroObject

open scoped TensorProduct

namespace Rep

variable (k : Type u) [Field k] (M : Type v) [Group M]

/-- The representations with central character `χ` contain a zero object. -/
instance containsZero_hasCentralCharacter (Z : Subgroup M) (χ : Z →* kˣ) :
    (HasCentralCharacter.{w} k M Z χ).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, fun z => by
    have : Subsingleton (0 : Rep.{w} k M).V := (Rep.isZero_iff _ _ _).1 (isZero_zero _)
    ext x
    exact Subsingleton.elim _ _⟩

/-- The shear is isomorphic to the identity exactly when the pairing `⟨γ, χ⟩` vanishes on every
character `χ ∈ X` that occurs (whose piece has a nonzero representation). -/
theorem nonempty_shear_functor_iso_id_iff {X : Type x} [AddCommGroup X]
    (γ : CentralCocharacter k M X) :
    Nonempty ((shear.{w} k M γ).functor ≅ 𝟭 (CentralDecomposition.{w} k M γ)) ↔
      ∀ χ : X, (∃ V : (HasCentralCharacter.{w} k M γ.central (γ.toChar χ).toMul).FullSubcategory,
        ¬ IsZero V) → γ.pairing χ = 0 := by
  classical
  constructor
  · rintro ⟨e⟩ χ ⟨V, hV⟩
    by_contra hp
    let K := (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj V
    let Y : CentralDecomposition.{w} k M γ := Function.update (fun _ => 0) χ K
    have hY : Y χ = K := Function.update_self _ _ _
    have h1 : IsZero ((Y χ).X (-γ.pairing χ)) := by
      rw [hY]
      exact HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
    have h2 : ¬ IsZero ((Y χ).X 0) := by
      rw [hY]
      exact fun h => hV (h.of_iso (HomologicalComplex.singleObjXSelf _ _ _).symm)
    apply h2
    refine (h1.of_iso ((HomologicalComplex.eval _ _ (-γ.pairing χ)).mapIso
      (Pi.isoApp (e.app Y) χ))).of_iso ?_
    exact (CochainComplex.shiftFunctorObjXIso (Y χ) (γ.pairing χ) (-γ.pairing χ) 0
      (by omega)).symm
  · intro h
    refine ⟨?_⟩
    change Functor.pi _ ≅ Functor.pi fun χ => 𝟭 _
    refine NatIso.pi fun χ => ?_
    by_cases hp : γ.pairing χ = 0
    · exact shiftFunctorZero' _ (γ.pairing χ) hp
    · have hz : ∀ V : (HasCentralCharacter.{w} k M γ.central (γ.toChar χ).toMul).FullSubcategory,
          IsZero V := fun V => by
        by_contra hV
        exact hp (h χ ⟨V, hV⟩)
      have hK : ∀ K : CochainComplex
          (HasCentralCharacter.{w} k M γ.central (γ.toChar χ).toMul).FullSubcategory ℤ,
          IsZero K := fun K =>
        (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun n => (hz _).eq_of_src _ _)
      exact NatIso.ofComponents (fun K => (hK _).iso (hK _)) (fun _ => (hK _).eq_of_src _ _)

/-- Over `ℚ` the pairing is determined by the character: two lattice points with the same
character `Z → ℚˣ` have the same pairing with `γ` (evaluate `χ(γ(2)) = 2^⟨γ, χ⟩`). -/
theorem CentralCocharacter.pairing_eq_of_toChar_eq {M : Type v} [Group M] {X : Type x}
    [AddCommGroup X] (γ : CentralCocharacter ℚ M X) {χ χ' : X}
    (h : γ.toChar χ = γ.toChar χ') : γ.pairing χ = γ.pairing χ' := by
  have hs := (γ.pairing_spec χ (Units.mk0 2 two_ne_zero)).symm.trans
    ((congrArg (fun c => c.toMul (γ.cochar (Units.mk0 2 two_ne_zero))) h).trans
      (γ.pairing_spec χ' (Units.mk0 2 two_ne_zero)))
  have h2 := congrArg (fun u : ℚˣ => (u : ℚ)) hs
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0] at h2
  exact zpow_right_injective₀ (by norm_num) (by norm_num) h2

/-- The trivial representation on `k` has no central character other than the trivial one. -/
theorem not_hasCentralCharacter_trivial (Z : Subgroup M) (χ : Z →* kˣ) (hχ : χ ≠ 1) :
    ¬ HasCentralCharacter k M Z χ (Rep.trivial k M k) := by
  intro h
  apply hχ
  refine MonoidHom.ext fun z => Units.ext ?_
  have h1 : (1 : k) = χ z := by simpa using LinearMap.congr_fun (h z) 1
  simp [← h1]

end Rep

namespace CochainComplex

section Unit

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [Preadditive C] [HasZeroObject C]

/-- `k[a]` vanishes outside degree `-a`. -/
theorem isZero_unitShift_X (a n : ℤ) (hn : n ≠ -a) : IsZero ((unitShift C a).X n) :=
  HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ C) (n + a) (by omega)

/-- `k[a]` is the unit `k` in degree `-a`. -/
theorem nonempty_unitShift_X_neg_iso (a : ℤ) : Nonempty ((unitShift C a).X (-a) ≅ 𝟙_ C) :=
  ⟨shiftFunctorObjXIso (HomologicalComplex.tensorUnit C (ComplexShape.up ℤ)) a (-a) 0
      (by omega) ≪≫ HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ C)⟩

end Unit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [(curriedTensor C).Additive] [∀ X₁ : C, ((curriedTensor C).obj X₁).Additive]

/-- The identification `M[a] ⊗ N[b] ≅ (M ⊗ N)[a + b]` is not the naive one: it is `(-1)^{ab}` times
the identification obtained by pulling out `k[b]` first. -/
theorem shiftTensorShiftIso_hom_eq (a b : ℤ) (M N : CochainComplex C ℤ)
    [HasMapBifunctor M N (curriedTensor C)] :
    (shiftTensorShiftIso a b M N).hom = (a * b).negOnePow •
      ((mapBifunctorShift₂Iso (M⟦a⟧) N (curriedTensor C) b).hom ≫
        (CategoryTheory.shiftFunctor (CochainComplex C ℤ) b).map
          (mapBifunctorShift₁Iso M N (curriedTensor C) a).hom ≫
        (CategoryTheory.shiftFunctorAdd' (CochainComplex C ℤ) a b (a + b) rfl).inv.app
          (mapBifunctor M N (curriedTensor C))) := by
  have h := congrArg Iso.hom
    (mapBifunctorShift₁Iso_trans_mapBifunctorShift₂Iso M N (curriedTensor C) a b)
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Preadditive.smul_iso_hom] at h
  simp only [shiftTensorShiftIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom]
  rw [← Category.assoc, h, Linear.units_smul_comp]
  congr 1
  simp [CategoryTheory.shiftFunctorComm_eq _ a b (a + b) rfl]

/-- With `a = 0`, `Hom(M, N)^m ≅ Hom(M, N[b])^n` carries no sign: `γ ↦ (γ_{p, p + m})`. -/
theorem HomComplex.Cochain.shiftHomAddEquiv_zero_v {D : Type u} [Category.{v} D] [Preadditive D]
    (M N : CochainComplex D ℤ) (b m n : ℤ) (h : m + 0 = n + b)
    (γ : HomComplex.Cochain M N m) (p q : ℤ) (hpq : p + n = q) :
    (HomComplex.Cochain.shiftHomAddEquiv M N 0 b m n h γ).v p q hpq =
      (M.shiftFunctorObjXIso 0 p p (add_zero p).symm).hom ≫ γ.v p (p + m) rfl ≫
        (N.shiftFunctorObjXIso b q (p + m) (by omega)).inv := by
  simp [HomComplex.Cochain.shiftHomAddEquiv, HomComplex.Cochain.rightShift_v,
    HomComplex.Cochain.leftShift_v, shiftFunctorObjXIso]
  exact Category.assoc _ _ _

end CochainComplex

namespace GeometricLanglands

open AlgebraicGeometry

/-- For `Op^λ = Spec R`, `z_λ`-mod is `R`-mod. -/
theorem nonempty_operModuleCat_spec_equiv (R : CommRingCat.{u}) :
    Nonempty (OperModuleCat (Spec R) ≌ ModuleCat.{u} R) :=
  ⟨ModuleCat.restrictScalarsEquivalenceOfRingEquiv
    (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.symm⟩

/-- If `Op^λ` is empty (`z_λ = 0`), every `z_λ`-module is zero. -/
theorem subsingleton_operModuleCat_of_zero
    (N : OperModuleCat (Spec (CommRingCat.of PUnit.{u + 1}))) : Subsingleton N := by
  have : Subsingleton Γ(Spec (CommRingCat.of PUnit.{u + 1}), ⊤) :=
    (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.injective.subsingleton
  exact Module.subsingleton Γ(Spec (CommRingCat.of PUnit.{u + 1}), ⊤) N

end GeometricLanglands

section WeakAction

open AlgebraicGeometry.AffineGroupScheme MonoidalLeftAction

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {C : Type u'} [Category.{v'} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace ComplementaryLemmas

/-- The zero objects form a localizing subcategory. -/
theorem isLocalizing_isZero : ObjectProperty.IsLocalizing.{u} fun X : C => IsZero X :=
  have : ObjectProperty.IsClosedUnderIsomorphisms fun X : C => IsZero X :=
    ⟨fun e h => h.of_iso e.symm⟩
  { exists_zero := ⟨_, isZero_zero C, isZero_zero C⟩
    isStableUnderShiftBy n := ⟨fun _ h => (shiftFunctor C n).map_isZero h⟩
    toIsTriangulatedClosed₂ := .mk' fun _ hT => Pretriangulated.Triangle.isZero₂_of_isZero₁₃ _ hT
    isClosedUnderCoproducts _ := ⟨fun _ ⟨p⟩ => (IsZero.iff_id_eq_zero _).2
      (p.isColimit.hom_ext fun j => (p.prop_diag_obj j).eq_of_src _ _)⟩ }

/-- An object is zero if its average is. -/
theorem isZero_of_averaging (α : WeakActionFunctor k A C) {X : C}
    (h : IsZero ((averaging α).obj X)) : IsZero X :=
  α.localizingClosure X _ isLocalizing_isZero fun _ hY =>
    ((ObjectProperty.singleton_iff _ _).1 hY) ▸ h

end ComplementaryLemmas

namespace AlgebraicGeometry.AffineGroupScheme

open ComplementaryLemmas

/-- For the trivial group `H = Spec k`, every t-structure is compatible with every weak action. -/
theorem WeakActionFunctor.isCompatible_of_trivial (α : WeakActionFunctor k k C)
    (t : Triangulated.TStructure C) : α.IsCompatible t := by
  let := α.action
  let e : structureSheaf k k ≅ 𝟙_ (BialgebraRep k k) :=
    BialgebraRep.isoMk (LinearEquiv.refl k k) fun _ => rfl
  let E : averaging α ≅ 𝟭 C := (curriedAction _ C).mapIso e ≪≫ actionUnitNatIso _ C
  intro X n
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact t.isLE_of_iso (X := X) (E.app X).symm n
  · exact t.isGE_of_iso (X := X) (E.app X).symm n

/-- For a compatible t-structure, averaging preserves the heart. -/
theorem WeakActionFunctor.IsCompatible.heart {α : WeakActionFunctor k A C}
    {t : Triangulated.TStructure C} (h : α.IsCompatible t) (X : C) (hX : t.heart X) :
    t.heart ((averaging α).obj X) := by
  rw [Triangulated.TStructure.mem_heart_iff] at hX ⊢
  exact ⟨(h X 0).1 hX.1, (h X 0).2 hX.2⟩

/-- If averaging is the shift `[1]`, no t-structure with a nonzero object in its heart is compatible
(`X[1]` would lie in degrees `≥ 0` and `≤ -1`). -/
theorem WeakActionFunctor.not_isCompatible_of_iso_shift (α : WeakActionFunctor k A C)
    (t : Triangulated.TStructure C) (e : averaging α ≅ shiftFunctor C (1 : ℤ))
    (Y : C) (hY : t.heart Y) (hY0 : ¬ IsZero Y) : ¬ α.IsCompatible t := by
  intro h
  rw [Triangulated.TStructure.mem_heart_iff] at hY
  obtain ⟨hLE, hGE⟩ := hY
  have := (h Y 0).2 hGE
  have : t.IsGE (Y⟦(1 : ℤ)⟧) 0 := t.isGE_of_iso (e.app Y) 0
  have : t.IsLE (Y⟦(1 : ℤ)⟧) (-1) := t.isLE_shift Y 0 1 (-1)
  have hz : IsZero (Y⟦(1 : ℤ)⟧) := t.isZero _ (-1) 0
  exact hY0 (((shiftFunctor C (-1 : ℤ)).map_isZero hz).of_iso
    ((shiftFunctorCompIsoId C (1 : ℤ) (-1) (by omega)).app Y).symm)

end AlgebraicGeometry.AffineGroupScheme

end WeakAction

namespace ComplementaryLemmas

open AlgebraicGeometry.AffineGroupScheme MonoidalLeftAction DerivedAction

section TStructure

variable {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory.{w} D] (G : D ⥤ D) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The derived functor of an exact functor keeps complexes in degrees `≤ n`. -/
theorem isLE_mapDerivedCategory (X : DerivedCategory D) (n : ℤ)
    (h : DerivedCategory.TStructure.t.IsLE X n) :
    DerivedCategory.TStructure.t.IsLE (G.mapDerivedCategory.obj X) n := by
  obtain ⟨K, e, hK⟩ := h.le
  refine ⟨⟨(G.mapHomologicalComplex _).obj K,
    G.mapDerivedCategory.mapIso e ≪≫ G.mapDerivedCategoryFactors.app K, ?_⟩⟩
  rw [CochainComplex.isStrictlyLE_iff]
  exact fun i hi => G.map_isZero (K.isZero_of_isStrictlyLE n i hi)

/-- The derived functor of an exact functor keeps complexes in degrees `≥ n`. -/
theorem isGE_mapDerivedCategory (X : DerivedCategory D) (n : ℤ)
    (h : DerivedCategory.TStructure.t.IsGE X n) :
    DerivedCategory.TStructure.t.IsGE (G.mapDerivedCategory.obj X) n := by
  obtain ⟨K, e, hK⟩ := h.ge
  refine ⟨⟨(G.mapHomologicalComplex _).obj K,
    G.mapDerivedCategory.mapIso e ≪≫ G.mapDerivedCategoryFactors.app K, ?_⟩⟩
  rw [CochainComplex.isStrictlyGE_iff]
  exact fun i hi => G.map_isZero (K.isZero_of_isStrictlyGE n i hi)

end TStructure

section TrivialAction

variable (k : Type u) [Field k] (A : Type u) [CommRing A] [HopfAlgebra k A]
  [HasDerivedCategory.{w} (ModuleCat.{u} k)]

/-- A sheaf `F` on `H = Spec A` acts on complexes of vector spaces by the tensor product with the
vector space of its sections. -/
@[instance_reducible]
def sectionsAction : MonoidalLeftAction (BialgebraRep k A) (DerivedCategory (ModuleCat.{u} k)) :=
  letI := vectorSpaceAction k
  PrTensorLemmas.actionAlong (BialgebraRep.forget k A) (DerivedCategory (ModuleCat.{u} k))

/-- If the unit is a retract of `c`, every object `X` is a retract of `c ⊙ₗ X`. -/
def retractAction {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D]
    [MonoidalLeftAction C D] {c : C} (r : Retract (𝟙_ C) c) (X : D) : Retract X (c ⊙ₗ X) where
  i := (λₗ X).inv ≫ r.i ⊵ₗ X
  r := r.r ⊵ₗ X ≫ (λₗ X).hom
  retract := by
    rw [Category.assoc, ← comp_actionHomLeft_assoc, r.retract, id_actionHomLeft, Category.id_comp,
      Iso.inv_hom_id]

/-- The vector space `k` is a retract of `A`, through the unit and the counit. -/
def retractUnit : Retract (𝟙_ (ModuleCat.{u} k)) (ModuleCat.of k A) where
  i := ModuleCat.ofHom (Algebra.linearMap k A)
  r := ModuleCat.ofHom (Coalgebra.counit (R := k) (A := A))
  retract := by
    ext
    exact (congrArg (Coalgebra.counit (R := k)) (map_one (algebraMap k A))).trans
      Bialgebra.counit_one

/-- The trivial weak action of `H = Spec A` on complexes of vector spaces: a sheaf `F` on `H` acts
by the tensor product with its sections. -/
def trivialWeakAction : WeakActionFunctor k A (DerivedCategory (ModuleCat.{u} k)) where
  action := sectionsAction k A
  isTriangulated F :=
    let T := (tensorLeft ((BialgebraRep.forget k A).obj F)).mapDerivedCategory
    ⟨(inferInstance : T.CommShift ℤ), (inferInstance : T.IsTriangulated)⟩
  preservesCoproducts_left F J :=
    SatakeTheory.preservesColimitsOfShape_mapDerivedCategory
      (tensorLeft ((BialgebraRep.forget k A).obj F)) J
  preservesCoproducts_right X J :=
    letI := vectorSpaceAction k
    have := preservesCoproducts_vectorSpaces J X
    have := BialgebraRep.forget_preservesColimits A k
    inferInstanceAs (PreservesColimitsOfShape (Discrete J) (BialgebraRep.forget k A ⋙
      (curriedAction (ModuleCat.{u} k) (DerivedCategory (ModuleCat.{u} k))).flip.obj X))
  exists_distinguished i p hi hip hp X :=
    exists_distinguished_vectorSpaces (S := .mk (ModuleCat.ofHom i.toLinearMap)
      (ModuleCat.ofHom p.toLinearMap) (ModuleCat.hom_ext (LinearMap.ext hip.apply_apply_eq_zero)))
      { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 hip
        mono_f := (ModuleCat.mono_iff_injective _).2 hi
        epi_g := (ModuleCat.epi_iff_surjective _).2 hp } X
  localizingClosure X Q _ hQ :=
    have := ObjectProperty.IsLocalizing.isStableUnderRetracts.{u} Q
    letI := vectorSpaceAction k
    Q.prop_of_retract (retractAction (retractUnit k A) X)
      (hQ _ ((ObjectProperty.singleton_iff _ _).2 rfl))

/-- The averaging functor of the trivial action is the tensor product with the algebra `A`. -/
theorem averaging_trivialWeakAction :
    averaging (trivialWeakAction k A) = (tensorLeft (ModuleCat.of k A)).mapDerivedCategory :=
  rfl

/-- The standard t-structure is compatible with the trivial action. -/
theorem isCompatible_trivialWeakAction :
    (trivialWeakAction k A).IsCompatible DerivedCategory.TStructure.t := fun X n =>
  ⟨isLE_mapDerivedCategory (tensorLeft (ModuleCat.of k A)) X n,
    isGE_mapDerivedCategory (tensorLeft (ModuleCat.of k A)) X n⟩

end TrivialAction

attribute [local instance] HasDerivedCategory.standard in
/-- The trivial weak action of the multiplicative group on complexes of rational vector spaces. -/
def trivialWeakActionGm :
    WeakActionFunctor ℚ (LaurentPolynomial ℚ) (DerivedCategory (ModuleCat.{0} ℚ)) :=
  trivialWeakAction ℚ (LaurentPolynomial ℚ)

end ComplementaryLemmas

namespace Rep

/-- The squaring cocharacter of `M = Z = ℚˣ` over `k = ℚ`, `t ↦ t²`, with character lattice
`X = ℤ` (`n ↦ (t ↦ tⁿ)`) and pairing `n ↦ 2n` (`(t²)ⁿ = t^{2n}`): a model with nonzero pairing.
-/
def CentralCocharacter.square : CentralCocharacter ℚ ℚˣ ℤ where
  central := ⊤
  le_center := by rw [CommGroup.center_eq_top]
  cochar := (powMonoidHom 2).codRestrict ⊤ fun _ => Subgroup.mem_top _
  toChar := zmultiplesHom _ (Additive.ofMul (⊤ : Subgroup ℚˣ).subtype)
  pairing := zmultiplesHom _ 2
  pairing_spec χ t := by
    rw [zmultiplesHom_apply, zmultiplesHom_apply, toMul_zsmul, toMul_ofMul, smul_eq_mul,
      MonoidHom.zpow_apply]
    change (t ^ 2) ^ χ = t ^ (χ * 2)
    rw [mul_comm, zpow_mul, zpow_ofNat]

/-- The tautological representation of `ℚˣ` on `ℚ`, `t ↦ (v ↦ t v)`. -/
abbrev tautological : Rep.{0} ℚ ℚˣ := Rep.of (Representation.ofDistribMulAction ℚ ℚˣ ℚ)

/-- The character `1 ∈ X = ℤ` of the squaring model is the identity `ℚˣ → ℚˣ`. -/
theorem CentralCocharacter.square_toChar_one (z : CentralCocharacter.square.central) :
    (CentralCocharacter.square.toChar 1).toMul z = z := by
  change ((zmultiplesHom _ (Additive.ofMul (⊤ : Subgroup ℚˣ).subtype)) 1).toMul z = z
  rw [zmultiplesHom_apply, one_zsmul, toMul_ofMul]
  rfl

/-- `ℚˣ` acts on the tautological representation through the character `1 ∈ X`. -/
theorem hasCentralCharacter_tautological :
    HasCentralCharacter ℚ ℚˣ CentralCocharacter.square.central
      (CentralCocharacter.square.toChar 1).toMul tautological := fun z => by
  ext
  simp [Units.smul_def, CentralCocharacter.square_toChar_one]

/-- For the squaring model the shear is not isomorphic to the identity: the tautological
representation occurs in the piece `χ = 1`, where `⟨γ, 1⟩ = 2 ≠ 0`. -/
theorem not_nonempty_shear_square_iso_id :
    ¬ Nonempty ((shear.{0} ℚ ℚˣ CentralCocharacter.square).functor ≅ 𝟭 _) := by
  rw [nonempty_shear_functor_iso_id_iff]
  intro h
  have hV : ¬ IsZero (⟨tautological, hasCentralCharacter_tautological⟩ :
      (HasCentralCharacter ℚ ℚˣ CentralCocharacter.square.central
        (CentralCocharacter.square.toChar 1).toMul).FullSubcategory) := fun hV => by
    have h0 := (Rep.isZero_iff _ _ _).1 ((ObjectProperty.ι _).map_isZero hV)
    exact zero_ne_one (@Subsingleton.elim ℚ h0 0 1)
  exact absurd (h 1 ⟨_, hV⟩) (by decide)

/-- For the squaring model, the shear moves the `χ = 1` piece by `⟨γ, 1⟩ = 2`: its degree `-2`
term is the degree `0` term of the original. -/
theorem shear_square_X_neg_two (Y : CentralDecomposition.{0} ℚ ℚˣ CentralCocharacter.square) :
    Nonempty ((((shear.{0} ℚ ℚˣ CentralCocharacter.square).functor.obj Y) 1).X (-2) ≅
      (Y 1).X 0) :=
  ⟨CochainComplex.shiftFunctorObjXIso (Y 1) _ (-2) 0 (by decide)⟩

end Rep

