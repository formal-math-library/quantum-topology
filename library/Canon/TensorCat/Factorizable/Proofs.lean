/-
Proofs: non-degeneracy of the pairing of the coend, factorizability, weak factorizability and
triviality of the Müger centre.
-/
import Canon.Lemmas.TensorCat.RadfordFourth.TensorCategory
import Canon.Lemmas.TensorCat.Shimizu.DualTranslation
import Canon.Lemmas.TensorCat.Shimizu.Nondegenerate
import Canon.TensorCat.Factorizable.Statements

/-!
# Proofs of Shimizu's conditions for non-degeneracy

The three statements of `Canon.TensorCat.Factorizable.Statements`.
-/

universe v

namespace TensorCat

open CategoryTheory MonoidalCategory

section Core

variable {k : Type v} [Field k] [IsAlgClosed k]
variable {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [IsFiniteAbelian k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

include k in
/-- The coend of `X ⊗ ᘁX` exists and has exactly one pairing. -/
private theorem exists_leftCoend_pairing [RigidCategory C] [Simple (𝟙_ C)] :
    ∃ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F),
      IsDualCoend (𝟭 C) F i ∧ ∃! ω : F ⊗ F ⟶ 𝟙_ C, IsLeftCoendPairing F i ω := by
  obtain ⟨P, _, _, _, T, -, hT⟩ := IsFiniteAbelian.exists_isDeligneTensorProduct k C C
  obtain ⟨M, hM, -, -, ⟨ψ⟩⟩ := hT.exists_multiplication ⟨inferInstance⟩
  obtain ⟨A, ev, j, -, -, -, hA⟩ := exists_coend_on_deligneSquare hT hM ψ
  exact ⟨_, _, hA, existsUnique_isLeftCoendPairing hA⟩

include k in
/-- The coend of `Xᘁ ⊗ X` exists and has exactly one pairing. -/
private theorem exists_rightCoend_pairing [RigidCategory C] [Simple (𝟙_ C)] :
    ∃ (F : C) (i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F),
      IsRightDualCoend F i ∧ ∃! ω : F ⊗ F ⟶ 𝟙_ C, IsRightCoendPairing F i ω := by
  obtain ⟨F, i, hi, -⟩ := exists_leftCoend_pairing (k := k) (C := C)
  exact ⟨F, _, isRightDualCoend_toRightCoendLeg hi,
    existsUnique_isRightCoendPairing (isRightDualCoend_toRightCoendLeg hi)⟩

include k in
omit [BraidedCategory C] in
/-- The endomorphisms of a simple unit are the scalars. -/
private theorem exists_eq_smul_id [Simple (𝟙_ C)] (e : 𝟙_ C ⟶ 𝟙_ C) : ∃ c : k, e = c • 𝟙 _ := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have : Module.Finite k (𝟙_ C ⟶ 𝟙_ C) := IsLocallyFinite.finite_hom _ _
  exact (endomorphism_simple_eq_smul_id k e).imp fun c h => h.symm

/-- For every presentation, the functor to the centre is an equivalence exactly when the pairing
is non-degenerate, and exactly when it is weakly factorizable. -/
private theorem nondegenerate_cycle [RigidCategory C] [Simple (𝟙_ C)] {F : C}
    {i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {ω : F ⊗ F ⟶ 𝟙_ C} (hω : IsRightCoendPairing F i ω)
    {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P] {T : C ⥤ C ⥤ P}
    {G : P ⥤ DrinfeldCenter C} (hG : IsFactorizationFunctor k T G) :
    (IsNondegeneratePairing ω ↔ G.IsEquivalence) ∧
      (G.IsEquivalence ↔ IsWeaklyFactorizablePairing ω) := by
  obtain ⟨hF, hl⟩ := (isRightCoendPairing_iff_isLeftCoendPairing hω.1 ω).1 hω
  have h₄₁ : HasTrivialMugerCenter C → IsNondegeneratePairing ω := fun h =>
    hG.isNondegeneratePairing_of_hasTrivialMugerCenter h hF hl
  have h₂₄ : G.IsEquivalence → HasTrivialMugerCenter C := fun h =>
    hG.hasTrivialMugerCenter_of_full fun e =>
      exists_eq_smul_id e
  have h₃₄ : IsWeaklyFactorizablePairing ω → HasTrivialMugerCenter C := fun h =>
    hasTrivialMugerCenter_of_injective_pairing (k := k) hF hl h.1
  have h₁₂ : IsNondegeneratePairing ω → G.IsEquivalence :=
    hG.isEquivalence_of_isNondegeneratePairing hF hl
  exact ⟨⟨h₁₂, fun h => h₄₁ (h₂₄ h)⟩,
    ⟨fun h => isWeaklyFactorizablePairing_of_isNondegeneratePairing (h₄₁ (h₂₄ h)),
      fun h => h₁₂ (h₄₁ (h₃₄ h))⟩⟩

end Core

/-- The unit object of a tensor category that is finite abelian is simple. -/
private theorem simple_unit_of_isTensor (k : Type v) [Field k] (C : Type (v + 1))
    [Category.{v} C] [Preadditive C] [Linear k C] [IsFiniteAbelian k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsTensor k C] :
    Simple (𝟙_ C) := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  exact simple_tensorUnit_of_isTensor k C

/-- **Shimizu, non-degeneracy and factorizability.**

Route: existence is `TensorCat.exists_isFactorizationFunctor`,
`TensorCat.exists_coend_on_deligneSquare` with `TensorCat.isRightDualCoend_toRightCoendLeg`, and
`TensorCat.existsUnique_isRightCoendPairing`. The restriction of scalars along the transpose of the
pairing and the descriptions of comodules and modules over the coend, which the published proof
uses, are replaced: the pairing is a morphism of the centre
(`TensorCat.IsDualCoend.exists_pairing_centre`); if `G` is an equivalence the Müger centre is
trivial (`TensorCat.IsFactorizationFunctor.hasTrivialMugerCenter_of_full`), and then `G` is exact,
faithful and full (`TensorCat.IsFactorizationFunctor.exact_and_faithful`,
`TensorCat.IsFactorizationFunctor.full_of_hasTrivialMugerCenter`) with image closed under subobjects
(`TensorCat.isImageSubquotient_iff_mem_essImage`), so the kernel of that morphism vanishes and it is
invertible (`TensorCat.isIso_of_mono_rightDual`). Conversely
`TensorCat.IsFactorizationFunctor.isEquivalence_of_isNondegeneratePairing`: a non-degenerate pairing
makes the free object of the centre on the unit a subquotient of values of `G`, hence every object
one. -/
theorem isNondegeneratePairing_iff_isFactorizable_proved {k : Type v} [Field k] [IsAlgClosed k]
    {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RightRigidCategory C]
    (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C)) :
    (∃ (P : Type (v + 1)) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear k P)
        (T : C ⥤ C ⥤ P) (G : P ⥤ DrinfeldCenter C), IsFactorizationFunctor k T G) ∧
      (∃ (F : C) (i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F),
        IsRightDualCoend F i ∧ ∃! ω : F ⊗ F ⟶ 𝟙_ C, IsRightCoendPairing F i ω) ∧
      ∀ (F : C) (i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (ω : F ⊗ F ⟶ 𝟙_ C),
        IsRightCoendPairing F i ω →
          (∀ (P : Type (v + 1)) [Category.{v} P] [Preadditive P] [Linear k P]
              (T : C ⥤ C ⥤ P) (G : P ⥤ DrinfeldCenter C), IsFactorizationFunctor k T G →
              (IsNondegeneratePairing ω ↔ G.IsEquivalence)) ∧
            (IsNondegeneratePairing ω ↔ IsFactorizable k C) := by
  have := hC.2
  let : RigidCategory C := BraidedCategory.rigidCategoryOfRightRigidCategory
  refine ⟨exists_isFactorizationFunctor ⟨inferInstance⟩, exists_rightCoend_pairing (k := k),
    fun F i ω hω => ⟨fun P _ _ _ T G hG => (nondegenerate_cycle hω hG).1, ?_⟩⟩
  obtain ⟨P, _, _, _, T, G, hG⟩ :=
    exists_isFactorizationFunctor (k := k) (C := C) ⟨inferInstance⟩
  rw [(nondegenerate_cycle hω hG).1, hG.isFactorizable_iff ⟨inferInstance⟩]

/-- **Shimizu, factorizability and weak factorizability.**

Route: factorizability gives a trivial Müger centre by
`TensorCat.IsFactorizationFunctor.hasTrivialMugerCenter_of_full`, hence non-degeneracy by
`TensorCat.IsFactorizationFunctor.isNondegeneratePairing_of_hasTrivialMugerCenter`, hence weak
factorizability by `TensorCat.isWeaklyFactorizablePairing_of_isNondegeneratePairing`; weak
factorizability gives a trivial Müger centre by
`TensorCat.hasTrivialMugerCenter_of_injective_pairing`, and so an equivalence by
`TensorCat.IsFactorizationFunctor.isEquivalence_of_isNondegeneratePairing`. These are the three
theorems that the published proof joins, with other proofs. Departures:
* The Frobenius-Perron dimensions are not used; fullness of `G` for a trivial Müger centre
  (`TensorCat.exists_sum_tensorHom_ofBraided_ofReverseBraided`) takes their place.
* Restriction of scalars along the pairing and the descriptions of comodules and modules over the
  coend are replaced by the pairing as a morphism of the centre
  (`TensorCat.IsDualCoend.exists_pairing_centre`).
* In place of the lower bound on class functions and of the description of the category of vector
  spaces by them, the legs of the coend at non-isomorphic simple objects are independent on the
  Deligne square (`TensorCat.exists_coend_on_deligneSquare`). -/
theorem isFactorizable_iff_isWeaklyFactorizablePairing_proved {k : Type v} [Field k]
    [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
    [RightRigidCategory C] (hC : IsFiniteAbelian k C) (hT : IsTensor k C) :
    (∃ (P : Type (v + 1)) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear k P)
        (T : C ⥤ C ⥤ P) (G : P ⥤ DrinfeldCenter C), IsFactorizationFunctor k T G) ∧
      (∃ (F : C) (i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F),
        IsRightDualCoend F i ∧ ∃! ω : F ⊗ F ⟶ 𝟙_ C, IsRightCoendPairing F i ω) ∧
      ∀ (F : C) (i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (ω : F ⊗ F ⟶ 𝟙_ C),
        IsRightCoendPairing F i ω →
          (∀ (P : Type (v + 1)) [Category.{v} P] [Preadditive P] [Linear k P]
              (T : C ⥤ C ⥤ P) (G : P ⥤ DrinfeldCenter C), IsFactorizationFunctor k T G →
              (G.IsEquivalence ↔ IsWeaklyFactorizablePairing ω)) ∧
            (IsFactorizable k C ↔ IsWeaklyFactorizablePairing ω) := by
  let : RigidCategory C := BraidedCategory.rigidCategoryOfRightRigidCategory
  have : Simple (𝟙_ C) := simple_unit_of_isTensor k C
  refine ⟨exists_isFactorizationFunctor ⟨inferInstance⟩, exists_rightCoend_pairing (k := k),
    fun F i ω hω => ⟨fun P _ _ _ T G hG => (nondegenerate_cycle hω hG).2, ?_⟩⟩
  obtain ⟨P, _, _, _, T, G, hG⟩ :=
    exists_isFactorizationFunctor (k := k) (C := C) ⟨inferInstance⟩
  rw [hG.isFactorizable_iff ⟨inferInstance⟩, (nondegenerate_cycle hω hG).2]

/-- **Shimizu, weak factorizability and the Müger centre.**

Route: `TensorCat.isWeaklyFactorizablePairing_iff_hasTrivialMugerCenter_of_rigid`. A trivial Müger
centre makes the pairing non-degenerate
(`TensorCat.IsFactorizationFunctor.isNondegeneratePairing_of_hasTrivialMugerCenter`), hence weakly
factorizable. For the converse, `TensorCat.hasTrivialMugerCenter_of_injective_pairing` replaces the
lower bound on class functions and the characterization of the category of vector spaces by one
class function: on the Deligne square the legs of non-isomorphic simple objects are independent, and
injectivity makes the leg of a transparent object factor through that of the unit object. Departure:
the Frobenius-Perron dimensions of the published proof are not used, for the functor to the centre
is full when the Müger centre is trivial
(`TensorCat.IsFactorizationFunctor.full_of_hasTrivialMugerCenter`). Nor are comodules and modules
over the coend, for the pairing comes from a morphism of the centre
(`TensorCat.IsFactorizationFunctor.exists_pairing_data`), the coend over the Müger centre, the
distinguished invertible object, the Maschke-type theorem and the Fourier transform. -/
theorem isWeaklyFactorizablePairing_iff_hasTrivialMugerCenter_proved {k : Type v} [Field k]
    [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
    [LeftRigidCategory C] (hC : IsFiniteAbelian k C) (hT : IsTensor k C) :
    (∃ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F),
        IsDualCoend (𝟭 C) F i ∧ ∃! ω : F ⊗ F ⟶ 𝟙_ C, IsLeftCoendPairing F i ω) ∧
      ∀ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (ω : F ⊗ F ⟶ 𝟙_ C),
        IsLeftCoendPairing F i ω →
          (IsWeaklyFactorizablePairing ω ↔ HasTrivialMugerCenter C) := by
  let : RigidCategory C := BraidedCategory.rigidCategoryOfLeftRigidCategory
  have : Simple (𝟙_ C) := simple_unit_of_isTensor k C
  exact ⟨exists_leftCoend_pairing (k := k), fun F i ω hω =>
    isWeaklyFactorizablePairing_iff_hasTrivialMugerCenter_of_rigid (k := k) hω.1 hω.2⟩

end TensorCat
