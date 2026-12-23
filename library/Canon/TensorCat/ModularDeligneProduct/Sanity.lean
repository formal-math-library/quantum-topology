import Canon.TensorCat.ModularDeligneProduct
import Canon.TensorCat.ProdBraided.Sanity
import Canon.TensorCat.ProdTwist.Sanity
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.Center.InductionPairing
import Canon.Lemmas.TensorCat.ModularDeligneProduct
import Canon.Lemmas.TensorCat.SymmetricModular
import Canon.Lemmas.TensorCat.VecG.External
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.TensorCat.VecG.Semion

/-!
# Tests for the Deligne product of two modular categories

* The product is a modular category (`TensorCat.IsModularDeligneProduct.isModular`).  Its
  simple objects are the objects `X ⊠ Y` with `X` and `Y` simple
  (`TensorCat.IsModularDeligneProduct.simple_iff`), so its rank is the product of the ranks
  (`TensorCat.IsModularDeligneProduct.card_simpleClass`); twists, dimensions and entries of the
  S-matrix of the objects `X ⊠ Y` are the products of those of `X` and `Y`; the dimension and
  the Gauss sums of the product are the products of those of the factors.
* Duals are taken in each coordinate and extended to direct sums: the dual of a direct sum of
  objects `X i ⊠ Y i` is the direct sum of the objects `(X i)* ⊠ (Y i)*`
  (`TensorCat.IsModularDeligneProduct.exists_rightDual_iso`).
* The two factors centralize each other in the product
  (`TensorCat.IsModularDeligneProduct.centralize_map_unit`), and the twist of the product is
  determined by the product functor (`TensorCat.IsModularDeligneProduct.twist_unique`), as is
  its braiding (`TensorCat.IsModularDeligneProduct.braiding_unique`); two Deligne products of
  the same modular categories are equivalent, compatibly with the product functors and the
  twists (`TensorCat.IsModularDeligneProduct.exists_equivalence`).
* Vector spaces.  Finite-dimensional vector spaces are the Deligne product of two copies of
  themselves by the tensor product, with the trivial twists; with scalar twists `a`, `b`, `c`
  on the three categories this is a product of modular categories only for `a = b = c = 1`.
* Graded vector spaces.  For finite abelian groups `G` and `H` with abelian 3-cocycles whose
  categories of graded vector spaces are modular, `Vec_{G × H}` is their Deligne product by the
  external product, with its ribbon twist and with no other multiple of it by a character.
  Examples: vector spaces and the semion category, with product of rank two; two copies of the
  semion category, with product of rank four in which the product of the two semions has
  twist `-1`.  Two copies of super vector spaces are a Deligne product of pre-modular
  categories that is not one of modular categories.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology

universe w v u u₁ u₂ u₃ u₄ v₁ v₂

/-! ### The structure of the product -/

section Structure

open Functor.LaxMonoidal

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear k E] [BraidedCategory E] [RightRigidCategory E]
  {T : C × D ⥤ E} [T.Monoidal] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θE : 𝟭 E ≅ 𝟭 E}

/-- The Deligne product of two modular categories over an algebraically closed field is a
modular category. -/
theorem IsModularDeligneProduct.isModular (h : IsModularDeligneProduct k T θ θ' θE) :
    IsModular k θE :=
  isModular_of_isDeligneProduct h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- The simple objects of the Deligne product of two modular categories are the objects
isomorphic to `X ⊠ Y` for simple objects `X` and `Y`. -/
theorem IsModularDeligneProduct.simple_iff (h : IsModularDeligneProduct k T θ θ' θE) (Z : E) :
    Simple Z ↔ ∃ (X : C) (Y : D), Simple X ∧ Simple Y ∧ Nonempty (Z ≅ T.obj (X, Y)) :=
  have := h.1.1.1
  have := h.2.1.1.1
  h.2.2.1.simple_iff_exists_iso_obj Z

/-- The rank of the Deligne product of two modular categories, the number of isomorphism
classes of its simple objects, is the product of the ranks of the factors. -/
theorem IsModularDeligneProduct.card_simpleClass (h : IsModularDeligneProduct k T θ θ' θE) :
    Nat.card (SimpleClass E) = Nat.card (SimpleClass C) * Nat.card (SimpleClass D) :=
  have := h.1.1.1
  have := h.2.1.1.1
  card_simpleClass_of_isDeligneProduct h.2.2.1 h.2.2.2.1

/-- The twist of `X ⊠ Y` is the product of the twists of the simple objects `X` and `Y`. -/
theorem IsModularDeligneProduct.twistScalar_map (h : IsModularDeligneProduct k T θ θ' θE)
    {X : C} {Y : D} (hX : Simple X) (hY : Simple Y) :
    twistScalar k θE (T.obj (X, Y)) = twistScalar k θ X * twistScalar k θ' Y :=
  have := h.1.1.1
  have := h.2.1.1.1
  twistScalar_map_prod h.2.2.1 h.2.2.2.2 (IsLocallyFinite.bijective_algebraMap_end k X)
    (IsLocallyFinite.bijective_algebraMap_end k Y)

omit [IsAlgClosed k] in
/-- The dimension of `X ⊠ Y` is the product of the dimensions of `X` and `Y`. -/
theorem IsModularDeligneProduct.ribbonScalarDim_map (h : IsModularDeligneProduct k T θ θ' θE)
    (X : C) (Y : D) :
    ribbonScalarDim k θE (T.obj (X, Y)) = ribbonScalarDim k θ X * ribbonScalarDim k θ' Y :=
  have := h.1.1.1
  have := h.2.1.1.1
  ribbonScalarDim_map_prod h.2.2.1 h.2.2.2.1 h.2.2.2.2 IsTensor.unit_end IsTensor.unit_end X Y

omit [IsAlgClosed k] in
/-- The S-matrix of the Deligne product of two modular categories is the Kronecker product of
the S-matrices of the factors: the entry at `X ⊠ Y` and `X' ⊠ Y'` is the product of the
entries at `X`, `X'` and at `Y`, `Y'`. -/
theorem IsModularDeligneProduct.endScalar_sPairing_map
    (h : IsModularDeligneProduct k T θ θ' θE) (X X' : C) (Y Y' : D) :
    endScalar k (sPairing θE (T.obj (X, Y)) (T.obj (X', Y'))) =
      endScalar k (sPairing θ X X') * endScalar k (sPairing θ' Y Y') :=
  have := h.1.1.1
  have := h.2.1.1.1
  endScalar_sPairing_map_prod h.2.2.1 h.2.2.2.1 h.2.2.2.2 IsTensor.unit_end IsTensor.unit_end
    X X' Y Y'

/-- The dimension of the Deligne product of two modular categories is the product of the
dimensions of the factors. -/
theorem IsModularDeligneProduct.premodularDim_eq (h : IsModularDeligneProduct k T θ θ' θE) :
    premodularDim k θE = premodularDim k θ * premodularDim k θ' :=
  premodularDim_eq_mul_of_isDeligneProduct h.1.1 h.2.1.1 h.isModular.1 h.2.2.1 h.2.2.2.1
    h.2.2.2.2

/-- The Gauss sums of the Deligne product of two modular categories are the products of the
Gauss sums of the factors. -/
theorem IsModularDeligneProduct.gaussSum_eq (h : IsModularDeligneProduct k T θ θ' θE)
    (ε : ℤˣ) : gaussSum k θE ε = gaussSum k θ ε * gaussSum k θ' ε :=
  gaussSum_eq_mul_of_isDeligneProduct h.1.1 h.2.1.1 h.isModular.1 h.2.2.1 h.2.2.2.1
    h.2.2.2.2 ε

omit [IsAlgClosed k] in
/-- Duals in the Deligne product of two modular categories are taken in each coordinate and
extended to direct sums: every object is a direct sum of objects `X i ⊠ Y i`, and its dual is
the direct sum of the objects `(X i)* ⊠ (Y i)*`. -/
theorem IsModularDeligneProduct.exists_rightDual_iso (h : IsModularDeligneProduct k T θ θ' θE)
    (Z : E) :
    ∃ (n : ℕ) (X : Fin n → C) (Y : Fin n → D) (b : Bicone fun i => T.obj (X i, Y i))
      (b' : Bicone fun i => T.obj (((X i)ᘁ : C), ((Y i)ᘁ : D))),
      Nonempty b.IsBilimit ∧ Nonempty b'.IsBilimit ∧ Nonempty (b.pt ≅ Z) ∧
        Nonempty ((Zᘁ : E) ≅ b'.pt) := by
  obtain ⟨n, X, Y, b, ⟨hb⟩, ⟨e⟩⟩ := h.2.2.1.exists_biproduct Z
  have := h.2.2.1.hasFiniteBiproducts
  let S : Fin n → E := fun i => T.obj (X i, Y i)
  let S' : Fin n → E := fun i => T.obj (((X i)ᘁ : C), ((Y i)ᘁ : D))
  let _ : ∀ i, ExactPairing (S i) (S' i) := fun i =>
    let _ : ExactPairing (C := C × D) (X i, Y i) (((X i)ᘁ : C), ((Y i)ᘁ : D)) :=
      prodExactPairing (X i) ((X i)ᘁ : C) (Y i) ((Y i)ᘁ : D)
    Functor.Monoidal.mapExactPairing T (X i, Y i) (((X i)ᘁ : C), ((Y i)ᘁ : D))
  let p : ExactPairing (⨁ S) (⨁ S') :=
    CenterInduction.biprodPairing S S' (fun _ => (1 : k)) fun _ => one_ne_zero
  let q : ExactPairing Z (⨁ S') := exactPairingCongrLeft (e.symm ≪≫ biproduct.uniqueUpToIso S hb)
  exact ⟨n, X, Y, b, biproduct.bicone S', ⟨hb⟩, ⟨biproduct.isBilimit S'⟩, ⟨e⟩,
    ⟨rightDualIso (inferInstance : ExactPairing Z (Zᘁ : E)) q⟩⟩

omit [IsAlgClosed k] in
/-- The two factors centralize each other in the Deligne product: the double braiding of
`X ⊠ 𝟙` and `𝟙 ⊠ Y` is the identity. -/
theorem IsModularDeligneProduct.centralize_map_unit (h : IsModularDeligneProduct k T θ θ' θE)
    (X : C) (Y : D) : Centralize (T.obj (X, 𝟙_ D)) (T.obj (𝟙_ C, Y)) :=
  h.2.2.2.1.centralize_map_prod (centralize_unit_right X) (centralize_unit_left Y)

omit [IsAlgClosed k] in
/-- The twist of the Deligne product of two modular categories is determined by the product
functor and the twists of the factors. -/
theorem IsModularDeligneProduct.twist_unique {φE : 𝟭 E ≅ 𝟭 E}
    (h : IsModularDeligneProduct k T θ θ' θE) (h' : IsModularDeligneProduct k T θ θ' φE) :
    θE = φE :=
  h.2.2.2.2.unique h.2.2.1 h'.2.2.2.2

omit [IsAlgClosed k] in
/-- The braiding of the Deligne product of two modular categories is determined by the product
functor and the braidings of the factors: a natural family of morphisms `Z ⊗ W ⟶ W ⊗ Z` that on
the objects `X ⊠ Y` and `X' ⊠ Y'` is the pair of the braidings of `X`, `X'` and of `Y`, `Y'` is
the braiding of the product. -/
theorem IsModularDeligneProduct.braiding_unique (h : IsModularDeligneProduct k T θ θ' θE)
    (σ : ∀ Z W : E, Z ⊗ W ⟶ W ⊗ Z)
    (hσ : ∀ {Z Z' W W' : E} (f : Z ⟶ Z') (g : W ⟶ W'),
      (f ⊗ₘ g) ≫ σ Z' W' = σ Z W ≫ (g ⊗ₘ f))
    (hσT : ∀ (X X' : C) (Y Y' : D),
      μ T (X, Y) (X', Y') ≫ T.map (Prod.mkHom (β_ X X').hom (β_ Y Y').hom) =
        σ (T.obj (X, Y)) (T.obj (X', Y')) ≫ μ T (X', Y') (X, Y)) (Z W : E) :
    σ Z W = (β_ Z W).hom :=
  h.2.2.2.1.eq_braiding_of_natural h.2.2.1 σ hσ hσT Z W

omit [IsAlgClosed k] in
/-- The Deligne product of two modular categories is unique: two Deligne products of the same
modular categories are equivalent, by a linear equivalence that carries the first product
functor to the second and the first twist to the second. -/
theorem IsModularDeligneProduct.exists_equivalence {E' : Type u₄} [Category.{v} E']
    [Preadditive E'] [Linear k E'] [MonoidalCategory E'] [MonoidalPreadditive E']
    [MonoidalLinear k E'] [BraidedCategory E'] [RightRigidCategory E']
    {T' : C × D ⥤ E'} [T'.Monoidal] {θE' : 𝟭 E' ≅ 𝟭 E'}
    (h : IsModularDeligneProduct k T θ θ' θE) (h' : IsModularDeligneProduct k T' θ θ' θE') :
    ∃ (F : E ≌ E') (_ : F.functor.Additive) (_ : F.functor.Linear k),
      Nonempty (T ⋙ F.functor ≅ T') ∧
        ∀ Z : E, F.functor.map (θE.hom.app Z) = θE'.hom.app (F.functor.obj Z) := by
  obtain ⟨F, hA, hL, ⟨i⟩⟩ := h.2.2.1.exists_equivalence h'.2.2.1
  exact ⟨F, hA, hL, ⟨i⟩, fun Z => h.2.2.2.2.map_app_of_iso h.2.2.1 h'.2.2.2.2 F.functor i Z⟩

end Structure

/-! ### Vector spaces -/

section Vec

variable (k : Type u) [Field k]

/-- Finite-dimensional vector spaces, with the trivial twist, are the Deligne product of two
copies of themselves by the tensor product functor. -/
theorem isModularDeligneProduct_tensor_fgModuleCat :
    IsModularDeligneProduct k (tensor (FGModuleCat.{u} k)) (Iso.refl _) (Iso.refl _)
      (Iso.refl _) :=
  ⟨fgModuleCat_isModular_refl k, fgModuleCat_isModular_refl k,
    isDeligneProduct_tensor_fgModuleCat k, isProdBraided_tensor_fgModuleCat k,
    isProdTwist_refl _⟩

/-- On finite-dimensional vector spaces, with the tensor product functor, the scalar twists
`a`, `b` on the factors and `c` on the product form a Deligne product of modular categories
only when `a = b = c = 1`. -/
theorem isModularDeligneProduct_tensor_fgModuleCat_scalarTwist_iff (a b c : kˣ) :
    IsModularDeligneProduct k (tensor (FGModuleCat.{u} k)) (scalarTwist (FGModuleCat.{u} k) a)
      (scalarTwist (FGModuleCat.{u} k) b) (scalarTwist (FGModuleCat.{u} k) c) ↔
      a = 1 ∧ b = 1 ∧ c = 1 := by
  have key : ∀ x : kˣ, IsModular k (scalarTwist (FGModuleCat.{u} k) x) → x = 1 := by
    intro x hx
    have h1 := hx.1.2.1.app_unit
    rw [scalarTwist_hom_app] at h1
    have h2 : ((x : k) - 1) • 𝟙 (𝟙_ (FGModuleCat.{u} k)) = 0 := by
      rw [sub_smul, one_smul, h1, sub_self]
    exact Units.ext (sub_eq_zero.mp
      ((smul_eq_zero.mp h2).resolve_right (fgModuleCat_id_unit_ne_zero k)))
  have hone : scalarTwist (FGModuleCat.{u} k) (1 : kˣ) = Iso.refl _ := by
    ext X
    rw [scalarTwist_hom_app, Units.val_one, one_smul]
    rfl
  constructor
  · intro h
    have ha := key a h.1
    have hb := key b h.2.1
    refine ⟨ha, hb, ?_⟩
    rw [((isProdTwist_tensor_fgModuleCat_iff k a b c).1 h.2.2.2.2), ha, hb, one_mul]
  · rintro ⟨rfl, rfl, rfl⟩
    rw [hone]
    exact isModularDeligneProduct_tensor_fgModuleCat k

end Vec

/-! ### Graded vector spaces -/

section Graded

open VecG mulAbelianCocycles₃

variable {k : Type u} [Field k] {G : Type v₁} [CommGroup G] {H : Type v₂} [CommGroup H]
  {ζ : mulAbelianCocycles₃ G kˣ} {ζ' : mulAbelianCocycles₃ H kˣ}

/-- Graded vector spaces.  For abelian groups `G` and `H` with abelian 3-cocycles whose
categories of graded vector spaces are modular, `Vec_{G × H}` with the product cocycle and its
ribbon twist is the Deligne product of `Vec_G` and `Vec_H`, by the external product functor. -/
theorem isModularDeligneProduct_external (hζ : IsModular k (twist ζ))
    (hζ' : IsModular k (twist ζ')) :
    IsModularDeligneProduct k (external ζ ζ') (twist ζ) (twist ζ') (twist (prod ζ ζ')) :=
  ⟨hζ, hζ', isDeligneProduct_external ζ ζ', isProdBraided_external ζ ζ',
    isProdTwist_external_twist ζ ζ'⟩

/-- The ribbon twist of `Vec_{G × H}` multiplied by the automorphism of a character of `G × H`
makes `Vec_{G × H}` the Deligne product of the modular categories `Vec_G` and `Vec_H` only for
the trivial character. -/
theorem isModularDeligneProduct_external_twist_trans_charAut_iff (hζ : IsModular k (twist ζ))
    (hζ' : IsModular k (twist ζ')) (Ξ : G × H →* kˣ) :
    IsModularDeligneProduct k (external ζ ζ') (twist ζ) (twist ζ')
      (twist (prod ζ ζ') ≪≫ charAut _ Ξ) ↔ Ξ = 1 :=
  ⟨fun h => (isProdTwist_external_twist_trans_charAut_iff ζ ζ' Ξ).1 h.2.2.2.2,
    fun h => ⟨hζ, hζ', isDeligneProduct_external ζ ζ', isProdBraided_external ζ ζ',
      (isProdTwist_external_twist_trans_charAut_iff ζ ζ' Ξ).2 h⟩⟩

end Graded

section Semion

open VecG mulAbelianCocycles₃

/-- Vector spaces, as the graded vector spaces of the trivial group, are modular. -/
theorem isModular_twist_unit : IsModular ℂ (twist (1 : mulAbelianCocycles₃ Unit ℂˣ)) :=
  (isModular_twist_iff _).2 fun _ _ => Subsingleton.elim _ _

/-- The Deligne product of vector spaces and the semion category `Vec_{ℤ/2}`: graded vector
spaces of the group with two elements, with the external product functor. -/
theorem isModularDeligneProduct_external_unit_semion :
    IsModularDeligneProduct ℂ (external (1 : mulAbelianCocycles₃ Unit ℂˣ) semion) (twist 1)
      (twist semion) (twist (prod 1 semion)) :=
  isModularDeligneProduct_external isModular_twist_unit isModular_semion

/-- The Deligne product of two copies of the semion category. -/
theorem isModularDeligneProduct_external_semion :
    IsModularDeligneProduct ℂ (external semion semion) (twist semion) (twist semion)
      (twist (prod semion semion)) :=
  isModularDeligneProduct_external isModular_semion isModular_semion

/-- The semion category has two classes of simple objects. -/
theorem card_semionClass : Nat.card SemionClass = 2 := by
  rw [← Nat.card_congr (simpleClassEquiv ℂ (toCocycle semion))]
  simp [Nat.card_eq_fintype_card]

/-- The product of vector spaces and the semion category has two classes of simple objects,
and the product of two copies of the semion category has four. -/
theorem card_simpleClass_external_semion :
    Nat.card (SimpleClass (VecG ℂ (toCocycle (prod (1 : mulAbelianCocycles₃ Unit ℂˣ)
        semion)))) = 2 ∧
      Nat.card (SimpleClass (VecG ℂ (toCocycle (prod semion semion)))) = 4 := by
  have h1 : Nat.card (SimpleClass (VecG ℂ (toCocycle (1 : mulAbelianCocycles₃ Unit ℂˣ)))) =
      1 := by
    rw [← Nat.card_congr (simpleClassEquiv ℂ (toCocycle (1 : mulAbelianCocycles₃ Unit ℂˣ)))]
    simp
  rw [isModularDeligneProduct_external_unit_semion.card_simpleClass,
    isModularDeligneProduct_external_semion.card_simpleClass, h1]
  change 1 * Nat.card SemionClass = 2 ∧ Nat.card SemionClass * Nat.card SemionClass = 4
  rw [card_semionClass]
  exact ⟨rfl, rfl⟩

/-- In every Deligne product of two copies of the semion category along the external product
functor, the product of the two semions has twist `i * i = -1`. -/
theorem IsModularDeligneProduct.twistScalar_external_semion
    {θE : 𝟭 (VecG ℂ (toCocycle (prod semion semion))) ≅ 𝟭 _}
    (h : IsModularDeligneProduct ℂ (external semion semion) (twist semion) (twist semion) θE) :
    twistScalar ℂ θE ((external semion semion).obj
      (single ℂ _ genTwo, single ℂ _ genTwo)) = -1 := by
  rw [h.twistScalar_map inferInstance inferInstance, twistScalar_twist_single,
    semion_braid, if_pos ⟨rfl, rfl⟩]
  simp [imagUnit]

/-- Two copies of super vector spaces: the external product functor is a Deligne product
functor of pre-modular categories, braided for the product braiding and compatible with the
ribbon twists, but it is not a Deligne product of modular categories, and the product is not
modular. -/
theorem not_isModularDeligneProduct_external_fermion :
    IsPremodular ℂ (twist fermion) ∧ IsDeligneProduct ℂ (external fermion fermion) ∧
      IsProdBraided (external fermion fermion) ∧
      IsProdTwist (external fermion fermion) (twist fermion) (twist fermion)
        (twist (prod fermion fermion)) ∧
      ¬ IsModular ℂ (twist (prod fermion fermion)) ∧
      ¬ IsModularDeligneProduct ℂ (external fermion fermion) (twist fermion) (twist fermion)
        (twist (prod fermion fermion)) := by
  refine ⟨isPremodular_twist fermion, isDeligneProduct_external _ _, isProdBraided_external _ _,
    isProdTwist_external_twist _ _, ?_, fun h => not_isModular_fermion h.1⟩
  intro h
  have h1 := (isModular_twist_iff _).1 h (genTwo, 1) fun x => by
    change fermion.1.2 genTwo x.1 * fermion.1.2 1 x.2 * (fermion.1.2 x.1 genTwo *
      fermion.1.2 x.2 1) = 1
    rw [mul_mul_mul_comm, fermion_pairing, fermion_pairing, one_mul]
  exact one_ne_genTwo (congrArg Prod.fst h1).symm

end Semion

end TensorCat
