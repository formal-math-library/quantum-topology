import Canon.CategoryTheory.Monoidal.Symmetric.Super
import Canon.Lemmas.ModularExtension.VecG
import Canon.Lemmas.TensorCat.SlightlyDegenerate
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.ModularExtension.Basic
import Canon.TensorCat.SlightlyDegenerate
import Canon.TensorCat.SuperVec.Sanity

/-!
# Tests for slightly degenerate braided fusion categories

`TensorCat.IsSlightlyDegenerate k C` says that the Müger centre of the braided fusion category
`C` over `k` is braided equivalent to the category `TensorCat.SuperVec k` of super vector
spaces.

Examples, over any field `k`:

* `sVec` itself is slightly degenerate;
* when `2 ≠ 0`, the product of `sVec` and the toric code is slightly degenerate; it is not
  symmetric and not equivalent to `sVec`, its Müger centre being a proper subcategory.

Non-examples, when `2 ≠ 0` in `k`:

* a pointed braided category in which every transparent line has trivial self-braiding;
* the toric code, which is non-degenerate;
* the `ℤ/2`-graded vector spaces with the exchange of the factors without sign, the
  representations of `ℤ/2`: all objects are transparent and there are two classes of simple
  objects, as for `sVec`, but the braidings differ;
* over the complex numbers, the product of `sVec` and the representations of `ℤ/2`, whose Müger
  centre contains `sVec` but has four classes of simple objects.

In characteristic `2`, outside the source's domain, the sign disappears and the `ℤ/2`-graded
vector spaces with the plain exchange are slightly degenerate.

Properties: a slightly degenerate category has a transparent fermion; its Müger centre has two
classes of simple objects and, when `2 ≠ 0`, is not trivial, so that a non-degenerate category
is not slightly degenerate, and contains no transparent boson besides the unit object; the
property is invariant under braided equivalence.

Links: over the complex numbers the Müger centre may be compared with the category
`TensorCat.SVec` of representations of `ℤ/2` with the Koszul sign instead, and a unitary
braided fusion category with its ribbon structure of positive dimensions is super-modular
(`TensorCat.IsSuperModular`) exactly when it is slightly degenerate.
-/

namespace TensorCat

namespace SlightlyDegenerateSanity

open CategoryTheory MonoidalCategory groupCohomology VecG

universe w v u

section Examples

variable (k : Type u) [Field k]

/-- The category of super vector spaces over `k` is a fusion category. -/
instance isFusion_superVec : IsFusion k (SuperVec k).1 :=
  VecG.isFusion

/-- The category `sVec` of super vector spaces is slightly degenerate: all its objects are
transparent, so that it is its own Müger centre. -/
theorem isSlightlyDegenerate_superVec : IsSlightlyDegenerate k (SuperVec k).1 :=
  isBraidedEquivalent_mugerCenter k
    (VecG k (mulAbelianCocycles₃.toCocycle (sVecCocycle k)))
    fun _ => by rw [mugerCenter_sVec]; trivial

/-- When `2 ≠ 0`, the product of super vector spaces and the toric code is slightly
degenerate: its transparent objects are those of the first factor. -/
theorem isSlightlyDegenerate_sVecToric (h2 : (2 : k) ≠ 0) :
    IsSlightlyDegenerate k (VecG k (mulAbelianCocycles₃.toCocycle (sVecToricCocycle k))) := by
  have := pushforward_sVecToSVecToric_full k
  exact (isBraidedEquivalent_mugerCenter_of_essImage k
    (pushforward (sVecToSVecToric k).toCocycleHom) (essImage_sVecToSVecToric k h2)).symm

/-- The product of super vector spaces and the toric code is not braided equivalent to the
category of super vector spaces: it has eight classes of simple objects, not two.  When
`2 ≠ 0` its line of degree `(0, 1, 0)` is not transparent. -/
theorem not_isBraidedEquivalent_sVecToric :
    ¬ IsBraidedEquivalent k (VecG k (mulAbelianCocycles₃.toCocycle (sVecToricCocycle k)))
        (SuperVec k).1 ∧
      ((2 : k) ≠ 0 → ¬ mugerCenter (VecG k (mulAbelianCocycles₃.toCocycle (sVecToricCocycle k)))
        (single k _ (Multiplicative.ofAdd ((0, 1, 0) : ZMod 2 × ZMod 2 × ZMod 2)))) := by
  refine ⟨?_, not_mugerCenter_sVecToric_single k⟩
  rintro ⟨F, _, ⟨_, _, _, _, _⟩, _⟩
  have h := (rank_eq_of_equivalence F.asEquivalence).symm.trans (VecG.rank_eq k _)
  rw [show rank (SuperVec k).1 = 2 from VecG.rank_sVec k, Nat.card_eq_fintype_card] at h
  exact absurd h (by decide)

end Examples

section NonExamples

variable {k : Type u} [Field k] {G : Type} [CommGroup G] [Finite G]
  {ζ : mulAbelianCocycles₃ G kˣ}

/-- When `2 ≠ 0`, a pointed braided category in which the elements `g` of the radical of the
double braiding pairing have `c g g = 1` is not slightly degenerate: it has no transparent
fermion. -/
theorem not_isSlightlyDegenerate_of_braid_self_eq_one (h2 : (2 : k) ≠ 0)
    (hζ : ∀ g : G, (∀ h : G, ζ.1.2 g h * ζ.1.2 h g = 1) → ζ.1.2 g g = 1) :
    ¬ IsSlightlyDegenerate k (VecG k (mulAbelianCocycles₃.toCocycle ζ)) := by
  intro h
  obtain ⟨X, hX, hβ, he, -⟩ := h.exists_fermion
  exact not_exists_transparent_fermion h2 hζ ⟨X, hX, hβ, he⟩

variable (k)

/-- When `2 ≠ 0`, the toric code is not slightly degenerate: it is non-degenerate. -/
theorem not_isSlightlyDegenerate_toric (h2 : (2 : k) ≠ 0) :
    HasTrivialMugerCenter (VecG k (mulAbelianCocycles₃.toCocycle (toricCocycle k))) ∧
      ¬ IsSlightlyDegenerate k (VecG k (mulAbelianCocycles₃.toCocycle (toricCocycle k))) :=
  ⟨VecG.hasTrivialMugerCenter (toricCocycle_nondegenerate h2), fun h =>
    h.not_hasTrivialMugerCenter h2 (VecG.hasTrivialMugerCenter (toricCocycle_nondegenerate h2))⟩

/-- When `2 ≠ 0`, the category of `ℤ/2`-graded vector spaces with the exchange of the two
factors without sign as braiding, the representations of `ℤ/2`, is not slightly degenerate,
although all its objects are transparent and it has two classes of simple objects, as the
super vector spaces have: its odd line has trivial braiding with itself. -/
theorem not_isSlightlyDegenerate_exchange (h2 : (2 : k) ≠ 0) :
    mugerCenter (VecG k (mulAbelianCocycles₃.toCocycle
        (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ))) = ⊤ ∧
      rank (VecG k (mulAbelianCocycles₃.toCocycle
        (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ))) = 2 ∧
      ¬ IsSlightlyDegenerate k (VecG k (mulAbelianCocycles₃.toCocycle
        (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ))) := by
  refine ⟨mugerCenter_one, ?_, not_isSlightlyDegenerate_of_braid_self_eq_one h2 fun _ _ => rfl⟩
  rw [VecG.rank_eq, Nat.card_eq_fintype_card]
  rfl

/-- Over the complex numbers, the product of super vector spaces and the representations of
`ℤ/2` is not slightly degenerate, although it has a transparent fermion: its Müger centre is
the whole category, with four classes of simple objects. -/
theorem not_isSlightlyDegenerate_sVecRep :
    (∃ X : VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecRepCocycle ℂ)),
      mugerCenter _ X ∧ (β_ X X).hom = -𝟙 (X ⊗ X) ∧ Nonempty (X ⊗ X ≅ 𝟙_ _) ∧
        ¬ Nonempty (X ≅ 𝟙_ _)) ∧
      ¬ IsSlightlyDegenerate ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecRepCocycle ℂ))) :=
  ⟨exists_fermion_sVecRep, fun h =>
    absurd (h.rank_mugerCenter.symm.trans rank_mugerCenter_sVecRep) (by decide)⟩

/-- In characteristic `2`, outside the source's domain, the Koszul sign is `1`: the
`ℤ/2`-graded vector spaces with the exchange of the factors without sign are the super vector
spaces, and they are slightly degenerate. -/
theorem isSlightlyDegenerate_exchange_of_two_eq_zero (h2 : (2 : k) = 0) :
    IsSlightlyDegenerate k (VecG k (mulAbelianCocycles₃.toCocycle
      (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ))) := by
  have h : sVecCocycle k = 1 := by
    refine Subtype.ext (Prod.ext rfl (funext fun a => funext fun b => ?_))
    change zsign k (a.toAdd * b.toAdd) = 1
    unfold zsign
    split_ifs
    · rfl
    · exact Units.ext (by rw [Units.val_neg, Units.val_one]; linear_combination -h2)
  rw [← h]
  exact isSlightlyDegenerate_superVec k

end NonExamples

section Properties

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

/-- A slightly degenerate braided fusion category has a transparent fermion: a transparent
object with self-braiding `-𝟙` whose tensor square is the unit object and which is not
isomorphic to the unit object. -/
theorem exists_fermion (h : IsSlightlyDegenerate k C) :
    ∃ X : C, mugerCenter C X ∧ (β_ X X).hom = -𝟙 (X ⊗ X) ∧ Nonempty (X ⊗ X ≅ 𝟙_ C) ∧
      ¬ Nonempty (X ≅ 𝟙_ C) :=
  h.exists_fermion

/-- The Müger centre of a slightly degenerate braided fusion category has two classes of
simple objects. -/
theorem rank_mugerCenter (h : IsSlightlyDegenerate k C) :
    rank (mugerCenter C).FullSubcategory = 2 :=
  h.rank_mugerCenter

/-- When `2 ≠ 0`, a slightly degenerate braided fusion category is degenerate: its Müger
centre is not trivial. -/
theorem not_hasTrivialMugerCenter (h2 : (2 : k) ≠ 0) (h : IsSlightlyDegenerate k C) :
    ¬ HasTrivialMugerCenter C :=
  h.not_hasTrivialMugerCenter h2

/-- When `2 ≠ 0`, a non-degenerate braided fusion category is not slightly degenerate. -/
theorem not_isSlightlyDegenerate_of_hasTrivialMugerCenter (h2 : (2 : k) ≠ 0)
    (h : HasTrivialMugerCenter C) : ¬ IsSlightlyDegenerate k C :=
  fun hC => hC.not_hasTrivialMugerCenter h2 h

/-- When `2 ≠ 0`, a slightly degenerate braided fusion category has no transparent boson: a
transparent object whose braiding with itself is the identity is the unit object or zero.  So
its Müger centre contains no copy of the representations of a non-trivial group, in which the
braiding of every object with itself is the exchange of the factors. -/
theorem nonempty_iso_unit_or_id_eq_zero (h2 : (2 : k) ≠ 0) (h : IsSlightlyDegenerate k C)
    {X : C} (hX : mugerCenter C X) (hβ : (β_ X X).hom = 𝟙 (X ⊗ X)) :
    Nonempty (X ≅ 𝟙_ C) ∨ 𝟙 X = 0 := by
  obtain ⟨F, _, ⟨_, _, _, _, _⟩, _⟩ := h
  have hβ' : (β_ (⟨X, hX⟩ : (mugerCenter C).FullSubcategory) ⟨X, hX⟩).hom = 𝟙 _ :=
    (mugerCenter C).ι.map_injective hβ
  rcases SuperVecSanity.nonempty_iso_unit_or_id_eq_zero k h2 _
    (braiding_self_eq_id_of_braided F _ hβ') with ⟨⟨e⟩⟩ | h0
  · exact Or.inl ⟨(mugerCenter C).ι.mapIso (F.preimageIso (e ≪≫ Functor.Monoidal.εIso F))⟩
  · refine Or.inr ?_
    have h1 : 𝟙 (⟨X, hX⟩ : (mugerCenter C).FullSubcategory) = 0 :=
      F.map_injective (by rw [F.map_id, F.map_zero]; exact h0)
    exact congrArg (mugerCenter C).ι.map h1

/-- Braided equivalent braided fusion categories are slightly degenerate together. -/
theorem isSlightlyDegenerate_iff_of_isBraidedEquivalent {D : Type u} [Category.{v} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D] [IsFusion k D]
    (e : IsBraidedEquivalent k C D) : IsSlightlyDegenerate k C ↔ IsSlightlyDegenerate k D :=
  ⟨fun h => h.of_isBraidedEquivalent e, fun h => h.of_isBraidedEquivalent e.symm⟩

end Properties

section Links

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [IsFusion ℂ B]

/-- Over the complex numbers the super vector spaces may be taken as the representations of
`ℤ/2` with the Koszul sign, `TensorCat.SVec`: a braided fusion category is slightly degenerate
exactly when its Müger centre is braided equivalent to `TensorCat.SVec`. -/
theorem isSlightlyDegenerate_iff_sVec :
    IsSlightlyDegenerate ℂ B ↔
      IsBraidedEquivalent ℂ (mugerCenter B).FullSubcategory SVec.1 :=
  ⟨fun h => IsBraidedEquivalent.trans h isBraidedEquivalent_sVec,
    fun h => IsBraidedEquivalent.trans h isBraidedEquivalent_sVec.symm⟩

/-- A unitary braided fusion category with a ribbon structure is super-modular exactly when
the ribbon structure makes it pre-modular with positive dimensions and the category is
slightly degenerate. -/
theorem isSuperModular_iff [RightRigidCategory B] [DaggerCategory B]
    [IsUnitaryBraidedFusion B] (θ : 𝟭 B ≅ 𝟭 B) :
    IsSuperModular B θ ↔ IsPremodular ℂ θ ∧
      (∀ X : B, Simple X → ∃ r : ℝ, 0 < r ∧ ribbonScalarDim ℂ θ X = (r : ℂ)) ∧
        IsSlightlyDegenerate ℂ B :=
  ⟨fun h => ⟨h.1, h.2.1, isSlightlyDegenerate_iff_sVec.2 h.2.2⟩,
    fun h => ⟨h.1, h.2.1, isSlightlyDegenerate_iff_sVec.1 h.2.2⟩⟩

/-- A super-modular category is slightly degenerate. -/
theorem isSlightlyDegenerate_of_isSuperModular [RightRigidCategory B] [DaggerCategory B]
    [IsUnitaryBraidedFusion B] {θ : 𝟭 B ≅ 𝟭 B} (h : IsSuperModular B θ) :
    IsSlightlyDegenerate ℂ B :=
  ((isSuperModular_iff θ).1 h).2.2

end Links

end SlightlyDegenerateSanity

end TensorCat
