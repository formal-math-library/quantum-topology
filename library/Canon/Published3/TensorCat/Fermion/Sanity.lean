import Canon.Lemmas.SharedLemmasB.SuperVectorCategory
import Canon.Lemmas.BraidRep.SimpleMap
import Canon.Lemmas.ModularExtension.SpinModular
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.SVec
import Canon.Lemmas.TensorCat.VecG.SingleBraiding
import Canon.ModularExtension.SuperModularFermion
import Canon.Published3.TensorCat.Fermion
import Canon.TensorCat.SuperVec.Sanity

/-!
# Tests for fermions and super vector spaces

Fermions:

* in the vector spaces graded by an abelian group, with the associativity and the braiding of an
  abelian 3-cocycle `(ω, c)`, the line `δ_g` is a fermion exactly when `g² = 1` and `c(g, g) = -1`;
* the odd line is a fermion, and the unit object is none unless `2 = 0`;
* link with `TensorCat.IsFermion`, which asks for an invertible object of twist `-1`: among the
  lines of order two of a pointed category the two notions agree.

The category of super vector spaces:

* `TensorCat.SuperVec k` and `TensorCat.SVec` are examples;
* over an algebraically closed field, a braided fusion category is an example exactly when it is
  braided equivalent to `TensorCat.SuperVec k`;
* an example has two classes of simple objects;
* the `ℤ/2`-graded vector spaces with the exchange of the factors without sign are no example.
-/

namespace Published3.FermionTest

universe u v w

open CategoryTheory MonoidalCategory TensorCat groupCohomology

section Lines

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- The fermions among the graded lines. -/
theorem isFermion_single_iff (g : G) :
    IsFermion (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g) ↔
      g * g = 1 ∧ (ζ.1.2 g g : k) = -1 := by
  have h0 : 𝟙 (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g ⊗ VecG.single k _ g) ≠ 0 :=
    VecG.id_single_tensor_single_ne_zero g g
  have h1 : Nonempty (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g ⊗ VecG.single k _ g ≅
      𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ))) ↔ g * g = 1 := by
    obtain ⟨e⟩ := VecG.nonempty_single_tensor_single_iso (k := k)
      (ω := mulAbelianCocycles₃.toCocycle ζ) g g
    exact ⟨fun ⟨e'⟩ => VecG.single_iso_iff.1 ⟨e.symm ≪≫ e'⟩,
      fun h => ⟨e ≪≫ (VecG.single_iso_iff.2 h).some⟩⟩
  have h2 : (β_ (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g) (VecG.single k _ g)).hom =
      -𝟙 (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g ⊗ VecG.single k _ g) ↔
        (ζ.1.2 g g : k) = -1 := by
    rw [VecG.braiding_hom_single_self, ← neg_one_smul k (𝟙 _)]
    exact (smul_left_injective k h0).eq_iff
  rw [IsFermion, h1, h2]
  exact and_iff_right (VecG.single_simple g)

/-- When `2 ≠ 0`, there is no fermion for the exchange of the factors without sign. -/
theorem not_isFermion_of_trivial_braiding (h2 : (2 : k) ≠ 0)
    (f : VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ))) : ¬ IsFermion f := by
  rintro ⟨hf, -, hβ⟩
  obtain ⟨i, hi⟩ := VecG.exists_iso_single_of_simple f
  have h1 := braiding_self_eq_smul_of_iso (asIso (VecG.incl f i)).symm
    (hβ.trans (neg_one_smul k (𝟙 (f ⊗ f))).symm)
  rw [VecG.braiding_hom_single_self] at h1
  have h3 : (1 : k) = -1 :=
    smul_left_injective k (VecG.id_single_tensor_single_ne_zero (f.deg i) (f.deg i)) h1
  exact h2 (by linear_combination h3)

/-- In a pointed category, the fermions of `TensorCat.IsFermion` of order two are the fermions. -/
theorem isFermion_single_iff_isFermion_twist (ζ : mulAbelianCocycles₃ G ℂˣ) (g : G) (hg : g * g = 1) :
    IsFermion (VecG.single ℂ (mulAbelianCocycles₃.toCocycle ζ) g) ↔
      TensorCat.IsFermion (VecG.twist ζ) (VecG.single ℂ (mulAbelianCocycles₃.toCocycle ζ) g) := by
  rw [isFermion_single_iff, TensorCat.IsFermion, twistScalar, VecG.endScalar_twist_single]
  exact and_congr_left fun _ => iff_of_true hg
    (VecG.isInvertible_single _ g)

end Lines

section SuperVectorSpaces

variable (k : Type w) [Field k]

/-- The odd line is a fermion. -/
theorem isFermion_oddLine : IsFermion (SuperVecSanity.oddLine k) :=
  ⟨SuperVecSanity.simple_oddLine k, SuperVecSanity.nonempty_oddLine_tensor_oddLine_iso_unit k,
    SuperVecSanity.braiding_oddLine k⟩

/-- The super vector spaces are an example. -/
theorem isSuperVectorCategory_superVec : IsSuperVectorCategory k (SuperVec k).1 :=
  ⟨SuperVecSanity.isFusion k, SuperVecSanity.mugerCenter_eq_top k, SuperVecSanity.oddLine k,
    isFermion_oddLine k, SuperVecSanity.isEmpty_oddLine_iso_unit k,
    fun S _ => SuperVecSanity.nonempty_iso_unit_or_oddLine k S⟩

/-- The odd line among the complex super vector spaces is a fermion. -/
theorem isFermion_sVec_fermion : IsFermion SVec.fermion :=
  ⟨SVec.simple_fermion, SVec.nonempty_fermion_tensor_fermion_iso_unit, SVec.braiding_fermion_fermion⟩

/-- The complex super vector spaces are an example. -/
theorem isSuperVectorCategory_sVec : IsSuperVectorCategory ℂ SVec.1 :=
  ⟨SVec.isFusion, SVec.mugerCenter_eq_top, SVec.fermion, isFermion_sVec_fermion,
    not_nonempty_iff.1 SVec.not_nonempty_fermion_iso_unit,
    fun S _ => SVec.nonempty_iso_unit_or_fermion_of_simple S⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]

/-- There are two classes of simple objects. -/
theorem rank_eq_two (h : IsSuperVectorCategory k C) : rank C = 2 := by
  obtain ⟨hC, -, f, ⟨hf, -⟩, hf1, hall⟩ := h
  have h1 : Simple (𝟙_ C) := IsFusion.simple_unit k C
  refine Nat.card_eq_two_iff.2 ⟨SimpleClass.mk (𝟙_ C), SimpleClass.mk f, fun he =>
    hf1.false ((SimpleClass.mk_eq_mk_iff _ _).1 he).some.symm, Set.eq_univ_of_forall fun a => ?_⟩
  obtain ⟨X, hX⟩ : ∃ (X : C) (_ : Simple X), SimpleClass.mk X = a :=
    ⟨a.out, inferInstance, SimpleClass.mk_out a⟩
  obtain ⟨hX, rfl⟩ := hX
  exact (hall X hX).imp (SimpleClass.mk_eq_mk_iff _ _).2 (SimpleClass.mk_eq_mk_iff _ _).2

/-- A group whose graded vector spaces are an example has two elements. -/
theorem card_eq_two_of_isSuperVectorCategory {G : Type u} [CommGroup G]
    (ζ : mulAbelianCocycles₃ G kˣ)
    (h : IsSuperVectorCategory k (VecG k (mulAbelianCocycles₃.toCocycle ζ))) : Nat.card G = 2 :=
  (VecG.rank_eq k _).symm.trans (rank_eq_two k h)

/-- Over an algebraically closed field, the notion is that of being braided equivalent to the super
vector spaces. -/
theorem isSuperVectorCategory_iff_isBraidedEquivalent [IsAlgClosed k] [IsFusion k C] :
    IsSuperVectorCategory k C ↔ IsBraidedEquivalent k (SuperVec k).1 C := by
  refine ⟨fun ⟨_, _, f, hf, hf1, hall⟩ =>
    SharedLemmasB.SuperVectorCategory.isBraidedEquivalent_superVec hf.1 hf1 hf.2.1 hf.2.2 hall, ?_⟩
  rintro ⟨F, hF, ⟨hadd, hlin, -⟩, hE⟩
  have hodd := isFermion_oddLine k
  have hsymm : ∀ X : C, mugerCenter C X := fun X =>
    (mugerCenter C).prop_of_iso (F.objObjPreimageIso X) (mugerCenter_map_of_essSurj F
      (SuperVecSanity.mugerCenter_eq_top k ▸ trivial))
  refine ⟨inferInstance, eq_top_iff.2 fun X _ => hsymm X, F.obj (SuperVecSanity.oddLine k),
    ⟨(BraidRep.simple_map_iff F _).2 hodd.1, ?_, ?_⟩, ⟨fun e => ?_⟩, fun S hS => ?_⟩
  · exact ⟨Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso hodd.2.1.some ≪≫ (Functor.Monoidal.εIso F).symm⟩
  · have h := map_braiding_self_eq_smul F (s := (-1 : k)) (hodd.2.2.trans (neg_one_smul k _).symm)
    rwa [neg_one_smul] at h
  · exact (SuperVecSanity.isEmpty_oddLine_iso_unit k).false
      (F.preimageIso (e ≪≫ Functor.Monoidal.εIso F))
  · have hS' : Simple (F.objPreimage S) :=
      (BraidRep.simple_map_iff F _).1 (Simple.of_iso (F.objObjPreimageIso S))
    exact (SuperVecSanity.nonempty_iso_unit_or_oddLine k (F.objPreimage S)).imp
      (fun ⟨e⟩ => ⟨(F.objObjPreimageIso S).symm ≪≫ F.mapIso e ≪≫ (Functor.Monoidal.εIso F).symm⟩)
      fun ⟨e⟩ => ⟨(F.objObjPreimageIso S).symm ≪≫ F.mapIso e⟩

/-- When `2 ≠ 0`, the `ℤ/2`-graded vector spaces with the exchange of the factors without sign are
no example. -/
theorem not_isSuperVectorCategory_exchange (h2 : (2 : k) ≠ 0) :
    ¬ IsSuperVectorCategory k (VecG k (mulAbelianCocycles₃.toCocycle
      (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ))) :=
  fun ⟨_, _, f, hf, _⟩ => not_isFermion_of_trivial_braiding h2 f hf

end SuperVectorSpaces

end Published3.FermionTest
