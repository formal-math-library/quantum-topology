/-
Tests for the multiplication functor of a braided linear monoidal category.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.TensorExchange
import Canon.Lemmas.TensorCat.VecG.Multiplication
import Canon.TensorCat.Deligne.Sanity
import Canon.TensorCat.MultiplicationFunctor

/-!
# Tests for the multiplication functor

General properties, for a multiplication functor `M` of `D` on a Deligne product
`T : D × D ⥤ P`:

* `M (X ⊠ Y) ≅ X ⊗ Y`, and the restrictions of `M` to the two factors are the identity:
  `M (X ⊠ 𝟙) ≅ X` and `M (𝟙 ⊠ Y) ≅ Y`;
* the tensor product of the Deligne product is the componentwise one on the objects `X ⊠ Y`,
  and `M ((X₁ ⊠ Y₁) ⊗ (X₂ ⊠ Y₂)) ≅ (X₁ ⊗ X₂) ⊗ (Y₁ ⊗ Y₂)`;
* the two comparison morphisms `M (X ⊠ 𝟙) ⊗ M (𝟙 ⊠ Y) ⟶ M (X ⊠ Y)` and
  `M (𝟙 ⊠ Y) ⊗ M (X ⊠ 𝟙) ⟶ M (X ⊠ Y)` given by the tensor structure of `M` differ by the
  braiding of `D`: the relative braiding of the two factors is the braiding;
* two multiplication functors on the same Deligne product are isomorphic.

Examples and non-examples:

* finite-dimensional vector spaces are their own Deligne square by the tensor product, and
  the identity functor is a multiplication functor;
* graded vector spaces `Vec_G` with the braiding of a bicharacter `c`, which need not be
  symmetric: on the Deligne product `Vec_{G × G}` the functor that multiplies degrees, with
  the tensor structure of a bicharacter `b`, is a multiplication functor exactly when
  `b = c`.  So the tensor structure of `c` gives a multiplication functor; for the integers
  and `c (m, n) = 2 ^ (m * n)` the trivial tensor structure does not, and neither does the
  tensor structure of the transpose inverse of `c`, which is the braiding used the other way
  round (Mathlib's monoidal structure on the tensor product functor);
* for a non-trivial group `G` the identity functor of `Vec_G` is not a multiplication functor
  on `T = ⊗`, because `⊗` does not exhibit `Vec_G` as its own Deligne square.
-/

namespace TensorCat.MultiplicationFunctorSanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal groupCohomology
open VecG

universe w v u₁ u₂ u

section General

variable {k : Type w} [Field k]
  {D : Type u₁} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D]
  {P : Type u₂} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P]
  {T : D × D ⥤ P} [T.Monoidal] {M : P ⥤ D} [M.Monoidal] [M.Additive] [M.Linear k]

/-- Value on objects. A multiplication functor sends `X ⊠ Y` to `X ⊗ Y`. -/
theorem nonempty_obj_iso (h : IsMultiplicationFunctor k T M) (X Y : D) :
    Nonempty (M.obj (T.obj (X, Y)) ≅ X ⊗ Y) := by
  obtain ⟨e, -⟩ := h.exists_iso
  exact ⟨e.app (X, Y)⟩

/-- Value on tensor products. The tensor product of `X₁ ⊠ Y₁` and `X₂ ⊠ Y₂` in the Deligne
product is the componentwise one, `(X₁ ⊗ X₂) ⊠ (Y₁ ⊗ Y₂)`, and a multiplication functor sends
it to `(X₁ ⊗ X₂) ⊗ (Y₁ ⊗ Y₂)`. -/
theorem nonempty_obj_tensor_iso (h : IsMultiplicationFunctor k T M) (X₁ Y₁ X₂ Y₂ : D) :
    Nonempty (T.obj (X₁, Y₁) ⊗ T.obj (X₂, Y₂) ≅ T.obj (X₁ ⊗ X₂, Y₁ ⊗ Y₂)) ∧
      Nonempty (M.obj (T.obj (X₁, Y₁) ⊗ T.obj (X₂, Y₂)) ≅ (X₁ ⊗ X₂) ⊗ (Y₁ ⊗ Y₂)) := by
  obtain ⟨e, -⟩ := h.exists_iso
  exact ⟨⟨Functor.Monoidal.μIso T (X₁, Y₁) (X₂, Y₂)⟩,
    ⟨M.mapIso (Functor.Monoidal.μIso T (X₁, Y₁) (X₂, Y₂)) ≪≫ e.app (X₁ ⊗ X₂, Y₁ ⊗ Y₂)⟩⟩

/-- Property. The restriction of a multiplication functor to the first factor of the Deligne
product is the identity: `M (X ⊠ 𝟙) ≅ X`. -/
theorem nonempty_obj_fst_iso (h : IsMultiplicationFunctor k T M) (X : D) :
    Nonempty (M.obj (T.obj (X, 𝟙_ D)) ≅ X) := by
  obtain ⟨e, -⟩ := h.exists_iso
  exact ⟨e.app (X, 𝟙_ D) ≪≫ ρ_ X⟩

/-- Property. The restriction of a multiplication functor to the second factor of the Deligne
product is the identity: `M (𝟙 ⊠ Y) ≅ Y`. -/
theorem nonempty_obj_snd_iso (h : IsMultiplicationFunctor k T M) (Y : D) :
    Nonempty (M.obj (T.obj (𝟙_ D, Y)) ≅ Y) := by
  obtain ⟨e, -⟩ := h.exists_iso
  exact ⟨e.app (𝟙_ D, Y) ≪≫ λ_ Y⟩

/-- Property. The relative braiding of the two factors is the braiding of `D`: the comparison
morphism `M (X ⊠ 𝟙) ⊗ M (𝟙 ⊠ Y) ⟶ M (X ⊠ Y)` of the tensor structure of `M` is the braiding of
`D` followed by the comparison morphism `M (𝟙 ⊠ Y) ⊗ M (X ⊠ 𝟙) ⟶ M (X ⊠ Y)`. -/
theorem μ_map_eq_braiding_μ_map (h : IsMultiplicationFunctor k T M) (X Y : D) :
    μ (T ⋙ M) (X, 𝟙_ D) (𝟙_ D, Y) ≫ (T ⋙ M).map (Prod.mkHom (ρ_ X).hom (λ_ Y).hom) =
      (β_ (M.obj (T.obj (X, 𝟙_ D))) (M.obj (T.obj (𝟙_ D, Y)))).hom ≫
        μ (T ⋙ M) (𝟙_ D, Y) (X, 𝟙_ D) ≫ (T ⋙ M).map (Prod.mkHom (λ_ X).hom (ρ_ Y).hom) := by
  obtain ⟨e, he⟩ := h.exists_iso
  exact MonoidalCategory.μ_map_eq_braiding_μ_map (T ⋙ M) e he X Y

/-- Property, uniqueness. Two multiplication functors on the same Deligne product are
isomorphic. -/
theorem nonempty_iso {M' : P ⥤ D} [M'.Monoidal] [M'.Additive] [M'.Linear k]
    (h : IsMultiplicationFunctor k T M) (h' : IsMultiplicationFunctor k T M') :
    Nonempty (M ≅ M') := by
  obtain ⟨e, -⟩ := h.exists_iso
  obtain ⟨e', -⟩ := h'.exists_iso
  exact h.isDeligneProduct.nonempty_iso_of_comp_iso (e ≪≫ e'.symm)

end General

section Vec

variable (k : Type u) [Field k]

/-- Example. The category of finite-dimensional vector spaces is its own Deligne square by
the tensor product, and its identity functor is a multiplication functor. -/
theorem isMultiplicationFunctor_id_fgModuleCat :
    IsMultiplicationFunctor k (tensor (FGModuleCat.{u} k)) (𝟭 (FGModuleCat.{u} k)) where
  isDeligneProduct := isDeligneProduct_tensor_fgModuleCat k
  exists_iso := ⟨(tensor (FGModuleCat.{u} k)).rightUnitor, fun X₁ Y₁ X₂ Y₂ => by
    rw [δ_tensor_comp_id_comp_rightUnitor, tensorδ_swap_eq_tensorμ]⟩

end Vec

section Graded

variable {k : Type u} [Field k] {G : Type v} [CommGroup G]
  (ζ : mulAbelianCocycles₃ G kˣ) (hζ : ∀ x y z : G, ζ.1.1 x y z = 1)
  (b : G → G → kˣ) (hbl : ∀ x y z : G, b (x * y) z = b x z * b y z)
  (hbr : ∀ x y z : G, b x (y * z) = b x y * b x z)

/-- Example and non-examples. Let `Vec_G` have the trivial associator and the braiding of a
bicharacter `c`, so that `Vec_{G × G}` is its Deligne square by the external product.  The
functor `Vec_{G × G} ⥤ Vec_G` that multiplies degrees, with the tensor structure whose scalar
on the pair of `δ_{x₁} ⊠ δ_{y₁}` and `δ_{x₂} ⊠ δ_{y₂}` is `b x₂ y₁` for a bicharacter `b`, is a
multiplication functor exactly when `b = c`. -/
theorem isMultiplicationFunctor_multiplicationOf_iff :
    IsMultiplicationFunctor k (external ζ ζ) (multiplicationOf ζ hζ b hbl hbr) ↔ b = ζ.1.2 := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := h.exists_iso
    funext g h'
    exact eq_braid_of_μ_map_eq_braiding_μ_map ζ hζ b hbl hbr g h'
      (MonoidalCategory.μ_map_eq_braiding_μ_map _ e he _ _)
  · rintro rfl
    refine ⟨isDeligneProduct_external _ _, multiplicationIso ζ hζ, ?_⟩
    intro X₁ Y₁ X₂ Y₂
    apply δ_comp_of_μ_comp
    rw [tensorμ_eq_exchange hζ]
    exact μ_comp_multiplicationIso_comp_exchange ζ hζ _ hbl hbr X₁ X₂ Y₁ Y₂

end Graded

section Integers

/-- Example. Graded vector spaces over the rationals, graded by the integers, with the
braiding `2 ^ (m * n)`, which is not symmetric: the functor that multiplies degrees, with the
tensor structure of the same bicharacter, is a multiplication functor. -/
theorem isMultiplicationFunctor_multiplicationOf_powCocycle :
    IsMultiplicationFunctor ℚ
      (external (powCocycle (Units.mk0 (2 : ℚ) two_ne_zero))
        (powCocycle (Units.mk0 (2 : ℚ) two_ne_zero)))
      (multiplicationOf (powCocycle (Units.mk0 (2 : ℚ) two_ne_zero)) (powCocycle_assoc _)
        (powBichar (Units.mk0 (2 : ℚ) two_ne_zero)) (powBichar_mul_left _)
        (powBichar_mul_right _)) :=
  (isMultiplicationFunctor_multiplicationOf_iff _ _ _ _ _).2 rfl

/-- Non-example. For the braiding `2 ^ (m * n)` on integer-graded rational vector spaces, the
functor that multiplies degrees, with the trivial tensor structure, is not a multiplication
functor. -/
theorem not_isMultiplicationFunctor_multiplicationOf_one :
    ¬ IsMultiplicationFunctor ℚ
      (external (powCocycle (Units.mk0 (2 : ℚ) two_ne_zero))
        (powCocycle (Units.mk0 (2 : ℚ) two_ne_zero)))
      (multiplicationOf (powCocycle (Units.mk0 (2 : ℚ) two_ne_zero)) (powCocycle_assoc _)
        (fun _ _ => 1) (fun _ _ _ => (one_mul 1).symm) (fun _ _ _ => (one_mul 1).symm)) := by
  intro h
  have h1 := (isMultiplicationFunctor_multiplicationOf_iff _ _ _ _ _).1 h
  have h2 := congrFun (congrFun h1 (Multiplicative.ofAdd 1)) (Multiplicative.ofAdd 1)
  rw [powCocycle_braid, powBichar_one_one] at h2
  have h3 := congrArg Units.val h2
  norm_num at h3

/-- Non-example, the direction of the braiding. For the braiding `c (m, n) = 2 ^ (m * n)` on
integer-graded rational vector spaces, the functor that multiplies degrees, with the tensor
structure of the transpose inverse `(m, n) ↦ (c (n, m))⁻¹`, is not a multiplication functor:
the exchange of the middle factors has to use `c_{X₂,Y₁}`, and not the inverse of
`c_{Y₁,X₂}`. -/
theorem not_isMultiplicationFunctor_multiplicationOf_swapInv :
    ¬ IsMultiplicationFunctor ℚ
      (external (powCocycle (Units.mk0 (2 : ℚ) two_ne_zero))
        (powCocycle (Units.mk0 (2 : ℚ) two_ne_zero)))
      (multiplicationOf (powCocycle (Units.mk0 (2 : ℚ) two_ne_zero)) (powCocycle_assoc _)
        (fun x y => (powBichar (Units.mk0 (2 : ℚ) two_ne_zero) y x)⁻¹)
        (fun x y z => swapInv_mul_left _ (powBichar_mul_right _) x y z)
        (fun x y z => swapInv_mul_right _ (powBichar_mul_left _) x y z)) := by
  intro h
  have h1 := (isMultiplicationFunctor_multiplicationOf_iff _ _ _ _ _).1 h
  have h2 := congrFun (congrFun h1 (Multiplicative.ofAdd 1)) (Multiplicative.ofAdd 1)
  rw [powCocycle_braid, powBichar_one_one] at h2
  have h3 := congrArg Units.val h2
  norm_num at h3

end Integers

section NotDeligne

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] [Nontrivial G]

/-- Non-example. For a non-trivial group `G` the identity functor of `Vec_G`, with the trivial
associator and the trivial braiding, is not a multiplication functor on `T = ⊗`, although it
carries the tensor product to the tensor product: the tensor product does not exhibit `Vec_G`
as its own Deligne square. -/
theorem not_isMultiplicationFunctor_id_vecG :
    ¬ IsMultiplicationFunctor k
      (tensor (VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ))))
      (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ)))) :=
  fun h => not_isDeligneProduct_tensor 1 h.isDeligneProduct

end NotDeligne

end TensorCat.MultiplicationFunctorSanity
