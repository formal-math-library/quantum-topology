/-
Tests for the cyclic isomorphism of the multiplicity spaces of a pivotal category.
-/
import Canon.TensorCat.CyclicIso
import Canon.CategoryTheory.Monoidal.Fusion.Multiplicity.Widening.FurtherChecks3
import Canon.Lemmas.TensorCat.CharacterLines
import Canon.Lemmas.TensorCat.VecSpherical

/-!
# Tests for the cyclic isomorphism of multiplicity spaces

* The formula of the source for a pair: the coevaluation of the last object `V`, the morphism
  `φ` between the two new strands, the evaluation of the pivotal structure.
* `z ^ n = id` for tuples of length one, two and three; for a pair the inverse of `z` is the
  cyclic isomorphism of the rotated pair.
* `z` is natural in the last entry and in the other entries.
* For a pair `W, V`, in terms of the morphism `g : Wᘁ ⟶ V` that corresponds to `φ`, `z` is the
  passage to the dual morphism.
* For the pair `V, Vᘁ` the image of the coevaluation of `V`, closed with the evaluation of `V`,
  is the dimension of `V`: the dimension of the space for finite-dimensional vector spaces,
  `-1` for the line of degree `1` with the sign pivotal structure, and `1 / 2` for the line of
  degree `1` with the pivotal structure `n ↦ 2 ^ n`, where the right dimension `2` fails.
* The rotation `CategoryTheory.MonoidalCategory.rotateMultiplicity` of the pivotal
  isomorphism, written with left
  duals, is the cyclic isomorphism when the two encodings give the same pairings of an object
  with its dual.
-/

namespace TensorCat.CyclicIsoSanity

open CategoryTheory MonoidalCategory PivotalCategoryB Autonomous

universe w v u

/-! ### The formula and the cyclic property -/

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Formula, for a pair. For `φ` from the unit object to the product of the pair `W, V`, read as
a morphism `φ' : 𝟙 ⟶ W ⊗ V` through the unit isomorphism, `z φ` is the composite of the
coevaluation of `V`, the morphism `φ'` between the two new strands, and the evaluation
`V ⊗ Vᘁ ⟶ 𝟙` of the pivotal structure on the last two strands. -/
theorem cyclicIso_pair_eq (W V : C) (φ : 𝟙_ C ⟶ W ⊗ (V ⊗ 𝟙_ C)) :
    cyclicIso k [W] V φ = (η_ V (Vᘁ : C) ≫ V ◁ ((λ_ (Vᘁ : C)).inv ≫
      (φ ≫ W ◁ (ρ_ V).hom) ▷ (Vᘁ : C) ≫ (α_ W V (Vᘁ : C)).hom ≫
      W ◁ ((pivotalIso V).hom ▷ (Vᘁ : C) ≫ ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C)) ≫ (ρ_ W).hom)) ≫
      V ◁ (ρ_ W).inv :=
  rotateLast_pair W V φ

/-- The products of tuples. The multiplicity space of the tuple `V₁, V₂, V₃` is the space of
morphisms from the unit object to `V₁ ⊗ (V₂ ⊗ (V₃ ⊗ 𝟙))`, and the cyclic isomorphism of the
tuple `[V₁, V₂] ++ [V₃]` takes values in the multiplicity space of `V₃, V₁, V₂`. -/
theorem cyclicIso_triple_type (V₁ V₂ V₃ : C) (φ : 𝟙_ C ⟶ V₁ ⊗ (V₂ ⊗ (V₃ ⊗ 𝟙_ C))) :
    ∃ ψ : 𝟙_ C ⟶ V₃ ⊗ (V₁ ⊗ (V₂ ⊗ 𝟙_ C)), cyclicIso k [V₁, V₂] V₃ φ = ψ :=
  ⟨_, rfl⟩

/-- Property of the source, `n = 1`. For a tuple of length one `z` is the identity. -/
theorem cyclicIso_length_one (V : C) (φ : 𝟙_ C ⟶ V ⊗ 𝟙_ C) : cyclicIso k [] V φ = φ :=
  rotateLast_single V φ

/-- Property of the source, `n = 2`. For a tuple of length two `z ^ 2 = id`: rotating `V` to
the front and then `W` to the front gives the morphism back. -/
theorem cyclicIso_cyclicIso_length_two (W V : C) (φ : 𝟙_ C ⟶ W ⊗ (V ⊗ 𝟙_ C)) :
    cyclicIso k [V] W (cyclicIso k [W] V φ) = φ := by
  have h1 : cyclicIso k [W] V φ =
      rotateLast W V (φ ≫ W ◁ (ρ_ V).hom) ≫ V ◁ (ρ_ W).inv := rotateLast_pair W V φ
  have h2 : cyclicIso k [V] W (cyclicIso k [W] V φ) =
      rotateLast V W (cyclicIso k [W] V φ ≫ V ◁ (ρ_ W).hom) ≫ W ◁ (ρ_ V).inv :=
    rotateLast_pair V W _
  rw [h2, h1, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.comp_id, rotateLast_rotateLast, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]

/-- Property of the source, `n = 3`. For a tuple of length three `z ^ 3 = id`: rotating `V₃`,
then `V₂`, then `V₁` to the front gives the morphism back. -/
theorem cyclicIso_cyclicIso_cyclicIso_length_three (V₁ V₂ V₃ : C)
    (φ : 𝟙_ C ⟶ V₁ ⊗ (V₂ ⊗ (V₃ ⊗ 𝟙_ C))) :
    cyclicIso k [V₂, V₃] V₁ (cyclicIso k [V₃, V₁] V₂ (cyclicIso k [V₁, V₂] V₃ φ)) = φ := by
  have h : ∀ (A B D : C) (ψ : 𝟙_ C ⟶ A ⊗ (B ⊗ (D ⊗ 𝟙_ C))), cyclicIso k [A, B] D ψ =
      rotateLast (A ⊗ B) D (ψ ≫ A ◁ B ◁ (ρ_ D).hom ≫ (α_ A B D).inv) ≫
        D ◁ (A ◁ (ρ_ B).inv) :=
    fun A B D ψ => rotateLast_triple A B D ψ
  have c : ∀ (A B D : C) (χ : 𝟙_ C ⟶ A ⊗ (B ⊗ D)),
      (χ ≫ A ◁ (B ◁ (ρ_ D).inv)) ≫ A ◁ B ◁ (ρ_ D).hom ≫ (α_ A B D).inv =
        χ ≫ (α_ A B D).inv := by
    intro A B D χ
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have key := rotateLast_rotateLast_rotateLast V₁ V₂ V₃ (φ ≫ V₁ ◁ V₂ ◁ (ρ_ V₃).hom)
  rw [Category.assoc] at key
  rw [h, h, h, c, c, key, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- For a pair, the inverse of `z` is the cyclic isomorphism of the rotated pair. -/
theorem cyclicIso_symm_length_two (W V : C) (ψ : 𝟙_ C ⟶ V ⊗ (W ⊗ 𝟙_ C)) :
    (cyclicIso k [W] V).symm ψ = cyclicIso k [V] W ψ := by
  rw [LinearEquiv.symm_apply_eq]
  exact (cyclicIso_cyclicIso_length_two k V W ψ).symm

/-- Property of the source. `z` is natural in the last entry of the tuple. -/
theorem cyclicIso_natural_last (l : List C) {V V' : C} (g : V ⟶ V')
    (φ : 𝟙_ C ⟶ listObj id (l ++ [V])) :
    cyclicIso k l V' (φ ≫ (appIso id l [V]).hom ≫ listObj id l ◁ g ▷ 𝟙_ C ≫
        (appIso id l [V']).inv) = cyclicIso k l V φ ≫ g ▷ listObj id l := by
  change rotateLast (listObj id l) V' ((φ ≫ (appIso id l [V]).hom ≫ listObj id l ◁ g ▷ 𝟙_ C ≫
      (appIso id l [V']).inv) ≫ (appIso id l [V']).hom ≫ listObj id l ◁ (ρ_ V').hom) =
    rotateLast (listObj id l) V (φ ≫ (appIso id l [V]).hom ≫ listObj id l ◁ (ρ_ V).hom) ≫
      g ▷ listObj id l
  rw [← rotateLast_naturality_right]
  congr 1
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp]
  rw [rightUnitor_naturality]

/-- Property of the source. `z` is natural in the entries other than the last: for every
morphism `f` between the products of two tuples `l` and `l'`, applied to the first factor. -/
theorem cyclicIso_natural_front {l l' : List C} (V : C) (f : listObj id l ⟶ listObj id l')
    (φ : 𝟙_ C ⟶ listObj id (l ++ [V])) :
    cyclicIso k l' V (φ ≫ (appIso id l [V]).hom ≫ f ▷ (V ⊗ 𝟙_ C) ≫ (appIso id l' [V]).inv) =
      cyclicIso k l V φ ≫ V ◁ f := by
  change rotateLast (listObj id l') V ((φ ≫ (appIso id l [V]).hom ≫ f ▷ (V ⊗ 𝟙_ C) ≫
      (appIso id l' [V]).inv) ≫ (appIso id l' [V]).hom ≫ listObj id l' ◁ (ρ_ V).hom) =
    rotateLast (listObj id l) V (φ ≫ (appIso id l [V]).hom ≫ listObj id l ◁ (ρ_ V).hom) ≫
      V ◁ f
  rw [← rotateLast_naturality_left]
  congr 1
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [whisker_exchange]
  rfl

/-- Property of the source. For pairs, `z` is natural in the first entry. -/
theorem cyclicIso_natural_first {W W' : C} (V : C) (f : W ⟶ W')
    (φ : 𝟙_ C ⟶ W ⊗ (V ⊗ 𝟙_ C)) :
    cyclicIso k [W'] V (φ ≫ f ▷ (V ⊗ 𝟙_ C)) = cyclicIso k [W] V φ ≫ V ◁ f ▷ 𝟙_ C := by
  have h1 : cyclicIso k [W] V φ =
      rotateLast W V (φ ≫ W ◁ (ρ_ V).hom) ≫ V ◁ (ρ_ W).inv := rotateLast_pair W V φ
  have h2 : cyclicIso k [W'] V (φ ≫ f ▷ (V ⊗ 𝟙_ C)) =
      rotateLast W' V ((φ ≫ f ▷ (V ⊗ 𝟙_ C)) ≫ W' ◁ (ρ_ V).hom) ≫ V ◁ (ρ_ W').inv :=
    rotateLast_pair W' V _
  rw [h1, h2, Category.assoc φ, ← whisker_exchange, ← Category.assoc φ,
    rotateLast_naturality_left, Category.assoc, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
    rightUnitor_inv_naturality]

/-- The rotation through duals. Every morphism `φ` from the unit object to the product of a pair
`W, V` is the coevaluation of `W` followed by a morphism `g : Wᘁ ⟶ V` on the second factor, and
`z` sends it to the coevaluation of `V` followed by the dual morphism `gᘁ : Vᘁ ⟶ Wᘁᘁ` and the
inverse pivotal isomorphism of `W`. -/
theorem cyclicIso_eq_of_coevaluation_comp {W V : C} (φ : 𝟙_ C ⟶ W ⊗ (V ⊗ 𝟙_ C)) :
    ∃ g : (Wᘁ : C) ⟶ V, η_ W (Wᘁ : C) ≫ W ◁ (g ≫ (ρ_ V).inv) = φ ∧
      cyclicIso k [W] V φ =
        η_ V (Vᘁ : C) ≫ V ◁ (gᘁ ≫ (pivotalIso W).inv ≫ (ρ_ W).inv) := by
  obtain ⟨g, rfl⟩ := ExactPairing.exists_coevaluation_comp_whiskerLeft_eq (W' := (Wᘁ : C)) φ
  have h1 : cyclicIso k [W] V (η_ W (Wᘁ : C) ≫ W ◁ g) =
      rotateLast W V ((η_ W (Wᘁ : C) ≫ W ◁ g) ≫ W ◁ (ρ_ V).hom) ≫ V ◁ (ρ_ W).inv :=
    rotateLast_pair W V _
  refine ⟨g ≫ (ρ_ V).hom, ?_, ?_⟩
  · rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [h1, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, rotateLast_coevaluation_comp,
      Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- Value. The cyclic isomorphism of the pair `V, Vᘁ` sends the coevaluation of `V` to the
coevaluation `𝟙 ⟶ Vᘁ ⊗ V` of the pivotal structure: the coevaluation of `Vᘁ` followed by the
inverse pivotal isomorphism of `V`. -/
theorem cyclicIso_coevaluation_eq (V : C) :
    cyclicIso k [V] (Vᘁ : C) (η_ V (Vᘁ : C) ≫ V ◁ (ρ_ (Vᘁ : C)).inv) =
      η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫ (Vᘁ : C) ◁ ((pivotalIso V).inv ≫ (ρ_ V).inv) := by
  have h1 : cyclicIso k [V] (Vᘁ : C) (η_ V (Vᘁ : C) ≫ V ◁ (ρ_ (Vᘁ : C)).inv) =
      rotateLast V (Vᘁ : C) ((η_ V (Vᘁ : C) ≫ V ◁ (ρ_ (Vᘁ : C)).inv) ≫
        V ◁ (ρ_ (Vᘁ : C)).hom) ≫ (Vᘁ : C) ◁ (ρ_ V).inv := rotateLast_pair V (Vᘁ : C) _
  rw [h1, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.comp_id, rotateLast_coevaluation, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp]

/-- Value. Closing the image of the coevaluation of `V` with the evaluation of `V` gives the
dimension of `V`. -/
theorem cyclicIso_coevaluation_comp_evaluation_eq_dim (V : C) :
    cyclicIso k [V] (Vᘁ : C) (η_ V (Vᘁ : C) ≫ V ◁ (ρ_ (Vᘁ : C)).inv) ≫
        (Vᘁ : C) ◁ (ρ_ V).hom ≫ ε_ V (Vᘁ : C) = dim V := by
  rw [cyclicIso_coevaluation_eq, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Category.assoc, Iso.inv_hom_id, dim, leftTrace]

end General

/-! ### Vector spaces -/

section Vec

variable (K : Type u) [Field K] [PivotalCategoryB (FGModuleCat.{u} K)]

/-- Example. For a finite-dimensional vector space `V` the image of the coevaluation under the
cyclic isomorphism of the pair `V, Vᘁ`, closed with the evaluation, is the dimension of `V`. -/
theorem cyclicIso_coevaluation_fgModuleCat (V : FGModuleCat.{u} K) :
    cyclicIso K [V] (Vᘁ : FGModuleCat.{u} K)
          (η_ V (Vᘁ : FGModuleCat.{u} K) ≫ V ◁ (ρ_ (Vᘁ : FGModuleCat.{u} K)).inv) ≫
        (Vᘁ : FGModuleCat.{u} K) ◁ (ρ_ V).hom ≫ ε_ V (Vᘁ : FGModuleCat.{u} K) =
      (Module.finrank K V : K) • 𝟙 (𝟙_ (FGModuleCat.{u} K)) := by
  rw [cyclicIso_coevaluation_comp_evaluation_eq_dim, dim, fgModuleCat_pivotal_leftTrace,
    FGModuleCat.hom_hom_id, LinearMap.trace_id]

end Vec

/-! ### Graded lines -/

section Lines

/-- Value. For the graded lines with the sign pivotal structure and the line `L` of degree `1`,
the image of the coevaluation of `L` under the cyclic isomorphism of the pair `L, Lᘁ`, closed
with the evaluation, is `-1`: the rotation goes through the pivotal structure, which is the
sign `-1` at `L`. -/
theorem cyclicIso_coevaluation_signLines :
    cyclicIso ℚ [SignLines.obj 1] ((SignLines.obj 1)ᘁ : SignLines)
          (η_ (SignLines.obj 1) ((SignLines.obj 1)ᘁ : SignLines) ≫
            SignLines.obj 1 ◁ (ρ_ ((SignLines.obj 1)ᘁ : SignLines)).inv) ≫
        ((SignLines.obj 1)ᘁ : SignLines) ◁ (ρ_ (SignLines.obj 1)).hom ≫
          ε_ (SignLines.obj 1) ((SignLines.obj 1)ᘁ : SignLines) =
      (-1 : ℚ) • 𝟙 (𝟙_ SignLines) := by
  rw [cyclicIso_coevaluation_comp_evaluation_eq_dim, dim, SignLines.leftTrace_eq]
  have h1 : SignLines.deg (SignLines.obj 1) = 1 := rfl
  rw [h1, SignLines.scalar_id]
  norm_num

/-- Value. For the graded lines with the pivotal structure `n ↦ 2 ^ n`, which is not spherical,
and the line `L` of degree `1`, the image of the coevaluation of `L`, closed with the
evaluation, is `1 / 2`, the left dimension of `L`. -/
theorem cyclicIso_coevaluation_twoPowLines :
    cyclicIso ℚ [TwoPowLines.obj 1] ((TwoPowLines.obj 1)ᘁ : TwoPowLines)
          (η_ (TwoPowLines.obj 1) ((TwoPowLines.obj 1)ᘁ : TwoPowLines) ≫
            TwoPowLines.obj 1 ◁ (ρ_ ((TwoPowLines.obj 1)ᘁ : TwoPowLines)).inv) ≫
        ((TwoPowLines.obj 1)ᘁ : TwoPowLines) ◁ (ρ_ (TwoPowLines.obj 1)).hom ≫
          ε_ (TwoPowLines.obj 1) ((TwoPowLines.obj 1)ᘁ : TwoPowLines) =
      (1 / 2 : ℚ) • 𝟙 (𝟙_ TwoPowLines) := by
  rw [cyclicIso_coevaluation_comp_evaluation_eq_dim, dim, TwoPowLines.leftTrace_eq]
  have h1 : TwoPowLines.deg (TwoPowLines.obj 1) = 1 := rfl
  rw [h1, TwoPowLines.scalar_id]
  norm_num

/-- Something that fails. For the same line the right dimension `2`, the value of the closed
diagram in which the coevaluation and the evaluation of the pivotal structure are exchanged,
is not the value of the cyclic isomorphism. -/
theorem cyclicIso_coevaluation_twoPowLines_ne :
    cyclicIso ℚ [TwoPowLines.obj 1] ((TwoPowLines.obj 1)ᘁ : TwoPowLines)
          (η_ (TwoPowLines.obj 1) ((TwoPowLines.obj 1)ᘁ : TwoPowLines) ≫
            TwoPowLines.obj 1 ◁ (ρ_ ((TwoPowLines.obj 1)ᘁ : TwoPowLines)).inv) ≫
        ((TwoPowLines.obj 1)ᘁ : TwoPowLines) ◁ (ρ_ (TwoPowLines.obj 1)).hom ≫
          ε_ (TwoPowLines.obj 1) ((TwoPowLines.obj 1)ᘁ : TwoPowLines) ≠
      rightTrace (𝟙 (TwoPowLines.obj 1)) := by
  rw [cyclicIso_coevaluation_twoPowLines, TwoPowLines.rightTrace_eq]
  have h1 : TwoPowLines.deg (TwoPowLines.obj 1) = 1 := rfl
  rw [h1, TwoPowLines.scalar_id]
  intro h
  have h2 := (TwoPowLines.bijective_algebraMap_end (𝟙_ TwoPowLines)).1
    (a₁ := (1 / 2 : ℚ)) (a₂ := (1 * 2 ^ (1 : ℤ) : ℚ))
    (by rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]; exact h)
  norm_num at h2

end Lines

/-! ### The encoding with left duals -/

section LeftDuals

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [PivotalCategory C]

/-- The two encodings of the duals. Let `C` carry a pivotal structure over Mathlib's right
duals and one over Mathlib's left duals, and let `θ : ᘁB ≅ Bᘁ` identify the two duals of `B`
so that the two pairings of `B` with its dual agree: the coevaluation `𝟙 ⟶ B ⊗ Bᘁ` is the
coevaluation `𝟙 ⟶ ᘁᘁB ⊗ ᘁB` followed by the inverse pivot of `B`, and the evaluation
`B ⊗ Bᘁ ⟶ 𝟙` of the pivotal structure is the evaluation `B ⊗ ᘁB ⟶ 𝟙`. Then on pairs the
cyclic isomorphism is the rotation `rotateMultiplicity` of the encoding with left
duals, whose products of tuples do not end with the unit object. -/
theorem cyclicIso_eq_rotateMultiplicity (A B : C) (θ : (ᘁB : C) ≅ (Bᘁ : C))
    (hη : η_ B (Bᘁ : C) =
      η_ (ᘁ(ᘁB : C) : C) (ᘁB : C) ≫ ((PivotalCategory.pivot B).inv ⊗ₘ θ.hom))
    (hε : (pivotalIso B).hom ▷ (Bᘁ : C) ≫ ε_ (Bᘁ : C) ((Bᘁ : C)ᘁ : C) =
      B ◁ θ.inv ≫ ε_ (ᘁB : C) B)
    (φ : 𝟙_ C ⟶ A ⊗ B) :
    cyclicIso k [A] B (φ ≫ A ◁ (ρ_ B).inv) ≫ B ◁ (ρ_ A).hom =
      rotateMultiplicity k [A] B (PivotalCategory.pivot B) φ := by
  have key : θ.hom ≫ (λ_ (Bᘁ : C)).inv ≫ φ ▷ (Bᘁ : C) ≫ (α_ A B (Bᘁ : C)).hom ≫
      A ◁ (B ◁ θ.inv ≫ ε_ (ᘁB : C) B) ≫ (ρ_ A).hom =
      (λ_ (ᘁB : C)).inv ≫ φ ▷ (ᘁB : C) ≫ (α_ A B (ᘁB : C)).hom ≫
        A ◁ ε_ (ᘁB : C) B ≫ (ρ_ A).hom := by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  have h0 : (φ ≫ A ◁ (ρ_ B).inv) ≫ A ◁ (ρ_ B).hom = φ := by
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rw [cyclicIso_pair_eq, h0, FurtherChecks3.pivotalMultiplicityRotation_pair_apply, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]
  rw [hη, hε, tensorHom_def', Category.assoc, Category.assoc, ← whisker_exchange,
    ← MonoidalCategory.whiskerLeft_comp_assoc, key]

end LeftDuals

end TensorCat.CyclicIsoSanity
