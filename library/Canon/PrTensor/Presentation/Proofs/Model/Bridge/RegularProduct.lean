import Canon.PrTensor.Presentation
import Canon.PrTensor.Presentation.Proofs.Model.CellData

/-!
# Products of regular bimodule categories

If two presentations of a tensor category `E` as a product of `C` and `D` differ by a monoidal
isomorphism, the regular bimodule categories of `C` and `D` have that of `E` as a product between
the two presentations. In particular this is so for an exchanged product and a product that
differs from the first by the exchange of the factors.

## Main results

* `BraidedDualizability.TensModel.exists_externalProduct_regular_of_iso`
* `BraidedDualizability.TensModel.exists_externalProduct_regular_of_isFlip`
-/

universe u

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open PrTensor
open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

variable {k : Type u} [Field k] {C D E : TensCat k}

/-- The regular bimodule category of `E` is a product of those of `C` and `D` between two
monoidally isomorphic presentations of `E` as the product of `C` and `D`. -/
theorem exists_externalProduct_regular_of_iso (T T' : TensCat.Product C D E)
    (θ : T.functor ≅ T'.functor) [θ.hom.IsMonoidal] :
    Nonempty (BimodCatB.ExternalProduct (BimodCatB.regular C) (BimodCatB.regular D) T T'
      (BimodCatB.regular E)) := by
  refine ⟨{
    functor := Functor.curry.obj T.functor
    isDeligneKellyProduct := T.isDeligneKellyProduct
    leftIso := fun a₁ a₂ m n ↦ ((Functor.Monoidal.μIso T.functor (a₁, a₂) (m, n)).symm :)
    rightIso := fun m n b₁ b₂ ↦ ((Functor.Monoidal.μIso T.functor (m, n) (b₁, b₂)).symm ≪≫
      whiskerLeftIso _ (θ.app (b₁, b₂)) :)
    leftIso_naturality := ?_
    rightIso_naturality := ?_
    leftIso_associativity := ?_
    leftIso_unitality := ?_
    rightIso_associativity := ?_
    rightIso_unitality := ?_
    middle := ?_ }⟩
  · intro a₁ a₁' a₂ a₂' m m' n n' f₁ f₂ g h
    change T.functor.map (Prod.mkHom (f₁ ⊗ₘ g) (𝟙 (a₂ ⊗ n))) ≫
        T.functor.map (Prod.mkHom (𝟙 (a₁' ⊗ m')) (f₂ ⊗ₘ h)) ≫ δ T.functor (a₁', a₂') (m', n') =
      δ T.functor (a₁, a₂) (m, n) ≫ (T.functor.map (Prod.mkHom f₁ f₂) ⊗ₘ
        (T.functor.map (Prod.mkHom g (𝟙 n)) ≫ T.functor.map (Prod.mkHom (𝟙 m') h)))
    rw [← Functor.map_comp_assoc, ← Functor.map_comp, δ_natural]
    congr 2
    ext <;> simp
  · intro m m' n n' b₁ b₁' b₂ b₂' g h f₁ f₂
    change T.functor.map _ ≫ T.functor.map _ ≫ δ T.functor (m', n') (b₁', b₂') ≫
        T.functor.obj (m', n') ◁ θ.hom.app (b₁', b₂') =
      (δ T.functor (m, n) (b₁, b₂) ≫ T.functor.obj (m, n) ◁ θ.hom.app (b₁, b₂)) ≫
        ((T.functor.map _ ≫ T.functor.map _) ⊗ₘ T'.functor.map _)
    rw [← Functor.map_comp_assoc, ← Functor.map_comp, Category.assoc, ← id_tensorHom,
      ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, ← θ.hom.naturality]
    conv_rhs => rw [← Category.comp_id (T.functor.map _), ← tensorHom_comp_tensorHom,
      δ_natural_assoc]
    congr 2
    ext <;> simp
  · intro a₁ a₁' a₂ a₂' m n
    change T.functor.map _ ≫ T.functor.map _ ≫ δ T.functor (a₁, a₂) ((a₁', a₂') ⊗ (m, n)) ≫
        T.functor.obj (a₁, a₂) ◁ δ T.functor (a₁', a₂') (m, n) =
      δ T.functor ((a₁, a₂) ⊗ (a₁', a₂')) (m, n) ≫
        δ T.functor (a₁, a₂) (a₁', a₂') ▷ T.functor.obj (m, n) ≫ (α_ _ _ _).hom
    rw [Functor.OplaxMonoidal.associativity, ← Functor.map_comp_assoc]
    congr 2
    ext <;> simp
  · intro m n
    change δ T.functor (𝟙_ _) (m, n) ≫ η T.functor ▷ T.functor.obj (m, n) ≫ (λ_ _).hom =
      T.functor.map _ ≫ T.functor.map _
    rw [left_unitality_hom, ← Functor.map_comp]
    congr 1
    ext <;> simp
  · intro m n b₁ b₁' b₂ b₂'
    change T.functor.map _ ≫ T.functor.map _ ≫
        (δ T.functor ((m, n) ⊗ (b₁, b₂)) (b₁', b₂') ≫
          T.functor.obj ((m, n) ⊗ (b₁, b₂)) ◁ θ.hom.app (b₁', b₂')) ≫
        (δ T.functor (m, n) (b₁, b₂) ≫ T.functor.obj (m, n) ◁ θ.hom.app (b₁, b₂)) ▷
          T'.functor.obj (b₁', b₂') =
      (δ T.functor (m, n) ((b₁, b₂) ⊗ (b₁', b₂')) ≫
          T.functor.obj (m, n) ◁ θ.hom.app ((b₁, b₂) ⊗ (b₁', b₂'))) ≫
        T.functor.obj (m, n) ◁ δ T'.functor (b₁, b₂) (b₁', b₂') ≫ (α_ _ _ _).inv
    have hδ : θ.hom.app ((b₁, b₂) ⊗ (b₁', b₂')) ≫ δ T'.functor (b₁, b₂) (b₁', b₂') =
        δ T.functor (b₁, b₂) (b₁', b₂') ≫ (θ.hom.app (b₁, b₂) ⊗ₘ θ.hom.app (b₁', b₂')) := by
      rw [← cancel_epi (μ T.functor (b₁, b₂) (b₁', b₂')),
        NatTrans.IsMonoidal.tensor_assoc (τ := θ.hom)]
      simp
    rw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hδ,
      MonoidalCategory.whiskerLeft_comp_assoc, ← id_tensorHom _ (θ.hom.app _ ⊗ₘ _),
      associator_inv_naturality, id_tensorHom, Functor.OplaxMonoidal.associativity_inv_assoc]
    simp only [← Functor.map_comp_assoc]
    congr 1
    · congr 1
      ext <;> simp
    · congr 1
      rw [whisker_exchange, comp_whiskerRight, tensorHom_def', Category.assoc]
      congr 1
      exact (whisker_exchange _ _).symm
  · intro m n
    change (δ T.functor (m, n) (𝟙_ _) ≫ T.functor.obj (m, n) ◁ θ.hom.app (𝟙_ _)) ≫
        T.functor.obj (m, n) ◁ η T'.functor ≫ (ρ_ _).hom =
      T.functor.map _ ≫ T.functor.map _
    have hη : θ.hom.app (𝟙_ _) ≫ η T'.functor = η T.functor := by
      rw [← cancel_epi (ε T.functor), NatTrans.IsMonoidal.unit_assoc (τ := θ.hom)]
      simp
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hη, right_unitality_hom,
      ← Functor.map_comp]
    congr 1
    ext <;> simp
  · intro a₁ a₂ m n b₁ b₂
    change T.functor.map _ ≫ T.functor.map _ ≫ δ T.functor (a₁, a₂) ((m, n) ⊗ (b₁, b₂)) ≫
        T.functor.obj (a₁, a₂) ◁
          (δ T.functor (m, n) (b₁, b₂) ≫ T.functor.obj (m, n) ◁ θ.hom.app (b₁, b₂)) =
      (δ T.functor ((a₁, a₂) ⊗ (m, n)) (b₁, b₂) ≫
          T.functor.obj ((a₁, a₂) ⊗ (m, n)) ◁ θ.hom.app (b₁, b₂)) ≫
        δ T.functor (a₁, a₂) (m, n) ▷ T'.functor.obj (b₁, b₂) ≫ (α_ _ _ _).hom
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_exchange_assoc,
      associator_naturality_right, Functor.OplaxMonoidal.associativity_assoc,
      ← Functor.map_comp_assoc]
    congr 2
    ext <;> simp [TensorCat.BimoduleCategory.middleAssocIso]

/-- The regular bimodule categories join an exchanged product to a product that differs from the
first by the exchange of the factors. -/
theorem exists_externalProduct_regular_of_isFlip {T : TensCat.Product C D E}
    {T' : TensCat.Product D C E} (h : BrTensPresentation.IsFlip T.functor T'.functor) :
    Nonempty (BimodCatB.ExternalProduct (BimodCatB.regular D) (BimodCatB.regular C)
      (productFlip T) T' (BimodCatB.regular E)) := by
  obtain ⟨φ, hn, hμ, hε⟩ := h
  let θ : (productFlip T).functor ≅ T'.functor :=
    NatIso.ofComponents (fun x ↦ φ (x.2, x.1)) fun {x y} f ↦ hn (Prod.mkHom f.2 f.1)
  have : θ.hom.IsMonoidal :=
    { unit := hε
      tensor := fun x y ↦ hμ (x.2, x.1) (y.2, y.1) }
  exact exists_externalProduct_regular_of_iso (productFlip T) T' θ

end BraidedDualizability.TensModel

end
