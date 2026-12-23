import Canon.DouglasReutter.Pentagon
import Canon.Lemmas.DouglasReutter.Strictification.Deloop
import Canon.Published2.DouglasReutter.BraidedPentagon

/-!
# Tests for the pentagonator endomorphisms of a braided category

* In the delooping of a braided category they are the pentagonator endomorphisms of the monoidal
  2-category, the tensor product being the composite in the other order.
* The two endomorphisms of inverse morphisms are inverse to each other.
* With one object on all triangles and identities at the tetrahedra they are the braiding of this
  object with itself and its inverse.
-/

namespace Published2.DouglasReutter.BraidedPentagonSanity

open CategoryTheory MonoidalCategory BraidedCategory MonoidalOpposite
open _root_.DouglasReutter

universe v u

section Delooping

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [RightRigidCategory D]
  [BraidedCategory D] (t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ : SignedWord D)

omit [BraidedCategory D] in
/-- Tensoring a morphism of words with the empty word. -/
theorem unit_whiskerLeft {X Y : SignedWord D} (f : X ⟶ Y) :
    (show X ⟶ Y from 𝟙_ (SignedWord D) ◁ f) = f :=
  (id_whiskerLeft (C := SignedWord D) f).trans ((Category.id_comp _).trans (Category.comp_id _))

/-- The pentagonator endomorphism of a positive 4-simplex in the delooping of a braided category. -/
theorem pentagonPos_deloop (a₄ : t₀₁₂ ⊗ t₀₂₃ ⟶ t₁₂₃ ⊗ t₀₁₃) (a₂ : t₀₁₃ ⊗ t₀₃₄ ⟶ t₁₃₄ ⊗ t₀₁₄)
    (a₀ : t₁₂₃ ⊗ t₁₃₄ ⟶ t₂₃₄ ⊗ t₁₂₄) (b₃ : t₁₂₄ ⊗ t₀₁₄ ⟶ t₀₁₂ ⊗ t₀₂₄)
    (b₁ : t₂₃₄ ⊗ t₀₂₄ ⟶ t₀₂₃ ⊗ t₀₃₄) :
    pentagonPos (O₀₁ := ⟨⟩) (O₁₂ := ⟨⟩) (O₂₃ := ⟨⟩) (O₃₄ := ⟨⟩) (O₀₂ := ⟨⟩) (O₁₃ := ⟨⟩)
        (O₂₄ := ⟨⟩) (O₀₃ := ⟨⟩) (O₁₄ := ⟨⟩) (O₀₄ := ⟨⟩) (Deloop.semistrict D) t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃
        t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ ((Deloop.semistrict D).interchange (A := ⟨⟩) (A' := ⟨⟩)
          (X := ⟨⟩) (X' := ⟨⟩) t₀₁₂ t₂₃₄).hom a₄ a₂ a₀ b₃ b₁ =
      (braidedPentagonPos (C := (SignedWord D)ᴹᵒᵖ) a₄.mop a₂.mop a₀.mop b₃.mop b₁.mop).unmop := by
  have h2 := congrArg (fun f : t₀₁₃ ⊗ t₀₃₄ ⟶ t₁₃₄ ⊗ t₀₁₄ => t₁₂₃ ◁ f) (unit_whiskerLeft a₂)
  exact congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) h2
    (congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) (unit_whiskerLeft (a₀ ▷ t₀₁₄)) (congrArg₂ (· ≫ ·) rfl
      (congrArg₂ (· ≫ ·) (unit_whiskerLeft (t₂₃₄ ◁ b₃)) (congrArg₂ (· ≫ ·) rfl
        (congrArg₂ (· ≫ ·) (unit_whiskerLeft ((β_ t₂₃₄ t₀₁₂).hom ▷ t₀₂₄)) (congrArg₂ (· ≫ ·) rfl
          (congrArg₂ (· ≫ ·) (unit_whiskerLeft (t₀₁₂ ◁ b₁)) rfl))))))))))

/-- The pentagonator endomorphism of a negative 4-simplex in the delooping of a braided category. -/
theorem pentagonNeg_deloop (a₁ : t₀₂₃ ⊗ t₀₃₄ ⟶ t₂₃₄ ⊗ t₀₂₄) (a₃ : t₀₁₂ ⊗ t₀₂₄ ⟶ t₁₂₄ ⊗ t₀₁₄)
    (b₀ : t₂₃₄ ⊗ t₁₂₄ ⟶ t₁₂₃ ⊗ t₁₃₄) (b₂ : t₁₃₄ ⊗ t₀₁₄ ⟶ t₀₁₃ ⊗ t₀₃₄)
    (b₄ : t₁₂₃ ⊗ t₀₁₃ ⟶ t₀₁₂ ⊗ t₀₂₃) :
    pentagonNeg (O₀₁ := ⟨⟩) (O₁₂ := ⟨⟩) (O₂₃ := ⟨⟩) (O₃₄ := ⟨⟩) (O₀₂ := ⟨⟩) (O₁₃ := ⟨⟩)
        (O₂₄ := ⟨⟩) (O₀₃ := ⟨⟩) (O₁₄ := ⟨⟩) (O₀₄ := ⟨⟩) (Deloop.semistrict D) t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃
        t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ ((Deloop.semistrict D).interchange (A := ⟨⟩) (A' := ⟨⟩)
          (X := ⟨⟩) (X' := ⟨⟩) t₀₁₂ t₂₃₄).inv a₁ a₃ b₀ b₂ b₄ =
      (braidedPentagonNeg (C := (SignedWord D)ᴹᵒᵖ) a₁.mop a₃.mop b₀.mop b₂.mop b₄.mop).unmop := by
  have h2 := congrArg (fun f : t₁₃₄ ⊗ t₀₁₄ ⟶ t₀₁₃ ⊗ t₀₃₄ => t₁₂₃ ◁ f) (unit_whiskerLeft b₂)
  exact congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) (unit_whiskerLeft (t₀₁₂ ◁ a₁))
    (congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) (unit_whiskerLeft ((β_ t₂₃₄ t₀₁₂).inv ▷ t₀₂₄))
      (congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) (unit_whiskerLeft (t₂₃₄ ◁ a₃)) (congrArg₂ (· ≫ ·) rfl
        (congrArg₂ (· ≫ ·) (unit_whiskerLeft (b₀ ▷ t₀₁₄)) (congrArg₂ (· ≫ ·) rfl
          (congrArg₂ (· ≫ ·) h2 rfl)))))))))

end Delooping

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {X₀₁₂ X₁₂₃ X₂₃₄ X₀₁₃ X₀₂₃ X₁₂₄ X₁₃₄ X₀₁₄ X₀₂₄ X₀₃₄ : C}

/-- The endomorphisms of inverse morphisms are inverse to each other. -/
theorem braidedPentagonPos_comp_braidedPentagonNeg (a₄ : X₀₂₃ ⊗ X₀₁₂ ≅ X₀₁₃ ⊗ X₁₂₃)
    (a₂ : X₀₃₄ ⊗ X₀₁₃ ≅ X₀₁₄ ⊗ X₁₃₄) (a₀ : X₁₃₄ ⊗ X₁₂₃ ≅ X₁₂₄ ⊗ X₂₃₄)
    (b₃ : X₀₁₄ ⊗ X₁₂₄ ≅ X₀₂₄ ⊗ X₀₁₂) (b₁ : X₀₂₄ ⊗ X₂₃₄ ≅ X₀₃₄ ⊗ X₀₂₃) :
    braidedPentagonPos a₄.hom a₂.hom a₀.hom b₃.hom b₁.hom ≫
      braidedPentagonNeg b₁.inv b₃.inv a₀.inv a₂.inv a₄.inv = 𝟙 _ := by
  simp [braidedPentagonPos, braidedPentagonNeg]

/-- With one object on all triangles and identities at the tetrahedra of a positive 4-simplex. -/
theorem braidedPentagonPos_id (X : C) :
    braidedPentagonPos (𝟙 (X ⊗ X)) (𝟙 (X ⊗ X)) (𝟙 (X ⊗ X)) (𝟙 (X ⊗ X)) (𝟙 (X ⊗ X)) =
      X ◁ (β_ X X).hom := by
  simp [braidedPentagonPos]

/-- With one object on all triangles and identities at the tetrahedra of a negative 4-simplex. -/
theorem braidedPentagonNeg_id (X : C) :
    braidedPentagonNeg (𝟙 (X ⊗ X)) (𝟙 (X ⊗ X)) (𝟙 (X ⊗ X)) (𝟙 (X ⊗ X)) (𝟙 (X ⊗ X)) =
      X ◁ (β_ X X).inv := by
  simp [braidedPentagonNeg]

end Published2.DouglasReutter.BraidedPentagonSanity
