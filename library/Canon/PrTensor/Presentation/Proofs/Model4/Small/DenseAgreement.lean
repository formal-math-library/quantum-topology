import Canon.PrTensor.Presentation.Proofs.Model4.Small.CompactCode

/-!
# Agreement on compact dense subcategories

Natural families in two variables whose source preserves filtered colimits in each variable agree
everywhere as soon as they agree on compact dense subcategories.

## Main results

* `BraidedDualizability.BrTensModel.Small.family_ext`, `family_ext₂`
* `BraidedDualizability.BrTensModel.Small.exists_linCover`
-/

open CategoryTheory Limits

universe u u₁ u₂ u₃

namespace BraidedDualizability.BrTensModel.Small

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- Natural families out of a functor that preserves filtered colimits agree if they agree on a
compact dense subcategory. -/
theorem family_ext {ℬ : Type u} [SmallCategory ℬ] {M : Type u₁} [Category.{u} M] {L : Type u₂}
    [Category.{u} L] {j : ℬ ⥤ M} (hj : IsCompactDense j) (F F' : M ⥤ L)
    [PreservesFilteredColimitsOfSize.{u, u} F] (φ ψ : ∀ m, F.obj m ⟶ F'.obj m)
    (hφ : ∀ {m m'} (g : m ⟶ m'), F.map g ≫ φ m' = φ m ≫ F'.map g)
    (hψ : ∀ {m m'} (g : m ⟶ m'), F.map g ≫ ψ m' = ψ m ≫ F'.map g)
    (h : ∀ b, φ (j.obj b) = ψ (j.obj b)) (m : M) : φ m = ψ m :=
  congrArg (fun t => NatTrans.app t m) ((whiskerLeft_bijective hj F F').1
    (a₁ := ⟨φ, fun _ _ g => hφ g⟩) (a₂ := ⟨ψ, fun _ _ g => hψ g⟩) (NatTrans.ext (funext h)))

/-- The same in two variables. -/
theorem family_ext₂ {ℬ₁ : Type u} [SmallCategory ℬ₁] {ℬ₂ : Type u} [SmallCategory ℬ₂]
    {M₁ : Type u₁} [Category.{u} M₁] {M₂ : Type u₃} [Category.{u} M₂] {L : Type u₂}
    [Category.{u} L] {j₁ : ℬ₁ ⥤ M₁} {j₂ : ℬ₂ ⥤ M₂} (hj₁ : IsCompactDense j₁)
    (hj₂ : IsCompactDense j₂) (F F' : M₁ ⥤ M₂ ⥤ L)
    (h₂ : ∀ x, PreservesColimitsOfSize.{u, u} (F.obj x))
    (h₁ : ∀ y, PreservesColimitsOfSize.{u, u} (F.flip.obj y))
    (φ ψ : ∀ x y, (F.obj x).obj y ⟶ (F'.obj x).obj y)
    (hφ₁ : ∀ {x x'} (g : x ⟶ x') y, (F.map g).app y ≫ φ x' y = φ x y ≫ (F'.map g).app y)
    (hφ₂ : ∀ x {y y'} (g : y ⟶ y'), (F.obj x).map g ≫ φ x y' = φ x y ≫ (F'.obj x).map g)
    (hψ₁ : ∀ {x x'} (g : x ⟶ x') y, (F.map g).app y ≫ ψ x' y = ψ x y ≫ (F'.map g).app y)
    (hψ₂ : ∀ x {y y'} (g : y ⟶ y'), (F.obj x).map g ≫ ψ x y' = ψ x y ≫ (F'.obj x).map g)
    (h : ∀ a b, φ (j₁.obj a) (j₂.obj b) = ψ (j₁.obj a) (j₂.obj b)) (x : M₁) (y : M₂) :
    φ x y = ψ x y := by
  have hl (b : ℬ₂) (x' : M₁) : φ x' (j₂.obj b) = ψ x' (j₂.obj b) :=
    have := h₁ (j₂.obj b)
    have : PreservesFilteredColimitsOfSize.{u, u} (F.flip.obj (j₂.obj b)) :=
      ⟨fun J _ _ ↦ inferInstance⟩
    family_ext hj₁ (F.flip.obj (j₂.obj b)) (F'.flip.obj (j₂.obj b)) (fun x' ↦ φ x' (j₂.obj b))
      (fun x' ↦ ψ x' (j₂.obj b)) (fun g ↦ hφ₁ g _) (fun g ↦ hψ₁ g _) (fun a ↦ h a b) x'
  have := h₂ x
  have : PreservesFilteredColimitsOfSize.{u, u} (F.obj x) := ⟨fun J _ _ ↦ inferInstance⟩
  exact family_ext hj₂ (F.obj x) (F'.obj x) (φ x) (ψ x) (hφ₂ x) (hψ₂ x) (fun b ↦ hl b x) y

variable (k : Type u) [Field k] {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]

/-- The compact objects of a finite semisimple category are equivalent to the category of a
code. -/
theorem exists_linCover (h : PrTensor.IsFiniteSemisimple k M) :
    ∃ (c : LinCode k) (G : c.Obj ⥤ Compacts M), G.IsEquivalence ∧
      IsCompactDense (G ⋙ (isCardinalPresentable M Cardinal.aleph0.{u}).ι) := by
  obtain ⟨r, hr⟩ := exists_cover_compacts k h
  have := finite_hom_compacts k h
  have := LinCode.isEquivalence_toCover (k := k) r hr
  exact ⟨LinCode.ofCover r, LinCode.toCover r, inferInstance, isCompactDense_comp_ι k h _⟩

end BraidedDualizability.BrTensModel.Small
