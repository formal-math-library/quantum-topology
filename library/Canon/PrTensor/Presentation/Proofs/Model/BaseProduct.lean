import Canon.PrTensor.Presentation.Proofs.Model.Interchange

/-!
# Products of bases

Two bases followed by a base of pairs make a base of the target of the pairs.

* `BraidedDualizability.TensModel.IsBase.prod`: the product of two bases.
-/

open CategoryTheory Limits
open Canon (IsCocontinuousLinear IsCocontinuousBilinear restrictBoth)
open scoped CategoryTheory.Prod

namespace BraidedDualizability.TensModel

universe u v₁ v₂ u₁ u₂

variable {k : Type u} [Field k]

/-- Two bases followed by a base of pairs make a base. -/
theorem IsBase.prod {E₁ : Type u₁} [Category.{v₁} E₁] {E₂ : Type u₂} [Category.{v₂} E₂]
    {A B C : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A] [Category.{u} B]
    [Preadditive B] [Linear k B] [Category.{u} C] [Preadditive C] [Linear k C]
    {b₁ : E₁ ⥤ A} {b₂ : E₂ ⥤ B} (h₁ : IsBase k b₁) (h₂ : IsBase k b₂) {Φ : A ⥤ B ⥤ C}
    (hΦ : IsCocontinuousBilinear k Φ) (hp : IsBase k (Functor.uncurry.obj Φ)) :
    IsBase k (b₁.prod b₂ ⋙ Functor.uncurry.obj Φ) where
  bijective L _ _ _ _ G G' hG hG' := by
    let T := Φ ⋙ (Functor.whiskeringRight B C L).obj G
    let T' := Φ ⋙ (Functor.whiskeringRight B C L).obj G'
    have hT : IsCocontinuousBilinear k T := hΦ.comp k hG
    have hS : IsCocontinuousBilinear k T' := hΦ.comp k hG'
    refine ⟨fun η θ e ↦ hp.natTrans_ext hG hG' fun ⟨X, Y⟩ ↦ ?_, fun θ ↦ ?_⟩
    · exact congr_app (congr_app (restrictBoth_ext h₁ h₂ hT hS
        (α := Functor.whiskerLeft Φ ((Functor.whiskeringRight B C L).map η))
        (α' := Functor.whiskerLeft Φ ((Functor.whiskeringRight B C L).map θ))
        fun x y ↦ congr_app e (x, y)) X) Y
    let t : restrictBoth T b₁ b₂ ⟶ restrictBoth T' b₁ b₂ :=
      { app := fun x ↦
          { app := fun y ↦ θ.app (x, y)
            naturality := fun y y' g ↦ by
              have n := θ.naturality ((𝟙 x, g) : (x, y) ⟶ (x, y'))
              simpa [T, T'] using n }
        naturality := fun x x' f ↦ NatTrans.ext (funext fun y ↦ by
          have n := θ.naturality ((f, 𝟙 y) : (x, y) ⟶ (x', y))
          simpa [T, T'] using n) }
    obtain ⟨α, hα⟩ := exists_restrictBoth_natTrans h₁ h₂ hT hS t
    obtain ⟨η, hη⟩ := hp.exists_natTrans hG hG'
      { app := fun z ↦ (α.app z.1).app z.2
        naturality := fun z z' f ↦ by
          have n₁ : G.map ((Φ.map f.1).app z.2) ≫ (α.app z'.1).app z.2 =
              (α.app z.1).app z.2 ≫ G'.map ((Φ.map f.1).app z.2) :=
            congr_app (α.naturality f.1) z.2
          have n₂ : G.map ((Φ.obj z'.1).map f.2) ≫ (α.app z'.1).app z'.2 =
              (α.app z'.1).app z.2 ≫ G'.map ((Φ.obj z'.1).map f.2) :=
            (α.app z'.1).naturality f.2
          simp only [Functor.comp_map, Functor.uncurry_obj_map, Functor.map_comp, Category.assoc]
          exact (congrArg (_ ≫ ·) n₂).trans ((reassoc_of% n₁) _) }
    exact ⟨η, NatTrans.ext (funext fun z ↦ (hη _).trans (hα z.1 z.2))⟩
  generates Q hQ h := hp.generates Q hQ fun ⟨X, Y⟩ ↦ by
    have hX : ∀ y, Q ((Φ.obj X).obj (b₂.obj y)) := fun y ↦
      h₁.generates (fun X ↦ Q ((Φ.obj X).obj (b₂.obj y)))
        (fun J _ K c hc hK ↦
          have := (hΦ.cocontinuousLinear_right (b₂.obj y)).preservesColimits
          hQ J (K ⋙ Φ.flip.obj (b₂.obj y)) _ (isColimitOfPreserves _ hc) hK)
        (fun x ↦ h (x, y)) X
    exact h₂.generates (fun Y ↦ Q ((Φ.obj X).obj Y))
      (fun J _ K c hc hK ↦
        have := (hΦ.cocontinuousLinear_left X).preservesColimits
        hQ J (K ⋙ Φ.obj X) _ (isColimitOfPreserves _ hc) hK) hX Y

end BraidedDualizability.TensModel
