import Canon.StandardForms.AnySize.Proofs.OnObjectsFixedEnds

/-!
# The counits of the noncompact cobordism hypothesis

The 2-morphisms that `IsCounitArrow` calls counits are those of the adjunctions of the homotopy
2-category, in the sense of Mathlib, up to an isomorphism of the two composable 1-morphisms.

## Main results

* `StandardForms.AnySize.isCounitArrow_iff`, `CobordismProgram.isCounitArrow_iff`
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

noncomputable section

namespace StandardForms.AnySize

open CobordismLow.DimensionTwo.DualPart in
/-- **Counits in the noncompact cobordism hypothesis**, for targets of any size: the 2-morphism `e` out of the composite
of the pair `t` is a counit exactly when it agrees, through an isomorphism `W` of composable pairs, with the
counit of an adjunction `f ⊣ g` of the homotopy 2-category, in the sense of Mathlib. -/
theorem isCounitArrow_iff {X : NUpleSimplicialSpace.{w} 2} (hX : IsCompleteNFoldSegal X)
    {t : ((pairLevels X _⦋2⦌) _⦋0⦌) _⦋0⦌} {e : HoArrow (pairLevels X _⦋1⦌)} :
    IsCounitArrow X hX t e ↔ e.tgt = edgeOf (pairLevels X) t 2 2 ∧
      ∃ (a : ULift.{w} (Fin 2) → X.Obj) (ω : levelPoint (onObjects X a) 4) (i j : MarkedBicat (isMarked_onObjects a hX.1.1))
        (f : i ⟶ j) (g : j ⟶ i) (adj : Bicategory.Adjunction f g)
        (B₀ : (⟨edgeOf _ ω 0 1⟩ :
          HoPoint ((isMarked_onObjects a hX.1.1).isPinned.segal 1)) ≅ MarkedArr.point g)
        (A₁ : (⟨edgeOf _ ω 1 2⟩ :
          HoPoint ((isMarked_onObjects a hX.1.1).isPinned.segal 1)) ≅ MarkedArr.point f)
        (_ : (⟨edgeOf _ ω 2 3⟩ :
          HoPoint ((isMarked_onObjects a hX.1.1).isPinned.segal 1)) ≅ MarkedArr.point g)
        (_ : (⟨edgeOf _ ω 3 4⟩ :
          HoPoint ((isMarked_onObjects a hX.1.1).isPinned.segal 1)) ≅ MarkedArr.point f)
        (W : HoArrow (pairLevels X _⦋2⦌)) (v : HoArrow (pairLevels X _⦋1⦌)), W.IsIso ∧
        W.src = (((onObjects.forget X a).app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
          (triangleOf (onObjects X a) ω 0 1 2) ∧
        W.tgt = t ∧ HoArrow.IsComposite (W.map ((pairLevels X).δ 1)) e v ∧
        HoArrow.IsComposite ((HoPoint.arrow (counitOn B₀ A₁ adj.counit)).map
            ((onObjects.forget X a).app (op ⦋1⦌)))
          (W.map ((pairLevels X).map (SimplexCategory.mkOfLe (2 : Fin 3) 2 le_rfl).op)) v := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨a, ω, η, ε, W, v, H, h₁, h₂, h₃, h₄, h₅⟩
    obtain ⟨i, j, f, g, adj, B₀, A₁, B₂, A₃, -, rfl⟩ := (isAdjunctionOn_iff hX.1.1).1 H
    exact ⟨a, ω, i, j, f, g, adj, B₀, A₁, B₂, A₃, W, v, h₁, h₂, h₃, h₄, h₅⟩
  · rintro ⟨a, ω, i, j, f, g, adj, B₀, A₁, B₂, A₃, W, v, h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨a, ω, _, _, W, v, (isAdjunctionOn_iff hX.1.1).2
      ⟨i, j, f, g, adj, B₀, A₁, B₂, A₃, rfl, rfl⟩, h₁, h₂, h₃, h₄, h₅⟩

end StandardForms.AnySize

namespace CobordismProgram

open CobordismLow.DimensionTwo.DualPart in
/-- **Counits in the noncompact cobordism hypothesis**: the 2-morphism `e` out of the composite
of the pair `t` is a counit exactly when it agrees, through an isomorphism `W` of composable pairs, with the
counit of an adjunction `f ⊣ g` of the homotopy 2-category, in the sense of Mathlib. -/
theorem isCounitArrow_iff {X : NUpleSimplicialSpace.{0} 2} (hX : IsCompleteNFoldSegal X)
    {t : ((pairLevels X _⦋2⦌) _⦋0⦌) _⦋0⦌} {e : HoArrow (pairLevels X _⦋1⦌)} :
    IsCounitArrow X hX t e ↔ e.tgt = edgeOf (pairLevels X) t 2 2 ∧
      ∃ (a : Fin 2 → X.Obj) (ω : levelPoint (twoObjects X a) 4) (i j : MarkedBicat (StandardForms.AnySize.isMarked_onObjects a hX.1.1))
        (f : i ⟶ j) (g : j ⟶ i) (adj : Bicategory.Adjunction f g)
        (B₀ : (⟨edgeOf (StandardForms.AnySize.onObjects X a) ω 0 1⟩ :
          HoPoint ((StandardForms.AnySize.isMarked_onObjects a hX.1.1).isPinned.segal 1)) ≅ MarkedArr.point g)
        (A₁ : (⟨edgeOf (StandardForms.AnySize.onObjects X a) ω 1 2⟩ :
          HoPoint ((StandardForms.AnySize.isMarked_onObjects a hX.1.1).isPinned.segal 1)) ≅ MarkedArr.point f)
        (_ : (⟨edgeOf (StandardForms.AnySize.onObjects X a) ω 2 3⟩ :
          HoPoint ((StandardForms.AnySize.isMarked_onObjects a hX.1.1).isPinned.segal 1)) ≅ MarkedArr.point g)
        (_ : (⟨edgeOf (StandardForms.AnySize.onObjects X a) ω 3 4⟩ :
          HoPoint ((StandardForms.AnySize.isMarked_onObjects a hX.1.1).isPinned.segal 1)) ≅ MarkedArr.point f)
        (W : HoArrow (pairLevels X _⦋2⦌)) (v : HoArrow (pairLevels X _⦋1⦌)), W.IsIso ∧
        W.src = (((twoObjectsFst X a).app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
          (triangleOf (twoObjects X a) ω 0 1 2) ∧
        W.tgt = t ∧ HoArrow.IsComposite (W.map ((pairLevels X).δ 1)) e v ∧
        HoArrow.IsComposite ((HoPoint.arrow (counitOn B₀ A₁ adj.counit)).map
            ((twoObjectsFst X a).app (op ⦋1⦌)))
          (W.map ((pairLevels X).map (SimplexCategory.mkOfLe (2 : Fin 3) 2 le_rfl).op)) v := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨a, ω, η, ε, W, v, H, h₁, h₂, h₃, h₄, h₅⟩
    obtain ⟨i, j, f, g, adj, B₀, A₁, B₂, A₃, -, rfl⟩ := (isAdjunctionOn_iff hX.1.1).1 H
    exact ⟨a, ω, i, j, f, g, adj, B₀, A₁, B₂, A₃, W, v, h₁, h₂, h₃, h₄, h₅⟩
  · rintro ⟨a, ω, i, j, f, g, adj, B₀, A₁, B₂, A₃, W, v, h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨a, ω, _, _, W, v, (isAdjunctionOn_iff hX.1.1).2
      ⟨i, j, f, g, adj, B₀, A₁, B₂, A₃, rfl, rfl⟩, h₁, h₂, h₃, h₄, h₅⟩

end CobordismProgram
