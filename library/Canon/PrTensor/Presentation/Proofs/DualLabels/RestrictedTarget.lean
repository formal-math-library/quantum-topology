import Canon.PrTensor.Presentation.Proofs.DualLabels.Restricted

/-!
# Labels of identities restricted on the second side

The identity of a braided tensor category restricted on the second side along a braided
equivalence has for labelled inverse the identity restricted along a quasi-inverse.

* `BraidedDualizability.DualLabels.Labels.arr_restrictTarget_comp`
* `BraidedDualizability.DualLabels.Labels.exists_inverse_restrictTarget`
-/

universe w' w u

open CategoryTheory MonoidalCategory PrTensor
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.DualLabels

variable {k : Type u} [Field k] {R : SubBrTens k}

attribute [local instance] brBraided

/-- A structure isomorphic to an identity restricted on the second side along a functor, restricted
along a quasi-inverse of it, is isomorphic to the identity. -/
theorem exists_restrictTarget_iso {A B : Canon.BraidedTensorCat.{u, u, u + 1} k}
    (Z : Canon.CentralAlgebra B A) {T : Canon.CentralStructure k B.carrier B.carrier Z.carrier}
    {φ : B.carrier ⥤ A.carrier} [φ.Braided] (hφ : Canon.IsCocontinuousLinear k φ)
    {ψ : A.carrier ⥤ B.carrier} [ψ.Braided] (η : φ ⋙ ψ ≅ 𝟭 B.carrier)
    (hη : NatTrans.IsMonoidal η.hom) (i : Z.central.left ≅ T.left)
    (hi : NatTrans.IsMonoidal i.hom) (j : Z.central.right ≅ ψ ⋙ T.right)
    (hj : NatTrans.IsMonoidal j.hom) :
    Nonempty (CentralStructureIso (Objects.restrictTarget Z φ hφ).central T) := by
  let l₁ := Functor.isoWhiskerLeft φ j
  let l₂ := (Functor.associator φ ψ T.right).symm
  let l₃ := Functor.isoWhiskerRight η T.right
  have h₁ : NatTrans.IsMonoidal l₁.hom := inferInstanceAs
    (NatTrans.IsMonoidal (Functor.whiskerLeft φ j.hom))
  have h₂ : NatTrans.IsMonoidal l₂.hom := by dsimp [l₂]; infer_instance
  have h₃ : NatTrans.IsMonoidal l₃.hom := inferInstanceAs
    (NatTrans.IsMonoidal (Functor.whiskerRight η.hom T.right))
  have h₄ : NatTrans.IsMonoidal T.right.leftUnitor.hom := inferInstance
  exact ⟨{ leftIso := i
           leftIso_isMonoidal := hi
           rightIso := l₁ ≪≫ l₂ ≪≫ l₃ ≪≫ T.right.leftUnitor
           rightIso_isMonoidal := Objects.isMonoidal_trans l₁ _ h₁
             (Objects.isMonoidal_trans l₂ _ h₂ (Objects.isMonoidal_trans l₃ _ h₃ h₄)) }⟩

namespace Labels

variable {C : Type w} [Category.{w'} C] [MonoidalCategory C] (L : Labels R C) (hR : HasBopCells R)
  {X Y : R.Obj}

/-- The label of an identity restricted on the second side along a functor. -/
noncomputable abbrev restrictedTarget (φ : (br Y.1).carrier ⥤ (br X.1).carrier) [φ.Braided]
    (hφ : Canon.IsCocontinuousLinear k φ) : L.obj X ⟶ L.obj Y :=
  L.arr ⟨algBack (Objects.restrictTarget (Canon.CentralAlgebra.id (br X.1)) φ hφ),
    hR.one_of_toTensCat_eq X.2 X.2 Y.2 rfl⟩

/-- Identities restricted on the second side along functors composing to the identity have inverse
labels. -/
theorem arr_restrictTarget_comp {φ : (br X.1).carrier ⥤ (br Y.1).carrier} [φ.Braided]
    {ψ : (br Y.1).carrier ⥤ (br X.1).carrier} [ψ.Braided]
    (hφ : Canon.IsCocontinuousLinear k φ) (hψ : Canon.IsCocontinuousLinear k ψ)
    (η : φ ⋙ ψ ≅ 𝟭 (br X.1).carrier) (hη : NatTrans.IsMonoidal η.hom) :
    L.restrictedTarget hR ψ hψ ≫ L.restrictedTarget hR φ hφ = 𝟙 _ := by
  let Z := Objects.restrictTarget (Canon.CentralAlgebra.id (br X.1)) ψ hψ
  let W := (Canon.CentralAlgebra.id (br X.1)).central
  obtain ⟨e⟩ := exists_restrictTarget_iso (alg (algBack Z)) (T := W) hφ (ψ := ψ) η hη
    (algBackIso Z).leftIso (algBackIso Z).leftIso_isMonoidal (algBackIso Z).rightIso
    (algBackIso Z).rightIso_isMonoidal
  obtain ⟨c⟩ := Objects.exists_composite_target φ hφ (algBack Z) (s := W) e
  rw [← L.arr_regular X]
  exact L.arr_composite c

/-- The label of an identity restricted on the second side along a braided equivalence has a
labelled inverse. -/
theorem exists_inverse_restrictTarget_of_equivalence (e : (br Y.1).carrier ≌ (br X.1).carrier)
    [e.functor.Braided] (hφ : Canon.IsCocontinuousLinear k e.functor) :
    ∃ D : R.One Y X,
      L.restrictedTarget hR e.functor hφ ≫ L.arr D = 𝟙 _ ∧
        L.arr D ≫ L.restrictedTarget hR e.functor hφ = 𝟙 _ := by
  let := e.inverseMonoidal
  have := hφ.additive
  have := hφ.linear
  have hψ : Canon.IsCocontinuousLinear k e.inverse :=
    ⟨e.inverse_additive, inferInstance, inferInstance⟩
  have : e.IsMonoidal := ⟨rfl, fun _ _ => rfl⟩
  have hc : NatTrans.IsMonoidal e.counitIso.hom :=
    inferInstanceAs (NatTrans.IsMonoidal e.toAdjunction.counit)
  have : NatTrans.IsMonoidal e.unitIso.hom :=
    inferInstanceAs (NatTrans.IsMonoidal e.toAdjunction.unit)
  have hu : NatTrans.IsMonoidal e.unitIso.symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal e.unitIso.inv)
  let : e.inverse.Braided := { braided := inverse_braided e }
  exact ⟨_, L.arr_restrictTarget_comp hR hψ hφ e.counitIso hc,
    L.arr_restrictTarget_comp hR hφ hψ e.unitIso.symm hu⟩

/-- The label of an identity restricted on the second side along a braided equivalence has a
labelled inverse. -/
theorem exists_inverse_restrictTarget (φ : (br Y.1).carrier ⥤ (br X.1).carrier) [φ.Braided]
    [φ.IsEquivalence] (hφ : Canon.IsCocontinuousLinear k φ) :
    ∃ D : R.One Y X,
      L.restrictedTarget hR φ hφ ≫ L.arr D = 𝟙 _ ∧
        L.arr D ≫ L.restrictedTarget hR φ hφ = 𝟙 _ := by
  let : φ.asEquivalence.functor.Braided := ‹φ.Braided›
  exact L.exists_inverse_restrictTarget_of_equivalence hR φ.asEquivalence hφ

end Labels

end BraidedDualizability.DualLabels
