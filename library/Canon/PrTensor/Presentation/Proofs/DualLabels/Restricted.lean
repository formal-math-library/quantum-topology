import Canon.BraidedDualizability.RigidBrTens.Proofs.LowCells
import Canon.PrTensor.Presentation.Proofs.DualLabels.Zigzag

/-!
# Labels of identities restricted along inverse functors

The identity of a braided tensor category restricted along a braided equivalence has for labelled
inverse the identity restricted along a quasi-inverse, so a zigzag with such a label is undone
by a label.

* `BraidedDualizability.DualLabels.Labels.arr_restrictSource_comp`
* `BraidedDualizability.DualLabels.Labels.exists_inverse_restrictSource`
* `BraidedDualizability.DualLabels.hasBopCells_of_isRigidBrTens`
-/

universe w' w u

open CategoryTheory MonoidalCategory PrTensor
open Functor.LaxMonoidal
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.DualLabels

variable {k : Type u} [Field k] {R : SubBrTens k}

/-- `RigidBrTens` has the cells for reverses to be duals. -/
theorem hasBopCells_of_isRigidBrTens (hR : R.IsRigidBrTens) : HasBopCells R :=
  ⟨fun hA => RigidCells.obj_bop hR hA, fun hA hX hY _ =>
    RigidCells.one_of_toTensCat_eq hR hA hX hY⟩

attribute [local instance] brBraided

/-- A structure isomorphic to an identity restricted along a functor, restricted along a
quasi-inverse of it, is isomorphic to the identity. -/
theorem exists_restrictSource_iso {A B : Canon.BraidedTensorCat.{u, u, u + 1} k}
    (Z : Canon.CentralAlgebra A B) {T : Canon.CentralStructure k B.carrier B.carrier Z.carrier}
    {φ : B.carrier ⥤ A.carrier} [φ.Braided] (hφ : Canon.IsCocontinuousLinear k φ)
    {ψ : A.carrier ⥤ B.carrier} [ψ.Braided] (η : φ ⋙ ψ ≅ 𝟭 B.carrier)
    (hη : NatTrans.IsMonoidal η.hom) (i : Z.central.left ≅ ψ ⋙ T.left)
    (hi : NatTrans.IsMonoidal i.hom) (j : Z.central.right ≅ T.right)
    (hj : NatTrans.IsMonoidal j.hom) :
    Nonempty (CentralStructureIso (Objects.restrictSource Z φ hφ).central T) := by
  let l₁ := Functor.isoWhiskerLeft φ i
  let l₂ := (Functor.associator φ ψ T.left).symm
  let l₃ := Functor.isoWhiskerRight η T.left
  have h₁ : NatTrans.IsMonoidal l₁.hom := inferInstanceAs
    (NatTrans.IsMonoidal (Functor.whiskerLeft φ i.hom))
  have h₂ : NatTrans.IsMonoidal l₂.hom := by dsimp [l₂]; infer_instance
  have h₃ : NatTrans.IsMonoidal l₃.hom := inferInstanceAs
    (NatTrans.IsMonoidal (Functor.whiskerRight η.hom T.left))
  have h₄ : NatTrans.IsMonoidal T.left.leftUnitor.hom := inferInstance
  exact ⟨{ leftIso := l₁ ≪≫ l₂ ≪≫ l₃ ≪≫ T.left.leftUnitor
           leftIso_isMonoidal := Objects.isMonoidal_trans l₁ _ h₁
             (Objects.isMonoidal_trans l₂ _ h₂ (Objects.isMonoidal_trans l₃ _ h₃ h₄))
           rightIso := j
           rightIso_isMonoidal := hj }⟩

/-- The quasi-inverse of a braided equivalence, with its monoidal structure, is braided. -/
theorem inverse_braided {B D : Type*} [Category B] [MonoidalCategory B] [BraidedCategory B]
    [Category D] [MonoidalCategory D] [BraidedCategory D] (e : B ≌ D) [e.functor.Braided]
    [e.inverse.Monoidal] [NatTrans.IsMonoidal e.counitIso.hom] (x y : D) :
    μ e.inverse x y ≫ e.inverse.map (β_ x y).hom =
      (β_ (e.inverse.obj x) (e.inverse.obj y)).hom ≫ μ e.inverse y x := by
  have h : ∀ a b : D, μ e.functor _ _ ≫ e.functor.map (μ e.inverse a b) ≫
      e.counitIso.hom.app (a ⊗ b) = e.counitIso.hom.app a ⊗ₘ e.counitIso.hom.app b :=
    fun a b => by simpa using NatTrans.IsMonoidal.tensor (τ := e.counitIso.hom) a b
  refine e.functor.map_injective ?_
  rw [← cancel_epi (μ e.functor _ _), ← cancel_mono (e.counitIso.hom.app (y ⊗ x))]
  simp only [Functor.map_comp, Category.assoc]
  have hn : e.functor.map (e.inverse.map (β_ x y).hom) ≫ e.counitIso.hom.app (y ⊗ x) =
      e.counitIso.hom.app (x ⊗ y) ≫ (β_ x y).hom := e.counitIso.hom.naturality (β_ x y).hom
  rw [hn, reassoc_of% (h x y), Functor.LaxBraided.braided_assoc (F := e.functor), h y x]
  exact BraidedCategory.braiding_naturality _ _

namespace Labels

variable {C : Type w} [Category.{w'} C] [MonoidalCategory C] (L : Labels R C) (hR : HasBopCells R)
  {X Y : R.Obj}

/-- The label of an identity restricted along a functor. -/
noncomputable abbrev restricted (φ : (br X.1).carrier ⥤ (br Y.1).carrier) [φ.Braided]
    (hφ : Canon.IsCocontinuousLinear k φ) : L.obj X ⟶ L.obj Y :=
  L.arr ⟨algBack (Objects.restrictSource (Canon.CentralAlgebra.id (br Y.1)) φ hφ),
    hR.one_of_toTensCat_eq Y.2 X.2 Y.2 rfl⟩

/-- Identities restricted along functors composing to the identity have inverse labels. -/
theorem arr_restrictSource_comp {φ : (br X.1).carrier ⥤ (br Y.1).carrier} [φ.Braided]
    {ψ : (br Y.1).carrier ⥤ (br X.1).carrier} [ψ.Braided]
    (hφ : Canon.IsCocontinuousLinear k φ) (hψ : Canon.IsCocontinuousLinear k ψ)
    (η : φ ⋙ ψ ≅ 𝟭 (br X.1).carrier) (hη : NatTrans.IsMonoidal η.hom) :
    L.restricted hR φ hφ ≫ L.restricted hR ψ hψ = 𝟙 _ := by
  let Z := Objects.restrictSource (Canon.CentralAlgebra.id (br X.1)) ψ hψ
  let W := (Canon.CentralAlgebra.id (br X.1)).central
  obtain ⟨e⟩ := exists_restrictSource_iso (alg (algBack Z)) (T := W) hφ (ψ := ψ) η hη
    (algBackIso Z).leftIso (algBackIso Z).leftIso_isMonoidal (algBackIso Z).rightIso
    (algBackIso Z).rightIso_isMonoidal
  obtain ⟨c⟩ := Objects.exists_composite_source φ hφ (algBack Z) (s := W) e
  rw [← L.arr_regular X]
  exact L.arr_composite c

/-- The label of an identity restricted along a braided equivalence has a labelled inverse. -/
theorem exists_inverse_of_equivalence (e : (br X.1).carrier ≌ (br Y.1).carrier)
    [e.functor.Braided] (hφ : Canon.IsCocontinuousLinear k e.functor) :
    ∃ D : R.One Y X,
      L.restricted hR e.functor hφ ≫ L.arr D = 𝟙 _ ∧
        L.arr D ≫ L.restricted hR e.functor hφ = 𝟙 _ := by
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
  exact ⟨_, L.arr_restrictSource_comp hR hφ hψ e.unitIso.symm hu,
    L.arr_restrictSource_comp hR hψ hφ e.counitIso hc⟩

/-- The label of an identity restricted along a braided equivalence has a labelled inverse. -/
theorem exists_inverse_restrictSource (φ : (br X.1).carrier ⥤ (br Y.1).carrier) [φ.Braided]
    [φ.IsEquivalence] (hφ : Canon.IsCocontinuousLinear k φ) :
    ∃ D : R.One Y X,
      L.restricted hR φ hφ ≫ L.arr D = 𝟙 _ ∧ L.arr D ≫ L.restricted hR φ hφ = 𝟙 _ := by
  let : φ.asEquivalence.functor.Braided := ‹φ.Braided›
  exact L.exists_inverse_of_equivalence hR φ.asEquivalence hφ

end Labels

end BraidedDualizability.DualLabels
