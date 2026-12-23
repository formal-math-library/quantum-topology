/-
Tests for composites of derived tensor functors of p-DG bimodules.
-/
import Canon.Published5.PDGBarResolution.Sanity
import Canon.Published5.PDGDerivedTensorComp
import Canon.Published5.PDGDerivedTensorMap.Sanity

/-!
# Tests for composites of derived tensor functors

The isomorphism is compatible with the associativity of tensor products and with the bar resolution.
Any resolution that is flat from the right may be taken in its place.  Without a resolution the
tensor product of the bimodules need not give the composite.
-/

noncomputable section

open CategoryTheory

namespace Published5.PDG

open _root_.PDG

namespace DerivedTensorCompSanity

open TensorSanity DerivedTensorSanity DerivedTensorMapSanity

universe u

section Field

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B C : Alg k p δ}

/-- A diagram chase. -/
theorem comp_eq_of_squares {D : Type*} [Category D] {a b c d e f g : D} {α : a ⟶ b} {u : b ⟶ c}
    {v : c ⟶ d} {w : d ⟶ e} {v' : b ⟶ f} {u' : f ⟶ d} {x : c ⟶ g} {y : g ⟶ e} {z : a ⟶ g}
    (h₁ : α ≫ u ≫ x = z) (h₂ : u ≫ v = v' ≫ u') (h₃ : v ≫ w = x ≫ y) :
    (α ≫ v') ≫ u' ≫ w = z ≫ y := by
  rw [Category.assoc, ← reassoc_of% h₂, h₃, ← h₁, Category.assoc, Category.assoc]

/-- The natural map to the tensor functor, followed by the associativity of tensor products. -/
theorem derivedTensorCompCounit_app (P : Bimodule A B) (Y : Bimodule B C) (N : Mod C) :
    (derivedTensorCompCounit P Y).app ((toHomotopy C).obj N) ≫
      (derivedQ A).map ((homotopyTensorTensorIso P Y).hom.app ((toHomotopy C).obj N)) =
        (derivedTensor P).map ((derivedTensorCounit Y).app ((toHomotopy C).obj N)) ≫
          (derivedTensorCounit P).app ((toHomotopy B).obj (tensor Y N)) := by
  have hi := ((homotopyTensorTensorIso P Y).app ((toHomotopy C).obj N)).inv_hom_id
  have hi' := ((derivedQ A).map_comp _ _).symm.trans
    (((derivedQ A).congr_map hi).trans ((derivedQ A).map_id _))
  dsimp [derivedTensorCompCounit]
  simp only [Category.id_comp, Category.assoc]
  exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) hi').trans (Category.comp_id _))

variable (X : Bimodule A B) (Y : Bimodule B C)

/-- Law. The isomorphism is the only natural map that is compatible with the isomorphisms
`(pX ⊗_B Y) ⊗_C N ≅ pX ⊗_B (Y ⊗_C N)`, after `X` is replaced by its bar resolution `pX`. -/
theorem eq_derivedTensorTensorIso_iff
    (β : derivedTensor (tensorBimodule (barModule X) Y) ⟶ derivedTensor Y ⋙ derivedTensor X) :
    β = (derivedTensorTensorIso X Y).hom ↔ ∀ N : Mod C,
      (β ≫ Functor.whiskerLeft (derivedTensor Y)
        (derivedTensorMapIso (barModuleHom X) (isQuasiIso_barModuleHom X)).1.inv).app
        (toDerived N) ≫
          (derivedTensor (barModule X)).map
              ((derivedTensorCounit Y).app ((toHomotopy C).obj N)) ≫
            (derivedTensorCounit (barModule X)).app ((toHomotopy B).obj (tensor Y N)) =
      (derivedTensorCounit (tensorBimodule (barModule X) Y)).app ((toHomotopy C).obj N) ≫
        toDerivedMap ((tensorTensorIso (barModule X) Y).hom.app N) := by
  have hP := quasiIso_le_homotopyTensor_barModule X
  have := isLeftDerivedFunctor_derivedTensor_comp hP Y
  have h₁ : β = (derivedTensorTensorIso X Y).hom ↔
      β ≫ Functor.whiskerLeft (derivedTensor Y)
        (derivedTensorMapIso (barModuleHom X) (isQuasiIso_barModuleHom X)).1.inv =
          (flatTensorTensorIso hP Y).hom :=
    (Iso.comp_inv_eq (Functor.isoWhiskerLeft (derivedTensor Y)
      (derivedTensorMapIso (barModuleHom X) (isQuasiIso_barModuleHom X)).1)).symm
  rw [h₁]
  generalize β ≫ Functor.whiskerLeft (derivedTensor Y) _ = γ
  have h₂ (N : HomotopyCategory C) : (flatTensorTensorIso hP Y).hom.app ((derivedQ C).obj N) ≫
      (derivedTensorCompCounit (barModule X) Y).app N =
        (derivedTensorCounit (tensorBimodule (barModule X) Y)).app N :=
    (Functor.leftDerivedNatTrans_app _ _ (derivedTensorCounit (tensorBimodule (barModule X) Y))
      (derivedTensorCompCounit (barModule X) Y) (quasiIso C) (𝟙 _) N).trans (Category.comp_id _)
  refine ⟨fun h N => ?_, fun h => ?_⟩
  · subst h
    exact (congrArg (_ ≫ ·) (derivedTensorCompCounit_app (barModule X) Y N).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (h₂ ((toHomotopy C).obj N))))
  · refine Functor.leftDerived_ext (derivedTensor Y ⋙ derivedTensor (barModule X))
      (derivedTensorCompCounit (barModule X) Y) (quasiIso C) _ _ _
        (NatTrans.ext (funext fun N => ?_))
    refine Eq.trans ?_ (h₂ N).symm
    refine (cancel_mono
      ((derivedQ A).map ((homotopyTensorTensorIso (barModule X) Y).hom.app N))).1 ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (derivedTensorCompCounit_app (barModule X) Y N.as)).trans (h N.as))

/-- Law. The isomorphism is compatible with the isomorphisms
`(pX ⊗_B Y) ⊗_C N ≅ pX ⊗_B (Y ⊗_C N)` and with the map from the bar resolution `pX` to `X`. -/
theorem derivedTensorTensorIso_app (N : Mod C) :
    (derivedTensorTensorIso X Y).hom.app (toDerived N) ≫
        (derivedTensor X).map ((derivedTensorCounit Y).app ((toHomotopy C).obj N)) ≫
          (derivedTensorCounit X).app ((toHomotopy B).obj (tensor Y N)) =
      ((derivedTensorCounit (tensorBimodule (barModule X) Y)).app ((toHomotopy C).obj N) ≫
        toDerivedMap ((tensorTensorIso (barModule X) Y).hom.app N)) ≫
          toDerivedMap ((tensorFunctor.map (barModuleHom X)).app (tensor Y N)) := by
  have hP := quasiIso_le_homotopyTensor_barModule X
  have := isLeftDerivedFunctor_derivedTensor_comp hP Y
  refine comp_eq_of_squares (α := (flatTensorTensorIso hP Y).hom.app (toDerived N)) ?_
    ((derivedTensorMap (barModuleHom X)).naturality _)
      (derivedTensorMap_app (barModuleHom X) ((toHomotopy B).obj (tensor Y N)))
  have h := Functor.leftDerivedNatTrans_app _ _
    (derivedTensorCounit (tensorBimodule (barModule X) Y))
      (derivedTensorCompCounit (barModule X) Y) (quasiIso C) (𝟙 _) ((toHomotopy C).obj N)
  exact (congrArg (_ ≫ ·) (derivedTensorCompCounit_app (barModule X) Y N).symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (h.trans (Category.comp_id _))))

variable {X} in
/-- Property. In place of the bar resolution any resolution `P` of `X` may be taken for which
`P ⊗_B -` preserves quasi-isomorphisms. -/
theorem nonempty_iso_of_resolution {P : Bimodule A B} {q : P ⟶ X} (hq : IsQuasiIso q)
    (hP : quasiIso B ≤ (quasiIso A).inverseImage (homotopyTensor P)) :
    Nonempty (derivedTensor (tensorBimodule P Y) ≅
      derivedTensor (tensorBimodule (barModule X) Y)) :=
  ⟨flatTensorTensorIso hP Y ≪≫ Functor.isoWhiskerLeft (derivedTensor Y)
    (derivedTensorMapIso q hq).1 ≪≫ (derivedTensorTensorIso X Y).symm⟩

/-- Value. Over `A` itself the composite is the second functor. -/
theorem derivedTensorTensorIso_regularBimodule (Y : Bimodule A B) :
    Nonempty (derivedTensor (tensorBimodule (barModule (regularBimodule A)) Y) ≅
      derivedTensor Y) := by
  obtain ⟨e⟩ := derivedTensor_regularBimodule (A := A)
  exact ⟨derivedTensorTensorIso (regularBimodule A) Y ≪≫
    Functor.isoWhiskerLeft (derivedTensor Y) e ≪≫ (derivedTensor Y).rightUnitor⟩

/-- The value of the derived tensor functor of `X ⊗_B V` on the ground field is `X ⊗_B V`. -/
def tensorValue (X : Bimodule A B) (V : Mod B) :
    (derivedTensor (tensorBimodule X (ofLeft V))).obj (toDerived (Mod.regular (Ground.alg k p δ))) ≅
      toDerived (tensor X V) :=
  regularValue _ ≪≫ toDerivedIso
    (leftIso _ _ _ _ _ ≪≫ (tensorFunctor.obj X).mapIso (leftIso V _ _ _ _))

end Field

open InductionSanity in
/-- Non-example. Without a resolution the composite need not be the derived tensor functor of the
tensor product: the free module `V` over `𝔽₃[x]` twisted by `x` is zero in the derived category, but
`𝔽₃ ⊗ V` is not. -/
theorem not_nonempty_iso_comp (h1 : evalHom.toNonUnitalAlgHom 1 = 1) :
    ¬ Nonempty (derivedTensor (tensorBimodule (along evalHom h1) (ofLeft twistedFree)) ≅
      derivedTensor (ofLeft twistedFree) ⋙ derivedTensor (along evalHom h1)) := fun ⟨e⟩ => by
  obtain ⟨i⟩ := tensorFunctor_along evalHom h1
  obtain ⟨adj⟩ := (Checks.PDGResolution.isInduction_iff_adjunction evalHom _).1
    (isInduction_derivedTensor evalHom h1)
  refine twistedFree_spec.2 ?_
  have h₁ : Limits.IsZero ((derivedTensor (ofLeft twistedFree)).obj
      (toDerived (Mod.regular (Ground.alg _ 3 2)))) :=
    twistedFree_spec.1.of_iso (regularValue _ ≪≫ toDerivedIso (leftIso _ _ _ _ _))
  exact (BarResolutionSanity.isZero_obj adj h₁).of_iso ((toDerivedIso (i.app twistedFree)).symm ≪≫
    (tensorValue (along evalHom h1) twistedFree).symm ≪≫ e.app _)

end DerivedTensorCompSanity

end Published5.PDG

end
