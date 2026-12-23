import Canon.Published3.PDG.DerivedTensorMap

/-!
# Tests for maps between derived tensor functors of p-DG modules

At a p-DG module the transformation of `f` is the class of `f ⊗ id`, it respects identities and
composition, and it is an isomorphism if `f` is a quasi-isomorphism.
-/

namespace Published3.PDG.DerivedTensorMapSanity

open CategoryTheory

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : PDG.Alg k p δ} [Fact p.Prime] [CharP k p]

/-- Value. At `V`, with `M ⊗ V` as the value of the derived tensor functor, the transformation is
the class of `f ⊗ id`. -/
theorem derivedTensorMap_app {M N : PDG.Mod A} (f : M ⟶ N) (V : PDG.Mod B) :
    (derivedTensorMap f).app (PDG.toDerived V) = (M.derivedTensorIso V).hom ≫
      (PDG.derivedQ A).map ((PDG.toHomotopy A).map ((tensorFunctor.map f).app V)) ≫
        (N.derivedTensorIso V).inv :=
  Localization.liftNatTrans_app (PDG.derivedQ B) (PDG.quasiIso B)
    (M.homotopyTensor ⋙ PDG.derivedQ A) (N.homotopyTensor ⋙ PDG.derivedQ A) M.derivedTensor
    N.derivedTensor (PDG.Mod.homotopyTensorMap f) ((PDG.toHomotopy B).obj V)

/-- Property. A quasi-isomorphism gives an isomorphism of functors. -/
theorem isIso_derivedTensorMap {M N : PDG.Mod A} {f : M ⟶ N} (hf : PDG.IsQuasiIso f) :
    IsIso (derivedTensorMap (B := B) f) :=
  (PDG.Mod.derivedTensorMapIso (B := B) hf).isIso_hom

/-- Law. The identity gives the identity. -/
theorem derivedTensorMap_id (M : PDG.Mod A) :
    derivedTensorMap (B := B) (𝟙 M) = 𝟙 (derivedTensor M) := by
  have h : PDG.Mod.homotopyTensorMap (B := B) (𝟙 M) = 𝟙 (M.homotopyTensor ⋙ PDG.derivedQ A) := by
    ext X
    have h1 : PDG.Mod.rTensorHom (𝟙 M) X.as = 𝟙 (M.tensorMod X.as) := PDG.Mod.hom_ext fun x => by
      change TensorProduct.map LinearMap.id LinearMap.id x = x
      rw [TensorProduct.map_id]
      rfl
    change (PDG.derivedQ A).map ((PDG.toHomotopy A).map (PDG.Mod.rTensorHom (𝟙 M) X.as)) = 𝟙 _
    rw [h1, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rw [derivedTensorMap, h]
  exact Localization.liftNatTrans_id _ _ _ _

/-- Law. A composite gives the composite. -/
theorem derivedTensorMap_comp {L M N : PDG.Mod A} (f : L ⟶ M) (g : M ⟶ N) :
    derivedTensorMap (B := B) (f ≫ g) = derivedTensorMap f ≫ derivedTensorMap g := by
  have h : PDG.Mod.homotopyTensorMap (B := B) (f ≫ g) =
      PDG.Mod.homotopyTensorMap f ≫ PDG.Mod.homotopyTensorMap g := by
    ext X
    have h1 : PDG.Mod.rTensorHom (f ≫ g) X.as =
        PDG.Mod.rTensorHom f X.as ≫ PDG.Mod.rTensorHom g X.as := PDG.Mod.hom_ext fun x => by
      change TensorProduct.map (PDG.Mod.Hom.base g ∘ₗ PDG.Mod.Hom.base f)
        (LinearMap.id ∘ₗ LinearMap.id) x = _
      rw [TensorProduct.map_comp]
      rfl
    change (PDG.derivedQ A).map ((PDG.toHomotopy A).map (PDG.Mod.rTensorHom (f ≫ g) X.as)) = _
    rw [h1, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    rfl
  rw [derivedTensorMap, h]
  exact (Localization.comp_liftNatTrans (PDG.derivedQ B) (PDG.quasiIso B)
    (L.homotopyTensor ⋙ PDG.derivedQ A) (M.homotopyTensor ⋙ PDG.derivedQ A)
    (N.homotopyTensor ⋙ PDG.derivedQ A) L.derivedTensor M.derivedTensor N.derivedTensor _ _).symm

end Published3.PDG.DerivedTensorMapSanity
