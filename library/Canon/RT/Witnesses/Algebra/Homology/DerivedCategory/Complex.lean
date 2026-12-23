import Canon.Algebra.Homology.DerivedCategory.Complex
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.RingTheory.Artinian.Module

open CategoryTheory

namespace RT.Witnesses.Algebra.Homology.DerivedCategory.Complex

section Transfer

variable {C : Type*} [Category C] {D : Type*} [Category D] (F : C ⥤ D) [F.Full] [F.Faithful]
  [F.PreservesMonomorphisms] {X : C}

/-- The image in `Subobject (F.obj X)` of a subobject of `X` under a mono-preserving functor. -/
noncomputable def subobjectImage (A : Subobject X) : Subobject (F.obj X) :=
  Subobject.mk (F.map A.arrow)

lemma subobjectImage_le_iff (A B : Subobject X) :
    subobjectImage F A ≤ subobjectImage F B ↔ A ≤ B := by
  constructor
  · intro h
    refine Subobject.le_of_comm (F.preimage (Subobject.ofMkLEMk _ _ h)) ?_
    apply F.map_injective
    rw [F.map_comp, F.map_preimage]
    exact Subobject.ofMkLEMk_comp h
  · intro h
    exact Subobject.mk_le_mk_of_comm (F.map (Subobject.ofLE A B h))
      (by rw [← F.map_comp, Subobject.ofLE_arrow])

/-- Subobjects of `X` embed, as an order, into subobjects of `F.obj X`. -/
noncomputable def subobjectEmbedding : Subobject X ↪o Subobject (F.obj X) :=
  OrderEmbedding.ofMapLEIff (subobjectImage F) (subobjectImage_le_iff F)

lemma isArtinianObject_of_map [IsArtinianObject (F.obj X)] : IsArtinianObject X :=
  (isArtinianObject.is_iff X).2 (subobjectEmbedding F).wellFoundedLT

lemma isNoetherianObject_of_map [IsNoetherianObject (F.obj X)] : IsNoetherianObject X :=
  (isNoetherianObject.is_iff X).2 (subobjectEmbedding F).wellFoundedGT

end Transfer

lemma isArtinianObject_moduleCat {K : Type*} [Field K] (M : ModuleCat K) [Module.Finite K M] :
    IsArtinianObject M :=
  (isArtinianObject.is_iff M).2 (ModuleCat.subobjectModule M).toOrderEmbedding.wellFoundedLT

lemma isNoetherianObject_moduleCat {K : Type*} [Field K] (M : ModuleCat K) [Module.Finite K M] :
    IsNoetherianObject M :=
  (isNoetherianObject.is_iff M).2 (ModuleCat.subobjectModule M).toOrderEmbedding.wellFoundedGT

/-- The category `FGModuleCat ℚ` of finitely generated `ℚ`-modules is Artinian: every object
satisfies the descending chain condition on subobjects.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.3, p. 84 (finite-length objects). -/
theorem fgModuleCat_rat_isArtinianCategory : IsArtinianCategory (FGModuleCat ℚ) where
  isArtinianObject X := by
    have : IsArtinianObject ((forget₂ (FGModuleCat ℚ) (ModuleCat ℚ)).obj X) :=
      isArtinianObject_moduleCat X.obj
    exact isArtinianObject_of_map (X := X) (forget₂ (FGModuleCat ℚ) (ModuleCat ℚ))

/-- The category `FGModuleCat ℚ` of finitely generated `ℚ`-modules is Noetherian: every object
satisfies the ascending chain condition on subobjects. This is deduced from the corresponding
statement in `ModuleCat ℚ` through the forgetful functor.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.3, p. 84 (finite-length objects). -/
theorem fgModuleCat_rat_isNoetherianCategory : IsNoetherianCategory (FGModuleCat ℚ) where
  isNoetherianObject X := by
    have : IsNoetherianObject ((forget₂ (FGModuleCat ℚ) (ModuleCat ℚ)).obj X) :=
      isNoetherianObject_moduleCat X.obj
    exact isNoetherianObject_of_map (X := X) (forget₂ (FGModuleCat ℚ) (ModuleCat ℚ))

end RT.Witnesses.Algebra.Homology.DerivedCategory.Complex

