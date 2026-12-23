/-
Tests for natural transformations of centered bimodule functors.
-/
import Canon.PrTensor.CenteredNatTrans
import Canon.PrTensor.Centered.Sanity

/-!
# Tests for natural transformations of centered bimodule functors

* Such a transformation is determined by its natural transformation; the natural
  transformations that occur are those that commute with the lineators of the left and of the
  right action, with no condition on the centered structures, and they are the 2-morphisms of
  the bicategory of centered bimodules.
* Identities, composites and scalar multiples of identities are such transformations; on the
  identity functor of the vector spaces over `ℚ`, the scalar `-1` is one, different from the
  identity, and so is `0`, which is not invertible; over any field the scalars are the only
  ones.
* For the representations of the group with two elements, the action of the non-trivial element
  is a natural automorphism of the identity functor that is not such a transformation.
-/

namespace PrTensor.CenteredNatTransSanity

open CategoryTheory MonoidalCategory CenteredBimod

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B}

/-! ### The notion -/

/-- A natural transformation of centered bimodule functors is determined by its natural
transformation. -/
theorem natTrans_app_injective {M N : CenteredBimod C D} (F G : CenteredBimod.Hom M N) :
    Function.Injective (fun t : NatTrans F G => t.app) := by
  rintro ⟨s, hs⟩ ⟨t, ht⟩ h
  cases h
  rfl

/-- The transformation is a morphism of module functors for the left actions of `C`: it
commutes with the lineators `F (c ⊙ₗ m) ⟶ c ⊙ₗ F m`. -/
theorem natTrans_app_left {M N : CenteredBimod C D} {F G : CenteredBimod.Hom M N}
    (t : NatTrans F G) (c : C.carrier) (m : M.carrier) :
    δₗ F.toHom.toBimoduleFunctor.toFunctor c m ≫ (c ⊴ₗ t.app.app m) =
      t.app.app (c ⊙ₗ m) ≫ δₗ G.toHom.toBimoduleFunctor.toFunctor c m :=
  t.isBimoduleTransformation.1 c m

/-- The transformation is a morphism of module functors for the right actions of `D`: it
commutes with the lineators `F (m ⊙ᵣ d) ⟶ F m ⊙ᵣ d`. -/
theorem natTrans_app_right {M N : CenteredBimod C D} {F G : CenteredBimod.Hom M N}
    (t : NatTrans F G) (m : M.carrier) (d : D.carrier) :
    δᵣ F.toHom.toBimoduleFunctor.toFunctor m d ≫ (t.app.app m ⊵ᵣ d) =
      t.app.app (m ⊙ᵣ d) ≫ δᵣ G.toHom.toBimoduleFunctor.toFunctor m d :=
  t.isBimoduleTransformation.2 m d

/-- **Nothing else is required**: a natural transformation of the underlying functors that
commutes with the lineators of both actions is a natural transformation of centered bimodule
functors; the centered structures enter no condition. -/
theorem exists_natTrans_app_eq_iff {M N : CenteredBimod C D} {F G : CenteredBimod.Hom M N}
    (ν : F.toHom.toBimoduleFunctor.toFunctor ⟶ G.toHom.toBimoduleFunctor.toFunctor) :
    (∃ t : NatTrans F G, t.app = ν) ↔
      (∀ (c : C.carrier) (m : M.carrier),
          δₗ F.toHom.toBimoduleFunctor.toFunctor c m ≫ (c ⊴ₗ ν.app m) =
            ν.app (c ⊙ₗ m) ≫ δₗ G.toHom.toBimoduleFunctor.toFunctor c m) ∧
        ∀ (m : M.carrier) (d : D.carrier),
          δᵣ F.toHom.toBimoduleFunctor.toFunctor m d ≫ (ν.app m ⊵ᵣ d) =
            ν.app (m ⊙ᵣ d) ≫ δᵣ G.toHom.toBimoduleFunctor.toFunctor m d := by
  constructor
  · rintro ⟨t, rfl⟩
    exact t.isBimoduleTransformation
  · exact fun h => ⟨⟨ν, h⟩, rfl⟩

/-- **Link**: the natural transformations of centered bimodule functors from `F` to `G` are
the 2-morphisms from `F` to `G` of the bicategory of centered bimodules. -/
theorem range_natTrans_app {M N : CenteredBimod C D} (F G : M ⟶ N) :
    Set.range (fun t : NatTrans F G => t.app) = Set.range (fun η : F ⟶ G => η.1) := by
  ext ν
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨⟨t.app, t.isBimoduleTransformation⟩, rfl⟩
  · rintro ⟨η, rfl⟩
    exact ⟨⟨η.1, η.2⟩, rfl⟩

/-- The identity transformation of a centered bimodule functor is one. -/
theorem exists_natTrans_id {M N : CenteredBimod C D} (F : CenteredBimod.Hom M N) :
    ∃ t : NatTrans F F, t.app = 𝟙 F.toHom.toBimoduleFunctor.toFunctor :=
  ⟨⟨𝟙 _, TensorCat.isBimoduleTransformation_id⟩, rfl⟩

/-- The composite of two natural transformations of centered bimodule functors is one. -/
theorem exists_natTrans_comp {M N : CenteredBimod C D} {F G H : CenteredBimod.Hom M N}
    (s : NatTrans F G) (t : NatTrans G H) : ∃ r : NatTrans F H, r.app = s.app ≫ t.app :=
  ⟨⟨s.app ≫ t.app, s.isBimoduleTransformation.comp t.isBimoduleTransformation⟩, rfl⟩

/-- Multiplication by a scalar is a natural transformation of centered bimodule functors from
every centered bimodule functor to itself. -/
theorem exists_natTrans_smul {M N : CenteredBimod C D} (F : M ⟶ N) (c : k) :
    ∃ t : NatTrans F F, ∀ m, t.app.app m = c • 𝟙 (F.toHom.toBimoduleFunctor.toFunctor.obj m) := by
  obtain ⟨η, hη⟩ := exists_hom₂_smul F c
  exact ⟨⟨η.1, η.2⟩, hη⟩

/-! ### The vector spaces -/

/-- **Example**: the scalar `-1` on the identity functor of the centered bimodule of the vector
spaces over `ℚ` is a natural transformation of centered bimodule functors, and it is not the
identity transformation. -/
theorem exists_natTrans_neg_one_vect :
    ∃ t : NatTrans (𝟙 (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect ℚ))))
        (𝟙 (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect ℚ)))),
      (∀ m : ModuleCat.{0} ℚ, t.app.app m = (-1 : ℚ) • 𝟙 m) ∧
        t.app.app (ModuleCat.of ℚ ℚ) ≠ 𝟙 (ModuleCat.of ℚ ℚ) := by
  obtain ⟨t, ht⟩ := exists_natTrans_smul
    (𝟙 (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect ℚ)))) (-1 : ℚ)
  refine ⟨t, ht, fun h => ?_⟩
  have h1 : (-1 : ℚ) • 𝟙 (ModuleCat.of ℚ ℚ) = 𝟙 (ModuleCat.of ℚ ℚ) := (ht _).symm.trans h
  have h2 := congrArg (fun f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => f.hom (1 : ℚ)) h1
  norm_num at h2

/-- **Example**: the zero transformation of the identity functor of the vector spaces over `ℚ`
is a natural transformation of centered bimodule functors: invertibility is not required. -/
theorem exists_natTrans_zero_vect :
    ∃ t : NatTrans (𝟙 (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect ℚ))))
        (𝟙 (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect ℚ)))),
      ∀ m : ModuleCat.{0} ℚ, t.app.app m = 0 := by
  obtain ⟨t, ht⟩ := exists_natTrans_smul
    (𝟙 (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect ℚ)))) (0 : ℚ)
  exact ⟨t, fun m => (ht m).trans (zero_smul _ _)⟩

/-- Over a field `k`, the natural transformations of centered bimodule functors from the
identity functor of the vector spaces to itself are the scalars. -/
theorem exists_smul_of_natTrans_id_vect (k : Type u) [Field k]
    (t : NatTrans (𝟙 (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k))))
      (𝟙 (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k))))) :
    ∃ c : k, ∀ m : ModuleCat.{u} k, t.app.app m = c • 𝟙 m :=
  exists_smul_of_hom₂_id_vect k ⟨t.app, t.isBimoduleTransformation⟩

/-! ### A natural transformation that is not one of centered bimodule functors -/

/-- **Non-example**: for the representations over `ℚ` of the group with two elements, the
action of the non-trivial element is a natural automorphism of the identity functor of the
regular centered bimodule; it is not a natural transformation of centered bimodule functors,
since it does not commute with the lineators. -/
theorem not_exists_natTrans_actionCentralAut :
    ¬ ∃ t : NatTrans
        (𝟙 (regular (PrTensorLemmas.regularCentralAlg
          (PrTensorLemmas.repBrTensCat ℚ (Multiplicative (ZMod 2))))))
        (𝟙 (regular (PrTensorLemmas.regularCentralAlg
          (PrTensorLemmas.repBrTensCat ℚ (Multiplicative (ZMod 2)))))),
      t.app = (PrTensorLemmas.actionCentralAut (ModuleCat.{0} ℚ)
        (Multiplicative.ofAdd (1 : ZMod 2))).hom := by
  rintro ⟨t, ht⟩
  exact hom₂_id_regular_ne_actionCentralAut ℚ (G := Multiplicative (ZMod 2))
    (g := Multiplicative.ofAdd (1 : ZMod 2)) (by decide) ⟨t.app, t.isBimoduleTransformation⟩ ht

end PrTensor.CenteredNatTransSanity
