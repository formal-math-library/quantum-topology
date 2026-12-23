import Canon.Lemmas.Links2.FrobeniusExtension.Examples
import Canon.Published2.FrobeniusExtension.Reciprocity
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Tests for Frobenius reciprocity
-/

namespace Published2.FrobeniusReciprocityTests

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra Subfactor FrobeniusSystem

universe w u

variable {k : Type w} [CommRing k] {S A D : Type u} [Ring S] [Ring A] [Ring D] [Algebra k S]
  [Algebra k A] [Algebra k D] {f : S →ₐ[k] A} (F : FrobeniusSystem f)
  {V V' : ModuleCat.{u} (D ⊗[k] Aᵐᵒᵖ)} {W W' : ModuleCat.{u} (D ⊗[k] Sᵐᵒᵖ)}

/-- The map that corresponds to `g` is `v ↦ ∑ g (v x i) ⊗ y i`. -/
theorem reciprocity_apply (g : (restrictBimod (AlgHom.id k D) f).obj V ⟶ W) (v : V) :
    (F.reciprocity V W g).hom v = ∑ i, bimodTensor.tmul
      (g.hom (((1 : D) ⊗ₜ[k] op (F.x i)) • v : V)) (algBimod.equiv f (AlgHom.id k A) (F.y i)) :=
  rfl

/-- For the dual numbers over `k` the map that corresponds to `g` is
`v ↦ g v ⊗ ε + g (v ε) ⊗ 1`. -/
theorem reciprocity_dualNumber {k D : Type u} [CommRing k] [Ring D] [Algebra k D]
    {V : ModuleCat.{u} (D ⊗[k] (DualNumber k)ᵐᵒᵖ)} {W : ModuleCat.{u} (D ⊗[k] kᵐᵒᵖ)}
    (g : (restrictBimod (AlgHom.id k D) (Algebra.ofId k (DualNumber k))).obj V ⟶ W) (v : V) :
    ((dualNumber k).reciprocity V W g).hom v =
      bimodTensor.tmul (g.hom v) (algBimod.equiv _ (AlgHom.id k _) DualNumber.eps) +
        bimodTensor.tmul (g.hom (((1 : D) ⊗ₜ[k] op (DualNumber.eps : DualNumber k)) • v : V))
          (algBimod.equiv _ (AlgHom.id k _) (1 : DualNumber k)) := by
  refine (reciprocity_apply _ g v).trans ((Fin.sum_univ_two _).trans ?_)
  congr 3
  exact one_smul _ v

/-- The map that corresponds to the identity of `W ⊗_S A` is `w ⊗ a ↦ w E a`. -/
theorem reciprocity_symm_id_apply (w : W) (a : A) :
    ((F.reciprocity _ W).symm (𝟙 (bimodTensor W (algBimod f (AlgHom.id k A))))).hom
      (bimodTensor.tmul w (algBimod.equiv f (AlgHom.id k A) a)) =
      ((1 : D) ⊗ₜ[k] op (F.E a)) • w :=
  F.ofInducedLinear_tmul w a

/-- The bijection is natural in the bimodule `V`. -/
theorem reciprocity_comp_left (p : V' ⟶ V) (g : (restrictBimod (AlgHom.id k D) f).obj V ⟶ W) :
    F.reciprocity V' W ((restrictBimod (AlgHom.id k D) f).map p ≫ g) =
      p ≫ F.reciprocity V W g := by
  ext v
  change ∑ i, bimodTensor.tmul (ofRestrict g (p.hom (((1 : D) ⊗ₜ[k] op (F.x i)) • v))) _ =
    ∑ i, bimodTensor.tmul (ofRestrict g (((1 : D) ⊗ₜ[k] op (F.x i)) • p.hom v)) _
  simp only [map_smul]

/-- The bijection is natural in the bimodule `W`. -/
theorem reciprocity_comp_right (g : (restrictBimod (AlgHom.id k D) f).obj V ⟶ W) (q : W ⟶ W') :
    F.reciprocity V W' (g ≫ q) = F.reciprocity V W g ≫ bimodTensor.map q (𝟙 _) := by
  ext v
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, reciprocity_apply, reciprocity_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => (bimodTensor.map_tmul (C := A) q
    (𝟙 (algBimod f (AlgHom.id k A))) (ofRestrict g _) (algBimod.equiv f _ (F.y i))).symm

/-- Restriction along a Frobenius extension `A/S` is left adjoint to the functor that sends `W` to
`W ⊗_S A`. -/
theorem exists_adjunction (h : IsFrobeniusExtension f) :
    ∃ G : ModuleCat.{u} (D ⊗[k] Sᵐᵒᵖ) ⥤ ModuleCat.{u} (D ⊗[k] Aᵐᵒᵖ),
      (∀ W, G.obj W = bimodTensor W (algBimod f (AlgHom.id k A))) ∧
        Nonempty (restrictBimod (AlgHom.id k D) f ⊣ G) := by
  obtain ⟨F⟩ := h
  refine ⟨{ obj := fun W => bimodTensor W (algBimod f (AlgHom.id k A))
            map := fun q => bimodTensor.map q (𝟙 _)
            map_id := fun W => bimodTensor.map_id _ _
            map_comp := fun p q => ?_ }, fun W => rfl, ⟨Adjunction.mkOfHomEquiv
      { homEquiv := fun V W => (F.reciprocity V W).toEquiv
        homEquiv_naturality_left_symm := fun p g => ?_
        homEquiv_naturality_right := fun g q => reciprocity_comp_right F g q }⟩⟩
  · rw [bimodTensor.map_comp, Category.comp_id]
  · refine (F.reciprocity _ _).injective ?_
    refine (LinearEquiv.apply_symm_apply _ _).trans ?_
    refine Eq.trans ?_ (reciprocity_comp_left F p _).symm
    exact congrArg (p ≫ ·) (LinearEquiv.apply_symm_apply _ _).symm

end Published2.FrobeniusReciprocityTests
