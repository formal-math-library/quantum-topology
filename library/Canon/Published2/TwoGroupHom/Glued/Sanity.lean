/-
Tests for `Canon.Published2.TwoGroupHom.Glued`.
-/
import Canon.Lemmas.Links2.TwoGroupHom.Pointed
import Canon.Published2.TwoGroupHom.Glued

/-!
# Tests for the glued category

A 3-cocycle on a group `G` gives a homomorphism over vector spaces. Its glued category is the
category of graded vector spaces.

* Graded vector spaces are isomorphic when their components have the same dimensions.
* The dimensions of a tensor product are the convolution of the dimensions of the factors.
* Multiples of the identity morphisms are multiplied.
-/

noncomputable section

namespace Published2.GluedSanity

open CategoryTheory CategoryTheory.Limits TensorCat groupCohomology TwoGroupHom TwoGroupHom.Glued

universe w v u t

section Graded

variable {G : Type} [Group G] (ω : G → G → G → ℚˣ) (hω : IsMulCocycle₃B ω)

/-- Graded vector spaces are isomorphic exactly when their components have the same dimensions. -/
theorem nonempty_iso_iff (X Y : (ofCocycle ω hω).Glued) :
    Nonempty (X ≅ Y) ↔ ∀ g, vectDim (X g) = vectDim (Y g) := by
  constructor
  · rintro ⟨e⟩ g
    exact (nonempty_iso_iff_vectDim _ _).1 ⟨(Pi.eval _ g).mapIso e⟩
  · exact fun h => ⟨Pi.isoMk fun g => ((nonempty_iso_iff_vectDim _ _).2 (h g)).some⟩

/-- The dimensions of the tensor product of graded vector spaces are the convolution of the
dimensions. -/
theorem vectDim_tensor_apply [Fintype G] (X Y : (ofCocycle ω hω).Glued) (m : G) :
    vectDim ((tensor (ofCocycle ω hω)).obj (X, Y) m) =
      ∑ g, vectDim (X g) * vectDim (Y (g⁻¹ * m)) := by
  classical
  have := IsLocallyFinite.hasFiniteBiproducts ℚ (FinTensorCat.vect ℚ).carrier
  refine (vectDim_biproduct fun p : {p : G × G // p.1 * p.2 = m} =>
    (show (FinTensorCat.vect ℚ).carrier from ((box p.2).obj (X p.1.1)).obj (Y p.1.2))).trans ?_
  refine (Finset.sum_congr rfl fun p _ => vectDim_tensor (X p.1.1) (Y p.1.2)).trans
    (Fintype.sum_equiv
      { toFun := fun p => p.1.1
        invFun := fun g => ⟨(g, g⁻¹ * m), mul_inv_cancel_left g m⟩
        left_inv := by
          rintro ⟨⟨g, h⟩, rfl⟩
          simp
        right_inv := fun _ => rfl } _ _ ?_)
  rintro ⟨⟨g, h⟩, rfl⟩
  dsimp only [Equiv.coe_fn_mk]
  rw [inv_mul_cancel_left]

end Graded

/-- The tensor product of multiples of identity morphisms. -/
theorem tensor_map_smul_id {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k}
    {S : BimodClass.{w, v, u, t} k C} {G : Type} [Group G] [Finite G] (F : TwoGroupHom S G)
    (X Y : F.Glued) (r s : k) (m : G) :
    (tensor F).map (X := (X, Y)) (Y := (X, Y)) (fun g => r • 𝟙 (X g), fun h => s • 𝟙 (Y h)) m =
      (r * s) • 𝟙 ((tensor F).obj (X, Y) m) := by
  refine biproduct.hom_ext' _ _ fun p => ?_
  have := ((F.product p.2).functor.isRightExactBilinear.1 (X p.1.1)).2.1
  have := ((F.product p.2).functor.isRightExactBilinear.2 (Y p.1.2)).2.1
  have hl := ((box p.2).flip.obj (Y p.1.2)).map_smul r (𝟙 (X p.1.1))
  have hr := ((box p.2).obj (X p.1.1)).map_smul s (𝟙 (Y p.1.2))
  refine (biproduct.ι_map (fun p : {p : G × G // p.1 * p.2 = m} =>
    ((box p.2).flip.obj (Y p.1.2)).map (r • 𝟙 (X p.1.1)) ≫
      ((box p.2).obj (X p.1.1)).map (s • 𝟙 (Y p.1.2))) p).trans ?_
  rw [hl, hr]
  refine Eq.trans ?_ (Linear.comp_smul (R := k) _ _ _ _ _ _).symm
  change _ = (r * s) • (_ ≫ 𝟙 (⨁ _))
  simp [smul_smul, mul_comm]

end Published2.GluedSanity

end
