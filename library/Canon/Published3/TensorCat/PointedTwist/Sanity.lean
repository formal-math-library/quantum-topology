import Canon.Published3.TensorCat.PointedTwist
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.SingleBraiding

/-!
# Tests for the twist of graded vector spaces

* The twist of the line `δ_g` is the braiding of `δ_g` with itself, which is the value `q(g)` of the
  quadratic form.
* For the braiding by a bicharacter `b`, the twist multiplies a basis vector of degree `g` by
  `b(g, g)`.
* It is balanced, and it is a ribbon structure for which every line has dimension one.
* The twist of the semion is `i`.
-/

namespace Published3.PointedTwistTest

universe u v

open CategoryTheory MonoidalCategory TensorCat groupCohomology

section Ring

variable {k : Type u} [CommRing k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- The twist of a line is its braiding with itself. -/
theorem pointedTwist_app_single_whiskerRight (g : G) :
    (pointedTwist ζ).hom.app (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g) ▷
        VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g =
      (β_ (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g)
        (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g)).hom := by
  rw [VecG.braiding_hom_single_self]
  refine VecG.hom_ext fun p q => ?_
  obtain ⟨⟨⟩, ⟨⟩⟩ := p
  obtain ⟨⟨⟩, ⟨⟩⟩ := q
  rw [VecG.mat_whiskerRight, if_pos rfl, VecG.mat_smul, Matrix.smul_apply]
  exact ((congrArg ((ζ.1.2 g g : k) • ·) (VecG.mat_id_apply_self _ _)).trans (mul_one _)).symm

/-- The twist of the braiding by a bicharacter. -/
theorem mat_pointedTwist_ofBicharacter (b : G → G → kˣ)
    (hl : ∀ x y z : G, b (x * y) z = b x z * b y z) (hr : ∀ x y z : G, b x (y * z) = b x y * b x z)
    (X : VecG k (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.ofBicharacter b hl hr)))
    (i j : X.ι) :
    VecG.mat ((pointedTwist (mulAbelianCocycles₃.ofBicharacter b hl hr)).hom.app X) i j =
      if i = j then (b (X.deg i) (X.deg i) : k) else 0 :=
  rfl

/-- The twist is balanced. -/
theorem isTwist_pointedTwist : IsTwist (pointedTwist ζ) :=
  VecG.isTwist_twist ζ

/-- The twist is a ribbon structure. -/
theorem isRibbon_pointedTwist : IsRibbon (pointedTwist ζ) :=
  VecG.isRibbon_twist ζ

/-- The dimension of every line is one. -/
theorem ribbonDim_pointedTwist_single (g : G) :
    ribbonDim (pointedTwist ζ) (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g) = 𝟙 (𝟙_ _) := by
  refine (VecG.ribbonDim_twist ζ _).trans ?_
  rw [show Fintype.card (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g).ι = 1 from
    Fintype.card_unique, Nat.cast_one, one_smul]

end Ring

/-- The twist of the semion is the imaginary unit. -/
theorem pointedTwist_semion :
    (pointedTwist VecG.semion).hom.app (VecG.single ℂ _ VecG.genTwo) =
      Complex.I • 𝟙 (VecG.single ℂ (mulAbelianCocycles₃.toCocycle VecG.semion) VecG.genTwo) := by
  refine (VecG.twist_hom_app_single VecG.semion VecG.genTwo).trans ?_
  rw [VecG.semion_braid, if_pos ⟨rfl, rfl⟩]
  rfl

end Published3.PointedTwistTest
