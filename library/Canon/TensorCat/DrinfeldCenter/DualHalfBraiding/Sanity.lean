import Canon.TensorCat.DrinfeldCenter.DualHalfBraiding
import Canon.TensorCat.DrinfeldCenter.Rigid
import Canon.TensorCat.DrinfeldCenter.Embedding
import Canon.Lemmas.DrinfeldCenter.PointedCenter
import Canon.Lemmas.DrinfeldCenter.Pivotal

/-!
# Tests for the dual half-braiding

* The dual half-braiding is unique (`IsDualHalfBraiding.unique`), and it is the family for which
  the coevaluation of `C` passes the half-braidings (`isDualHalfBraiding_iff_coevaluation`).
* With the dual half-braiding the dual `Z'` is an object of the Drinfeld centre, and a dual
  there of the object `X`, with the coevaluation and the evaluation of `C`
  (`IsDualHalfBraiding.exists_exactPairing`).
* In a rigid category the dual of `X` in the centre carries the dual half-braiding
  (`isDualHalfBraiding_rightDual`), and the dual half-braiding at a dual `Uᘁ` is the transpose of
  the half-braiding of `X` at `U` (`IsDualHalfBraiding.hom_rightDual_eq_rightMate`).
* A braided category: for an object with the braiding as half-braiding, the braiding of its dual
  is the dual half-braiding (`isDualHalfBraiding_ofBraided`).
* The pointed category of an abelian group: for the object of the centre given by an element `g`
  and a character `χ`, a family of scalars is the dual half-braiding exactly when it is the
  inverse character (`isDualHalfBraiding_charObj_iff`); the character `χ` itself is not, unless
  its square is one (`not_isDualHalfBraiding_charObj_self`).
-/

namespace TensorCat

namespace DualHalfBraidingSanity

open CategoryTheory MonoidalCategory DrinfeldCenter ExactPairing

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (X : DrinfeldCenter C) (Z' : C) [ExactPairing ((forget C).obj X) Z']
  {g g' : ∀ U : C, Z' ⊗ U ≅ U ⊗ Z'}

/-- **The dual half-braiding is unique.** -/
theorem IsDualHalfBraiding.unique (h : IsDualHalfBraiding X Z' g)
    (h' : IsDualHalfBraiding X Z' g') : g = g' :=
  funext fun U => Iso.ext ((h U).trans (h' U).symm)

/-- **The coevaluation passes the half-braidings.**  A family `g` is the dual half-braiding
exactly when, for every `U`, creating `Z ⊗ Z'` on the left of `U` and moving `U` across `Z'` by
`g` is creating `Z ⊗ Z'` on the right of `U` and moving `U` across `Z` by the inverse of the
half-braiding of `X`. -/
theorem isDualHalfBraiding_iff_coevaluation :
    IsDualHalfBraiding X Z' g ↔ ∀ U : C,
      (λ_ U).inv ≫ η_ ((forget C).obj X) Z' ▷ U ≫ (α_ ((forget C).obj X) Z' U).hom ≫
          (forget C).obj X ◁ (g U).hom =
        (ρ_ U).inv ≫ U ◁ η_ ((forget C).obj X) Z' ≫ (α_ U ((forget C).obj X) Z').inv ≫
          (halfBraiding X U).inv ▷ Z' ≫ (α_ ((forget C).obj X) U Z').hom :=
  forall_congr' fun U =>
    ⟨fun h => by
      have h' : (g U).hom = rotate ((forget C).obj X) Z' (halfBraiding X U).inv := h
      rw [h']
      exact coevaluation_rotate _ _ _,
    fun h => eq_rotate _ _ _ _ h⟩

/-- **The dual with the dual half-braiding is a dual in the centre.**  If `g` is the dual
half-braiding, it is a half-braiding of `Z'`, and the object of the centre so obtained is a dual
of `X` there whose coevaluation and evaluation are those of `C`. -/
theorem IsDualHalfBraiding.exists_exactPairing (h : IsDualHalfBraiding X Z' g) :
    ∃ (b' : HalfBraiding Z') (p : ExactPairing X (mk Z' b')),
      (∀ U : C, halfBraiding (mk Z' b') U = g U) ∧
        (forget C).map p.coevaluation' = η_ ((forget C).obj X) Z' ∧
        (forget C).map p.evaluation' = ε_ ((forget C).obj X) Z' := by
  have hr : ∀ U : C, (g U).hom = rotate ((forget C).obj X) Z' ((Sigma.snd X).β U).inv := h
  let b' : HalfBraiding Z' :=
    { β := g
      monoidal := fun U V => by
        rw [hr, hr U, hr V]
        exact HalfBraiding.rotate_inv_monoidal (X := (forget C).obj X) (Sigma.snd X) Z' U V
      naturality := fun {U V} f => by
        rw [hr, hr]
        exact HalfBraiding.rotate_inv_naturality (X := (forget C).obj X) (Sigma.snd X) Z' f }
  refine ⟨b',
    { coevaluation' := homMk (X := 𝟙_ (DrinfeldCenter C)) (Y := X ⊗ mk Z' b')
        (η_ ((forget C).obj X) Z') fun U => ?_
      evaluation' := homMk (X := mk Z' b' ⊗ X) (Y := 𝟙_ (DrinfeldCenter C))
        (ε_ ((forget C).obj X) Z') fun U => ?_
      coevaluation_evaluation' := coevaluation_evaluation_of_forget _ _
        (coevaluation_evaluation ((forget C).obj X) Z')
      evaluation_coevaluation' := evaluation_coevaluation_of_forget _ _
        (evaluation_coevaluation ((forget C).obj X) Z') }, fun U => rfl, rfl, rfl⟩
  · have := HalfBraiding.coevaluation_comm (X := (forget C).obj X) (Sigma.snd X) Z' U
    rw [← hr U] at this
    exact this
  · have := HalfBraiding.evaluation_comm (X := (forget C).obj X) (Sigma.snd X) Z' U
    rw [← hr U] at this
    exact this

end General

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- **The dual of the centre carries the dual half-braiding.**  In a rigid category the
half-braiding of the dual `Xᘁ` of an object `X` of the centre, which lies over the dual of the
underlying object, is the dual half-braiding. -/
theorem isDualHalfBraiding_rightDual (X : DrinfeldCenter C) :
    IsDualHalfBraiding X ((forget C).obj X)ᘁ (halfBraiding (Xᘁ : DrinfeldCenter C)) :=
  fun _ => rfl

/-- In a rigid category the dual half-braiding on the chosen dual is the half-braiding of the
dual of the centre, and nothing else. -/
theorem isDualHalfBraiding_rightDual_iff (X : DrinfeldCenter C)
    (g : ∀ U : C, ((forget C).obj X)ᘁ ⊗ U ≅ U ⊗ ((forget C).obj X)ᘁ) :
    IsDualHalfBraiding X ((forget C).obj X)ᘁ g ↔ g = halfBraiding (Xᘁ : DrinfeldCenter C) :=
  ⟨fun h => IsDualHalfBraiding.unique X _ h (isDualHalfBraiding_rightDual X),
    fun h => h ▸ isDualHalfBraiding_rightDual X⟩

/-- **The dual half-braiding is the transpose of the half-braiding.**  At the dual `Uᘁ` of an
object `U`, the dual half-braiding `Zᘁ ⊗ Uᘁ ⟶ Uᘁ ⊗ Zᘁ` is the mate of the half-braiding
`Z ⊗ U ⟶ U ⊗ Z` of `X` at `U`, a morphism between tensor products, for the pairings of the
tensor products with the tensor products of the duals in the opposite order. -/
theorem IsDualHalfBraiding.hom_rightDual_eq_rightMate (X : DrinfeldCenter C)
    {g : ∀ U : C, ((forget C).obj X)ᘁ ⊗ U ≅ U ⊗ ((forget C).obj X)ᘁ}
    (h : IsDualHalfBraiding X ((forget C).obj X)ᘁ g) (U : C) :
    (g (Uᘁ : C)).hom =
      Pivotal.rightMate ((forget C).obj X ⊗ U) ((Uᘁ : C) ⊗ (((forget C).obj X)ᘁ : C))
        (U ⊗ (forget C).obj X) ((((forget C).obj X)ᘁ : C) ⊗ (Uᘁ : C)) (halfBraiding X U).hom :=
  (h (Uᘁ : C)).trans (HalfBraiding.rightMate_tensor (X := (forget C).obj X) (Sigma.snd X)
    (((forget C).obj X)ᘁ : C) U (Uᘁ : C)).symm

end Rigid

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- **A braided category.**  For an object `X` with the braiding as half-braiding and a dual
`X'` of `X`, the braiding of `X'` is the dual half-braiding. -/
theorem isDualHalfBraiding_ofBraided (X X' : C) [ExactPairing X X'] :
    @IsDualHalfBraiding C _ _ ((ofBraided C).obj X) X' ‹ExactPairing X X'› (fun U => β_ X' U) :=
  fun U => (ExactPairing.rotate_braiding_inv X X' U).symm

end Braided

section Pointed

variable {G : Type} {R : Type} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- **The pointed category of an abelian group.**  For the object of the centre given by an
element `g` and a character `χ`, whose half-braiding with the object of degree `u` is the scalar
`χ u`, the family of scalars `c u` on the dual, an object of degree `-g`, is the dual
half-braiding exactly when `c` is the inverse character. -/
theorem isDualHalfBraiding_charObj_iff (g : G) (χ : G → Rˣ)
    (hχ : ∀ u v, χ (u + v) = χ u * χ v) (c : G → Rˣ) :
    @IsDualHalfBraiding (Pointed b) _ _ (Pointed.charObj g χ hχ) ((⟨g⟩ : Pointed b)ᘁ)
        (inferInstanceAs (ExactPairing (⟨g⟩ : Pointed b) (⟨g⟩ : Pointed b)ᘁ))
        (fun u => Pointed.isoOfUnit (c u.deg) (add_comm _ _)) ↔
      ∀ u : G, c u = (χ u)⁻¹ := by
  constructor
  · intro h u
    have h1 := congrArg Pointed.scalar (h (⟨u⟩ : Pointed b))
    have h2 := Pointed.scalar_rotate (⟨g⟩ : Pointed b)
      (halfBraiding (Pointed.charObj g χ hχ : DrinfeldCenter (Pointed b)) (⟨u⟩ : Pointed b)).inv
    rw [Pointed.scalar_isoOfUnit_hom] at h1
    exact Units.ext (h1.trans h2)
  · intro h u
    apply Pointed.hom_ext
    have h2 := Pointed.scalar_rotate (⟨g⟩ : Pointed b)
      (halfBraiding (Pointed.charObj g χ hχ : DrinfeldCenter (Pointed b)) u).inv
    rw [Pointed.scalar_isoOfUnit_hom, h u.deg]
    exact h2.symm

/-- The character itself, not inverted, does not give the dual half-braiding, unless its square
is one. -/
theorem not_isDualHalfBraiding_charObj_self (g : G) (χ : G → Rˣ)
    (hχ : ∀ u v, χ (u + v) = χ u * χ v) (u : G) (hu : χ u * χ u ≠ 1) :
    ¬ @IsDualHalfBraiding (Pointed b) _ _ (Pointed.charObj g χ hχ) ((⟨g⟩ : Pointed b)ᘁ)
        (inferInstanceAs (ExactPairing (⟨g⟩ : Pointed b) (⟨g⟩ : Pointed b)ᘁ))
        (fun u => Pointed.isoOfUnit (χ u.deg) (add_comm _ _)) := by
  intro h
  have h' := (isDualHalfBraiding_charObj_iff g χ hχ χ).1 h u
  exact hu (by rw [← mul_inv_cancel (χ u)]; exact congrArg (χ u * ·) h')

end Pointed

end DualHalfBraidingSanity

end TensorCat
