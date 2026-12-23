import Canon.Lemmas.Links3.HigherCat.GammaExamples
import Canon.Lemmas.Links3.HigherCat.GammaFold
import Canon.Published3.HigherCat.GammaAssociator

/-!
# Tests for the associator of a special Γ-category

Every special Γ-category has exactly one associator. It satisfies the pentagon identity and is the
associator of a symmetric monoidal structure on the underlying category. For the Γ-category of a
commutative monoid with one object it is the identity.
-/

namespace Published3

namespace GammaAssociatorSanity

universe v u

open CategoryTheory HigherCat GammaCategory SegalDiagram
open scoped CategoryTheory.Prod

variable {P : SegalGamma ⥤ Cat.{v, u}} (hP : IsSpecial P)

/-- The components of the associator are the associativity isomorphisms of the symmetric monoidal
structure `SegalDiagram.monoidalCategory`. -/
theorem isAssociator_iff (α : (tensor hP).prod (𝟭 (gammaLevel P 1)) ⋙ tensor hP ≅
      prod.associator _ _ _ ⋙ (𝟭 (gammaLevel P 1)).prod (tensor hP) ⋙ tensor hP) :
    IsAssociator hP α ↔ ∀ x y z, α.hom.app ((x, y), z) =
      (@MonoidalCategoryStruct.associator _ _ (monoidalStruct hP) x y z).hom := by
  have key : ∀ W : gammaLevel P 3, _ :=
    fun W => assocIso_fold hP split₁₂ split₂₃ split₁₂₃ split₁₂₃' (W := W) (𝟙 _) (𝟙 _) (𝟙 _)
  rw [isAssociator_iff_fold]
  constructor
  · intro h x y z
    let i₀ := tripleIso₁ hP x y z
    let i₁ := tripleIso₂ hP x y z
    let i₂ := tripleIso₃ hP x y z
    have e := α.hom.naturality (X := ((x, y), z)) (Y := ((_, _), _)) ((i₀.hom ×ₘ i₁.hom) ×ₘ i₂.hom)
    have e' := assocIso_naturality hP i₀.hom i₁.hom i₂.hom
    let W := lift hP ![x, y, z]
    have hP' : SegalDiagram P := hP
    have e'' := (cancel_mono (fold hP' split₁₂₃' (W := W) (𝟙 _)
      (fold hP' split₂₃ (W := W) (𝟙 _) (𝟙 _)))).1 ((h W).trans (key W).symm)
    have : IsIso ((tensorFunctor hP).map (i₀.hom ×ₘ (tensorFunctor hP).map (i₁.hom ×ₘ i₂.hom))) :=
      ((tensorFunctor hP).mapIso (i₀.prod ((tensorFunctor hP).mapIso (i₁.prod i₂)))).isIso_hom
    refine (cancel_mono ((tensorFunctor hP).map
      (i₀.hom ×ₘ (tensorFunctor hP).map (i₁.hom ×ₘ i₂.hom)))).1 ?_
    exact e.symm.trans ((congrArg (_ ≫ ·) e'').trans e')
  · intro h W
    rw [h]
    exact key W

/-- There is exactly one associator. -/
theorem existsUnique_isAssociator : ∃! α, IsAssociator hP α := by
  refine ⟨NatIso.ofComponents (fun X => assocIso hP X.1.1 X.1.2 X.2)
    fun f => assocIso_naturality hP f.1.1 f.1.2 f.2, ?_, fun α hα => ?_⟩
  · exact (isAssociator_iff hP _).2 fun _ _ _ => rfl
  · ext X
    exact (isAssociator_iff hP α).1 hα X.1.1 X.1.2 X.2

/-- The associator satisfies the pentagon identity. -/
theorem IsAssociator.pentagon {α : (tensor hP).prod (𝟭 (gammaLevel P 1)) ⋙ tensor hP ≅
      prod.associator _ _ _ ⋙ (𝟭 (gammaLevel P 1)).prod (tensor hP) ⋙ tensor hP}
    (hα : IsAssociator hP α) (w x y z : gammaLevel P 1) :
    (tensor hP).map (α.hom.app ((w, x), y) ×ₘ 𝟙 z) ≫ α.hom.app ((w, (tensor hP).obj (x, y)), z) ≫
        (tensor hP).map (𝟙 w ×ₘ α.hom.app ((x, y), z)) =
      α.hom.app (((tensor hP).obj (w, x), y), z) ≫ α.hom.app ((w, x), (tensor hP).obj (y, z)) := by
  have h := (isAssociator_iff hP α).1 hα
  rw [h, h, h, h, h]
  exact SegalDiagram.pentagon hP w x y z

/-- For the Γ-category of a commutative monoid with one object the associator is the identity. -/
theorem isAssociator_loopGamma_iff {M : Type u} [AddCommMonoid M]
    (α : (tensor (segalDiagram_loopGamma M)).prod (𝟭 _) ⋙ tensor (segalDiagram_loopGamma M) ≅
      prod.associator _ _ _ ⋙ (𝟭 _).prod (tensor (segalDiagram_loopGamma M)) ⋙
        tensor (segalDiagram_loopGamma M)) :
    IsAssociator (segalDiagram_loopGamma M) α ↔
      ∀ X, α.hom.app X = (1 : Multiplicative (Fin 1 → M)) := by
  have key : ∀ β, IsAssociator (segalDiagram_loopGamma M) β →
      ∀ X, β.hom.app X = (1 : Multiplicative (Fin 1 → M)) := by
    intro β hβ X
    let s : gammaLevel (loopGamma M) 1 := SingleObj.star (Multiplicative (Fin 1 → M))
    let a : Multiplicative (Fin 1 → M) := β.hom.app ((s, s), s)
    have ha : IsUnit a :=
      .of_mul_eq_one_right (β.inv.app ((s, s), s)) (β.hom_inv_id_app ((s, s), s))
    let f : Multiplicative (Fin 1 → M) :=
      (tensor (segalDiagram_loopGamma M)).map (X := (s, s)) (Y := (s, s)) (a, 𝟙 s)
    let g : Multiplicative (Fin 1 → M) :=
      (tensor (segalDiagram_loopGamma M)).map (X := (s, s)) (Y := (s, s)) (𝟙 s, a)
    have hf : f = a :=
      (tensorFunctor_map_loopGamma (M := M) a 0).trans (add_zero (M := Fin 1 → M) a)
    have hg : g = a :=
      (tensorFunctor_map_loopGamma (M := M) 0 a).trans (zero_add (M := Fin 1 → M) a)
    have e : g * a * f = a * a :=
      IsAssociator.pentagon (segalDiagram_loopGamma M) hβ s s s s
    rw [hf, hg] at e
    exact (ha.mul ha).mul_left_cancel (e.trans (mul_one _).symm)
  refine ⟨key α, fun h => ?_⟩
  obtain ⟨β, hβ, -⟩ := existsUnique_isAssociator (segalDiagram_loopGamma M)
  obtain rfl : α = β := by
    ext X
    exact (h X).trans (key β hβ X).symm
  exact hβ

end GammaAssociatorSanity

end Published3
