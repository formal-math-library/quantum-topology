/-
Tests for the ribbon structure on the idempotent completion of a ribbon category.
-/
import Canon.Published3.Category.KaroubiRibbon
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.Equivalence.Ribbon
import Canon.Lemmas.TensorCat.PointedExamples

namespace Published3.IdempotentCompletion.Sanity

open CategoryTheory MonoidalCategory Idempotents TensorCat

universe v u

attribute [local instance] Karoubi.monoidalCategoryStruct Karoubi.monoidalCategory
  Karoubi.braidedCategory Karoubi.rightRigidCategory Karoubi.toKaroubiBraided

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

omit [BraidedCategory C] [RightRigidCategory C] in
/-- The tensor product of `(X, p)` and `(Y, q)` is `(X ⊗ Y, p ⊗ q)`. -/
theorem tensorObj_eq (P Q : Karoubi C) :
    (P ⊗ Q).X = P.X ⊗ Q.X ∧ (P ⊗ Q).p = P.p ⊗ₘ Q.p := ⟨rfl, rfl⟩

omit [RightRigidCategory C] in
/-- The braiding of `(X, p)` and `(Y, q)` is the braiding of `X` and `Y` cut down by `p` and `q`. -/
theorem braiding_f (P Q : Karoubi C) :
    (β_ P Q).hom.f = (P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom := rfl

omit [BraidedCategory C] in
/-- The dual of `(X, p)` is the dual of `X` with the dual of `p`. -/
theorem rightDual_eq (P : Karoubi C) : (Pᘁ : Karoubi C).X = P.Xᘁ ∧ (Pᘁ : Karoubi C).p = P.pᘁ :=
  ⟨rfl, rfl⟩

/-- The twist of `(X, p)` is also `p ∘ θ_X`. -/
theorem twist_app_f (r : RibbonStructure C) (P : Karoubi C) :
    ((ribbonStructure r).twist.hom.app P).f = r.twist.hom.app P.X ≫ P.p :=
  r.twist.hom.naturality P.p

/-- The embedding of a ribbon category in its idempotent completion preserves the ribbon
structures. -/
theorem isRibbonFunctor_toKaroubi (r : RibbonStructure C) :
    IsRibbonFunctor (toKaroubi C) r.twist (ribbonStructure r).twist :=
  ⟨r.isRibbon, (ribbonStructure r).isRibbon, fun X => by
    apply Karoubi.Hom.ext
    exact (Category.id_comp _).symm⟩

/-- The ribbon structure is the only one on the idempotent completion that the embedding
preserves. -/
theorem eq_ribbonStructure (r : RibbonStructure C) (s : RibbonStructure (Karoubi C))
    (h : IsRibbonFunctor (toKaroubi C) r.twist s.twist) : s = ribbonStructure r := by
  have h₁ : s.twist = (ribbonStructure r).twist := by
    apply Iso.ext
    apply NatTrans.ext
    funext P
    apply Karoubi.Hom.ext
    have h₂ := congrArg Karoubi.Hom.f (s.twist.hom.naturality P.decompId_i)
    change P.p ≫ (s.twist.hom.app ((toKaroubi C).obj P.X)).f = (s.twist.hom.app P).f ≫ P.p at h₂
    rw [← h.2.2 P.X] at h₂
    exact (Karoubi.comp_p (s.twist.hom.app P)).symm.trans h₂.symm
  cases s
  cases h₁
  rfl

/-- The dimension of `(X, p)` is the trace of `p`. -/
theorem ribbonDim_eq (r : RibbonStructure C) (P : Karoubi C) :
    (show 𝟙_ (Karoubi C) ⟶ 𝟙_ (Karoubi C) from ribbonDim (ribbonStructure r).twist P).f =
      ribbonTrace r.twist P.p := by
  have h : ribbonDim (ribbonStructure r).twist P =
      ribbonTrace (ribbonStructure r).twist ((toKaroubi C).map P.p) := by
    rw [ribbonDim, Karoubi.decomp_p, ← ribbonTrace_comm, ← Karoubi.decompId]
  rw [h, ribbonTrace_map _ (isRibbonFunctor_toKaroubi r).2.2]
  change 𝟙 (𝟙_ C) ≫ ribbonTrace r.twist P.p ≫ 𝟙 (𝟙_ C) = ribbonTrace r.twist P.p
  rw [Category.id_comp]
  exact Category.comp_id _

end General

section Example

open Pointed

/-- A ribbon category with an idempotent that does not split: two lines, even and odd, over the ring
`ℤ × ℤ`, with the Koszul braiding and the twist `-1` on the odd line. -/
def lines : RibbonStructure (Pointed (superBicharacter (ℤ × ℤ))) :=
  ⟨quadraticTwist _, isRibbon_quadraticTwist _⟩

/-- The odd line with the idempotent `(1, 0)`. -/
def oddHalf : Karoubi (Pointed (superBicharacter (ℤ × ℤ))) where
  X := ⟨1⟩
  p := ofScalar (1, 0) rfl
  idem := Pointed.hom_ext (by decide)

/-- The idempotent `(1, 0)` of the odd line does not split: the new object is not isomorphic to
either of the two lines. -/
theorem isEmpty_iso_oddHalf (x : Pointed (superBicharacter (ℤ × ℤ))) :
    IsEmpty (oddHalf ≅ (toKaroubi _).obj x) := by
  refine ⟨fun e => ?_⟩
  have h := congrArg (fun t => scalar t.f) e.inv_hom_id
  change scalar e.inv.f * scalar e.hom.f = 1 at h
  have h₁ : (1, 0) * (scalar e.hom.f * 1) = scalar e.hom.f := congrArg scalar e.hom.comm
  rw [← h₁] at h
  simpa using congrArg Prod.snd h

/-- The twist of the new object is `-1`, as that of the odd line. -/
theorem twist_oddHalf : (ribbonStructure lines).twist.hom.app oddHalf = -𝟙 oddHalf := by
  apply Karoubi.Hom.ext
  apply Pointed.hom_ext
  change (1, 0) * ((superBicharacter (ℤ × ℤ)).quadratic 1).val = -(1, 0)
  simp [superBicharacter, Bicharacter.ofSign_quadratic, superSign]

end Example

end Published3.IdempotentCompletion.Sanity
