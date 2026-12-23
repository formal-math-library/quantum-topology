/-
Adjoints of rigid labelled 2-morphisms from invertibility of natural endomorphisms of rigid loops.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.TwoCells.Detect
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.TwoCells.NaturalZigzag
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.TwoCells.StandardAdjunctions

/-!
# Adjoints of rigid labelled 2-morphisms

Let a space be presented as a sub-4-category full on 3-morphisms that contains the 2-morphisms of
`RigidBrTens`, for instance `BrTens` itself. A labelled 2-morphism of `RigidBrTens` has adjoints
in the bicategory of labelled 2-morphisms whose labels are of `RigidBrTens` again, once natural
endomorphisms of the rigid loops at the product of the two objects are invertible.

* `BraidedDualizability.RigidField.exists_adjunctions_label`: the adjoints.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

universe u v w w' u'

namespace BraidedDualizability.RigidField

open CategoryTheory Bicategory HigherCat PrTensor Reading

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A) {X Y : S.Obj}
  {B : Type u'} [Bicategory.{w, w'} B] (K : Comparison (isComplete_oneHom P X Y) B)
  {W : BrTensCat k} (π : BrTensCat.Product X.1 Y.1.bop W)
  (hfull : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f : M.1 ⟶ N.1), S.three f)
  {R : SubBrTens k} (hR : R.IsRigidBrTens)
  (hle : ∀ {X' Y' : BrTensCat k} {C D : CentralAlg X' Y'} (M : CenteredBimod C D),
    R.two M → S.two M)
  (hX : R.obj X.1) (hY : R.obj Y.1)

omit hR in
/-- The identity of a labelled 1-morphism of `RigidBrTens` is labelled in it. -/
theorem two_id {i : (twoLabels P X Y).Bicat K} (hi : R.one i.val.1) :
    R.two (twoOf P K (𝟙 i)).1 :=
  R.two_regular hi

include hfull in
/-- Labelled 2-morphisms of `RigidBrTens` have both adjoints among themselves when natural
endomorphisms of such loops at the product of the two objects, invertible at the identity, are
invertible. -/
theorem exists_adjunctions_label
    (hloop : ∀ z : ∀ M : base π hR hle hX hY K ⟶ base π hR hle hX hY K,
        R.two (twoOf P K M).1 → (M ⟶ M),
      (∀ {M N} (hM : R.two (twoOf P K M).1) (hN : R.two (twoOf P K N).1) (F : M ⟶ N),
        z M hM ≫ F = F ≫ z N hN) →
      IsIso (z (𝟙 _) (two_id P K (one_productAlg π hR hX hY))) → ∀ M hM, IsIso (z M hM))
    {i j : (twoLabels P X Y).Bicat K} (f : i ⟶ j) (hf : R.two (twoOf P K f).1) :
    (∃ g : j ⟶ i, R.two (twoOf P K g).1 ∧ Nonempty (f ⊣ g)) ∧
      ∃ g : j ⟶ i, R.two (twoOf P K g).1 ∧ Nonempty (g ⊣ f) := by
  refine exists_adjunctions_of_class (base π hR hle hX hY K)
    (standardConstraints P K hfull) (fun _ _ f => R.two (twoOf P K f).1)
    (two_id P K (one_productAlg π hR hX hY))
    (fun {a b d f g} h h' => R.two_composite (chosen P K f g) h h')
    (fun f h => (exists_isStandard P K hfull hR hle f h).1)
    (fun g h => (exists_isStandard P K hfull hR hle g h).2) hloop ?_ f hf
  intro a b f h
  obtain ⟨r, hr, hd⟩ := exists_detect π hR hle hfull hX hY a (R.one_source h)
  exact ⟨r, hr, hd⟩

end BraidedDualizability.RigidField
