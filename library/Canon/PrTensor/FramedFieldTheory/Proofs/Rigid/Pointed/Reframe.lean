/-
Pointings moved to another frame of their point.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.LabelledPointing

/-!
# Pointings in another frame

Two frames of one point are compared by the identity, pointed by the right unitor. When this is
labelled, every pointing and every good 2-morphism of the first frame has a form in the second.

* `BraidedDualizability.RigidField.Pointing.reframe`: the pointing in the second frame.
* `BraidedDualizability.RigidField.exists_witness_reframe`: good 2-morphisms in the second frame.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.RigidField

open Reading LevelOne

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {R : SubBrTens k} {x : B}
  {q t t' : labelObj P C₀ (vectObj P C₀) ⟶ x} {b b' : PointFrame P C₀ R q} {π : q ⟶ t}
  {π' : q ⟶ t'}

/-- A pointing in a second frame of its point. -/
def Pointing.reframe (c : LabelledPointing b b' (ρ_ q).inv) (a : Pointing b π) :
    Pointing b' π where
  one := (c.compose a).one
  mem := (c.compose a).mem
  gen := (c.compose a).gen
  hasRightGenerator := (c.compose a).hasRightGenerator
  iso := (c.compose a).iso ≪≫ ρ_ t
  eq := by
    rw [Iso.trans_hom, reassoc_of% (c.compose a).eq, rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- A good 2-morphism in a second frame of its point. -/
theorem exists_witness_reframe (c : LabelledPointing b b' (ρ_ q).inv) {a : Pointing b π}
    {a' : Pointing b π'} {μ : t ⟶ t'} {φ : a.one ⟶ a'.one} (hφ : IsTwoIn P C₀ R φ)
    (h : a.iso.hom ≫ μ = labelCell P C₀ φ ▷ b.equiv.hom ≫ a'.iso.hom) :
    ∃ ψ : (a.reframe c).one ⟶ (a'.reframe c).one, IsTwoIn P C₀ R ψ ∧
      (a.reframe c).iso.hom ≫ μ = labelCell P C₀ ψ ▷ b'.equiv.hom ≫ (a'.reframe c).iso.hom := by
  refine ⟨φ ▷ c.one, hφ.whiskerRight c.mem, ?_⟩
  change ((composeIso a.iso c.iso).hom ≫ (ρ_ t).hom) ≫ μ =
    _ ≫ (composeIso a'.iso c.iso).hom ≫ (ρ_ t').hom
  rw [Category.assoc, ← rightUnitor_naturality,
    reassoc_of% (composeIso_naturality_left a.iso a'.iso c.iso φ μ h)]
  rfl

end BraidedDualizability.RigidField

end
