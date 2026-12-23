import Canon.TensorCat.GCentre.Statements
import Canon.Lemmas.DefectTQFT.GCentre.CrossingLimit
import Canon.Lemmas.TensorCat.GCentre.CrossingExists
import Canon.Lemmas.TensorCat.GCentre.Modular
import Canon.Lemmas.TensorCat.GCentre.Ribbon

/-!
# The centre of a spherical fusion graded category is modular

The crossing is split off from a simple object of each degree, the centre is semisimple by
averaging over the simple objects of the neutral component, and its neutral component is the
Drinfeld centre of that component with the reversed braiding, so its S-matrix is invertible.

## Main results

* `TensorCat.gCentre_isGModular_proved`.
-/

universe w w' v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory FurtherTheory

/-- The `G`-centre of an additive spherical `G`-fusion category over an algebraically closed
field whose neutral component has non-zero dimension is additive, spherical and `G`-modular.

Route: as in Turaev–Virelizier. The crossing of a half-braiding by `g` is split off by an
idempotent on `V ⊗ A ⊗ Vᘁ`, one simple object `V` of degree `g` being enough as its dimension is
not zero (`TensorCat.Grading.IsGFusion.anchor`, `TensorCat.Grading.Crossing.ofAnchor`,
`TensorCat.Grading.Crossing.structure'`); it then splits the idempotent of every object of
invertible dimension, so it is the constructed one
(`DefectTQFT.GCentre.isGCentreConstruction`). The centre is a `G`-fusion category by averaging over
the simple objects of degree `1`, weighted by their dimensions, which gives semisimplicity and
finitely many simple objects of each degree (`TensorCat.Grading.IsGFusion.centre_isGFusion`), it
is `G`-ribbon (`TensorCat.Grading.IsGFusion.centre_isGRibbon`), and its component of degree `1`
is the Drinfeld centre of the neutral component with the reversed braiding, so that its S-matrix
is invertible by Müger's theorem `TensorCat.DrinfeldCenter.hasTrivialMugerCenter_of_isFusion`
and the modularity criterion `TensorCat.isModular_pivotalTwist_iff_categoryDim`
(`TensorCat.Grading.IsGFusion.centre_isUnit_det`). -/
theorem gCentre_isGModular_proved {k : Type w} [Field k] [IsAlgClosed k] {G : Type w'} [Group G]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] [HasFiniteBiproducts C] (γ : Grading G C) (hγ : IsFusionGraded k γ)
    (hdim : ∀ (n : ℕ) (I : Fin n → C), γ.IsRepresentativeSimples k 1 I →
      ∑ i, (PivotalCategoryB.dim (I i) ≫ PivotalCategoryB.dim (I i)) ≠ 0) :
    ∃ (S : BraidedGCrossed k G γ.GCentre) (_ : RightRigidCategory γ.GCentre)
      (_ : PivotalCategoryB γ.GCentre),
      IsPivotalFunctor (Grading.GCentre.forget γ) ∧ DefectTQFT.IsGCentreConstruction γ S ∧
        HasFiniteBiproducts γ.GCentre ∧ IsSpherical γ.GCentre ∧ IsModularGraded S := by
  replace hγ := hγ.isGFusion
  have := hγ.isIdempotentComplete
  let cr : ∀ (g : G) (A : γ.GCentre), Grading.Crossing γ g A := fun g A =>
    Grading.Crossing.ofAnchor (hγ.anchor g) A
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  exact ⟨Grading.Crossing.structure' hγ.anchor cr, inferInstance, inferInstance,
    Grading.GCentre.isPivotalFunctor_forget γ,
    DefectTQFT.GCentre.isGCentreConstruction hγ.anchor cr hγ.unit_end
      (DefectTQFT.GCentre.nonempty_dimensionedObject hγ),
    (hγ.centre_isGFusion hdim).hasFiniteBiproducts, Grading.GCentre.isSpherical γ,
    (hγ.centre_isGFusion hdim).isFusionGraded, hγ.centre_isGRibbon hdim cr,
    fun n I h => hγ.centre_isUnit_det hdim cr n I h⟩

end TensorCat
