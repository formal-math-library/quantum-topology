import Canon.TangleGeneral.Assembly.Proofs.StepBandSquares
import Canon.TangleGeneral.Assembly.Proofs.StepRegular
import Canon.TangleGeneral.Glued.Proofs.SlicesAlongIso

/-!
# Configurations compared on a band, read as theories over planes

Configurations over the parameters of the caps which are compared with maps out of members on a
band are read there as theories over simplices of planes.  This reading is a weak equivalence on
sections as soon as the comparison is one and reading at every parameter is one on the slices of
a band isomorphic to a product.

## Main definitions

* `TangleGeneral.toBandValues`: configurations on the band read as theories over planes.

## Main results

* `TangleGeneral.restrict_toBandValues`: reading on the band through the comparison.
* `TangleGeneral.isWeakEquivalence_restrict_toBandValues`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (snd)
open HigherCat HigherTangle HigherBord
open TangleGeneral.Glued (sectionSpace sectionSpaceMap sectionSpaceRestrict elementDegree)
open TangleGeneral.Local (Diagram prism)
open TangleGeneral.Descent (planeMembers membersBase)

noncomputable section

namespace TangleGeneral

section Band

variable {r e n : ℕ} {T E Conf : SSet.{0}} {Z : Diagram (e + n)}
  (c : HigherBord.IntN (e + n) ⟶ Z) {P : (Functor.Elements T)ᵒᵖ ⥤ Diagram (e + n)}
  (α : elementDegree T ⋙ prism (HigherBord.IntN (e + n)) ⟶ P) (q : E ⟶ T)
  (k : E ⟶ Descent.planeSimplices r e n)
  (φ : planeMembers k ⟶ (CategoryOfElements.map q).op ⋙ P)
  (hφ : ∀ s, (membersBase k).app s ≫ φ.app s = α.app ((CategoryOfElements.map q).op.obj s))
  {label : Conf ⟶ T} (g : Conf ⟶ configurationsOver c α) (hg : g ≫ configurationsLabel c α = label)

/-- A configuration on the band, compared. -/
def toOverBand : pullback label q ⟶ overBand c α q :=
  pullback.map _ _ _ _ g (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hg]) (by simp)

/-- **Configurations on the band as theories over planes**, through the comparison. -/
def toBandValues : pullback label q ⟶ pullback (Descent.proj r c) k :=
  toOverBand c α q g hg ≫ bandValue c α q k φ hφ

/-- They lie over the band. -/
theorem toBandValues_snd :
    toBandValues c α q k φ hφ g hg ≫ pullback.snd (Descent.proj r c) k = pullback.snd label q := by
  rw [toBandValues, Category.assoc, bandValue_snd]
  exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- **Reading on the band through the comparison** is comparing, then reading. -/
theorem restrict_toBandValues :
    sectionSpaceRestrict (IsPullback.of_hasPullback label q).flip ≫
        sectionSpaceMap (toBandValues c α q k φ hφ g hg) (toBandValues_snd c α q k φ hφ g hg) =
      sectionSpaceMap g hg ≫
        sectionSpaceRestrict (IsPullback.of_hasPullback (configurationsLabel c α) q).flip ≫
          sectionSpaceMap (bandValue c α q k φ hφ) (bandValue_snd c α q k φ hφ) := by
  have h : toOverBand c α q g hg ≫ pullback.snd (configurationsLabel c α) q =
      pullback.snd label q := (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  rw [← Category.assoc (sectionSpaceMap g hg),
    Glued.sectionSpaceMap_restrict (IsPullback.of_hasPullback label q).flip
      (IsPullback.of_hasPullback (configurationsLabel c α) q).flip g hg
      (toOverBand c α q g hg) h (pullback.lift_fst _ _ _),
    Category.assoc, Glued.sectionSpaceMap_comp]
  rfl

/-- Sections compared with those of a receiver are read on the band as the receiver's. -/
theorem sections_restrict_toBandValues {A U : SSet.{0}} (sections : A ⟶ sectionSpace label)
    (u : A ⟶ U) (v : U ⟶ sectionSpace (configurationsLabel c α))
    (w : U ⟶ sectionSpace (pullback.snd (Descent.proj r c) k))
    (hv : sections ≫ sectionSpaceMap g hg = u ≫ v)
    (hw : v ≫ sectionSpaceRestrict (IsPullback.of_hasPullback (configurationsLabel c α) q).flip ≫
      sectionSpaceMap (bandValue c α q k φ hφ) (bandValue_snd c α q k φ hφ) = w) :
    sections ≫ sectionSpaceRestrict (IsPullback.of_hasPullback label q).flip ≫
        sectionSpaceMap (toBandValues c α q k φ hφ g hg) (toBandValues_snd c α q k φ hφ g hg) =
      u ≫ w := by
  rw [restrict_toBandValues, reassoc_of% hv, hw]

variable {S : SSet.{0}}

/-- **Reading on the band is a weak equivalence on sections** when the comparison is one and
reading at every parameter is one on the slices of a product isomorphic to the band. -/
theorem isWeakEquivalence_restrict_toBandValues [SSet.KanComplex T] [Fibration label]
    [Fibration (configurationsLabel c α)] [Fibration (Descent.proj r c)]
    (hgw : Canon.IsWeakEquivalence g) (θ : S ⊗ T ≅ E) (hθ : θ.hom ≫ q = snd S T)
    (hread : ∀ t : T _⦋0⦌, Canon.IsWeakEquivalence
      (pullback.map (configurationsLabel c α) (SSet.const (X := Δ[0]) t)
        (Glued.alongSndProj (pullback.snd (Descent.proj r c) k ≫ θ.inv)) (SSet.const t)
        (Glued.toSlices (Glued.isPullback_comp_iso_inv θ hθ
          (IsPullback.of_hasPullback (configurationsLabel c α) q).flip)
          (bandValue c α q k φ hφ) ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ θ.inv) (bandValue_snd c α q k φ hφ))))
        (𝟙 _) (𝟙 _) (by simp [Glued.toSlices_proj]) (by simp))) :
    Canon.IsWeakEquivalence (sectionSpaceRestrict (IsPullback.of_hasPullback label q).flip ≫
      sectionSpaceMap (toBandValues c α q k φ hφ g hg) (toBandValues_snd c α q k φ hφ g hg)) := by
  have : Fibration (pullback.snd (Descent.proj r c) k) := Canon.fibration_pullback_snd _ _
  rw [restrict_toBandValues]
  exact (Glued.isWeakEquivalence_sectionSpaceMap g hg hgw).comp
    (Glued.isWeakEquivalence_restrict_read_of_iso θ hθ _ _ _ hread)

end Band

end TangleGeneral
