/-
The loops of the vector spaces in a presented space are labelled by tensor categories.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.LoopCalculus
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.FiniteEquivalence
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.LabelData
import Canon.Lemmas.PrTensor.CenteredCompositeExistence
import Canon.PrTensor.Presentation.Proofs.AdjointOne.CompositeTransport
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Loops.ProductHComposite
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Loops.VectAlgebra
import Mathlib.CategoryTheory.Bicategory.End

/-!
# Labels of loops

In a space presenting a sub-4-category with all 1-morphisms, bimodule categories and functors, the
loops of the vector spaces form a monoidal category under composition. Every tensor category is a
loop, every bimodule category has one centred structure and products of tensor categories are
composites of loops, so tensor categories and bimodule categories label this monoidal category.

* `BraidedDualizability.AdjointOne.centreComposite`: composites get the unique centred structures.
* `BraidedDualizability.AdjointOne.loopLabels`: the labels.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory MonoidalCategory PrTensor
open HigherCat HigherCat.NUpleSimplicialSpace

namespace BraidedDualizability.AdjointOne

open Reading LevelOne

variable {k : Type u} [Field k]

/-- A square pasted with the inverse identifications on the two sides. -/
theorem square_change {W : Type*} [Category W] {x₀ x x' y y₀ y' : W} {a : x₀ ⟶ x} {m : x ⟶ y}
    (b : y ≅ y₀) {c : y ⟶ y'} {d : x ⟶ x'} {q : x' ⟶ y'} (h : m ≫ c = d ≫ q) :
    (a ≫ m ≫ b.hom) ≫ b.inv ≫ c = (a ≫ d) ≫ q := by
  simp [h]

/-- A composite of bimodule categories between loops is one of their centred structures. -/
def centreComposite {C D E : CentralAlg (BrTensCat.vect k) (BrTensCat.vect k)}
    {M : BimodCatB C.toTensCat D.toTensCat} {N : BimodCatB D.toTensCat E.toTensCat}
    {Q : BimodCatB C.toTensCat E.toTensCat} (c : BimodCatB.Composite M N Q) :
    CenteredBimod.Composite (centre M) (centre N) (centre Q) :=
  ⟨c, centre_toBimodCatB (CenteredBimod.ofBimodComposite (centre M) (centre N) c)⟩

variable {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation S A} {B : Type u'} [Bicategory.{w, w'} B] {C₀ : Comparison P.complete B}
  (h₁ : ∀ {X Y : BrTensCat k} (C : CentralAlg X Y), S.one C)
  (h₂ : ∀ {X Y : BrTensCat k} {C D : CentralAlg X Y} (M : CenteredBimod C D), S.two M)
  (h₃ : ∀ {X Y : BrTensCat k} {C D : CentralAlg X Y} {M N : CenteredBimod C D} (F : M ⟶ N),
    S.three F)

/-- The tensor category of a loop. -/
abbrev loopCat (f : vectObj P C₀ ⟶ vectObj P C₀) : TensCat k :=
  ((oneLabels P).label C₀ f).1.toTensCat

include h₁ in
variable (P C₀) in
/-- The loop of a tensor category. -/
def loopObj (C : TensCat k) : vectObj P C₀ ⟶ vectObj P C₀ :=
  (⟨vectLoop C, h₁ _⟩ : S.One (vectObj P C₀).val (vectObj P C₀).val)

variable {f g h : vectObj P C₀ ⟶ vectObj P C₀}

include h₂ in
/-- The 2-morphism of a bimodule category between the tensor categories of two loops. -/
def loopHom (M : BimodCatB (loopCat f) (loopCat g)) : f ⟶ g :=
  twoMor P C₀ ⟨centre M, h₂ _⟩

/-- A composite of bimodule categories gives the composite. -/
theorem loopHom_composite {M : BimodCatB (loopCat f) (loopCat g)}
    {N : BimodCatB (loopCat g) (loopCat h)} {Q : BimodCatB (loopCat f) (loopCat h)}
    (c : BimodCatB.Composite M N Q) :
    loopHom h₂ M ≫ loopHom h₂ N = loopHom h₂ Q :=
  twoMor_comp P (M := ⟨centre M, h₂ _⟩) (N := ⟨centre N, h₂ _⟩) (Q := ⟨centre Q, h₂ _⟩)
    (centreComposite c)

/-- The regular bimodule category gives the identity. -/
theorem loopHom_regular (f : vectObj P C₀ ⟶ vectObj P C₀) :
    loopHom h₂ (f := f) (g := f) (BimodCatB.regular (loopCat f)) = 𝟙 f := by
  rw [← twoMor_regular P (f := f)]
  exact congrArg (twoMor P C₀)
    (Subtype.ext (centre_toBimodCatB (CenteredBimod.regular ((oneLabels P).label C₀ f).1)))

/-- Every 2-morphism between loops comes from a bimodule category. -/
theorem exists_loopHom_eq (φ : f ⟶ g) : ∃ M, loopHom h₂ M = φ := by
  obtain ⟨M, hM⟩ := exists_twoMor_eq P φ
  exact ⟨M.1.toBimodCatB,
    (congrArg (twoMor P C₀) (Subtype.ext (centre_toBimodCatB M.1))).trans hM⟩

include h₃ in
/-- Two bimodule categories give one 2-morphism exactly when they are equivalent. -/
theorem loopHom_eq_iff (M N : BimodCatB (loopCat f) (loopCat g)) :
    loopHom h₂ M = loopHom h₂ N ↔ Nonempty (Bicategory.Equivalence M N) := by
  let M' : S.Two ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g) := ⟨centre M, h₂ _⟩
  let N' : S.Two ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g) := ⟨centre N, h₂ _⟩
  refine ⟨fun h => ?_, fun ⟨e⟩ => ?_⟩
  · obtain ⟨e⟩ := exists_equivalence_of_twoClass_eq P (M := M') (N := N')
      (congrArg ((oneLabels P).cellHom C₀) h)
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
      (f := e.hom.toHom) (g := e.inv.toHom) ⟨e.unit.hom, e.unit.inv, e.unit.hom_inv_id,
        e.unit.inv_hom_id⟩ ⟨e.counit.hom, e.counit.inv, e.counit.hom_inv_id,
        e.counit.inv_hom_id⟩⟩
  · let F : M'.1 ⟶ N'.1 := ⟨e.hom, centering_comm_of_vect (M := centre M) (N := centre N) e.hom⟩
    let G : N'.1 ⟶ M'.1 := ⟨e.inv, centering_comm_of_vect (M := centre N) (N := centre M) e.inv⟩
    have i₁ : 𝟙 M'.1 ≅ F ≫ G :=
      ⟨e.unit.hom, e.unit.inv, e.unit.hom_inv_id, e.unit.inv_hom_id⟩
    have i₂ : G ≫ F ≅ 𝟙 N'.1 :=
      ⟨e.counit.hom, e.counit.inv, e.counit.hom_inv_id, e.counit.inv_hom_id⟩
    exact congrArg ((oneLabels P).cell C₀) (Objects.twoClass_eq_of_isEquivalentTwo P
      ⟨Bicategory.Equivalence.mkOfAdjointifyCounit i₁ i₂, h₃ _, h₃ _⟩)

/-- A loop is that of its tensor category. -/
def loopIso (f : vectObj P C₀ ⟶ vectObj P C₀) : loopObj P C₀ h₁ (loopCat f) ≅ f where
  hom := loopHom h₂ (f := loopObj P C₀ h₁ (loopCat f)) (g := f) (BimodCatB.regular (loopCat f))
  inv := loopHom h₂ (f := f) (g := loopObj P C₀ h₁ (loopCat f)) (BimodCatB.regular (loopCat f))
  hom_inv_id :=
    (loopHom_composite h₂ (f := loopObj P C₀ h₁ (loopCat f)) (g := f)
      (h := loopObj P C₀ h₁ (loopCat f))
      (BimodCatB.Composite.ofLeftAction (BimodCatB.regular (loopCat f)))).trans
      (loopHom_regular h₂ (loopObj P C₀ h₁ (loopCat f)))
  inv_hom_id :=
    (loopHom_composite h₂ (f := f) (g := loopObj P C₀ h₁ (loopCat f)) (h := f)
      (BimodCatB.Composite.ofLeftAction (BimodCatB.regular (loopCat f)))).trans
      (loopHom_regular h₂ f)

/-- The identification of two presentations of a composite, between loops. -/
def productIso {C D E : TensCat k} (T : TensCat.Product C D E) :
    loopObj P C₀ h₁ C ≫ loopObj P C₀ h₁ D ≅ loopObj P C₀ h₁ E where
  hom := (oneLabels P).cell C₀ (compositeChange P
    (C := (oneLabels P).label C₀ (loopObj P C₀ h₁ C))
    (D := (oneLabels P).label C₀ (loopObj P C₀ h₁ D))
    (E₀ := (oneLabels P).label C₀ (loopObj P C₀ h₁ E))
    (oneComposite S _ _).2 (loopComposite T)).hom
  inv := (oneLabels P).cell C₀ (compositeChange P
    (C := (oneLabels P).label C₀ (loopObj P C₀ h₁ C))
    (D := (oneLabels P).label C₀ (loopObj P C₀ h₁ D))
    (E₀ := (oneLabels P).label C₀ (loopObj P C₀ h₁ E))
    (oneComposite S _ _).2 (loopComposite T)).inv
  hom_inv_id := (oneLabels P).cellHom_injective C₀ (Iso.hom_inv_id _)
  inv_hom_id := (oneLabels P).cellHom_injective C₀ (Iso.inv_hom_id _)

include h₂ in
/-- The identifications are natural in external products. -/
theorem productIso_natural {A₁ A₂ A' B₁ B₂ B' : TensCat k} {M : BimodCatB A₁ B₁}
    {N : BimodCatB A₂ B₂} {TA : TensCat.Product A₁ A₂ A'} {TB : TensCat.Product B₁ B₂ B'}
    {Q : BimodCatB A' B'} (e : BimodCatB.ExternalProduct M N TA TB Q) :
    (loopHom h₂ (f := loopObj P C₀ h₁ A₁) (g := loopObj P C₀ h₁ B₁) M ⊗ₘ
        loopHom h₂ (f := loopObj P C₀ h₁ A₂) (g := loopObj P C₀ h₁ B₂) N) ≫
      (productIso h₁ TB).hom =
    (productIso h₁ TA).hom ≫
      loopHom h₂ (f := loopObj P C₀ h₁ A') (g := loopObj P C₀ h₁ B') Q := by
  let fA₁ := loopObj P C₀ h₁ A₁
  let fA₂ := loopObj P C₀ h₁ A₂
  let fA := loopObj P C₀ h₁ A'
  let fB₁ := loopObj P C₀ h₁ B₁
  let fB₂ := loopObj P C₀ h₁ B₂
  let fB := loopObj P C₀ h₁ B'
  let lab := fun f => (oneLabels P).label C₀ (i := vectObj P C₀) (j := vectObj P C₀) f
  let M' : S.Two (lab fA₁) (lab fB₁) := ⟨centre M, h₂ _⟩
  let N' : S.Two (lab fA₂) (lab fB₂) := ⟨centre N, h₂ _⟩
  let Q' : S.Two (lab fA) (lab fB) := ⟨centre Q, h₂ _⟩
  let cA : CentralAlg.Composite (lab fA₁).1 (lab fA₂).1 (lab fA).1 := loopComposite TA
  let cB : CentralAlg.Composite (lab fB₁).1 (lab fB₂).1 (lab fB).1 := loopComposite TB
  let hc : CenteredBimod.HComposite M'.1 N'.1 cA cB Q'.1 := loopHComposite e
  let V : S.Obj := (vectObj P C₀).val
  have n := (oneReading P V V V).composeIso_natural (compFunctorIso P.complete _ _ _)
    (τ := ⟨(lab fA₁, lab fA₂, lab fA), cA⟩) (τ' := ⟨(lab fB₁, lab fB₂, lab fB), cB⟩)
    ⟨(M', N', Q'), hc⟩
  refine (oneLabels P).cellHom_injective C₀ ?_
  change (oneLabels P).cellHom C₀ (twoMor P C₀ M' ▷ fA₂ ≫ fB₁ ◁ twoMor P C₀ N') ≫
      (oneComposeIso P (oneComposite S (lab fB₁) (lab fB₂))).inv ≫
        (oneComposeIso P ⟨(lab fB₁, lab fB₂, lab fB), cB⟩).hom =
    ((oneComposeIso P (oneComposite S (lab fA₁) (lab fA₂))).inv ≫
        (oneComposeIso P ⟨(lab fA₁, lab fA₂, lab fA), cA⟩).hom) ≫ twoClass P Q'
  exact (congrArg (· ≫ _) ((oneLabels P).cellHom_hcomp C₀ (twoMor P C₀ M') (twoMor P C₀ N'))).trans
    (square_change (oneComposeIso P (oneComposite S (lab fB₁) (lab fB₂))) n)

variable (P C₀) in
/-- Tensor categories and bimodule categories label the loops of the vector spaces. -/
def loopLabels : TensBridge.LabelData k (vectObj P C₀ ⟶ vectObj P C₀) where
  obj C := loopObj P C₀ h₁ C
  hom M := loopHom h₂ M
  prodIso T := productIso h₁ T
  unitIso := (loopIso h₁ h₂ (𝟙 (vectObj P C₀))).symm
  obj_essSurj x := ⟨loopCat x, ⟨loopIso h₁ h₂ x⟩⟩
  hom_surjective φ := exists_loopHom_eq h₂ φ
  hom_eq_iff {C D} M N :=
    loopHom_eq_iff h₂ h₃ (f := loopObj P C₀ h₁ C) (g := loopObj P C₀ h₁ D) M N
  hom_regular C := loopHom_regular h₂ (loopObj P C₀ h₁ C)
  hom_composite c := (loopHom_composite h₂ c).symm
  prodIso_natural e := productIso_natural h₁ h₂ e

end BraidedDualizability.AdjointOne

end
