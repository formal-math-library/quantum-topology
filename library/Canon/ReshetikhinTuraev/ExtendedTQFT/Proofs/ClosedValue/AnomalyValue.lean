/-
The value of the anomaly on the cylinder of a circle in a field theory.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Classification.ParagraphTransfer
import Canon.Lemmas.BordismPresentation.Signature.Proofs.AnomalyLoop
import Canon.Lemmas.BordismPresentation.Signature.Shift.Loops
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.ClosedValue.EmptySpace
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.ClosedValue.SphereScalar

/-!
# The value of the anomaly

Let `W` carry a model `κ` to a model `ψ` and let a field theory `Z`, after `W`, be equivalent to
a homomorphism which carries `κ` to a model `φ` in linear categories.  A paragraph which is a
scalar in `φ` has this scalar as value under `Z` on `ψ`.  For the anomaly on the cylinder of a
circle the scalar is the root of the anomaly, the bubble with the twist in the data of `φ`.

## Main results

* `BordismPresentation.SignatureTheory.linearValues_map₂_paragraph_eq_smul`: the transfer.
* `BordismPresentation.SignatureTheory.linearValues_map₂_anomaly`: the value of the anomaly.
* `BordismPresentation.SignatureTheory.exists_anomalyAut_value`: as an automorphism.
-/

open CategoryTheory Bicategory FinSemisimpleLinCat
open ReshetikhinTuraev.ExtendedTheory

noncomputable section

universe w v u w₁ v₁ u₁ w₂ v₂ u₂ u₃

namespace BordismPresentation.SignatureTheory

variable {k : Type w} [Field k]

/-- A scalar 2-cell is scalar after a change of its ends. -/
private theorem eq_smul_id_of_heq {X X' Y Y' : FinSemisimpleLinCat.{w, v, u} k} (hX : X = X')
    (hY : Y = Y') {F : X ⟶ Y} {G : X' ⟶ Y'} (hF : F ≍ G) {c : F ⟶ F} {c' : G ⟶ G}
    (h : c ≍ c') {r : k} (hc : c = r • 𝟙 F) : c' = r • 𝟙 G := by
  subst hX hY
  obtain rfl := eq_of_heq hF
  obtain rfl := eq_of_heq h
  exact hc

/-- A 2-cell with a scalar value keeps it after a change of its ends. -/
private theorem map₂_eq_smul_of_heq {B : Type u₂} [Bicategory.{w₂, v₂} B]
    (Z : Pseudofunctor B (FinSemisimpleLinCat.{w, v, u} k)) {a a' b b' : B} (ha : a = a')
    (hb : b = b') {f : a ⟶ b} {g : a' ⟶ b'} (hf : f ≍ g) {c : f ⟶ f} {c' : g ⟶ g} (h : c ≍ c')
    {r : k} (hc : Z.map₂ c = r • 𝟙 (Z.map f)) : Z.map₂ c' = r • 𝟙 (Z.map g) := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq h
  exact hc

variable {M : SymMonBicat.{w₁, v₁, u₁}} {B : SymMonBicat.{w₂, v₂, u₂}}
  {V : DeligneSymMonBicat.{w, v, u} k}

section

variable {P : SymmetricMonoidalPresentation.{u₃}} {κ : P.Model M} {ψ : P.Model B}
  {φ : P.Model V.toSymMonBicat} {W : SymmetricMonoidalHomomorphism M B}
  {H : SymmetricMonoidalHomomorphism M V.toSymMonBicat}
  (Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat)

/-- A paragraph which is a scalar in the model of linear categories is that scalar under every
field theory which gives this model. -/
theorem linearValues_map₂_paragraph_eq_smul (hW : CarriesComposites W κ ψ) (hH : CarriesComposites H κ φ)
    (hZ : (W.comp Z).IsEquivalentTo H) {a b : FreeMonoidalCategory P.gen₀}
    {f : BinarySentence P.gen₁ a b} (p : Paragraph P.gen₂ f f) {r : k}
    (hp :
      let X : FinSemisimpleLinCat.{w, v, u} k := φ.word a
      let Y : FinSemisimpleLinCat.{w, v, u} k := φ.word b
      let F : X ⟶ Y := φ.sentence f
      φ.paragraph p = r • 𝟙 F) :
    (linearValues Z).map₂ (ψ.paragraph p) = r • 𝟙 ((linearValues Z).map (ψ.sentence f)) := by
  obtain ⟨θ, hθ⟩ := hZ
  have hc : (linearValues H).map₂ (κ.paragraph p) = r • 𝟙 ((linearValues H).map (κ.sentence f)) :=
    eq_smul_id_of_heq (hH.word a).symm (hH.word b).symm (hH.sentence f).symm
      (hH.paragraph p).symm hp
  refine map₂_eq_smul_of_heq (linearValues Z) (hW.word a) (hW.word b) (hW.sentence f)
    (hW.paragraph p) (NatTrans.ext (funext fun x => ?_))
  exact app_map₂_eq_smul_of_transformation (F₁ := linearValues (W.comp Z)) (F₂ := linearValues H)
    θ.toStrongTrans (Classification.isEquivalence_app hθ (κ.word b)) (κ.paragraph p)
    (fun y => congrArg (fun t => NatTrans.app t y) hc) x

end

/-- **The value of the anomaly**: on the cylinder of a circle it is the scalar by which the
bubble with the twist acts in the model. -/
theorem linearValues_map₂_anomaly {κ : braidedPresentation.{u₃}.Model M}
    {ψ : braidedPresentation.{u₃}.Model B} {φ : braidedPresentation.{u₃}.Model V.toSymMonBicat}
    {W : SymmetricMonoidalHomomorphism M B}
    {H : SymmetricMonoidalHomomorphism M V.toSymMonBicat}
    (Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat) (hW : CarriesComposites W κ ψ)
    (hH : CarriesComposites H κ φ) (hZ : (W.comp Z).IsEquivalentTo H) {r : k}
    (hφ :
      let A : FinSemisimpleLinCat.{w, v, u} k := φ.braidedData.obj
      φ.braidedData.bubble φ.braidedData.twist.hom (𝟙 _) = r • 𝟙 (𝟙 A)) :
    (linearValues Z).map₂
        (ψ.braidedData.bubble ψ.braidedData.twist.hom (𝟙 _)) =
      r • 𝟙 ((linearValues Z).map (𝟙 ψ.braidedData.obj)) := by
  rw [← (Signature.paragraph_anomalyCylinder ψ).1]
  exact linearValues_map₂_paragraph_eq_smul Z hW hH hZ Signature.anomalyCylinder
    ((Signature.paragraph_anomalyCylinder φ).1.trans hφ)

/-- The anomaly on the cylinder is an automorphism with this value. -/
theorem exists_anomalyAut_value {κ : braidedPresentation.{u₃}.Model M}
    {ψ : braidedPresentation.{u₃}.Model B} {φ : braidedPresentation.{u₃}.Model V.toSymMonBicat}
    {W : SymmetricMonoidalHomomorphism M B}
    {H : SymmetricMonoidalHomomorphism M V.toSymMonBicat}
    (Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat) (hW : CarriesComposites W κ ψ)
    (hH : CarriesComposites H κ φ) (hZ : (W.comp Z).IsEquivalentTo H) {r : k}
    (hφ :
      let A : FinSemisimpleLinCat.{w, v, u} k := φ.braidedData.obj
      φ.braidedData.bubble φ.braidedData.twist.hom (𝟙 _) = r • 𝟙 (𝟙 A)) :
    ∃ ξ : Aut (𝟙 ψ.braidedData.obj),
      ξ.hom = ψ.braidedData.bubble ψ.braidedData.twist.hom (𝟙 _) ∧
        (linearValues Z).map₂ ξ.hom =
          r • 𝟙 ((linearValues Z).map (𝟙 ψ.braidedData.obj)) :=
  have h := Signature.bubble_twistInv_comp_bubble_twist (isModular_braidedData ψ)
  ⟨⟨_, _, h.2, h.1⟩, rfl, linearValues_map₂_anomaly Z hW hH hZ hφ⟩

end BordismPresentation.SignatureTheory

end
