/-
The model of a homomorphism with the centre as the category of the circle.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.SentenceTransport
import Canon.Lemmas.ShortProofs.TuraevViro.Units.UnitGauge
import Canon.TensorCat.DrinfeldCenter
import Canon.TuraevViro.ExtendedTheory.Proofs.Comparison.CentreTheory

/-!
# The data of a homomorphism on the generators

A homomorphism out of the bordism bicategory is, sentence by sentence, the model of anomaly-free
data.  If it has a category with only scalar endomorphisms of the unit as the category of the
circle, such as the centre of a fusion category, then the data have simple unit.

## Main results

* `ShortProofs.TuraevViroExtended.hasSimpleUnit_of_cellsMake`: data with simple unit.
* `ShortProofs.TuraevViroExtended.exists_sentenceTransport`: the data and the comparison.
* `ShortProofs.TuraevViroExtended.exists_eq_smul_id_center`: the unit of the centre.
-/

open CategoryTheory Bicategory MonoidalCategory TensorCat BordismB
open BordismPresentation BordismPresentation.Model BordismPresentation.Classification

universe v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- Every endomorphism of the unit of the centre of a fusion category is a scalar. -/
theorem exists_eq_smul_id_center {k : Type*} [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [IsFusion k C] (f : 𝟙_ (DrinfeldCenter C) ⟶ 𝟙_ (DrinfeldCenter C)) :
    ∃ a : k, f = a • 𝟙 _ := by
  obtain ⟨a, ha⟩ := (IsFusion.unit_end (k := k) (C := C)).2 f.f
  refine ⟨a, Center.ext _ _ ?_⟩
  change f.f = a • 𝟙 _
  rw [← ha]
  exact Algebra.algebraMap_eq_smul_one (A := End (𝟙_ C)) a

/-- A model of the anomaly-free modular presentation is the model of its data. -/
theorem modelOfData_dataOfModel {N : SymMonBicat} (φ : anomalyFreeModularPresentation.{0}.Model N) :
    modelOfData (dataOfModel φ) (isAnomalyFree_dataOfModel φ) = φ := by
  have ext' : ∀ (o : PUnit.{1} → N.carrier)
      (m m' : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, RibbonGen₁.{0} a b →
        (N.evalWord o a ⟶ N.evalWord o b))
      (t : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence RibbonGen₁.{0} a b},
        RibbonGen₂ f g → (N.evalSentence o m f ⟶ N.evalSentence o m g))
      (t' : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence RibbonGen₁.{0} a b},
        RibbonGen₂ f g → (N.evalSentence o m' f ⟶ N.evalSentence o m' g)) (h) (h'),
      (∀ {a b} (x : RibbonGen₁.{0} a b), m x = m' x) →
      (∀ {a b} {f g : BinarySentence RibbonGen₁.{0} a b} (x : RibbonGen₂ f g), t x ≍ t' x) →
        ({ obj := o, hom := m, hom₂ := t, rel_eq := h } :
            anomalyFreeModularPresentation.{0}.Model N) =
          { obj := o, hom := m', hom₂ := t', rel_eq := h' } := by
    intro o m m' t t' h h' hm ht
    obtain rfl : @m = @m' := by funext a b x; exact hm x
    obtain rfl : @t = @t' := by funext a b f g x; exact eq_of_heq (ht x)
    rfl
  exact ext' φ.obj (dataHom (dataOfModel φ)) φ.hom (dataHom₂ (dataOfModel φ)) φ.hom₂ _ _
    (fun x => by cases x <;> rfl) fun x => by cases x <;> rfl

variable {k : Type} [Field k] {V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, u} k}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- Data that make a category with only scalar endomorphisms of the unit have simple unit. -/
theorem hasSimpleUnit_of_cellsMake {D : ModularObjectData V.toSymMonBicat}
    (hC : CellsMake V C θ D.obj D.mul D.unit D.assoc D.leftUnit D.rightUnit D.braid D.twist)
    (hunit : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ a : k, f = a • 𝟙 _) : HasSimpleUnit V D := by
  let A : FinSemisimpleLinCat.{0, v, u} k := D.obj
  let e : V.monoidal.tensorUnit.unit ⟶ A := D.unit
  obtain ⟨E, hadd, hlin, ⟨_, _, _, i, _⟩, _⟩ : CellsMake V C θ A _ e _ _ _ _ _ := hC
  intro f
  obtain ⟨g, hg⟩ := E.functor.map_surjective (i.hom ≫ f ≫ i.inv)
  obtain ⟨a, rfl⟩ := hunit g
  refine ⟨a, ?_⟩
  rw [Functor.map_smul, CategoryTheory.Functor.map_id] at hg
  have := congrArg (fun x => i.inv ≫ x ≫ i.hom) hg
  simpa [Linear.smul_comp, Linear.comp_smul] using this.symm

/-- **The data of a homomorphism.** -/
theorem exists_sentenceTransport {I : BuildInput} (hI : I.IsCircleInput)
    (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat)
    (hZ : V.IsBalancedCategoryOfImage Z (circlePseudomonoid hI) C θ)
    (hunit : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ a : k, f = a • 𝟙 _) :
    ∃ (D : ModularObjectData V.toSymMonBicat) (hD : D.IsAnomalyFree), HasSimpleUnit V D ∧
      CellsMake V C θ D.obj D.mul D.unit D.assoc D.leftUnit D.rightUnit D.braid D.twist ∧
      Nonempty (SentenceTransport Z (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data)
        (modelOfData D hD)) := by
  obtain ⟨φ, hφ, h⟩ := Comparison.exists_model_of_homomorphism hI Z
  have hC := ((h C θ).1 hZ).2
  refine ⟨dataOfModel φ, isAnomalyFree_dataOfModel φ, hasSimpleUnit_of_cellsMake hC hunit, hC, ?_⟩
  rw [modelOfData_dataOfModel]
  exact nonempty_sentenceTransport Z (carriesTo_freeCoordinates _ _)
    (carriesTo_freeCoordinates _ φ) hφ

end ShortProofs.TuraevViroExtended

end
