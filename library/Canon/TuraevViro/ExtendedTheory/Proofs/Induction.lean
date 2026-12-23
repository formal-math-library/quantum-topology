/-
The state-sum equation of every cobordism class from that of the generators in contexts.
-/
import Canon.Lemmas.BordismPresentation.Generation.Proofs.BuiltModelMain
import Canon.Lemmas.BordismPresentation.Surfaces.WordValues
import Canon.Lemmas.FurtherNotions.CirclePseudomonoid.Cells
import Canon.Lemmas.FurtherNotions.TuraevViro.Proofs.RelativeTriangulation
import Canon.Lemmas.ShortProofs.TuraevViro.Induction.NormalForm
import Canon.TuraevViro.ExtendedTheory
import Canon.Lemmas.FurtherNotions.CirclePseudomonoid

/-!
# From the generators to every cobordism class

Fix a homomorphism out of the bordism bicategory and isomorphisms `Φ` of its spaces of surfaces
out of the empty manifold with the images of the cylinder operators.  The equation of
`TuraevViro.IsExtendedTheory` for a class of cobordisms says that `Φ` carries the value of the
homomorphism to the state sum of every triangulation.  It holds of all classes as soon as it is
kept by composition, holds of the coherence cells and of the generators in normal contexts
(tensored with one identity, between one sentence before and one after), and holds of an
isomorphism from the value of a sentence to each surface and of its inverse.

## Main definitions

* `ShortProofs.TuraevViroExtended.SurfaceSpaces`: the type of the isomorphisms `Φ`.
* `ShortProofs.TuraevViroExtended.HasStateSumValue`: the equation for one class.

## Main results

* `ShortProofs.TuraevViroExtended.hasStateSumValue_comp`: it is kept by composition, given that
  state sums of triangulations of a composite class split.
* `ShortProofs.TuraevViroExtended.hasStateSumValue_of_generators`: the induction.
* `ShortProofs.TuraevViroExtended.isExtendedTheory_of_hasStateSumValue`: a natural family with
  the equation for every class makes the homomorphism the extended Turaev–Viro theory.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat TuraevViro
open Supplements (circleProduct)
open BordismPresentation BordismPresentation.Model

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- The value of the word of `n` circles is the object of `n` circles of the extended theory. -/
theorem evalWord_circlesWord :
    ∀ n, (BordismBicat 1).evalWord (fun _ : PUnit.{1} => TuraevViro.circleObj)
      (Surfaces.circlesWord n) = TuraevViro.circles n
  | 0 => rfl
  | n + 1 => congrArg ((BordismBicat 1).monoidal.tensorObj TuraevViro.circleObj)
      (evalWord_circlesWord n)

variable {k : Type w} [Field k] [IsAlgClosed k]
  {V : FinSemisimpleLinCat.DeligneSymMonBicat.{w, v, max u v} k}
  (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat)
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (e : DrinfeldCenter C ≌ (V.imageObj Z TuraevViro.circleObj).carrier)

/-- A family of linear isomorphisms from the spaces of a homomorphism at the surfaces out of the
empty manifold, with colours `Y` of their circles, to the images of the cylinder operators of
their triangulations. -/
abbrev SurfaceSpaces :=
  ∀ (n : ℕ) (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n)
    (T : SurfaceTriangulation false f (markedPoint n)) (Y : Fin n → DrinfeldCenter C),
    ((circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z f) ≃ₗ[k]
      LinearMap.range (T.closure.projector k (fun j => (Y j : Center C)) ⟨r.1, r.2.1⟩)

variable {Z r e} (D : {D : k // TensorCat.IsGlobalDimension k C D}) (Φ : SurfaceSpaces Z r e)

/-- The isomorphisms `Φ` carry the value of the homomorphism at the class `η` to the state sum of
every triangulation of every cobordism of that class. -/
def HasStateSumValue {n : ℕ}
    {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n} (η : f ⟶ f') :
    Prop :=
  ∀ W : TwoBordism f f', TwoBordism.Class.mk W = η →
    ∀ (T : SurfaceTriangulation false f (markedPoint n))
      (T' : SurfaceTriangulation false f' (markedPoint n))
      (K : CobordismTriangulation W T T') (Y : Fin n → DrinfeldCenter C)
      (x : (circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z f),
      K.value k (fun j => (Y j : Center C)) r D (Φ n f T Y x).1 =
        (Φ n f' T' Y (x ≫ cobordismValue Z η)).1

omit [IsAlgClosed k] in
/-- The value of a composite class is the composite of the values. -/
theorem cobordismValue_comp {n : ℕ}
    {f f' f'' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
    (η : f ⟶ f') (θ : f' ⟶ f'') :
    cobordismValue Z (η ≫ θ) = cobordismValue Z η ≫ cobordismValue Z θ := by
  unfold cobordismValue
  rw [PrelaxFunctor.map₂_comp]
  rfl

/-- The equation is kept by composition when every triangulation of a representative of the
composite class has, on the image of the cylinder operator of its source, the state sum of two
triangulations of representatives of the factors with a common middle. -/
theorem hasStateSumValue_comp {n : ℕ}
    {f f' f'' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
    {η : f ⟶ f'} {θ : f' ⟶ f''}
    (hsplit : ∀ W'' : TwoBordism f f'', TwoBordism.Class.mk W'' = η ≫ θ →
      ∀ (T : SurfaceTriangulation false f (markedPoint n))
        (T'' : SurfaceTriangulation false f'' (markedPoint n))
        (K'' : CobordismTriangulation W'' T T'') (Y : Fin n → DrinfeldCenter C),
        ∃ (W : TwoBordism f f') (W' : TwoBordism f' f''),
          TwoBordism.Class.mk W = η ∧ TwoBordism.Class.mk W' = θ ∧
          ∃ (T' : SurfaceTriangulation false f' (markedPoint n))
            (K : CobordismTriangulation W T T') (K' : CobordismTriangulation W' T' T''),
            ∀ a ∈ LinearMap.range
                (T.closure.projector k (fun j => (Y j : Center C)) ⟨r.1, r.2.1⟩),
              K''.value k (fun j => (Y j : Center C)) r D a =
                K'.value k (fun j => (Y j : Center C)) r D
                  (K.value k (fun j => (Y j : Center C)) r D a))
    (hη : HasStateSumValue D Φ η) (hθ : HasStateSumValue D Φ θ) :
    HasStateSumValue D Φ (η ≫ θ) := by
  intro W'' hW'' T T'' K'' Y x
  obtain ⟨W, W', hW, hW', T', K, K', hK⟩ := hsplit W'' hW'' T T'' K'' Y
  rw [hK _ (Φ n f T Y x).2, hη W hW T T' K Y x, hθ W' hW' T' T'' K' Y, cobordismValue_comp,
    Category.assoc]

/-- **The induction on classes of cobordisms.**  In the model of an input of the circle let the
coherence cells and the generators in normal contexts between surfaces out of the empty manifold
have the equation, let every surface be isomorphic to the value of a sentence by an isomorphism that
has it with its inverse, and let composition keep it.  Then every class has it. -/
theorem hasStateSumValue_of_generators {I : BuildInput} (hI : I.IsCircleInput)
    (hA : I.data.IsAnomalyFree)
    (hcomp : ∀ (n : ℕ) (f f' f'' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶
        TuraevViro.circles n) (η : f ⟶ f') (θ : f' ⟶ f''),
      HasStateSumValue D Φ η → HasStateSumValue D Φ θ → HasStateSumValue D Φ (η ≫ θ))
    (hcoh : ∀ (n : ℕ)
      (s s' : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ .unit (Surfaces.circlesWord n))
      (p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ s s'), p.IsCoherence →
      ∀ (f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n) (η : f ⟶ f'),
        f ≍ (modelOfData.{1, 1, 1, 0} I.data hA).sentence s →
        f' ≍ (modelOfData.{1, 1, 1, 0} I.data hA).sentence s' →
        η ≍ (modelOfData.{1, 1, 1, 0} I.data hA).paragraph p → HasStateSumValue D Φ η)
    (hgen : ∀ (n : ℕ) {a b : FreeMonoidalCategory anomalyFreeModularPresentation.{0}.gen₀}
      (c : FreeMonoidalCategory anomalyFreeModularPresentation.{0}.gen₀)
      (l : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ .unit (a.tensor c))
      (u : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ (b.tensor c)
        (Surfaces.circlesWord n))
      {s s' : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ a b}
      (g : anomalyFreeModularPresentation.{0}.gen₂ s s')
      (f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n) (η : f ⟶ f'),
        f ≍ (modelOfData.{1, 1, 1, 0} I.data hA).sentence ((Context.normal c l u).plug s) →
        f' ≍ (modelOfData.{1, 1, 1, 0} I.data hA).sentence ((Context.normal c l u).plug s') →
        η ≍ (Context.normal c l u).map (BordismBicat 1) (modelOfData.{1, 1, 1, 0} I.data hA).obj
          (modelOfData.{1, 1, 1, 0} I.data hA).hom
          ((modelOfData.{1, 1, 1, 0} I.data hA).hom₂ g) →
        HasStateSumValue D Φ η)
    (hiso : ∀ (n : ℕ) (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n),
      ∃ (s : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ .unit (Surfaces.circlesWord n))
        (f₀ : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n),
        f₀ ≍ (modelOfData.{1, 1, 1, 0} I.data hA).sentence s ∧
          ∃ i : f₀ ≅ f, HasStateSumValue D Φ i.hom ∧ HasStateSumValue D Φ i.inv)
    {n : ℕ} {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
    (η : f ⟶ f') : HasStateSumValue D Φ η :=
  induction_of_iso_of_normal (N := BordismBicat 1) (o := (modelOfData.{1, 1, 1, 0} I.data hA).obj)
    (m := fun g => (modelOfData.{1, 1, 1, 0} I.data hA).hom g)
    (t := fun g => (modelOfData.{1, 1, 1, 0} I.data hA).hom₂ g)
    (x := FreeMonoidalCategory.unit) (y := Surfaces.circlesWord n)
    (A := (BordismBicat 1).monoidal.tensorUnit.unit) (B := TuraevViro.circles n)
    (E := fun u u' θ => HasStateSumValue D Φ (f := u) (f' := u') θ) rfl (evalWord_circlesWord n)
    (fun s s' x => Generation.exists_paragraph_eq_builtModel hI hA s s' x) (hcomp n) (hcoh n)
    (fun c l u _ _ g => hgen n c l u g) (hiso n) f f' η

/-- A natural family of isomorphisms with the equation for every class makes a homomorphism
with the centre as balanced category of the circle the extended Turaev–Viro theory. -/
theorem isExtendedTheory_of_hasStateSumValue [e.functor.Additive] [e.functor.Linear k]
    (hcircle : ∀ P : BalancedPseudomonoid (BordismBicat 1),
      (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P →
        V.IsBalancedCategoryOfImage Z P (DrinfeldCenter C)
          (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
            PivotalCategoryB.pivotalIso_naturality))
    (hP : ∃ P : BalancedPseudomonoid (BordismBicat 1),
      (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P)
    (hnat : ∀ (n : ℕ) (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n)
      (T : SurfaceTriangulation false f (markedPoint n))
      (Y Y' : Fin n → DrinfeldCenter C) (g : ∀ j, Y j ⟶ Y' j)
      (x : (circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z f),
      (Φ n f T Y' ((circleProduct Z n).map (fun j => e.functor.map ((g j)ᘁ)) ≫ x) :
          T.closure.space k fun j => (Y' j : Center C)) =
        T.closure.colourMap k (fun j => g j) (Φ n f T Y x).1)
    (h : ∀ (n : ℕ) (f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n)
      (η : f ⟶ f'), HasStateSumValue D Φ η) :
    IsExtendedTheory Z C r D :=
  ⟨⟨hP.imp fun _ => FurtherNotions.isCirclePseudomonoid_iff.2, fun P h =>
      ⟨DrinfeldCenter C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        _, 𝟭 _, inferInstance, inferInstance, inferInstance,
        hcircle P (FurtherNotions.isCirclePseudomonoid_iff.1 h), fun _ => rfl⟩⟩,
    e.functor, inferInstance, inferInstance, Φ, hnat, fun n f f' η W hW T T' _ _ _ K Y x =>
      let ⟨K', _, hK⟩ := FurtherNotions.TuraevViro.RelativeTriangulation.exists_value_eq k K
        (fun j => (Y j : Center C)) r D
      (LinearMap.congr_fun hK _).trans (h n f f' η W hW T T' K' Y x)⟩

end ShortProofs.TuraevViroExtended

end
