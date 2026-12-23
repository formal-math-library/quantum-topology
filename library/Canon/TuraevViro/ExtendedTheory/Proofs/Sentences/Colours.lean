/-
The colours of circles under the comparison of a homomorphism with the model of its image.
-/
import Canon.Lemmas.BordismPresentation.Surfaces.Words
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.SentenceTransport
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.LinearColour
import Canon.TuraevViro.ExtendedTheory
import Canon.TuraevViro.ExtendedTheory.Proofs.Induction

/-!
# Colours of circles as pure tensors

An equivalence of a homomorphism with a model carries the object of a colouring of `n` circles to
the pure tensor of the images of the colours, up to isomorphism.

## Main definitions

* `ShortProofs.TuraevViroExtended.circleColour`: colours of `n` circles as colours of their word.
* `ShortProofs.TuraevViroExtended.pureWord`: the pure tensor of objects at the letters.
* `ShortProofs.TuraevViroExtended.circlesApp`: the equivalence at `n` circles.

## Main results

* `ShortProofs.TuraevViroExtended.pureWord_circleColour`: the pure tensor of coloured letters.
* `ShortProofs.TuraevViroExtended.nonempty_circlesApp_colouring`: the comparison.
-/

open CategoryTheory Bicategory BordismB TuraevViro BordismPresentation
open Supplements (circleProduct)
open CategoryTheory.FinSemisimpleLinCat
open scoped CategoryTheory.Prod

universe w v u'

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- Colours of `n` circles as colours of the letters of their word. -/
def circleColour (I : Type) : ∀ n, (Fin n → I) ≃ Pieces.WordColour I (Surfaces.circlesWord n)
  | 0 => Equiv.ofUnique _ PUnit
  | n + 1 => (Fin.consEquiv fun _ => I).symm.trans
      ((Equiv.refl I).prodCongr (circleColour I n))

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u'} k}
  (o : PUnit.{1} → FinSemisimpleLinCat.{w, v, u'} k)

/-- The pure tensor of objects at the letters of the word of `n` circles. -/
def pureWord (n : ℕ) (x : Fin n → o PUnit.unit) : Pieces.wordCat V o (Surfaces.circlesWord n) :=
  colourObject (A := o PUnit.unit) (X := fun m => Pieces.wordCat V o (Surfaces.circlesWord m))
    (𝟙 _) (fun _ => 𝟙 _) n x

/-- The pure tensor of coloured letters. -/
theorem pureWord_circleColour {I : Type} (c : ∀ g, I → o g) :
    ∀ (n : ℕ) (l : Fin n → I),
      Pieces.colourPure V o c (Surfaces.circlesWord n) (circleColour I n l) =
        pureWord o n fun j => c PUnit.unit (l j)
  | 0, _ => rfl
  | n + 1, l => congrArg (V.box.pure (c PUnit.unit (l 0)))
      (pureWord_circleColour c n fun j => l j.succ)

/-- Pure tensors of isomorphic objects are isomorphic. -/
theorem nonempty_pureWord_iso : ∀ (n : ℕ) {x y : Fin n → o PUnit.unit},
    (∀ j, Nonempty (x j ≅ y j)) → Nonempty (pureWord (V := V) o n x ≅ pureWord o n y)
  | 0, _, _, _ => ⟨Iso.refl _⟩
  | n + 1, _, _, h => (nonempty_pureWord_iso n fun j => h j.succ).map fun i =>
      V.pureIso (h 0).some i

variable {Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}
  {P : SymmetricMonoidalPresentation.{0}} {φ₀ : P.Model (BordismBicat 1)}
  {φ : P.Model V.toSymMonBicat} (T : SentenceTransport Z φ₀ φ)

/-- The equivalence at a word, between linear categories. -/
abbrev transportMap (a : FreeMonoidalCategory P.gen₀) :
    V.imageObj Z (φ₀.word a) ⟶ Pieces.wordCat V φ.obj a :=
  T.app a

/-- The equivalence at a tensor product of two words carries the image of a pure tensor to the
pure tensor of the images. -/
theorem nonempty_app_tensor_pure (a b : FreeMonoidalCategory P.gen₀) {Y : (BordismBicat 1).carrier}
    (h : φ₀.word b = Y) (x : V.imageObj Z (φ₀.word a)) (z : V.imageObj Z Y) :
    Nonempty ((eqToHom (congrArg (V.imageObj Z)
        (congrArg ((BordismBicat 1).monoidal.tensorObj (φ₀.word a)) h).symm) ≫
          transportMap T (a.tensor b)).functor.obj
        ((tensorMap Z (φ₀.word a) Y).functor.obj (V.box.pure x z)) ≅
      V.box.pure ((transportMap T a).functor.obj x)
        ((eqToHom (congrArg (V.imageObj Z) h.symm) ≫ transportMap T b).functor.obj z)) := by
  subst h
  obtain ⟨j⟩ := T.nonempty_app_tensor a b
  exact ⟨appIso j (V.box.pure x z) ≪≫
    V.box.mapPure (transportMap T a) (transportMap T b) x z⟩

/-- The category of the circle in a model of the presentation. -/
abbrev modelCat (ψ : anomalyFreeModularPresentation.{0}.Model V.toSymMonBicat) :
    PUnit.{1} → FinSemisimpleLinCat.{w, v, u'} k :=
  ψ.obj

section Circles

open BordismPresentation.Model

variable {I : BuildInput} {hI : I.data.IsAnomalyFree}
  {ψ : anomalyFreeModularPresentation.{0}.Model V.toSymMonBicat}
  (T : SentenceTransport Z (modelOfData.{1, 1, 1, 0} I.data hI) ψ)

/-- The equivalence at the union of `n` circles. -/
def circlesApp (n : ℕ) : V.imageObj Z (TuraevViro.circles n) ⟶
    Pieces.wordCat V ψ.obj (Surfaces.circlesWord n) :=
  eqToHom (congrArg (V.imageObj Z) (evalWord_circlesWord n).symm) ≫
    transportMap T (Surfaces.circlesWord n)

/-- The equivalence at one circle. -/
abbrev circleApp : V.imageObj Z TuraevViro.circleObj ⟶ modelCat ψ PUnit.unit :=
  transportMap T (.of PUnit.unit)

/-- **Colours are pure tensors.** -/
theorem nonempty_circlesApp_colouring :
    ∀ (n : ℕ) (x : Fin n → (V.imageObj Z TuraevViro.circleObj).carrier),
      Nonempty ((circlesApp T n).functor.obj ((circleProduct Z n).obj x) ≅
        pureWord (modelCat ψ) n fun j => (circleApp T).functor.obj (x j))
  | 0, _ => T.nonempty_app_unit.map fun i => appIso i V.unitObj
  | n + 1, x => by
    obtain ⟨i⟩ := nonempty_circlesApp_colouring n fun j => x j.succ
    exact (nonempty_app_tensor_pure T (.of PUnit.unit) (Surfaces.circlesWord n)
      (evalWord_circlesWord n) (x 0) ((circleProduct Z n).obj fun j => x j.succ)).map
      fun j => j ≪≫ V.pureIso (C := modelCat ψ PUnit.unit)
        (D := Pieces.wordCat V ψ.obj (Surfaces.circlesWord n)) (Iso.refl _) i

end Circles

end ShortProofs.TuraevViroExtended

end
