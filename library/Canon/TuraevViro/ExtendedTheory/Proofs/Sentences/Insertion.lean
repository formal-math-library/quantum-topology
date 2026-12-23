/-
An insertion system from a piece and insertions along the circles.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.InsertionPieces
import Canon.TuraevViro.ExtendedTheory.Proofs.Sentences.Whiskering

/-!
# Insertion systems from pieces

Let morphisms into the values of `h` give states of a triangulated piece of `h`, naturally in the
outer colours and bijectively at a family of middle colours, whose duals are on its inner discs.
When every glued surface arises by an insertion from the disjoint union of the piece with the
given surface, these insertions at the evaluations of the middle colours form an insertion
system.

## Main definitions

* `ShortProofs.TuraevViroExtended.evalPairing`: the evaluations of colours.
* `ShortProofs.TuraevViroExtended.pieceInsertion`: the rule of a piece and an insertion.
* `ShortProofs.TuraevViroExtended.insertionSystemOfPiece`: **the insertion system.**
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat TuraevViro
open Supplements (circleProduct)
open TuraevViro.Excision (IsInsertion sumHom colourMap_id bijective_toModule_comp_equiv)
open ShortProofs.TuraevViro (IsDisjointUnion)
open scoped CategoryTheory.Prod TensorProduct DirectSum

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The evaluation of a colour against its dual, as a morphism of Mathlib's centre. -/
def evalPairing (x : DrinfeldCenter C) :
    ((xᘁ : DrinfeldCenter C) : Center C) ⊗ (x : Center C) ⟶ 𝟙_ (Center C) :=
  ε_ x xᘁ

variable (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) {m n : ℕ}
  {V : FinSemisimpleLinCat.DeligneSymMonBicat.{w, v, max u v} k}
  (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat)
  (h : TuraevViro.circles m ⟶ TuraevViro.circles n)
  (e : DrinfeldCenter C ≌ (V.imageObj Z TuraevViro.circleObj).carrier)
  {nR : ℕ} {KR : PreAbstractSimplicialComplex (Fin nR)} {PR : Set (Fin 3 → Fin nR)}
  {vR : Fin n ⊕ Fin m → Fin nR} (R : DiscClosure KR PR vR)

/-- The colours of a piece: those of the outer circles, the duals of those of the inner ones. -/
abbrev pieceColours (Y : Fin n → DrinfeldCenter C) (i : Fin m → DrinfeldCenter C) :
    Fin n ⊕ Fin m → Center C :=
  Sum.elim (fun j => (Y j : Center C)) fun q => (((i q)ᘁ : DrinfeldCenter C) : Center C)

variable (J : ∀ (Y : Fin n → DrinfeldCenter C) (i : Fin m → DrinfeldCenter C),
    ((circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶
        (middleMap Z h).functor.obj ((circleProduct Z m).obj fun j => e.functor.obj ((i j)ᘁ))) →ₗ[k]
      LinearMap.range (R.projector k (pieceColours Y i) ⟨r.1, r.2.1⟩))
  {n₀ nS nU : ℕ} {ι₀ : Type} {K₀ : PreAbstractSimplicialComplex (Fin n₀)}
  {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀}
  {KS : PreAbstractSimplicialComplex (Fin nS)} {PS : Set (Fin 3 → Fin nS)} {vS : Fin m → Fin nS}
  {KU : PreAbstractSimplicialComplex (Fin nU)} {PU : Set (Fin 3 → Fin nU)} {vU : Fin n → Fin nU}
  {U₀ : DiscClosure K₀ P₀ v₀} {S : DiscClosure KS PS vS} {U : DiscClosure KU PU vU}
  {i₁ : Fin nS → Fin n₀} {i₂ : Fin nR → Fin n₀} {j₁ : Fin m → ι₀} {j₂ : Fin n ⊕ Fin m → ι₀}
  {ins : ∀ Y : ι₀ → Center C, (∀ q, Y (j₂ (Sum.inr q)) ⊗ Y (j₁ q) ⟶ 𝟙_ (Center C)) →
    (U₀.space k Y →ₗ[k] U.space k (Y ∘ fun c => j₂ (Sum.inl c)))}
  (hI : IsInsertion.{t} k ⟨r.1, r.2.1⟩ U₀ U j₁ (fun q => j₂ (Sum.inr q))
    (fun c => j₂ (Sum.inl c)) ins)
  (hU : IsDisjointUnion U₀ S R i₁ i₂ j₁ j₂)

/-- The rule of a piece and an insertion: a morphism into the value of `h` and a state of the
surface give the insertion of the state of the piece at the evaluations. -/
def pieceInsertion (Y : Fin n → DrinfeldCenter C) (i : Fin m → DrinfeldCenter C) :
    ((circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶
        (middleMap Z h).functor.obj ((circleProduct Z m).obj fun j => e.functor.obj ((i j)ᘁ))) →ₗ[k]
      LinearMap.range (S.projector k (fun j => (i j : Center C)) ⟨r.1, r.2.1⟩) →ₗ[k]
        LinearMap.range (U.projector k (fun j => (Y j : Center C)) ⟨r.1, r.2.1⟩) :=
  (hI.insertPiece k ⟨r.1, r.2.1⟩ hU fun q => evalPairing (i q)).flip ∘ₗ J Y i

/-- The value of the rule. -/
theorem pieceInsertion_apply (Y : Fin n → DrinfeldCenter C) (i : Fin m → DrinfeldCenter C)
    (H : (circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶
      (middleMap Z h).functor.obj ((circleProduct Z m).obj fun j => e.functor.obj ((i j)ᘁ)))
    (a : LinearMap.range (S.projector k (fun j => (i j : Center C)) ⟨r.1, r.2.1⟩)) :
    pieceInsertion r Z h e R J hI hU Y i H a =
      hI.insertPiece k ⟨r.1, r.2.1⟩ hU (fun q => evalPairing (i q)) a (J Y i H) :=
  rfl

variable
  (hJ : ∀ (Y Y' : Fin n → DrinfeldCenter C) (i : Fin m → DrinfeldCenter C) (f : ∀ j, Y j ⟶ Y' j)
    (H : (circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶
      (middleMap Z h).functor.obj ((circleProduct Z m).obj fun j => e.functor.obj ((i j)ᘁ))),
    (J Y' i ((circleProduct Z n).map (fun j => e.functor.map ((f j)ᘁ)) ≫ H)).1 =
      R.colourMap k (sumHom (fun j => f j) fun q =>
        𝟙 (((i q)ᘁ : DrinfeldCenter C) : Center C)) (J Y i H).1)

include hJ in
/-- The rule is natural in the outer colours. -/
theorem pieceInsertion_natural (Y Y' : Fin n → DrinfeldCenter C) (i : Fin m → DrinfeldCenter C)
    (g : ∀ j, Y j ⟶ Y' j) (H : (circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶
      (middleMap Z h).functor.obj ((circleProduct Z m).obj fun j => e.functor.obj ((i j)ᘁ)))
    (a : LinearMap.range (S.projector k (fun j => (i j : Center C)) ⟨r.1, r.2.1⟩)) :
    (pieceInsertion r Z h e R J hI hU Y' i
        ((circleProduct Z n).map (fun j => e.functor.map ((g j)ᘁ)) ≫ H) a).1 =
      U.colourMap k (fun j => g j) (pieceInsertion r Z h e R J hI hU Y i H a).1 := by
  have hcomp := hJ Y Y' i g H
  rw [pieceInsertion_apply, pieceInsertion_apply]
  have hn := hI.insertPiece_natural k ⟨r.1, r.2.1⟩ hU (fun j => g j)
    (fun q => 𝟙 (i q : Center C)) (fun q => 𝟙 (((i q)ᘁ : DrinfeldCenter C) : Center C))
    (fun q => evalPairing (i q)) (fun q => evalPairing (i q))
    (fun q => (congrArg (· ≫ (evalPairing (i q)).f) (MonoidalCategory.id_tensorHom_id _ _)).trans
      (Category.id_comp _))
    (LinearMap.congr_fun (colourMap_id k S fun q => (i q : Center C)) a.1).symm hcomp
  convert hn.symm using 3

/-- The sums over the families of paired colours are the images of the operators. -/
theorem pieceInsertion_bijective {S' : Type t} [Finite S'] (z : S' → DrinfeldCenter C)
    (hglue : ∀ A B : C, Function.Bijective (tubeGlue k (fun x => (z x : Center C))
      (fun x => (((z x)ᘁ : DrinfeldCenter C) : Center C)) (fun x => (evalPairing (z x)).f) A B))
    [inst : DecidableEq (Fin m → S')] (Y : Fin n → DrinfeldCenter C)
    (hJb : ∀ l : Fin m → S', Function.Bijective (J Y fun q => z (l q))) :
    Function.Bijective (DirectSum.toModule k (Fin m → S')
      (LinearMap.range (U.projector k (fun j => (Y j : Center C)) ⟨r.1, r.2.1⟩))
      fun l => TensorProduct.lift (pieceInsertion r Z h e R J hI hU Y fun q => z (l q))) := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  let _ : DecidableEq (Fin m → S') := fun a b => Classical.propDecidable (a = b)
  let _ := Fintype.ofFinite (Fin m → S')
  have hbig := hI.bijective_sum_insertPiece k ⟨r.1, r.2.1⟩ hU (fun x => (z x : Center C))
    (fun x => (((z x)ᘁ : DrinfeldCenter C) : Center C)) (fun x => evalPairing (z x)) hglue
    fun j => (Y j : Center C)
  let E := fun l : Fin m → S' => (TensorProduct.congr (LinearEquiv.ofBijective _ (hJb l))
    (LinearEquiv.refl k (LinearMap.range (S.projector k (fun q => (z (l q) : Center C))
      ⟨r.1, r.2.1⟩)))).trans (TensorProduct.comm k _ _)
  exact bijective_toModule_comp_equiv hbig E fun l => TensorProduct.ext' fun _ _ => rfl

section System

variable {σ : Type*} (F : σ → ((BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles m))
  (T : ∀ o, SurfaceTriangulation false (F o) (markedPoint m))
  (G : ∀ o, SurfaceTriangulation false (F o ≫ h) (markedPoint n))
  {ι₁ : Type} {j₁' : Fin m → ι₁} {j₂' : Fin n ⊕ Fin m → ι₁} {nV : σ → ℕ}
  {KV : ∀ o, PreAbstractSimplicialComplex (Fin (nV o))} {PV : ∀ o, Set (Fin 3 → Fin (nV o))}
  {vV : ∀ o, ι₁ → Fin (nV o)} {W : ∀ o, DiscClosure (KV o) (PV o) (vV o)}
  {a₂ : ∀ o, Fin nR → Fin (nV o)}
  {insW : ∀ o (Y : ι₁ → Center C), (∀ q, Y (j₂' (Sum.inr q)) ⊗ Y (j₁' q) ⟶ 𝟙_ (Center C)) →
    ((W o).space k Y →ₗ[k] (G o).closure.space k (Y ∘ fun c => j₂' (Sum.inl c)))}
  (hIW : ∀ o, IsInsertion.{t} k ⟨r.1, r.2.1⟩ (W o) (G o).closure j₁' (fun q => j₂' (Sum.inr q))
    (fun c => j₂' (Sum.inl c)) (insW o))
  {S' : Type t} [Finite S'] [DecidableEq (Fin m → S')] (z : S' → DrinfeldCenter C)
  (hglue : ∀ A B : C, Function.Bijective (tubeGlue k (fun x => (z x : Center C))
    (fun x => (((z x)ᘁ : DrinfeldCenter C) : Center C)) (fun x => (evalPairing (z x)).f) A B))
  (hJb : ∀ (Y : Fin n → DrinfeldCenter C) (l : Fin m → S'),
    Function.Bijective (J Y fun q => z (l q)))

/-- **The insertion system of a piece:** the rules are the insertions at the evaluations, given
that the state sums of the whiskered classes follow the insertions of every state of the piece. -/
def insertionSystemOfPiece {a₁ : ∀ o, _ → Fin (nV o)}
    (hUW : ∀ o, IsDisjointUnion (W o) (T o).closure R (a₁ o) (a₂ o) j₁' j₂')
    (hsq : ∀ {o o' : σ} {η : F o ⟶ F o'} {X : TwoBordism (F o) (F o')},
      TwoBordism.Class.mk X = η →
      ∀ (K : CobordismTriangulation X (T o) (T o'))
        (U₁ : SurfaceTriangulation false (F o ≫ h) (markedPoint n)),
        U₁.IsChordFree → U₁.AgreeOnCircles (G o) →
        ∃ (X₀ : TwoBordism (F o ≫ h) (F o ≫ h)) (L : CobordismTriangulation X₀ U₁ (G o))
          (X₁ : TwoBordism (F o ≫ h) (F o' ≫ h)) (K₁ : CobordismTriangulation X₁ U₁ (G o')),
          TwoBordism.Class.mk X₀ = 𝟙 (F o ≫ h) ∧ TwoBordism.Class.mk X₁ = η ▷ h ∧
          ∀ (Y : Fin n → DrinfeldCenter C) (i : Fin m → DrinfeldCenter C) c a b x,
            K.relative.map k (fun j => (i j : Center C)) r D a.1 = b.1 →
            L.relative.map k (fun j => (Y j : Center C)) r D x =
              ((hIW o).insertPiece k ⟨r.1, r.2.1⟩ (hUW o) (Y := fun j => (Y j : Center C))
                (fun q => evalPairing (i q)) a c).1 →
            K₁.relative.map k (fun j => (Y j : Center C)) r D x =
              ((hIW o').insertPiece k ⟨r.1, r.2.1⟩ (hUW o') (Y := fun j => (Y j : Center C))
                (fun q => evalPairing (i q)) b c).1) :
    InsertionSystem r D Z h e F T fun (l : Fin m → S') q => z (l q) where
  surface := G
  insertion o Y i := pieceInsertion r Z h e R J (hIW o) (hUW o) Y i
  natural o Y Y' i g H a := pieceInsertion_natural r Z h e R J (hIW o) (hUW o) hJ Y Y' i g H a
  bijective o Y := pieceInsertion_bijective r Z h e R J (hIW o) (hUW o) z hglue Y (hJb Y)
  square {o o' η X} hX K U₁ hc ha := by
    obtain ⟨X₀, L, X₁, K₁, h₀, h₁, H⟩ := hsq hX K U₁ hc ha
    exact ⟨X₀, L, X₁, K₁, h₀, h₁, fun Y i v a b x => H Y i (J Y i v) a b x⟩

end System

end ShortProofs.TuraevViroExtended
