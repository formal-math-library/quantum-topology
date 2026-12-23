import Canon.PrTensor.Presentation
import Canon.PrTensor.Presentation.Proofs.Model.Bridge.SpanLift
import Canon.PrTensor.Presentation.Proofs.Model.Bridge.StrictLift

/-!
# Functorial families of witnesses from strict cells

Let the legs of a span of fold Segal spaces restrict, along a map from a multisimplicial space
of strict witnesses, to three maps of strict cells, and let the first two legs form a pair
span. Strict witnesses, morphisms between them and cells between these, all with given faces,
give one family of witnesses in three dimensions whose images are the arrows of the faces; it
respects composites and identities wherever these arrows do.

## Main results

* `BraidedDualizability.TensModel.exists_strictFamily`: the family.
-/

universe v

noncomputable section

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (Hom mapCell₁ mapCell₂ cell)
open PrTensor (TensPresentation)
open TensorCat (IsCompositeArrow)
open TensorCat.TCPresentation (homSpaceArrow IsInvertibleArrow IsCommutingSquare)
open BraidedDualizability.Reading (IsPairSpan)

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

variable {Z P A₁ A₂ A₃ V₁ V₂ V₃ : NUpleSimplicialSpace.{v} 2}

/-- Squares in a space of arrows go to squares in the space of all arrows. -/
theorem exists_squares_arrow {P V : NUpleSimplicialSpace.{v} 2} (π : P ⟶ V)
    (hV : IsCompleteNFoldSegal V) {t t' : P.Obj} {x x' : V.Obj} (hx : objMap π t = x)
    (hx' : objMap π t' = x') {T : Type*} {S : T → T → Type*} (F : T → (V.homSpace x x').Obj)
    (Fm : ∀ {τ τ' : T}, S τ τ' → ((V.homSpace x x').homSpace (F τ) (F τ')).Obj)
    (w : T → (P.homSpace t t').Obj)
    (u : ∀ {τ τ' : T}, S τ τ' → ((P.homSpace t t').homSpace (w τ) (w τ')).Obj)
    (a : ∀ τ, ((V.homSpace x x').homSpace (objMap (homSpaceMapOfEq π hx hx') (w τ)) (F τ)).Obj)
    (ha : ∀ τ, IsInvertibleArrow _ (a τ))
    (hsq : ∀ {τ τ' : T} (s : S τ τ'), IsCommutingSquare _
      (objMap (homSpaceMap (homSpaceMapOfEq π hx hx') (w τ) (w τ')) (u s)) (a τ') (a τ) (Fm s)) :
    ∃ a' : ∀ τ, ((V.curry _⦋1⦌).homSpace
        (objMap (homSpaceArrow P t t' ≫ (curryMap π).app (op ⦋1⦌)) (w τ))
          (objMap (homSpaceArrow V x x') (F τ))).Obj,
      (∀ τ, IsInvertibleArrow _ (a' τ)) ∧ ∀ {τ τ' : T} (s : S τ τ'), IsCommutingSquare _
        (objMap (homSpaceMap (homSpaceArrow P t t' ≫ (curryMap π).app (op ⦋1⦌)) (w τ) (w τ')) (u s))
          (a' τ') (a' τ) (objMap (homSpaceMap (homSpaceArrow V x x') (F τ) (F τ')) (Fm s)) :=
  exists_squares_map (homSpaceArrow V x x')
    (isCompleteNFoldSegal_curry_obj hV ⦋1⦌) _
    (homSpaceMapOfEq_comp_homSpaceArrow π hx hx') F Fm w u a ha hsq

-- The statement names iterated spaces of arrows in three dimensions, costly to elaborate.
set_option maxHeartbeats 600000 in
/-- Strict witnesses, morphisms and cells with given faces give a family of witnesses in three
dimensions, functorial wherever the arrows of the faces are. -/
theorem exists_strictFamily (p : Z ⟶ P) (π₁ : P ⟶ V₁) (π₂ : P ⟶ V₂) (π₃ : P ⟶ V₃)
    (f₁ : Z ⟶ A₁) (f₂ : Z ⟶ A₂) (f₃ : Z ⟶ A₃) (ψ₁ : A₁ ⟶ V₁) (ψ₂ : A₂ ⟶ V₂) (ψ₃ : A₃ ⟶ V₃)
    (e₁ : p ≫ π₁ = f₁ ≫ ψ₁) (e₂ : p ≫ π₂ = f₂ ≫ ψ₂) (e₃ : p ≫ π₃ = f₃ ≫ ψ₃)
    (hP : IsPairSpan π₁ π₂) (hV₁ : IsCompleteNFoldSegal V₁) (hV₂ : IsCompleteNFoldSegal V₂)
    (hV₃ : IsCompleteNFoldSegal V₃) {T : Type*} (z : T → Z.Obj) (a₁ : T → A₁.Obj)
    (a₂ : T → A₂.Obj) (a₃ : T → A₃.Obj) (hz₁ : ∀ τ, objMap f₁ (z τ) = a₁ τ)
    (hz₂ : ∀ τ, objMap f₂ (z τ) = a₂ τ) (hz₃ : ∀ τ, objMap f₃ (z τ) = a₃ τ)
    {S J : T → T → Type*} (toS : ∀ {τ τ' : T}, J τ τ' → S τ τ')
    (rep : ∀ {τ τ' : T}, S τ τ' → J τ τ') (hrep : ∀ {τ τ' : T} (s : S τ τ'), toS (rep s) = s)
    (F₁ : ∀ {τ τ' : T}, S τ τ' → (Hom (a₁ τ) (a₁ τ')).Object)
    (F₂ : ∀ {τ τ' : T}, S τ τ' → (Hom (a₂ τ) (a₂ τ')).Object)
    (F₃ : ∀ {τ τ' : T}, S τ τ' → (Hom (a₃ τ) (a₃ τ')).Object)
    (v : ∀ {τ τ' : T}, J τ τ' → (Hom (z τ) (z τ')).Object)
    (hv : ∀ {τ τ' : T} (j : J τ τ'), mapCell₁ f₁ (v j).1 = (F₁ (toS j)).1 ∧
      mapCell₁ f₂ (v j).1 = (F₂ (toS j)).1 ∧ mapCell₁ f₃ (v j).1 = (F₃ (toS j)).1)
    {R : ∀ {τ τ' : T}, J τ τ' → J τ τ' → Type*}
    (η₁ : ∀ {τ τ' : T} {i j : J τ τ'}, R i j → (Hom (F₁ (toS i)) (F₁ (toS j))).Object)
    (η₂ : ∀ {τ τ' : T} {i j : J τ τ'}, R i j → (Hom (F₂ (toS i)) (F₂ (toS j))).Object)
    (η₃ : ∀ {τ τ' : T} {i j : J τ τ'}, R i j → (Hom (F₃ (toS i)) (F₃ (toS j))).Object)
    (hη : ∀ {τ τ' : T} {i j : J τ τ'} (σ : R i j), ∃ w : (Hom (v i) (v j)).Object,
      mapCell₂ f₁ (cell w) = cell (η₁ σ) ∧ mapCell₂ f₂ (cell w) = cell (η₂ σ) ∧
        mapCell₂ f₃ (cell w) = cell (η₃ σ)) :
    ∃ (t : T → P.Obj) (u : ∀ {τ τ' : T}, S τ τ' → (P.homSpace (t τ) (t τ')).Obj),
      TensPresentation.IsSpanFamily π₁ π₂ π₃
        (fun τ => (objMap ψ₁ (a₁ τ), objMap ψ₂ (a₂ τ), objMap ψ₃ (a₃ τ)))
        (fun s => (objMap (homToMap ψ₁ _ _) (F₁ s), objMap (homToMap ψ₂ _ _) (F₂ s),
          objMap (homToMap ψ₃ _ _) (F₃ s))) t u ∧
      (∀ {τ τ' τ'' : T} (s : S τ τ') (s' : S τ' τ'') (s'' : S τ τ''),
        hoCat.homMk (objMap (homToMap ψ₁ _ _) (F₁ s)) ≫
            hoCat.homMk (objMap (homToMap ψ₁ _ _) (F₁ s')) =
          hoCat.homMk (objMap (homToMap ψ₁ _ _) (F₁ s'')) →
        hoCat.homMk (objMap (homToMap ψ₂ _ _) (F₂ s)) ≫
            hoCat.homMk (objMap (homToMap ψ₂ _ _) (F₂ s')) =
          hoCat.homMk (objMap (homToMap ψ₂ _ _) (F₂ s'')) →
        IsCompositeArrow P (u s) (u s') (u s'')) ∧
      (∀ {τ : T} (s : S τ τ), hoCat.homMk (objMap (homToMap ψ₁ _ _) (F₁ s)) = 𝟙 _ →
        hoCat.homMk (objMap (homToMap ψ₂ _ _) (F₂ s)) = 𝟙 _ →
          IsEquivalentObj _ (u s) (P.idHom (t τ))) ∧
      ∀ τ τ', ∃ w : ∀ {i j : J τ τ'},
          R i j → ((P.homSpace (t τ) (t τ')).homSpace (u (toS i)) (u (toS j))).Obj,
        TensPresentation.IsSpanFamily
          (homSpaceArrow _ (t τ) (t τ') ≫ (curryMap π₁).app (op ⦋1⦌))
          (homSpaceArrow _ (t τ) (t τ') ≫ (curryMap π₂).app (op ⦋1⦌))
          (homSpaceArrow _ (t τ) (t τ') ≫ (curryMap π₃).app (op ⦋1⦌))
          (T := J τ τ') (S := fun i j => R i j)
          (fun j => (objMap (homSpaceArrow _ (objMap ψ₁ (a₁ τ)) (objMap ψ₁ (a₁ τ')))
              (objMap (homToMap ψ₁ _ _) (F₁ (toS j))),
            objMap (homSpaceArrow _ (objMap ψ₂ (a₂ τ)) (objMap ψ₂ (a₂ τ')))
              (objMap (homToMap ψ₂ _ _) (F₂ (toS j))),
            objMap (homSpaceArrow _ (objMap ψ₃ (a₃ τ)) (objMap ψ₃ (a₃ τ')))
              (objMap (homToMap ψ₃ _ _) (F₃ (toS j)))))
          (fun σ => (objMap (homSpaceMap (homSpaceArrow _ (objMap ψ₁ (a₁ τ)) (objMap ψ₁ (a₁ τ')))
              _ _) (objMap (homToMap (homToMap ψ₁ _ _) _ _) (η₁ σ)),
            objMap (homSpaceMap (homSpaceArrow _ (objMap ψ₂ (a₂ τ)) (objMap ψ₂ (a₂ τ'))) _ _)
              (objMap (homToMap (homToMap ψ₂ _ _) _ _) (η₂ σ)),
            objMap (homSpaceMap (homSpaceArrow _ (objMap ψ₃ (a₃ τ)) (objMap ψ₃ (a₃ τ'))) _ _)
              (objMap (homToMap (homToMap ψ₃ _ _) _ _) (η₃ σ))))
          (fun j => u (toS j)) w ∧
        (∀ {i j l : J τ τ'} (σ : R i j) (σ' : R j l) (σ'' : R i l),
          hoCat.homMk (objMap (homToMap (homToMap ψ₁ _ _) _ _) (η₁ σ)) ≫
              hoCat.homMk (objMap (homToMap (homToMap ψ₁ _ _) _ _) (η₁ σ')) =
            hoCat.homMk (objMap (homToMap (homToMap ψ₁ _ _) _ _) (η₁ σ'')) →
          hoCat.homMk (objMap (homToMap (homToMap ψ₂ _ _) _ _) (η₂ σ)) ≫
              hoCat.homMk (objMap (homToMap (homToMap ψ₂ _ _) _ _) (η₂ σ')) =
            hoCat.homMk (objMap (homToMap (homToMap ψ₂ _ _) _ _) (η₂ σ'')) →
          IsCompositeArrow (P.homSpace (t τ) (t τ')) (w σ) (w σ') (w σ'')) ∧
        ∀ {j : J τ τ'} (σ : R j j),
          hoCat.homMk (objMap (homToMap (homToMap ψ₁ _ _) _ _) (η₁ σ)) = 𝟙 _ →
          hoCat.homMk (objMap (homToMap (homToMap ψ₂ _ _) _ _) (η₂ σ)) = 𝟙 _ →
            IsEquivalentObj _ (w σ) ((P.homSpace (t τ) (t τ')).idHom (u (toS j))) := by
  have x₁ : ∀ τ, objMap π₁ (objMap p (z τ)) = objMap ψ₁ (a₁ τ) := fun τ =>
    (congrArg (fun χ => objMap χ (z τ)) e₁).trans (congrArg (objMap ψ₁) (hz₁ τ))
  have x₂ : ∀ τ, objMap π₂ (objMap p (z τ)) = objMap ψ₂ (a₂ τ) := fun τ =>
    (congrArg (fun χ => objMap χ (z τ)) e₂).trans (congrArg (objMap ψ₂) (hz₂ τ))
  have x₃ : ∀ τ, objMap π₃ (objMap p (z τ)) = objMap ψ₃ (a₃ τ) := fun τ =>
    (congrArg (fun χ => objMap χ (z τ)) e₃).trans (congrArg (objMap ψ₃) (hz₃ τ))
  have y₁ : ∀ {τ τ'} (j : J τ τ'), objMap (homSpaceMapOfEq π₁ (x₁ τ) (x₁ τ'))
      (objMap (homToMap p _ _) (v j)) = objMap (homToMap ψ₁ _ _) (F₁ (toS j)) := fun {τ τ'} j =>
    objMap_homSpaceMapOfEq_homToMap p π₁ f₁ ψ₁ e₁ (hz₁ τ) (hz₁ τ') _ _ (v j) _ (hv j).1
  have y₂ : ∀ {τ τ'} (j : J τ τ'), objMap (homSpaceMapOfEq π₂ (x₂ τ) (x₂ τ'))
      (objMap (homToMap p _ _) (v j)) = objMap (homToMap ψ₂ _ _) (F₂ (toS j)) := fun {τ τ'} j =>
    objMap_homSpaceMapOfEq_homToMap p π₂ f₂ ψ₂ e₂ (hz₂ τ) (hz₂ τ') _ _ (v j) _ (hv j).2.1
  have y₃ : ∀ {τ τ'} (j : J τ τ'), objMap (homSpaceMapOfEq π₃ (x₃ τ) (x₃ τ'))
      (objMap (homToMap p _ _) (v j)) = objMap (homToMap ψ₃ _ _) (F₃ (toS j)) := fun {τ τ'} j =>
    objMap_homSpaceMapOfEq_homToMap p π₃ f₃ ψ₃ e₃ (hz₃ τ) (hz₃ τ') _ _ (v j) _ (hv j).2.2
  have z₁ : ∀ {τ τ'} (s : S τ τ'), objMap (homSpaceMapOfEq π₁ (x₁ τ) (x₁ τ'))
      (objMap (homToMap p _ _) (v (rep s))) = objMap (homToMap ψ₁ _ _) (F₁ s) := fun s =>
    (y₁ (rep s)).trans (congrArg (fun r => objMap (homToMap ψ₁ _ _) (F₁ r)) (hrep s))
  have z₂ : ∀ {τ τ'} (s : S τ τ'), objMap (homSpaceMapOfEq π₂ (x₂ τ) (x₂ τ'))
      (objMap (homToMap p _ _) (v (rep s))) = objMap (homToMap ψ₂ _ _) (F₂ s) := fun s =>
    (y₂ (rep s)).trans (congrArg (fun r => objMap (homToMap ψ₂ _ _) (F₂ r)) (hrep s))
  have z₃ : ∀ {τ τ'} (s : S τ τ'), objMap (homSpaceMapOfEq π₃ (x₃ τ) (x₃ τ'))
      (objMap (homToMap p _ _) (v (rep s))) = objMap (homToMap ψ₃ _ _) (F₃ s) := fun s =>
    (y₃ (rep s)).trans (congrArg (fun r => objMap (homToMap ψ₃ _ _) (F₃ r)) (hrep s))
  refine ⟨fun τ => objMap p (z τ), fun {τ τ'} s => objMap (homToMap p _ _) (v (rep s)), ?_,
    fun {τ τ' τ''} s s' s'' h₁ h₂ => ?_, fun {τ} s h₁ h₂ => ?_, fun τ τ' => ?_⟩
  · obtain ⟨a, ha, ha'⟩ := exists_squares_of_images hV₁ π₁ _ _ (fun τ => objMap p (z τ))
      x₁ _ fun s => isEquivalentObj_of_homMk_eq hV₁ (congrArg hoCat.homMk (z₁ s))
    obtain ⟨b, hb, hb'⟩ := exists_squares_of_images hV₂ π₂ _ _ (fun τ => objMap p (z τ))
      x₂ _ fun s => isEquivalentObj_of_homMk_eq hV₂ (congrArg hoCat.homMk (z₂ s))
    obtain ⟨c, hc, hc'⟩ := exists_squares_of_images hV₃ π₃ _ _ (fun τ => objMap p (z τ))
      x₃ _ fun s => isEquivalentObj_of_homMk_eq hV₃ (congrArg hoCat.homMk (z₃ s))
    exact ⟨a, b, c, fun τ => ⟨ha τ, hb τ, hc τ⟩, fun s => ⟨ha' s, hb' s, hc' s⟩⟩
  · exact isCompositeArrow_of_pair hP (x₁ τ) (x₁ τ') (x₁ τ'') (x₂ τ) (x₂ τ') (x₂ τ'')
      (by rw [z₁, z₁, z₁]; exact h₁) (by rw [z₂, z₂, z₂]; exact h₂)
  · exact isEquivalentObj_idHom_of_pair hP (x₁ τ) (x₂ τ)
      ((congrArg hoCat.homMk (z₁ s)).trans h₁) ((congrArg hoCat.homMk (z₂ s)).trans h₂)
  have hA := isCompleteNFoldSegal_homSpace hV₁ (objMap ψ₁ (a₁ τ)) (objMap ψ₁ (a₁ τ'))
  have hB := isCompleteNFoldSegal_homSpace hV₂ (objMap ψ₂ (a₂ τ)) (objMap ψ₂ (a₂ τ'))
  have hC := isCompleteNFoldSegal_homSpace hV₃ (objMap ψ₃ (a₃ τ)) (objMap ψ₃ (a₃ τ'))
  obtain ⟨w, ⟨a, b, c, hi, hw⟩, hcomp, hid⟩ := exists_functorial_lift
    (homSpaceMapOfEq π₁ (x₁ τ) (x₁ τ')) (homSpaceMapOfEq π₂ (x₂ τ) (x₂ τ'))
    (homSpaceMapOfEq π₃ (x₃ τ) (x₃ τ')) (isPairSpan_homSpaceMapOfEq hP _ _ _ _) hC
    (T := J τ τ') (S := fun i j => R i j)
    (fun j => (objMap (homToMap ψ₁ _ _) (F₁ (toS j)), objMap (homToMap ψ₂ _ _) (F₂ (toS j)),
      objMap (homToMap ψ₃ _ _) (F₃ (toS j))))
    (fun σ => (objMap (homToMap (homToMap ψ₁ _ _) _ _) (η₁ σ),
      objMap (homToMap (homToMap ψ₂ _ _) _ _) (η₂ σ),
      objMap (homToMap (homToMap ψ₃ _ _) _ _) (η₃ σ)))
    (fun j => objMap (homToMap p _ _) (v j)) y₁ y₂ y₃
    (fun {i j} σ => by
      obtain ⟨l, l₁, l₂, l₃⟩ := hη σ
      exact ⟨objMap (homToMap (homToMap p _ _) (v i) (v j)) l,
        isEquivalentObj_of_homMk_eq hA (congrArg hoCat.homMk
          (objMap_homSpaceMapOfEq_homToMap₂ p π₁ f₁ ψ₁ e₁ (hz₁ τ) (hz₁ τ') _ _ (hv i).1
            (hv j).1 (y₁ i) (y₁ j) l _ l₁)),
        isEquivalentObj_of_homMk_eq hB (congrArg hoCat.homMk
          (objMap_homSpaceMapOfEq_homToMap₂ p π₂ f₂ ψ₂ e₂ (hz₂ τ) (hz₂ τ') _ _ (hv i).2.1
            (hv j).2.1 (y₂ i) (y₂ j) l _ l₂)),
        isEquivalentObj_of_homMk_eq hC (congrArg hoCat.homMk
          (objMap_homSpaceMapOfEq_homToMap₂ p π₃ f₃ ψ₃ e₃ (hz₃ τ) (hz₃ τ') _ _ (hv i).2.2
            (hv j).2.2 (y₃ i) (y₃ j) l _ l₃))⟩)
    (fun j => objMap (homToMap p _ _) (v (rep (toS j)))) (fun j => z₁ (toS j))
    (fun j => z₂ (toS j))
  refine ⟨@w, ?_, fun {i j l} => hcomp, fun {j} => hid⟩
  obtain ⟨a', ha', hsa⟩ := exists_squares_arrow π₁ hV₁ (x₁ τ) (x₁ τ')
    (fun j => objMap (homToMap ψ₁ _ _) (F₁ (toS j)))
    (fun σ => objMap (homToMap (homToMap ψ₁ _ _) _ _) (η₁ σ)) _ @w a (fun j => (hi j).1)
    (fun σ => (hw σ).1)
  obtain ⟨b', hb', hsb⟩ := exists_squares_arrow π₂ hV₂ (x₂ τ) (x₂ τ')
    (fun j => objMap (homToMap ψ₂ _ _) (F₂ (toS j)))
    (fun σ => objMap (homToMap (homToMap ψ₂ _ _) _ _) (η₂ σ)) _ @w b (fun j => (hi j).2.1)
    (fun σ => (hw σ).2.1)
  obtain ⟨c', hc', hsc⟩ := exists_squares_arrow π₃ hV₃ (x₃ τ) (x₃ τ')
    (fun j => objMap (homToMap ψ₃ _ _) (F₃ (toS j)))
    (fun σ => objMap (homToMap (homToMap ψ₃ _ _) _ _) (η₃ σ)) _ @w c (fun j => (hi j).2.2)
    (fun σ => (hw σ).2.2)
  exact ⟨a', b', c', fun j => ⟨ha' j, hb' j, hc' j⟩, fun σ => ⟨hsa σ, hsb σ, hsc σ⟩⟩

end BraidedDualizability.TensModel

end
