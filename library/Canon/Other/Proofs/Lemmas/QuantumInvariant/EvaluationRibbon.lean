import Canon.Other.Proofs.Category.Ribbon.Functor
import Canon.Other.Proofs.Knot.Tangle.DiagramRibbon
import Canon.Other.Proofs.Lemmas.Category.Ribbon
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Curls
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationBraiding

/-!
# Evaluation is a ribbon functor

Crossing bundles evaluate to braidings and the loop of a bundle to the twist, the latter by
balancing from the curl of one strand.
-/

open CategoryTheory MonoidalCategory ExactPairing Functor.LaxMonoidal

namespace Canon

universe v u w w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {κ : Type w} {F : κ → C}
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  {G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t)}

namespace SlicedTangle

open RibbonCategory

/-- The curl of writhe `+1` on one strand, opened to the right. -/
abbrev curlDiagram (a : TangleEnd κ) : SlicedTangle κ Coupon [a] [a] :=
  ⟨[⟨[a], .cup a, []⟩, ⟨[], .crossing a a true, [a.flip]⟩, ⟨[a], .cap a, []⟩],
    ⟨rfl, rfl, rfl, rfl⟩⟩

lemma eval_curlDiagram (a : TangleEnd κ) :
    (curlDiagram a).eval F G = (twist (endObject F a)).hom ▷ 𝟙_ C := by
  let : ExactPairing (endObject F a) (endObject F a.flip) := endPairing F a
  change 𝟙 (endsObject F [a]) ≫ Slice.eval F G ⟨[a], .cup a, []⟩ ≫
      𝟙 (endsObject F [a, a, a.flip]) ≫ Slice.eval F G ⟨[], .crossing a a true, [a.flip]⟩ ≫
      𝟙 (endsObject F [a, a, a.flip]) ≫ Slice.eval F G ⟨[a], .cap a, []⟩ ≫
      𝟙 (endsObject F [a]) = _
  simp only [Slice.eval, padEnds, Generator.eval, crossingMap, Generator.src, Generator.tgt,
    Slice.tgt, List.nil_append, List.cons_append,
    tensorList_cons, tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  erw [capMap_eq_twisted, cupMap_eq]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 (endObject F a) ⊗≫ endObject F a ◁ η_ (endObject F a) (endObject F a.flip) ⊗≫
          (β_ (endObject F a) (endObject F a)).hom ▷ endObject F a.flip ⊗≫
          endObject F a ◁ twistedPairing (ε_ (endObject F a) (endObject F a.flip)) ⊗≫
            𝟙 (endObject F a)) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [curl_right]; monoidal

/-- A negative curl evaluates to the inverse twist. -/
lemma eval_negativeCurl (a : TangleEnd κ) :
    evalPath F G (curlWord a false) (isPath_curlWord a false) =
      (twist (endObject F a)).inv ▷ 𝟙_ C := by
  let : ExactPairing (endObject F a) (endObject F a.flip) := endPairing F a
  change 𝟙 (endsObject F [a]) ≫ Slice.eval F G ⟨[a], .cup a, []⟩ ≫
      𝟙 (endsObject F [a, a, a.flip]) ≫
        Slice.eval F G ⟨[], .crossing a a false, [a.flip]⟩ ≫
      𝟙 (endsObject F [a, a, a.flip]) ≫ Slice.eval F G ⟨[a], .cap a, []⟩ ≫
      𝟙 (endsObject F [a]) = _
  simp only [Slice.eval, padEnds, Generator.eval, crossingMap, Generator.src, Generator.tgt,
    Slice.tgt, List.nil_append, List.cons_append,
    tensorList_cons, tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  erw [capMap_eq_twisted_inv, cupMap_eq]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 (endObject F a) ⊗≫ endObject F a ◁ η_ (endObject F a) (endObject F a.flip) ⊗≫
          (β_ (endObject F a) (endObject F a)).inv ▷ endObject F a.flip ⊗≫
          endObject F a ◁ ((twist (endObject F a)).inv ▷ endObject F a.flip ≫
            (β_ (endObject F a.flip) (endObject F a)).inv ≫
              ε_ (endObject F a) (endObject F a.flip)) ⊗≫
            𝟙 (endObject F a)) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [curl_right_inv]; monoidal

namespace DiagramCategory

variable (hG : RespectsCouponMoves F G)

lemma evaluation_map_braiding (X Y : DiagramCategory κ Coupon) :
    (evaluation hG).map (β_ X Y).hom =
      (tensorListAppendIso (endObject F) X.ends Y.ends).hom ≫
        (β_ (endsObject F X.ends) (endsObject F Y.ends)).hom ≫
          (tensorListAppendIso (endObject F) Y.ends X.ends).inv :=
  eval_crossingDiagram F G true X.ends Y.ends

lemma twistHom_singleton (a : TangleEnd κ) :
    twistHom (Coupon := Coupon) ⟨[a]⟩ = homMk (curlDiagram a) :=
  homMk_eq_of_wordIsotopic (wordIsotopic_twistWord_singleton a)

lemma twistHom_nil :
    twistHom (Coupon := Coupon) (⟨[]⟩ : DiagramCategory κ Coupon) = 𝟙 _ :=
  homMk_eq_of_slices rfl

lemma evaluation_map_twist : ∀ X : DiagramCategory κ Coupon,
    (evaluation hG).map (RibbonCategory.twist X).hom =
      (RibbonCategory.twist ((evaluation hG).obj X)).hom
  | ⟨[]⟩ => by
    change (evaluation hG).map (twistHom ⟨[]⟩) = (twist (𝟙_ C)).hom
    rw [twistHom_nil, (evaluation hG).map_id, twist_tensorUnit]
    rfl
  | ⟨a :: s⟩ => by
    have ha : (evaluation hG).map (twist (⟨[a]⟩ : DiagramCategory κ Coupon)).hom =
        (twist ((evaluation hG).obj ⟨[a]⟩)).hom := by
      change (evaluation hG).map (twistHom ⟨[a]⟩) = (twist (endObject F a ⊗ 𝟙_ C)).hom
      rw [twistHom_singleton]
      refine (eval_curlDiagram a).trans ?_
      rw [twist_tensor, twist_tensorUnit, braiding_tensorUnit_right, braiding_tensorUnit_left]
      simp
    have hs := evaluation_map_twist ⟨s⟩
    set X : DiagramCategory κ Coupon := ⟨[a]⟩
    set Y : DiagramCategory κ Coupon := ⟨s⟩
    change (evaluation hG).map (twist (X ⊗ Y)).hom = (twist ((evaluation hG).obj (X ⊗ Y))).hom
    rw [twist_tensor, Functor.map_comp, Functor.map_comp, Functor.Monoidal.map_tensor, ha, hs,
      evaluation_map_braiding hG X Y, evaluation_map_braiding hG Y X]
    have hμ : ∀ {A P Q : C} (μ : A ≅ P ⊗ Q),
        (twist A).hom = μ.hom ≫ (β_ P Q).hom ≫ (β_ Q P).hom ≫
          ((twist P).hom ⊗ₘ (twist Q).hom) ≫ μ.inv := by
      intro A P Q μ
      rw [← cancel_mono μ.hom, ← twist_naturality, twist_tensor]
      simp
    have k : ∀ {A B P Q : C} (μ : A ≅ P ⊗ Q) (ν : B ≅ Q ⊗ P) (b₁ : P ⊗ Q ⟶ Q ⊗ P)
        (b₂ : Q ⊗ P ⟶ P ⊗ Q) (f : P ⊗ Q ⟶ P ⊗ Q),
        (μ.hom ≫ b₁ ≫ ν.inv) ≫ (ν.hom ≫ b₂ ≫ μ.inv) ≫ μ.hom ≫ f ≫ μ.inv =
          μ.hom ≫ b₁ ≫ b₂ ≫ f ≫ μ.inv := by
      intros; simp
    exact (k (tensorListAppendIso (endObject F) X.ends Y.ends)
      (tensorListAppendIso (endObject F) Y.ends X.ends) _ _ _).trans
      (hμ (tensorListAppendIso (endObject F) X.ends Y.ends)).symm

/-- Evaluation is a ribbon functor. -/
lemma isRibbonFunctor_evaluation : IsRibbonFunctor (evaluation hG) where
  map_braiding X Y := by
    rw [evaluation_map_braiding]
    exact Iso.inv_hom_id_assoc _ _
  map_twist := evaluation_map_twist hG

end DiagramCategory

end SlicedTangle

end Canon
