import Canon.Other.Proofs.Category.Ribbon.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Pivotal
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationRibbon
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LeftDuality

/-!
# The values of coloured circles with kinks

An unknotted circle evaluates to the dimension of its colour, and with a kink of either sign to
the trace of the twist or of its inverse.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon.SlicedTangle

open RibbonCategory

universe v u w

variable {κ : Type w}

/-- A minimum with the colour `c` going up on the left. -/
def cupDiagram (c : κ) : SlicedTangle κ (NoCoupon κ) [] [(c, true), (c, false)] :=
  ofGenerator (.cup (c, true))

/-- A maximum with the colour `c` going up on the left. -/
def capDiagram (c : κ) : SlicedTangle κ (NoCoupon κ) [(c, true), (c, false)] [] :=
  ofGenerator (.cap (c, true))

/-- A circle on the colour `c`. -/
def circleDiagram (c : κ) : SlicedTangle κ (NoCoupon κ) [] [] :=
  (cupDiagram c).comp (capDiagram c)

/-- A strand with one kink, of writhe `+1` for `true` and `-1` for `false`. -/
def kinkDiagram (c : κ) (o : Bool) : SlicedTangle κ (NoCoupon κ) [(c, true)] [(c, true)] :=
  ⟨[⟨[(c, true)], .cup (c, true), []⟩, ⟨[], .crossing (c, true) (c, true) o, [(c, false)]⟩,
    ⟨[(c, true)], .cap (c, true), []⟩], ⟨rfl, rfl, rfl, rfl⟩⟩

/-- A circle with one kink. -/
def kinkCircleDiagram (c : κ) (o : Bool) : SlicedTangle κ (NoCoupon κ) [] [] :=
  ((cupDiagram c).comp ((kinkDiagram c o).whiskerRight [(c, false)])).comp (capDiagram c)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] (F : κ → C)

lemma eval_kinkDiagram_true (c : κ) :
    (kinkDiagram c true).eval F (noCouponMap F) = (twist (F c)).hom ▷ 𝟙_ C :=
  eval_curlDiagram (c, true)

lemma eval_kinkDiagram_false (c : κ) :
    (kinkDiagram c false).eval F (noCouponMap F) = (twist (F c)).inv ▷ 𝟙_ C := by
  change 𝟙 (endsObject F [(c, true)]) ≫
      Slice.eval F (noCouponMap F) ⟨[(c, true)], .cup (c, true), []⟩ ≫
      𝟙 (endsObject F [(c, true), (c, true), (c, false)]) ≫
        Slice.eval F (noCouponMap F) ⟨[], .crossing (c, true) (c, true) false, [(c, false)]⟩ ≫
      𝟙 (endsObject F [(c, true), (c, true), (c, false)]) ≫
        Slice.eval F (noCouponMap F) ⟨[(c, true)], .cap (c, true), []⟩ ≫
      𝟙 (endsObject F [(c, true)]) = _
  simp only [Slice.eval, padEnds, Generator.eval, crossingMap, cupMap, capMap,
    leftEvaluation_eq, Generator.src, Generator.tgt, TangleEnd.flip,
    List.nil_append, List.cons_append, tensorList_cons, tensorList_nil, tensorListAppendIso_cons,
    tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, endObject, signedObject, cond_true, cond_false]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 (F c) ⊗≫ F c ◁ η_ (F c) (F c)ᘁ ⊗≫ (β_ (F c) (F c)).inv ▷ (F c)ᘁ ⊗≫
          F c ◁ ((twist (F c)).inv ▷ (F c)ᘁ ≫ (β_ (F c)ᘁ (F c)).inv ≫ ε_ (F c) (F c)ᘁ) ⊗≫
            𝟙 (F c)) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [curl_right_inv]; monoidal

lemma catTrace_eq_leftEvaluation {X : C} (f : X ⟶ X) :
    catTrace f = η_ X Xᘁ ≫ f ▷ Xᘁ ≫ leftEvaluation X := by
  simp [catTrace, leftQuantumTrace, leftEvaluation, PivotalCategory.pivotalIso,
    RibbonCategory.pivotalIso, drinfeldMorphism_whiskerRight_comp_evaluation]

lemma eval_cupDiagram (c : κ) :
    (cupDiagram c).eval F (noCouponMap F) = η_ (F c) (F c)ᘁ ≫ F c ◁ (ρ_ (F c)ᘁ).inv :=
  eval_ofGenerator F _ _

lemma eval_capDiagram (c : κ) :
    (capDiagram c).eval F (noCouponMap F) = F c ◁ (ρ_ (F c)ᘁ).hom ≫ leftEvaluation (F c) :=
  eval_ofGenerator F _ _

/-- An unknotted circle evaluates to the dimension of its colour. -/
theorem eval_circleDiagram (c : κ) :
    (circleDiagram c).eval F (noCouponMap F) = catDim (F c) := by
  rw [circleDiagram, eval_comp, eval_cupDiagram, eval_capDiagram, ← catTrace_id,
    catTrace_eq_leftEvaluation, id_whiskerRight, Category.id_comp]
  exact (Category.assoc _ _ _).trans (congrArg (η_ (F c) (F c)ᘁ ≫ ·)
    ((whiskerLeft_inv_hom_assoc (F c) (ρ_ (F c)ᘁ) (leftEvaluation (F c)))))

lemma eval_closed_strand (c : κ)
    (d : SlicedTangle κ (NoCoupon κ) [(c, true)] [(c, true)]) (f : F c ⟶ F c)
    (h : d.eval F (noCouponMap F) = f ▷ 𝟙_ C) :
    (((cupDiagram c).comp (d.whiskerRight [(c, false)])).comp (capDiagram c)).eval F
      (noCouponMap F) = catTrace f := by
  have p : padRight F (d.eval F (noCouponMap F)) [(c, false)] =
      f ▷ endsObject F [(c, false)] := by
    rw [h]
    simp only [padRight, tensorListAppendIso_cons, tensorListAppendIso_nil,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv]
    change ((F c) ◁ (λ_ ((F c)ᘁ ⊗ 𝟙_ C)).inv ≫ (α_ (F c) (𝟙_ C) ((F c)ᘁ ⊗ 𝟙_ C)).inv) ≫
      (f ▷ 𝟙_ C) ▷ ((F c)ᘁ ⊗ 𝟙_ C) ≫ ((α_ (F c) (𝟙_ C) ((F c)ᘁ ⊗ 𝟙_ C)).hom ≫
        (F c) ◁ (λ_ ((F c)ᘁ ⊗ 𝟙_ C)).hom) = f ▷ ((F c)ᘁ ⊗ 𝟙_ C)
    monoidal
  rw [catTrace_eq_leftEvaluation]
  refine (eval_comp _ _ _ _).trans ?_
  refine (congrArg₂ (· ≫ ·) ((eval_comp _ _ _ _).trans
    (congrArg₂ (· ≫ ·) (eval_cupDiagram F c) ((eval_whiskerRight _ _ _ _).trans p)))
      (eval_capDiagram F c)).trans ?_
  change ((η_ (F c) (F c)ᘁ ≫ F c ◁ (ρ_ (F c)ᘁ).inv) ≫ f ▷ ((F c)ᘁ ⊗ 𝟙_ C)) ≫
    F c ◁ (ρ_ (F c)ᘁ).hom ≫ leftEvaluation (F c) = _
  rw [Category.assoc, Category.assoc, whisker_exchange_assoc]
  simp

/-- A circle with a positive kink evaluates to the trace of the twist. -/
theorem eval_kinkCircleDiagram_true (c : κ) :
    (kinkCircleDiagram c true).eval F (noCouponMap F) = catTrace (twist (F c)).hom :=
  eval_closed_strand F c _ _ (eval_kinkDiagram_true F c)

/-- A circle with a negative kink evaluates to the trace of the inverse twist. -/
theorem eval_kinkCircleDiagram_false (c : κ) :
    (kinkCircleDiagram c false).eval F (noCouponMap F) = catTrace (twist (F c)).inv :=
  eval_closed_strand F c _ _ (eval_kinkDiagram_false F c)

end Canon.SlicedTangle
