/-
Tests for the small sliced diagrams.
-/
import Canon.Published3.Tangle.StandardDiagrams
import Canon.Published3.Tangle.Evaluation
import Canon.Published3.Tangle.ForgetDirections
import Canon.Published3.Tangle.Writhe.Sanity
import Canon.Diagram.BottomTangleLinkingMatrix
import Canon.Diagram.Sliced.Sanity
import Canon.Lemmas.ModifiedTrace.BraidClosure
import Canon.Lemmas.ModifiedTrace.Ribbon
import Canon.Lemmas.Pivotal.Ribbon

/-!
# Tests for the small sliced diagrams

* Without colours and directions these are the standard sliced diagrams of the library, which draw
  the standard diagrams of the unknot and of the Hopf link.
* Writhes: `1` and `-1` for the curls, `2` and `-2` for the Hopf links, `0` for trivial diagrams.
* Values in a ribbon category: the dimension for the circle, the twist for the positive curl, its
  inverse for the negative one, and an entry of the S-matrix for the Hopf link.
* The closure of a trivial bottom tangle with one component is the circle.
-/

namespace Published3.StandardDiagramsSanity

open CategoryTheory MonoidalCategory Diagram.Layered Diagram.Sliced SlicedTangle

universe u v w w'

variable {I : Type w} {K : Type w'} {bot top : K → List (TangleEnd I)}

/-! ### The underlying diagrams -/

section Underlying

variable [IsEmpty K]

/-- The circle is the round circle, a maximum above a minimum. -/
theorem forgetDirections_circle (a : TangleEnd I) :
    (circle a : SlicedTangle bot top [] []).forgetDirections = Example.circle :=
  rfl

/-- The positive curl is the loop of the first Turaev move. -/
theorem forgetDirections_curl (a : TangleEnd I) :
    (curl a true : SlicedTangle bot top [a] [a]).forgetDirections = Example.loop :=
  rfl

/-- The circle with a positive curl draws the standard diagram of the unknot with one positive
crossing. -/
theorem toPD_curledCircle (a : TangleEnd I) :
    (toPD (curledCircle a true : SlicedTangle bot top [] []).forgetDirections).Iso
      Diagram.Example.kink := by
  have h : (curledCircle a true : SlicedTangle bot top [] []).forgetDirections =
    Example.curl := rfl
  rw [h, toPD_curl.1]
  exact toPD_kink_iso

/-- The Hopf link draws the standard diagram of the Hopf link. -/
theorem toPD_hopfLink (a b : TangleEnd I) :
    (toPD (hopfLink a b true : SlicedTangle bot top [] []).forgetDirections).Iso
        Diagram.Example.hopf ∧
      toPD (hopfLink a b false : SlicedTangle bot top [] []).forgetDirections =
        Diagram.Example.hopf :=
  ⟨toPD_hopf_iso, toPD_hopfNeg⟩

/-- The trivial bottom tangles with up to three components are bottom tangles whose components are
neither linked nor framed. -/
theorem isBottomTangle_trivialBottom (i j k : I) :
    (IsBottomTangle (trivialBottom [i] : SlicedTangle bot top _ _).forgetDirections 1 ∧
      bottomTangleLinkingMatrix
        (trivialBottom [i] : SlicedTangle bot top _ _).forgetDirections 1 = 0) ∧
    (IsBottomTangle (trivialBottom [i, j] : SlicedTangle bot top _ _).forgetDirections 2 ∧
      bottomTangleLinkingMatrix
        (trivialBottom [i, j] : SlicedTangle bot top _ _).forgetDirections 2 = 0) ∧
    IsBottomTangle (trivialBottom [i, j, k] : SlicedTangle bot top _ _).forgetDirections 3 ∧
      bottomTangleLinkingMatrix
        (trivialBottom [i, j, k] : SlicedTangle bot top _ _).forgetDirections 3 = 0 := by
  have h1 : (trivialBottom [i] : SlicedTangle bot top _ _).forgetDirections = [[.max]] := rfl
  have h2 : (trivialBottom [i, j] : SlicedTangle bot top _ _).forgetDirections =
    [[.max], [.max, .id, .id]] := rfl
  have h3 : (trivialBottom [i, j, k] : SlicedTangle bot top _ _).forgetDirections =
    [[.max], [.max, .id, .id], [.max, .id, .id, .id, .id]] := rfl
  rw [h1, h2, h3]
  decide

end Underlying

/-- The trivial bottom tangle with one component, closed by a cup, is a circle. -/
theorem comp_trivialBottom (i : I) :
    (ofElementary (.cup (i, false)) : SlicedTangle bot top [] _).comp (trivialBottom [i]) =
      circle (i, false) :=
  rfl

/-! ### Writhes -/

/-- The writhe of a curl is `1` or `-1`, whichever way the strand runs, and so is the writhe of the
circle with this curl. -/
theorem writhe_curl (a : TangleEnd I) :
    (curl a true : SlicedTangle bot top [a] [a]).writhe = 1 ∧
      (curl a false : SlicedTangle bot top [a] [a]).writhe = -1 ∧
      (curledCircle a true : SlicedTangle bot top [] []).writhe = 1 ∧
      (curledCircle a false : SlicedTangle bot top [] []).writhe = -1 := by
  obtain ⟨i, _ | _⟩ := a <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- The writhe of the Hopf link is twice the linking number of its components: `1` if both strands
run upwards and the first one is over, `-1` if the crossings or the direction of one component are
changed. -/
theorem writhe_hopfLink (i j : I) :
    (hopfLink (i, true) (j, true) true : SlicedTangle bot top [] []).writhe = 2 * 1 ∧
      (hopfLink (i, true) (j, true) false : SlicedTangle bot top [] []).writhe = 2 * -1 ∧
      (hopfLink (i, true) (j, false) true : SlicedTangle bot top [] []).writhe = 2 * -1 :=
  ⟨rfl, rfl, rfl⟩

/-- Circles and trivial bottom tangles have no crossings. -/
theorem writhe_trivial (a : TangleEnd I) (c : List I) :
    (circle a : SlicedTangle bot top [] []).writhe = 0 ∧
      (trivialBottom c : SlicedTangle bot top (bottomEnds c) []).writhe = 0 := by
  refine ⟨rfl, ?_⟩
  induction c with
  | nil => rfl
  | cons i c ih => exact (WritheSanity.writhe_tensor _ _).trans (congrArg (0 + ·) ih)

/-! ### Values in a ribbon category -/

section Ribbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) (F : I → C)
  (G : ∀ k, endsObject F (bot k) ⟶ endsObject F (top k))

/-- The value of a strand with a curl is the right partial trace of the value of its crossing. -/
theorem evaluation_curl (i : I) (positive : Bool) :
    (curl (i, true) positive : SlicedTangle bot top _ _).evaluation θ F G =
      ModifiedTrace.rightPartialTrace θ (F i)
        (if positive then (β_ (F i) (F i)).hom else (β_ (F i) (F i)).inv) ▷ 𝟙_ C := by
  let R := endsObject F [(i, true), (i, true), (i, false)]
  let c := if positive then (β_ (F i) (F i)).hom else (β_ (F i) (F i)).inv
  let cup : endsObject F [(i, true)] ⟶ R :=
    endsWhisker F (s := []) (t := [(i, true), (i, false)]) [(i, true)] []
      (η_ (F i) (F i)ᘁ ≫ (endsObjectPair F (i, true) (i, false)).inv)
  let cross : R ⟶ R :=
    endsWhisker F (s := [(i, true), (i, true)]) (t := [(i, true), (i, true)]) [] [(i, false)]
      ((endsObjectPair F (i, true) (i, true)).hom ≫ c ≫ (endsObjectPair F (i, true) (i, true)).inv)
  let cap : R ⟶ endsObject F [(i, true)] :=
    endsWhisker F (s := [(i, true), (i, false)]) (t := []) [(i, true)] []
      ((endsObjectPair F (i, true) (i, false)).hom ≫ ModifiedTrace.twistedEvaluation θ (F i))
  have h : (curl (i, true) positive : SlicedTangle bot top _ _).evaluation θ F G =
      𝟙 _ ≫ cup ≫ 𝟙 _ ≫ cross ≫ 𝟙 _ ≫ cap ≫ 𝟙 _ := by cases positive <;> rfl
  rw [h]
  simp only [Category.id_comp, Category.comp_id]
  dsimp [R, cup, cross, cap, endsWhisker, endsObjectAppend, endsObjectPair, endsObject,
    TangleEnd.toObject, RibbonDiagramB.signedObj, ModifiedTrace.rightPartialTrace]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  monoidal

/-- **The positive curl is the twist.** -/
theorem evaluation_curl_true (i : I) :
    (curl (i, true) true : SlicedTangle bot top _ _).evaluation θ F G =
      θ.hom.app (F i) ▷ 𝟙_ C := by
  rw [evaluation_curl, if_pos rfl, ModifiedTrace.rightPartialTrace_braiding]

/-- **The negative curl is the inverse of the twist**, in a ribbon category. -/
theorem evaluation_curl_false (hθ : TensorCat.IsRibbon θ) (i : I) :
    (curl (i, true) false : SlicedTangle bot top _ _).evaluation θ F G =
      θ.inv.app (F i) ▷ 𝟙_ C := by
  rw [evaluation_curl, if_neg (by decide), ModifiedTrace.rightPartialTrace_braiding_inv hθ]

/-- **The circle is the dimension** of its colour. -/
theorem evaluation_circle (i : I) :
    (circle (i, true) : SlicedTangle bot top _ _).evaluation θ F G =
      TensorCat.ribbonDim θ (F i) := by
  let R := endsObject F [(i, true), (i, false)]
  let cup : endsObject F ([] : List (TangleEnd I)) ⟶ R :=
    endsWhisker F (s := []) (t := [(i, true), (i, false)]) [] []
      (η_ (F i) (F i)ᘁ ≫ (endsObjectPair F (i, true) (i, false)).inv)
  let cap : R ⟶ endsObject F ([] : List (TangleEnd I)) :=
    endsWhisker F (s := [(i, true), (i, false)]) (t := []) [] []
      ((endsObjectPair F (i, true) (i, false)).hom ≫ ModifiedTrace.twistedEvaluation θ (F i))
  have h : (circle (i, true) : SlicedTangle bot top _ _).evaluation θ F G =
      𝟙 _ ≫ cup ≫ 𝟙 _ ≫ cap ≫ 𝟙 _ := rfl
  rw [h, TensorCat.ribbonDim, TensorCat.ribbonTrace_eq_braiding_comp_evaluation]
  dsimp [R, cup, cap, endsWhisker, endsObjectAppend, endsObjectPair, endsObject,
    TangleEnd.toObject, RibbonDiagramB.signedObj, ModifiedTrace.twistedEvaluation]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  monoidal

/-- **The Hopf link is the S-matrix**: with the colours `V` and `W` it has the value `s_{V,W}`. -/
theorem evaluation_hopfLink (hθ : TensorCat.IsTwist θ) (i j : I) :
    (hopfLink (i, true) (j, true) true : SlicedTangle bot top _ _).evaluation θ F G =
      TensorCat.sPairing θ (F i) (F j) := by
  let R := endsObject F [(i, true), (i, false)]
  let S := endsObject F [(i, true), (j, true), (j, false), (i, false)]
  let S' := endsObject F [(j, true), (i, true), (j, false), (i, false)]
  let cup : endsObject F ([] : List (TangleEnd I)) ⟶ R :=
    endsWhisker F (s := []) (t := [(i, true), (i, false)]) [] []
      (η_ (F i) (F i)ᘁ ≫ (endsObjectPair F (i, true) (i, false)).inv)
  let cup' : R ⟶ S :=
    endsWhisker F (s := []) (t := [(j, true), (j, false)]) [(i, true)] [(i, false)]
      (η_ (F j) (F j)ᘁ ≫ (endsObjectPair F (j, true) (j, false)).inv)
  let cross : S ⟶ S' :=
    endsWhisker F (s := [(i, true), (j, true)]) (t := [(j, true), (i, true)]) []
      [(j, false), (i, false)] ((endsObjectPair F (i, true) (j, true)).hom ≫
        (β_ (F i) (F j)).hom ≫ (endsObjectPair F (j, true) (i, true)).inv)
  let cross' : S' ⟶ S :=
    endsWhisker F (s := [(j, true), (i, true)]) (t := [(i, true), (j, true)]) []
      [(j, false), (i, false)] ((endsObjectPair F (j, true) (i, true)).hom ≫
        (β_ (F j) (F i)).hom ≫ (endsObjectPair F (i, true) (j, true)).inv)
  let cap' : S ⟶ R :=
    endsWhisker F (s := [(j, true), (j, false)]) (t := []) [(i, true)] [(i, false)]
      ((endsObjectPair F (j, true) (j, false)).hom ≫ ModifiedTrace.twistedEvaluation θ (F j))
  let cap : R ⟶ endsObject F ([] : List (TangleEnd I)) :=
    endsWhisker F (s := [(i, true), (i, false)]) (t := []) [] []
      ((endsObjectPair F (i, true) (i, false)).hom ≫ ModifiedTrace.twistedEvaluation θ (F i))
  have h : (hopfLink (i, true) (j, true) true : SlicedTangle bot top _ _).evaluation θ F G =
      𝟙 _ ≫ cup ≫ 𝟙 _ ≫ cup' ≫ 𝟙 _ ≫ cross ≫ 𝟙 _ ≫ cross' ≫ 𝟙 _ ≫ cap' ≫ 𝟙 _ ≫ cap ≫ 𝟙 _ := rfl
  rw [h, TensorCat.sPairing, TensorCat.ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ,
    TensorCat.ribbonTrace_eq_braiding_comp_evaluation]
  change _ = η_ (F i) (F i)ᘁ ≫ (ModifiedTrace.rightPartialTrace θ (F j)
    ((β_ (F i) (F j)).hom ≫ (β_ (F j) (F i)).hom) ≫ θ.hom.app (F i)) ▷ (F i)ᘁ ≫
      (β_ (F i) (F i)ᘁ).hom ≫ ε_ (F i) (F i)ᘁ
  dsimp [R, S, S', cup, cup', cross, cross', cap', cap, endsWhisker, endsObjectAppend,
    endsObjectPair, endsObject, TangleEnd.toObject, RibbonDiagramB.signedObj,
    ModifiedTrace.rightPartialTrace, ModifiedTrace.twistedEvaluation]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  monoidal

end Ribbon

end Published3.StandardDiagramsSanity
