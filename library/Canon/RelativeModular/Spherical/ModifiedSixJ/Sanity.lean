import Canon.Lemmas.FurtherTheory.ModifiedSixJ.CutIndependence
import Canon.Lemmas.FurtherTheory.RelativeModular.FourValentGraph
import Canon.Lemmas.FurtherTheory.RelativeModular.IntegerLines
import Canon.Lemmas.ModifiedTrace.Pairwise.RelativeSpherical
import Canon.Lemmas.ModifiedTrace.Pairwise.SixJInvariance
import Canon.Lemmas.PlaneMaps.Circle
import Canon.Lemmas.PlaneMaps.Deform.SphereMoves
import Canon.Lemmas.PlaneMaps.Moves
import Canon.Lemmas.TensorCat.PointedSymmetric
import Canon.Models.FurtherTheory.ModifiedSixJ.Misprints
import Canon.RelativeModular.Spherical.ModifiedSixJ
import Canon.RelativeModular.Spherical.Sanity

/-!
# Tests of cut graphs and modified 6j-symbols

* In the lines graded by the integers, with the signs as pivotal character: a circle cut open has
  the value of `d` at its colour whichever half is marked; circles of an odd and an even colour
  are different graphs, the two drawings of one circle are the same graph.
* Closing a cut graph of lines gives back the number of the graph. In any pivotal category a graph
  with one input and one output, closed and cut open at the closing arc, denotes what it denoted.
* A labelling of the tetrahedron is read backwards from the other vertex. Its ends at a vertex
  follow counterclockwise seen from outside; carrying the first leg round is linear, natural and of
  period three, so a symmetrised family is one vector at each vertex, and the 6j-symbol is linear in
  it. A flow with six non-zero values gives an example, whose 6j-symbol is computed.
* The tetrahedral graph cut open is, in any pivotal category, the composite that compares two
  bracketings of three objects; the symbol vanishes where the degrees at a vertex do not cancel.
* Relabelling composes as the rotations do; reversing an edge changes that edge alone and
  transports vectors by the pivotal isomorphism at the vertex to which the edge points.
* With one generic simple colour and arbitrary other ones every cut at such a colour gives the
  modified 6j-symbol, which keeps its symmetries.
* For basic data and vectors in the multiplicity modules the modified 6j-symbol of six indices is a
  number, with the published symmetries.
* Values: the modified 6j-symbols of quantum `sl(2)` at the sixth root of unity. The published table
  of these values, as we read it, differs from the formalised values in two places.
* Two circles are coloured by a class exactly when both colours lie in it; the colours of a graph
  are those of any of its drawings.
* An endomorphism `f` of `V ⊗ W` gives a graph with one four-valent vertex. Its cuts at `V` and at
  `W` are the two partial traces of `f`: so cut independence gives back the ambidexterity asked of
  a relative spherical category, and under the abundance hypotheses the two are equivalent.
* The moves are the isotopies. The figures of drawings lie in the sphere, and two drawings of a
  connected graph show the same graph exactly when a deformation of the sphere carries one figure to
  the other; they do so exactly when they have the same vertices, each with its ends in cyclic
  order, their edges and its vector.
* A drawing reaches the empty row only by highest points; it may have vertices of any valence, on
  either side of the point, or none. A graph is more than its evaluation: the number of vertices
  and the vector at a vertex are invariants, the choice of first edge at a vertex is not.
* Every edge has two ends, so the charges of the vertices of a graph add up to zero. A graph with a
  vertex at which the degrees do not cancel vanishes, wherever it is cut.
-/

namespace CategoryTheory.PivotalCategoryB.ModifiedSixJSanity

open MonoidalCategory StringDiagram RelativeModular RelativeModular.SphericalSanity
open TetrahedralLabelling FurtherTheory.FourValentGraph FurtherTheory.PublishedSixJ
open FurtherTheory.IntegerLines (Line line)

noncomputable section

universe w v u

/-- The pivotal character `n ↦ (-1) ^ n`. -/
abbrev sign (n : ℤ) : ℚˣ := (-1) ^ n

/-- The pivotal structure of the signs. -/
abbrev signPivotal : PivotalCategoryB Line :=
  TensorCat.Pointed.pivotalOfCharacter sign fun u v => zpow_add (-1 : ℚˣ) u v

/-- The dimension of a line for the signs. -/
abbrev signDim (x : Line) : ℚ := ((sign x.deg : ℚˣ) : ℚ)

attribute [local instance] signPivotal
attribute [local simp] TensorCat.Pointed.scalar_eqToHom

/-- The two partial traces for any pivotal character, on scalars. -/
theorem scalar_partialTrace (κ : ℤ → ℚˣ) (hκ : ∀ u v, κ (u + v) = κ u * κ v) (x y : Line)
    (f : x ⊗ y ⟶ x ⊗ y) :
    letI := TensorCat.Pointed.pivotalOfCharacter (b := TensorCat.trivialBicharacter ℤ ℚ) κ hκ
    TensorCat.Pointed.scalar (TensorCat.partialTracePlus pivotalNatIso f) =
        TensorCat.Pointed.scalar f * (κ y.deg : ℚ) ∧
      TensorCat.Pointed.scalar (TensorCat.partialTraceMinus pivotalNatIso f) =
        TensorCat.Pointed.scalar f * ((κ x.deg : ℚˣ)⁻¹ : ℚˣ) := by
  let _ := TensorCat.Pointed.pivotalOfCharacter (b := TensorCat.trivialBicharacter ℤ ℚ) κ hκ
  rw [partialTracePlus_eq_ptrRight, partialTraceMinus_eq_ptrLeft]
  simp [ptrRight, ptrLeft, Pivotal.rightPartialTrace, Pivotal.leftPartialTrace,
    leftDualPairing_evaluation, leftDualPairing_coevaluation, mul_comm]

/-- The lines are relative spherical with the multiples of the dimensions for the signs, which have
the law for all endomorphisms. -/
theorem isAmbidextrousSpherical_signDim (c : ℚ) (hc : c ≠ 0) :
    IsAmbidextrousSpherical ℚ degree {0} fun x => c * signDim x where
  toIsRelativeSpherical := by
    have h : (fun x : Line => c * signDim x) = fun V => c * (-1) ^ V.deg :=
      funext fun x => by simp [signDim, sign]
    rw [h]
    exact isRelativeSpherical_line c hc
  ambidextrous V W _ _ f a b ha hb := by
    obtain ⟨h₁, h₂⟩ := scalar_partialTrace sign (fun u v => zpow_add (-1 : ℚˣ) u v) V W f
    rw [ha, TensorCat.Pointed.scalar_smul, TensorCat.Pointed.scalar_id, smul_eq_mul, mul_one] at h₁
    rw [hb, TensorCat.Pointed.scalar_smul, TensorCat.Pointed.scalar_id, smul_eq_mul, mul_one] at h₂
    have hs : (sign V.deg)⁻¹ = sign V.deg := by simp [sign, ← inv_zpow]
    rw [h₁, h₂, hs]
    ring

/-- The lines of a degree outside `X` are generic simple. -/
theorem isGenericSimple_line {X : Set ℤ} {n : ℤ} (h : n ∉ X) :
    IsGenericSimple ℚ degree X (line n) :=
  (isGenericSimple_line_iff X n).2 h

/-- The generic lines: those of a degree other than zero. -/
abbrev generic : ObjectProperty Line := IsGenericSimple ℚ degree {0}

/-- The scalar of an endomorphism of a line. -/
theorem endScalar_line {X : Line} (f : X ⟶ X) :
    TensorCat.endScalar ℚ f = TensorCat.Pointed.scalar f :=
  (TensorCat.Pointed.isSimple X).endScalar_eq (TensorCat.Pointed.eq_scalar_smul_id f)

/-- An equality of lines has the scalar one. -/
theorem scalar_eqToIso {x y : Line} (h : x = y) :
    TensorCat.Pointed.scalar (eqToIso h).hom = 1 ∧
      TensorCat.Pointed.scalar (eqToIso h).inv = 1 := by
  subst h
  exact ⟨rfl, rfl⟩

/-- Two rows side by side are one row with the scalar one. -/
theorem scalar_rowAppend : ∀ a b : List Line,
    TensorCat.Pointed.scalar (rowAppend a b).hom = 1 ∧
      TensorCat.Pointed.scalar (rowAppend a b).inv = 1
  | [], _ => by simp [rowAppend]
  | [_], [] => by simp [rowAppend]
  | [_], _ :: _ => ⟨rfl, rfl⟩
  | x :: y :: a, b => by simp [rowAppend, scalar_rowAppend (y :: a) b]

/-! ### Circles -/

section Circle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A circle with the marked point on the half that runs up, the other half on its right. -/
def circleUp (x : C) : MarkedDrawing C where
  before := []
  edge := (x, true)
  after := [(x, false)]
  lower := cupRight (graphCoupons C) x true
  upper := capRight (graphCoupons C) x true

/-- A circle with the marked point on the half that runs up, the other half on its left. -/
def circleUpLeft (x : C) : MarkedDrawing C where
  before := [(x, false)]
  edge := (x, true)
  after := []
  lower := cupLeft (graphCoupons C) x true
  upper := capLeft (graphCoupons C) x true

/-- A circle with the marked point on the half that runs down, the other half on its left. -/
def circleDown (x : C) : MarkedDrawing C where
  before := [(x, true)]
  edge := (x, false)
  after := []
  lower := cupRight (graphCoupons C) x true
  upper := capRight (graphCoupons C) x true

variable [PivotalCategoryB C]

/-- The two drawings of one circle are the same graph. -/
theorem sameGraph_circle (x : C) : (circleUp x).SameGraph (circleUpLeft x) :=
  Quot.sound (Or.inr (Or.inr (Or.inr (Or.inr ⟨x, true, 𝟙 _,
    (congrArg (cupRight (graphCoupons C) x true ≫ ·) ((congrArg (· ≫ capRight _ x true)
      ((rightStrands [(x, !true)]).map_id _)).trans (Category.id_comp _))).symm,
    (congrArg (cupLeft (graphCoupons C) x true ≫ ·) ((congrArg (· ≫ capLeft _ x true)
      ((leftStrands [(x, !true)]).map_id _)).trans (Category.id_comp _))).symm⟩))))

/-- A drawing is a drawing of its own graph. -/
theorem sameGraph_refl (P : MarkedDrawing C) : P.SameGraph P :=
  rfl

section Closure

variable {x : C} {b : Bool}
  (d : drawingRow (graphCoupons C) [(x, b)] ⟶ drawingRow (graphCoupons C) [(x, b)])

/-- A drawing from one strand to itself closed on the right, marked where the closing arc leaves
it. -/
def closureRight : MarkedDrawing C where
  before := []
  edge := (x, b)
  after := [(x, !b)]
  lower := cupRight (graphCoupons C) x b ≫ (rightStrands [(x, !b)]).map d
  upper := capRight (graphCoupons C) x b

/-- The same closed on the left. -/
def closureLeft : MarkedDrawing C where
  before := [(x, !b)]
  edge := (x, b)
  after := []
  lower := cupLeft (graphCoupons C) x b ≫ (leftStrands [(x, !b)]).map d
  upper := capLeft (graphCoupons C) x b

/-- Property: the two closures of a graph with one input and one output are one graph on the
sphere, with either orientation of the open strand. -/
theorem sameGraph_closures : (closureRight d).SameGraph (closureLeft d) :=
  Quot.sound (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨x, b, d, Category.assoc _ _ _, Category.assoc _ _ _⟩))))

end Closure

section CutOpen

attribute [local instance] leftDualPairing

variable {x : C}
  (d : drawingRow (graphCoupons C) [(x, true)] ⟶ drawingRow (graphCoupons C) [(x, true)])

/-- Property: a graph with one input and one output, closed on the right and cut open again at the
closing arc, denotes what it denoted. -/
theorem cutEnd_closureRight : (closureRight d).cutEnd = (denote (graphCoupons C)).map d := by
  have hi : (closureRight d).rowIso = (λ_ (x ⊗ (xᘁ : C))).symm :=
    Iso.ext (show 𝟙 _ ≫ (λ_ _).inv ≫ 𝟙_ C ◁ 𝟙 _ = (λ_ _).inv by simp)
  have hl : (denote (graphCoupons C)).map (closureRight d).lower =
      η_ x (xᘁ : C) ≫ (show x ⟶ x from (denote (graphCoupons C)).map d) ▷ (xᘁ : C) := by
    dsimp only [closureRight]
    erw [Functor.map_comp, denote_map_rightStrands, denote_map_cupRight_true]
    change η_ x (xᘁ : C) ≫ (eqToHom rfl ≫ 𝟙 _) ≫
      (show x ⟶ x from (denote (graphCoupons C)).map d) ▷ (xᘁ : C) ≫ (𝟙 _ ≫ eqToHom rfl) = _
    simp
  dsimp only [MarkedDrawing.cutEnd]
  rw [hi, partialTraceMinus_eq_ptrLeft, partialTracePlus_eq_ptrRight]
  erw [ptrLeft_one]
  rw [hl, show (denote (graphCoupons C)).map (closureRight d).upper = _ from denote_capRight x]
  refine (congrArg (ptrRight (xᘁ : C)) (Category.assoc _ _ _).symm).trans ?_
  exact (ptrRight_comp_right _ (capCupRight x) _).trans
    ((congrArg (· ≫ _) (ptrRight_capCupRight x)).trans (Category.id_comp _))

/-- Property: the same with the closing arc on the left. -/
theorem cutEnd_closureLeft : (closureLeft d).cutEnd = (denote (graphCoupons C)).map d := by
  have hi : (closureLeft d).rowIso = whiskerLeftIso (xᘁ : C) (ρ_ x).symm :=
    Iso.ext (show 𝟙 _ ≫ 𝟙 _ ≫ (xᘁ : C) ◁ (ρ_ x).inv = _ by simp)
  have hl : (denote (graphCoupons C)).map (closureLeft d).lower =
      η_ (xᘁ : C) x ≫ (xᘁ : C) ◁ (show x ⟶ x from (denote (graphCoupons C)).map d) := by
    dsimp only [closureLeft]
    erw [Functor.map_comp, denote_map_leftStrands, denote_map_cupLeft_true]
    rw [leftDualPairing_coevaluation]
    change _ ≫ (eqToHom rfl ≫ 𝟙 _) ≫
      (xᘁ : C) ◁ (show x ⟶ x from (denote (graphCoupons C)).map d) ≫ (𝟙 _ ≫ eqToHom rfl) = _
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    rfl
  dsimp only [MarkedDrawing.cutEnd]
  rw [hi, partialTraceMinus_eq_ptrLeft, partialTracePlus_eq_ptrRight]
  rw [hl, show (denote (graphCoupons C)).map (closureLeft d).upper = _ from
    denote_map_capLeft_true x]
  refine (congrArg (ptrRight (𝟙_ C)) ((congrArg (fun g => ptrLeft (xᘁ : C)
    ((xᘁ : C) ◁ (ρ_ x).hom ≫ g ≫ (xᘁ : C) ◁ (ρ_ x).inv)) (Category.assoc _ _ _).symm).trans
      (ptrLeft_natural _ (ρ_ x).hom (capCupLeft x ≫ _) (ρ_ x).inv))).trans ?_
  exact (ptrRight_unit _).trans ((ptrLeft_comp_right _ (capCupLeft x) _).trans
    ((congrArg (· ≫ _) (ptrLeft_capCupLeft x)).trans (Category.id_comp _)))

end CutOpen

end Circle

/-- A circle cut open has the value of the function at its colour. -/
theorem cutValue_circleUp (d : Line → ℚ) (x : Line) : (circleUp x).cutValue ℚ d = d x := by
  change d x * TensorCat.endScalar ℚ (circleUp x).cutEnd = d x
  rw [endScalar_line]
  refine mul_right_eq_self₀.2 (Or.inl ?_)
  simp only [MarkedDrawing.cutEnd]
  erw [(scalar_partialTrace sign (fun u v => zpow_add (-1 : ℚˣ) u v) _ _ _).1,
    (scalar_partialTrace sign (fun u v => zpow_add (-1 : ℚˣ) u v) _ _ _).2]
  erw [denote_map_cupRight_true, denote_map_capRight_true]
  simp [circleUp, MarkedDrawing.rowIso, scalar_rowAppend]
  erw [(scalar_eqToIso _).1, TensorCat.Pointed.scalar_comp, TensorCat.Pointed.scalar_comp]
  simp [rowObj, signedEnd]
  erw [TensorCat.Pointed.scalar_whiskerRight, TensorCat.Pointed.scalar_evaluation,
    TensorCat.Pointed.scalar_isoOfUnit_hom]
  simp [sign, zpow_ne_zero]

/-- It has the same value when the other half is drawn on the left. -/
theorem cutValue_circleUpLeft (d : Line → ℚ) (x : Line) :
    (circleUpLeft x).cutValue ℚ d = d x := by
  change d x * TensorCat.endScalar ℚ (circleUpLeft x).cutEnd = d x
  rw [endScalar_line]
  refine mul_right_eq_self₀.2 (Or.inl ?_)
  simp only [MarkedDrawing.cutEnd]
  erw [(scalar_partialTrace sign (fun u v => zpow_add (-1 : ℚˣ) u v) _ _ _).1,
    (scalar_partialTrace sign (fun u v => zpow_add (-1 : ℚˣ) u v) _ _ _).2]
  erw [denote_map_cupLeft_true, denote_map_capLeft_true]
  simp [circleUpLeft, MarkedDrawing.rowIso, scalar_rowAppend]
  erw [(scalar_eqToIso _).1, TensorCat.Pointed.scalar_comp, TensorCat.Pointed.scalar_comp]
  simp [rowObj, signedEnd]
  erw [TensorCat.Pointed.scalar_whiskerLeft, TensorCat.Pointed.scalar_evaluation,
    TensorCat.Pointed.scalar_isoOfUnit_inv]
  simp [sign, zpow_ne_zero]

/-- Marked on the half that runs down it has the value of the function at the colour, not at the
object of that half, which is the dual. -/
theorem cutValue_circleDown (d : Line → ℚ) (x : Line) : (circleDown x).cutValue ℚ d = d x := by
  change d x * TensorCat.endScalar ℚ (circleDown x).cutEnd = d x
  rw [endScalar_line]
  refine mul_right_eq_self₀.2 (Or.inl ?_)
  simp only [MarkedDrawing.cutEnd]
  erw [(scalar_partialTrace sign (fun u v => zpow_add (-1 : ℚˣ) u v) _ _ _).1,
    (scalar_partialTrace sign (fun u v => zpow_add (-1 : ℚˣ) u v) _ _ _).2]
  erw [denote_map_cupRight_true, denote_map_capRight_true]
  simp [circleDown, MarkedDrawing.rowIso, scalar_rowAppend]
  erw [(scalar_eqToIso _).1, TensorCat.Pointed.scalar_comp, TensorCat.Pointed.scalar_comp]
  simp [rowObj, signedEnd]
  erw [TensorCat.Pointed.scalar_whiskerRight, TensorCat.Pointed.scalar_evaluation,
    TensorCat.Pointed.scalar_isoOfUnit_hom]
  simp [sign, zpow_ne_zero]

/-- Strands may stand on either side of the marked point. -/
theorem exists_before_ne_nil :
    (∃ P : MarkedDrawing Line, P.before ≠ []) ∧ ∃ P : MarkedDrawing Line, P.after ≠ [] :=
  ⟨⟨circleUpLeft (line 1), List.cons_ne_nil _ _⟩, ⟨circleUp (line 1), List.cons_ne_nil _ _⟩⟩

/-- Non-example: circles coloured by the lines of degrees one and two are different graphs. -/
theorem not_sameGraph_circle : ¬ (circleUp (line 1)).SameGraph (circleUp (line 2)) := by
  intro h
  have hC := isAmbidextrousSpherical_signDim 1 one_ne_zero
  have hA := hC.hasShifts
    (TensorCat.Pointed.exists_decomposition_model (TensorCat.trivialBicharacter ℤ ℚ) id)
    (fun g _ => ⟨line g, rfl, TensorCat.Pointed.isSimple _⟩)
    fun V W _ _ h0 => TensorCat.Pointed.id_ne_zero (V ⊗ W) ((Limits.IsZero.iff_id_eq_zero _).1 h0)
  have h1 := hC.isPairwiseAmbidextrous.cutValue_eq_of_sameGraph hA
    (P := circleUp (line 1)) (P' := circleUp (line 2))
    (isGenericSimple_line (show (1 : ℤ) ∉ ({0} : Set ℤ) by simp))
    (isGenericSimple_line (show (2 : ℤ) ∉ ({0} : Set ℤ) by simp)) h
  rw [cutValue_circleUp, cutValue_circleUp] at h1
  norm_num [signDim, sign] at h1

/-- Property: in the lines, two cuts of one graph at generic colours give the same number, whatever
the graph. -/
theorem cutValue_eq_of_sameGraph_line (c : ℚ) (hc : c ≠ 0) (P P' : MarkedDrawing Line)
    (hP : generic P.edge.1) (hP' : generic P'.edge.1) (hG : P.SameGraph P') :
    P.cutValue ℚ (fun x => c * signDim x) = P'.cutValue ℚ (fun x => c * signDim x) := by
  have hC := isAmbidextrousSpherical_signDim c hc
  exact hC.isPairwiseAmbidextrous.cutValue_eq_of_sameGraph
    (hC.hasShifts
      (TensorCat.Pointed.exists_decomposition_model (TensorCat.trivialBicharacter ℤ ℚ) id)
    (fun g _ => ⟨line g, rfl, TensorCat.Pointed.isSimple _⟩)
      fun V W _ _ h0 => TensorCat.Pointed.id_ne_zero (V ⊗ W)
        ((Limits.IsZero.iff_id_eq_zero _).1 h0)) hP hP' hG

/-- Non-example: circles coloured by the lines of degrees one and three are different graphs,
although they denote the same number and have the same values cut open. -/
theorem not_sameGraph_circle_one_three :
    ¬ (circleUp (line 1)).SameGraph (circleUp (line 3)) := by
  intro h
  have h1 := (ModifiedTrace.hasColoredRow_iff_of_sphereMoves
    (A := fun x : Line => x.deg = 1) (Quot.eqvGen_exact h)).1 ⟨_, (circleUp (line 1)).lower,
      (circleUp (line 1)).upper, rfl, (line 1, true), List.mem_cons_self, rfl⟩
  obtain hu | hu := (ModifiedTrace.hasColoredRow_comp _ _).1 h1 <;>
    obtain hu | hu := (ModifiedTrace.hasColoredRow_map_of _).1 hu <;>
    simp [ModifiedTrace.IsColoredRow, drawingRow] at hu

/-- Property: closing a cut graph gives back the graph: with the dimension of the lines
as `d`, the number of any cut is the number that the closed drawing denotes. -/
theorem cutValue_signDim (P : MarkedDrawing Line) :
    P.cutValue ℚ signDim = TensorCat.Pointed.scalar
      ((denote (graphCoupons Line)).map (P.lower ≫ P.upper)) := by
  set l := TensorCat.Pointed.scalar ((denote (graphCoupons Line)).map P.lower) with hl
  set u := TensorCat.Pointed.scalar ((denote (graphCoupons Line)).map P.upper) with hu
  have hcl : TensorCat.Pointed.scalar ((denote (graphCoupons Line)).map (P.lower ≫ P.upper)) =
      l * u := by
    rw [Functor.map_comp, TensorCat.Pointed.scalar_comp]
  change signDim P.edge.1 * TensorCat.endScalar ℚ P.cutEnd = _
  rw [endScalar_line, hcl]
  simp only [MarkedDrawing.cutEnd]
  erw [(scalar_partialTrace sign (fun u v => zpow_add (-1 : ℚˣ) u v) _ _ _).1,
    (scalar_partialTrace sign (fun u v => zpow_add (-1 : ℚˣ) u v) _ _ _).2]
  have hiso : TensorCat.Pointed.scalar P.rowIso.inv * TensorCat.Pointed.scalar P.rowIso.hom =
      1 := by
    rw [← TensorCat.Pointed.scalar_comp, Iso.inv_hom_id, TensorCat.Pointed.scalar_id]
  have hmid : TensorCat.Pointed.scalar (P.rowIso.inv ≫
      ((denote (graphCoupons Line)).map P.upper ≫ (denote (graphCoupons Line)).map P.lower) ≫
        P.rowIso.hom) = l * u := by
    simp only [TensorCat.Pointed.scalar_comp, ← hl, ← hu]
    linear_combination (l * u) * hiso
  erw [hmid]
  rcases eq_or_ne (l * u) 0 with h | h
  · simp [h]
  have hdeg : ((signedEnd id P.edge).deg + (rowObj (endRow id P.before)).deg +
      (rowObj (endRow id P.after)).deg) = 0 := by
    have h1 : (𝟙_ Line).deg = ((denote (graphCoupons Line)).obj (drawingRow (graphCoupons Line)
        (P.before ++ P.edge :: P.after))).deg := by
      by_contra hne
      have h0 : l = 0 := TensorCat.Pointed.scalar_eq_zero _ hne
      exact h (by rw [h0, zero_mul])
    have h2 := TensorCat.Pointed.deg_eq_of_iso P.rowIso
    rw [TensorCat.Pointed.deg_tensorObj, TensorCat.Pointed.deg_tensorObj] at h2
    have h3 : (𝟙_ Line).deg = 0 := rfl
    omega
  have he : sign P.edge.1.deg = sign (signedEnd id P.edge).deg := by
    rcases P.edge with ⟨x, _ | _⟩
    · change sign x.deg = sign (-x.deg)
      simp [sign, ← inv_zpow]
    · rfl
  have hinv : ∀ n, (sign n)⁻¹ = sign n := fun n => by simp [sign, ← inv_zpow]
  have hs : signDim P.edge.1 * (((sign (rowObj (endRow id P.before)).deg)⁻¹ : ℚˣ) : ℚ) *
      ((sign (rowObj (endRow id P.after)).deg : ℚˣ) : ℚ) = 1 := by
    simp only [signDim, he, hinv, ← Units.val_mul]
    simp only [sign, ← zpow_add, hdeg, zpow_zero, Units.val_one]
  linear_combination (l * u) * hs

/-! ### The tetrahedron -/

section Labelling

variable {C : Type u}

/-- An edge read from its other vertex has the same colour and runs the other way: if it comes in
at one vertex it goes out at the other. -/
theorem edgeEnd_other (L : TetrahedralLabelling C) (a b : Fin 4) (h : a ≠ b) :
    (L.edgeEnd b a h.symm).1 = (L.edgeEnd a b h).1 ∧
      (L.edgeEnd b a h.symm).2 ≠ (L.edgeEnd a b h).2 := by
  rw [L.edgeEnd_symm a b h]
  simp

/-- Non-example: the edges cannot all leave both their vertices. -/
theorem not_exists_all_leave (c : C) :
    ¬ ∃ L : TetrahedralLabelling C, ∀ a b h, L.edgeEnd a b h = (c, true) := by
  rintro ⟨L, hL⟩
  have h := (edgeEnd_other L 0 1 (by decide)).2
  simp [hL] at h

/-- Property: a labelling is the same as a free choice of colour and arrow on each of the six edges,
read at the smaller vertex. -/
theorem existsUnique_labelling (f : ∀ a b : Fin 4, a < b → C × Bool) :
    ∃! L : TetrahedralLabelling C, ∀ (a b : Fin 4) (h : a < b), L.edgeEnd a b h.ne = f a b h := by
  refine ⟨⟨fun a b h => if hab : a < b then f a b hab else
    ((f b a (lt_of_le_of_ne (not_lt.1 hab) h.symm)).1,
      !(f b a (lt_of_le_of_ne (not_lt.1 hab) h.symm)).2), fun a b h => ?_⟩,
    fun a b h => dif_pos h, fun L hL => ?_⟩
  · rcases lt_or_gt_of_ne h with h1 | h1 <;> simp [h1, not_lt.2 h1.le]
  · obtain ⟨e, he⟩ := L
    simp only [TetrahedralLabelling.mk.injEq]
    funext a b h
    rcases lt_or_gt_of_ne h with h1 | h1
    · simp [h1, ← hL a b h1]
    · simp [not_lt.2 h1.le, ← hL b a h1, he a b h]

variable (L : TetrahedralLabelling C)

/-- At the vertex `0` the edges follow in the order to `1`, to `3`, to `2`. -/
theorem ends_one : L.ends 1 =
    [L.edgeEnd 0 1 (by decide), L.edgeEnd 0 3 (by decide), L.edgeEnd 0 2 (by decide)] :=
  rfl

/-- The turn fixes the vertex, carries `1` to `3`, `3` to `2` and `2` to `1`. -/
theorem turn_apply : turn.1 0 = 0 ∧ turn.1 1 = 3 ∧ turn.1 3 = 2 ∧ turn.1 2 = 1 := by
  decide

/-- Three turns are none. -/
theorem turn_pow_three : turn * turn * turn = 1 := by
  decide

/-- The representatives of the drawing are at the four vertices. -/
theorem frame_apply_zero (a : Fin 4) : (frame a).1 0 = a := by
  revert a
  decide

/-- The turned representative has the ends in the turned order. -/
theorem ends_turn : L.ends turn =
    [L.edgeEnd 0 3 (by decide), L.edgeEnd 0 2 (by decide), L.edgeEnd 0 1 (by decide)] :=
  rfl

/-- The corner `0` at the origin and the corners `1, 2, 3` at the unit vectors: a positively
oriented tetrahedron. -/
def corner : Fin 4 → Fin 3 → ℤ := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- Property: at every vertex each end is followed counterclockwise by the next one, seen from
outside: with the outward vector (from the centroid, times four) as third vector the determinant
is positive. -/
theorem turn_counterclockwise (τ : alternatingGroup (Fin 4)) :
    0 < Matrix.det (Matrix.of ![corner (τ.1 1) - corner (τ.1 0),
      corner ((τ * turn).1 1) - corner (τ.1 0), fun i => 4 * corner (τ.1 0) i - 1]) := by
  simp only [Matrix.det_fin_three, Matrix.of_apply]
  revert τ
  decide +kernel

/-- Relabelling composes as the rotations do. -/
theorem relabel_relabel (σ τ : alternatingGroup (Fin 4)) :
    (L.relabel σ).relabel τ = L.relabel (σ * τ) :=
  rfl

/-- Every edge, in either direction, is rotated to the edge from `2` to `0` that is cut. -/
theorem exists_rotation_to_cut_edge :
    ∀ a b : Fin 4, a ≠ b → ∃ σ : alternatingGroup (Fin 4), σ.1 2 = a ∧ σ.1 0 = b := by
  decide

/-- The relabelled edge between `a` and `b` is the edge between their images. -/
theorem relabel_edgeEnd (σ : alternatingGroup (Fin 4)) (a b : Fin 4) (h : a ≠ b) :
    (L.relabel σ).edgeEnd a b h = L.edgeEnd (σ.1 a) (σ.1 b) (σ.1.injective.ne h) :=
  rfl

variable [Category.{v} C]

/-- The cut is at an edge with its colour in `I₀` as soon as one of the six edges has one. -/
theorem cutRotation_mem (I₀ : ObjectProperty C) (a b : Fin 4) (h : a ≠ b)
    (hI : I₀ (L.edgeEnd a b h).1) :
    I₀ (L.edgeEnd ((L.cutRotation I₀).1 2) ((L.cutRotation I₀).1 0)
      ((L.cutRotation I₀).1.injective.ne (by decide))).1 := by
  classical
  obtain ⟨σ, hσ, hab⟩ : ∃ σ ∈ cutRotations,
      (σ.1 2 = a ∧ σ.1 0 = b) ∨ (σ.1 2 = b ∧ σ.1 0 = a) := by
    have key : ∀ a b : Fin 4, a ≠ b → ∃ σ ∈ cutRotations,
        (σ.1 2 = a ∧ σ.1 0 = b) ∨ (σ.1 2 = b ∧ σ.1 0 = a) := by decide
    exact key a b h
  obtain ⟨τ, hτ⟩ : ∃ τ, cutRotations.find? (fun σ => decide
      (I₀ (L.edgeEnd (σ.1 2) (σ.1 0) (σ.1.injective.ne (by decide))).1)) = some τ := by
    refine Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨σ, hσ, decide_eq_true ?_⟩)
    obtain ⟨ha, hb⟩ | ⟨ha, hb⟩ := hab
    · simpa only [ha, hb] using hI
    · simpa only [ha, hb, L.edgeEnd_symm a b h] using hI
  have hcut : L.cutRotation I₀ = τ := by simp [cutRotation, hτ]
  simpa only [hcut] using of_decide_eq_true (List.find?_some hτ :)

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The reversed edge has the dual colour and runs the other way. -/
theorem reverse_edgeEnd_self (a b : Fin 4) (h : a ≠ b) :
    (L.reverse s(a, b)).edgeEnd a b h =
      (((L.edgeEnd a b h).1ᘁ : C), !(L.edgeEnd a b h).2) := by
  simp [reverse, reverseIf]

/-- The other edges are not changed. -/
theorem reverse_edgeEnd_other {s : Sym2 (Fin 4)} (a b : Fin 4) (h : a ≠ b) (hs : s(a, b) ≠ s) :
    (L.reverse s).edgeEnd a b h = L.edgeEnd a b h := by
  simp [reverse, reverseIf, hs]

variable [PivotalCategoryB C]

/-- Symmetrised vectors: the vectors of one vertex are determined by one of them. -/
theorem IsSymmetrized.apply_turn_turn {x : ∀ τ, L.multiplicitySpace τ} (hx : L.IsSymmetrized x)
    (τ : alternatingGroup (Fin 4)) :
    x (τ * turn * turn) = L.cyclicMap (τ * turn) (L.cyclicMap τ (x τ)) := by
  rw [hx (τ * turn), hx τ]

end Labelling

section Flow

/-- A flow on the edges, with six different non-zero values and no source. -/
def flow : Fin 4 → Fin 4 → ℤ :=
  ![![0, 7, -1, -6], ![-7, 0, 5, 2], ![1, -5, 0, 4], ![6, -2, -4, 0]]

/-- The tetrahedron of lines of a flow: each edge points to the larger vertex and has the degree
of the flow in this direction. -/
def flowLabelling : TetrahedralLabelling Line where
  edgeEnd a b _ := (line (if a < b then flow a b else flow b a), decide (a < b))
  edgeEnd_symm a b h := by
    rcases lt_or_gt_of_ne h with h1 | h1 <;> simp [h1, not_lt.2 h1.le]

/-- The degree of the end at `a` of the edge between `a` and `b` is the flow from `a` to `b`. -/
theorem deg_signedEnd_flow : ∀ (a b : Fin 4) (h : a ≠ b),
    (signedEnd id (flowLabelling.edgeEnd a b h)).deg = flow a b := by
  intro a b h
  rcases lt_or_gt_of_ne h with h1 | h1
  · simp [flowLabelling, signedEnd, h1]
  · have : flow b a = -flow a b := by revert a b; decide
    simp only [flowLabelling, signedEnd, not_lt.2 h1.le, decide_false, cond_false]
    change -(if a < b then flow a b else flow b a) = flow a b
    rw [if_neg (not_lt.2 h1.le), this, neg_neg]

/-- Example: the edges of a labelling may carry different colours. -/
theorem exists_two_colours :
    ∃ L : TetrahedralLabelling Line,
      (L.edgeEnd 0 1 (by decide)).1 ≠ (L.edgeEnd 0 2 (by decide)).1 :=
  ⟨flowLabelling, fun h => by
    have h' := congrArg TensorCat.Pointed.deg h
    simp [flowLabelling, flow] at h'⟩

/-- All six colours are generic. -/
theorem isGenericSimple_flow (a b : Fin 4) (h : a ≠ b) :
    IsGenericSimple ℚ degree {0} (flowLabelling.edgeEnd a b h).1 := by
  refine isGenericSimple_line ?_
  revert a b
  decide

/-- Example: the arrows round a face may form a cycle. -/
theorem exists_cyclic_face :
    ∃ L : TetrahedralLabelling Line, (L.edgeEnd 0 1 (by decide)).2 = true ∧
      (L.edgeEnd 1 2 (by decide)).2 = true ∧ (L.edgeEnd 2 0 (by decide)).2 = true :=
  ⟨flowLabelling.reverse s(0, 2), by decide +kernel⟩

/-- The flow has no source, so the ends at a vertex have total degree zero. -/
theorem deg_ends (τ : alternatingGroup (Fin 4)) :
    (rowObj (endRow id (flowLabelling.ends τ))).deg = 0 := by
  simp only [ends, endRow, List.map, rowObj, TensorCat.Pointed.deg_tensorObj]
  erw [deg_signedEnd_flow, deg_signedEnd_flow, deg_signedEnd_flow]
  revert τ
  decide

/-- The vector with a given scalar at a vertex of the flow. -/
def vec (τ : alternatingGroup (Fin 4)) (c : ℚ) : flowLabelling.multiplicitySpace τ :=
  TensorCat.Pointed.ofScalar c (by rw [deg_ends]; rfl)

end Flow

section Turning

variable (κ : ℤ → ℚˣ) (hκ : ∀ u v, κ (u + v) = κ u * κ v)

/-- The turning points at an end of a line: the plain ones have the scalar one, the others the
pivotal factor. -/
theorem scalar_endPairing {e e' : Line × Bool} (h : e' = (e.1, !e.2)) :
    letI := TensorCat.Pointed.pivotalOfCharacter (b := TensorCat.trivialBicharacter ℤ ℚ) κ hκ
    TensorCat.Pointed.scalar
        (@ExactPairing.coevaluation _ _ _ (signedEnd id e) (signedEnd id e') (endPairing h)) =
        (if e.2 then 1 else ((κ e.1.deg : ℚˣ) : ℚ)⁻¹) ∧
      TensorCat.Pointed.scalar
        (@ExactPairing.evaluation _ _ _ (signedEnd id e) (signedEnd id e') (endPairing h)) =
        (if e.2 then 1 else ((κ e.1.deg : ℚˣ) : ℚ)) := by
  let _ := TensorCat.Pointed.pivotalOfCharacter (b := TensorCat.trivialBicharacter ℤ ℚ) κ hκ
  obtain ⟨x, _ | _⟩ := e <;> subst h
  · constructor
    · change TensorCat.Pointed.scalar
        (η_ (xᘁ : Line) ((xᘁ : Line)ᘁ : Line) ≫ (xᘁ : Line) ◁ (pivotalIso x).inv) = _
      simp
    · change TensorCat.Pointed.scalar
        ((pivotalIso x).hom ▷ (xᘁ : Line) ≫ ε_ (xᘁ : Line) ((xᘁ : Line)ᘁ : Line)) = _
      simp
  · exact ⟨rfl, rfl⟩

/-- Carrying the first leg of a vector round, on scalars. -/
theorem scalar_rotateFirst {A B D : Line} (A' : Line) [ExactPairing A A'] [ExactPairing A' A]
    (x : 𝟙_ Line ⟶ A ⊗ (B ⊗ D)) :
    TensorCat.Pointed.scalar (Pivotal.rotateFirst A' x) = TensorCat.Pointed.scalar x *
      (TensorCat.Pointed.scalar (ε_ A A') * TensorCat.Pointed.scalar (η_ A' A)) := by
  simp [Pivotal.rotateFirst, Pivotal.splitFirst]
  ring

/-- The composite of four bent vertices, on scalars. -/
theorem scalar_bent {A B D : Line} (D' : Line) [ExactPairing D' D]
    (x : 𝟙_ Line ⟶ A ⊗ (B ⊗ D)) :
    TensorCat.Pointed.scalar (Pivotal.splitLast D' x) =
      TensorCat.Pointed.scalar x * TensorCat.Pointed.scalar (ε_ D' D) := by
  simp [Pivotal.splitLast]

/-- A vector with its first leg bent down, on scalars. -/
theorem scalar_splitFirst {A W : Line} (A' : Line) [ExactPairing A A']
    (x : 𝟙_ Line ⟶ A ⊗ W) :
    TensorCat.Pointed.scalar (Pivotal.splitFirst A' x) =
      TensorCat.Pointed.scalar x * TensorCat.Pointed.scalar (ε_ A A') := by
  simp [Pivotal.splitFirst]

/-- A leg lowered on the left, on scalars. -/
theorem scalar_lowerLeft {X Y Y' Z : Line} [ExactPairing Y Y'] (f : X ⟶ Y ⊗ Z) :
    TensorCat.Pointed.scalar ((tensorLeftHomEquiv X Y Y' Z).symm f) =
      TensorCat.Pointed.scalar f * TensorCat.Pointed.scalar (ε_ Y Y') := by
  simp [tensorLeftHomEquiv]

/-- A leg lowered on the right, on scalars. -/
theorem scalar_lowerRight {X Y Y' Z : Line} [ExactPairing Y Y'] (g : X ⟶ Z ⊗ Y') :
    TensorCat.Pointed.scalar ((tensorRightHomEquiv X Y Y' Z).symm g) =
      TensorCat.Pointed.scalar g * TensorCat.Pointed.scalar (ε_ Y Y') := by
  simp [tensorRightHomEquiv]

/-- Carrying a leg round multiplies the scalar by the inverse pivotal factor of the end. -/
theorem scalar_cyclicMap (L : TetrahedralLabelling Line) (τ : alternatingGroup (Fin 4))
    (φ : L.multiplicitySpace τ) :
    letI := TensorCat.Pointed.pivotalOfCharacter (b := TensorCat.trivialBicharacter ℤ ℚ) κ hκ
    TensorCat.Pointed.scalar (L.cyclicMap τ φ) = TensorCat.Pointed.scalar φ *
      (if (L.edgeEnd (τ.1 0) (τ.1 1) (τ.1.injective.ne (by decide))).2 then
        ((κ (L.edgeEnd (τ.1 0) (τ.1 1)
          (τ.1.injective.ne (by decide))).1.deg : ℚˣ) : ℚ)⁻¹
      else ((κ (L.edgeEnd (τ.1 0) (τ.1 1)
          (τ.1.injective.ne (by decide))).1.deg : ℚˣ) : ℚ)) := by
  let _ := TensorCat.Pointed.pivotalOfCharacter (b := TensorCat.trivialBicharacter ℤ ℚ) κ hκ
  rw [cyclicMap_eq]
  erw [scalar_rotateFirst]
  erw [(scalar_endPairing κ hκ (L.edgeEnd_symm _ _ (τ.1.injective.ne (vertex_ne rfl)))).2,
    (scalar_endPairing κ hκ (L.edgeEnd_symm _ _ (τ.1.injective.ne (vertex_ne rfl)).symm)).1]
  rw [L.edgeEnd_symm (τ.1 0) (τ.1 1)]
  · cases (L.edgeEnd (τ.1 0) (τ.1 1) (τ.1.injective.ne (vertex_ne rfl))).2 <;>
      simp [mul_comm] <;> rfl
  · exact τ.1.injective.ne (vertex_ne rfl)

/-- The scalar of an evaluation at the end in `a` of the edge between `a` and `b`. -/
def pairingFactor (L : TetrahedralLabelling Line) (a b : Fin 4) (h : a ≠ b) : ℚ :=
  if (L.edgeEnd a b h).2 then 1 else ((κ (L.edgeEnd a b h).1.deg : ℚˣ) : ℚ)

/-- Four maps composed in the shape of a tetrahedron, on scalars. -/
theorem scalar_tetraComp {i j k l m n : Line} (f₁ : m ⟶ k ⊗ l) (f₂ : k ⟶ i ⊗ j)
    (f₃ : j ⊗ l ⟶ n) (f₄ : i ⊗ n ⟶ m) :
    TensorCat.Pointed.scalar (tetraComp f₁ f₂ f₃ f₄) = TensorCat.Pointed.scalar f₁ *
      TensorCat.Pointed.scalar f₂ * TensorCat.Pointed.scalar f₃ *
        TensorCat.Pointed.scalar f₄ := by
  simp [tetraComp]
  ring

attribute [local instance] edgePairing in
/-- The endomorphism made by the four bent vertices, on scalars. -/
theorem scalar_tetraEnd (L : TetrahedralLabelling Line) (φ₂ : L.multiplicitySpace (frame 2))
    (φ₁ : L.multiplicitySpace (frame 1)) (φ₀ : L.multiplicitySpace (frame 0))
    (φ₃ : L.multiplicitySpace (frame 3)) :
    letI := TensorCat.Pointed.pivotalOfCharacter (b := TensorCat.trivialBicharacter ℤ ℚ) κ hκ
    TensorCat.Pointed.scalar (L.tetraEnd φ₂ φ₁ φ₀ φ₃) =
      TensorCat.Pointed.scalar φ₂ *
      TensorCat.Pointed.scalar φ₁ * TensorCat.Pointed.scalar φ₀ *
        TensorCat.Pointed.scalar φ₃ *
      (pairingFactor κ L 2 0 (vertex_ne rfl) * pairingFactor κ L 0 1 (vertex_ne rfl) *
        pairingFactor κ L 3 0 (vertex_ne rfl) * pairingFactor κ L 3 1 (vertex_ne rfl) *
        pairingFactor κ L 3 2 (vertex_ne rfl) * pairingFactor κ L 1 2 (vertex_ne rfl)) := by
  let _ := TensorCat.Pointed.pivotalOfCharacter (b := TensorCat.trivialBicharacter ℤ ℚ) κ hκ
  have he : ∀ (a b : Fin 4) (h : a ≠ b), TensorCat.Pointed.scalar
      (ε_ (L.edgeObj a b h) (L.edgeObj b a h.symm)) = pairingFactor κ L a b h :=
    fun a b h => (scalar_endPairing κ hκ (L.edgeEnd_symm a b h)).2
  simp only [tetraEnd, scalar_tetraComp, scalar_lowerLeft, scalar_lowerRight]
  erw [scalar_bent, scalar_bent, scalar_splitFirst, scalar_bent,
    he 2 0 (vertex_ne rfl), he 0 1 (vertex_ne rfl),
    he 3 0 (vertex_ne rfl),
    he 3 1 (vertex_ne rfl), he 3 2 (vertex_ne rfl), he 1 2 (vertex_ne rfl)]
  ring!

end Turning

section FlowValues

/-- The representatives of the drawing with the sign by which a vector changes from the frame:
the sign of the colour of the edge that was carried round. -/
def flowSign (τ : alternatingGroup (Fin 4)) : ℚ :=
  if τ = frame (τ.1 0) then 1
  else if τ = frame (τ.1 0) * turn then (sign (flow (τ.1 0) ((frame (τ.1 0)).1 1)) : ℚˣ)
  else (sign (flow (τ.1 0) ((frame (τ.1 0)).1 2)) : ℚˣ)

/-- The vectors with the scalar `c` at the representatives of the drawing and the signs that make
them symmetrised. -/
def flowVectors (c : Fin 4 → ℚ) (τ : alternatingGroup (Fin 4)) :
    flowLabelling.multiplicitySpace τ :=
  vec τ (c (τ.1 0) * flowSign τ)

/-- Carrying the first leg round at a vertex of the flow multiplies by the sign of its colour. -/
theorem scalar_cyclicMap_flow (τ : alternatingGroup (Fin 4))
    (φ : flowLabelling.multiplicitySpace τ) :
    TensorCat.Pointed.scalar (flowLabelling.cyclicMap τ φ) =
      TensorCat.Pointed.scalar φ * ((sign (flow (τ.1 0) (τ.1 1)) : ℚˣ) : ℚ) := by
  erw [scalar_cyclicMap sign (fun u v => zpow_add (-1 : ℚˣ) u v)]
  congr 1
  clear φ
  revert τ
  decide +kernel

/-- Example: the signed vectors are symmetrised. -/
theorem isSymmetrized_flowVectors (c : Fin 4 → ℚ) :
    flowLabelling.IsSymmetrized (flowVectors c) := by
  intro τ
  apply TensorCat.Pointed.hom_ext
  rw [scalar_cyclicMap_flow]
  simp only [flowVectors, vec, TensorCat.Pointed.scalar_ofScalar]
  have h : (τ * turn).1 0 = τ.1 0 ∧
      flowSign (τ * turn) = flowSign τ * ((sign (flow (τ.1 0) (τ.1 1)) : ℚˣ) : ℚ) := by
    revert τ
    decide +kernel
  rw [h.1, h.2, mul_assoc]

/-- Non-example: the vectors with the scalar one at every choice of first edge are not symmetrised:
the edge from `0` to `1` has an odd colour. -/
theorem not_isSymmetrized_vec : ¬ flowLabelling.IsSymmetrized fun τ => vec τ 1 := by
  intro h
  have h1 := congrArg TensorCat.Pointed.scalar (h 1)
  rw [scalar_cyclicMap_flow] at h1
  simp only [vec, TensorCat.Pointed.scalar_ofScalar] at h1
  revert h1
  decide +kernel

/-- Non-example: the condition is asked at each first edge: signed vectors with the scalar doubled
at one turned representative of the vertex `0` are not symmetrised. -/
theorem not_isSymmetrized_third : ¬ flowLabelling.IsSymmetrized fun τ =>
    vec τ ((if τ = frame 0 * turn * turn then 2 else 1) * flowSign τ) := by
  intro h
  have h1 := congrArg TensorCat.Pointed.scalar (h (frame 0 * turn))
  rw [scalar_cyclicMap_flow] at h1
  simp only [vec, TensorCat.Pointed.scalar_ofScalar] at h1
  revert h1
  decide +kernel

/-- The modified 6j-symbol of the flow: the product of the four scalars with the value of the
function at the colour of the cut edge and the sign of the turning points. -/
theorem modifiedSixJ_flow (d : Line → ℚ) (x : ∀ τ, flowLabelling.multiplicitySpace τ) :
    flowLabelling.modifiedSixJ ℚ generic d x = -d (line (-1)) *
      (TensorCat.Pointed.scalar (x (frame 2)) * TensorCat.Pointed.scalar (x (frame 1)) *
        TensorCat.Pointed.scalar (x (frame 0)) * TensorCat.Pointed.scalar (x (frame 3))) := by
  rw [modifiedSixJ_eq_cutValue flowLabelling (isGenericSimple_flow 2 0 (vertex_ne rfl)) x]
  change d (flowLabelling.tetrahedralGraph x).edge.1 *
    TensorCat.endScalar ℚ (flowLabelling.tetrahedralGraph x).cutEnd = _
  erw [cutEnd_tetrahedralGraph, endScalar_line, scalar_tetraEnd sign
    (fun u v => zpow_add (-1 : ℚˣ) u v)]
  have h : pairingFactor sign flowLabelling 2 0 (vertex_ne rfl) *
      pairingFactor sign flowLabelling 0 1 (vertex_ne rfl) *
      pairingFactor sign flowLabelling 3 0 (vertex_ne rfl) *
      pairingFactor sign flowLabelling 3 1 (vertex_ne rfl) *
      pairingFactor sign flowLabelling 3 2 (vertex_ne rfl) *
      pairingFactor sign flowLabelling 1 2 (vertex_ne rfl) = -1 := by
    decide +kernel
  rw [h, show (flowLabelling.tetrahedralGraph x).edge.1 = line (-1) from rfl]
  ring

/-- The drawing of the tetrahedral graph is marked on the edge from `2` to `0`, with the other
half on its right, and the graph cut there has this value. -/
theorem tetrahedralGraph_flow (d : Line → ℚ) (x : ∀ τ, flowLabelling.multiplicitySpace τ) :
    (flowLabelling.tetrahedralGraph x).before = [] ∧
      (flowLabelling.tetrahedralGraph x).edge = (line (-1), false) ∧
      (flowLabelling.tetrahedralGraph x).after = [(line (-1), true)] ∧
      (flowLabelling.tetrahedralGraph x).cutValue ℚ d = -d (line (-1)) *
        (TensorCat.Pointed.scalar (x (frame 2)) * TensorCat.Pointed.scalar (x (frame 1)) *
          TensorCat.Pointed.scalar (x (frame 0)) * TensorCat.Pointed.scalar (x (frame 3))) :=
  ⟨rfl, rfl, rfl,
    (modifiedSixJ_eq_cutValue flowLabelling (isGenericSimple_flow 2 0 (vertex_ne rfl)) x).symm.trans
      (modifiedSixJ_flow d x)⟩

/-- The modified 6j-symbol of the signed vectors is the product of their four scalars with
the negative of the value of the function at the colour of the cut edge. -/
theorem modifiedSixJ_flowVectors (d : Line → ℚ) (c : Fin 4 → ℚ) :
    flowLabelling.modifiedSixJ ℚ generic d (flowVectors c) =
      -d (line (-1)) * (c 2 * c 1 * c 0 * c 3) := by
  rw [modifiedSixJ_flow]
  simp only [flowVectors, vec, TensorCat.Pointed.scalar_ofScalar, frame_apply_zero, flowSign,
    if_true, mul_one]

/-- With the dimension of the lines the symbol is the product of the four scalars. -/
theorem modifiedSixJ_flowVectors_dim (c : Fin 4 → ℚ) :
    flowLabelling.modifiedSixJ ℚ generic signDim (flowVectors c) = c 2 * c 1 * c 0 * c 3 := by
  rw [modifiedSixJ_flowVectors]
  norm_num [signDim, sign]

/-- It is additive in the vector of each vertex. -/
theorem modifiedSixJ_flowVectors_update (c : Fin 4 → ℚ) (a : Fin 4) (u v : ℚ) :
    flowLabelling.modifiedSixJ ℚ generic signDim (flowVectors (Function.update c a (u + v))) =
      flowLabelling.modifiedSixJ ℚ generic signDim (flowVectors (Function.update c a u)) +
        flowLabelling.modifiedSixJ ℚ generic signDim (flowVectors (Function.update c a v)) := by
  simp only [modifiedSixJ_flowVectors_dim]
  fin_cases a <;> simp <;> ring

/-- It is homogeneous in the vector of each vertex. -/
theorem modifiedSixJ_flowVectors_mul (c : Fin 4 → ℚ) (a : Fin 4) (r : ℚ) :
    flowLabelling.modifiedSixJ ℚ generic signDim (flowVectors (Function.update c a (r * c a))) =
      r * flowLabelling.modifiedSixJ ℚ generic signDim (flowVectors c) := by
  simp only [modifiedSixJ_flowVectors_dim]
  fin_cases a <;> simp <;> ring

/-- It is one, so not zero, for the signed vectors with the scalars one. -/
theorem modifiedSixJ_flowVectors_one :
    flowLabelling.modifiedSixJ ℚ generic signDim (flowVectors fun _ => 1) = 1 := by
  simp [modifiedSixJ_flowVectors_dim]

/-- Three turns of the first leg bring a vector back. -/
theorem cyclicMap_flow_three (τ : alternatingGroup (Fin 4))
    (φ : flowLabelling.multiplicitySpace τ) :
    TensorCat.Pointed.scalar (flowLabelling.cyclicMap (τ * turn * turn)
        (flowLabelling.cyclicMap (τ * turn) (flowLabelling.cyclicMap τ φ))) =
      TensorCat.Pointed.scalar φ := by
  rw [scalar_cyclicMap_flow, scalar_cyclicMap_flow, scalar_cyclicMap_flow, mul_assoc, mul_assoc]
  refine (congrArg _ ?_).trans (mul_one _)
  clear φ
  revert τ
  decide +kernel

/-- The vectors at a vertex of the flow are the multiples of one non-zero vector. -/
theorem eq_vec (τ : alternatingGroup (Fin 4)) (φ : flowLabelling.multiplicitySpace τ) :
    φ = vec τ (TensorCat.Pointed.scalar φ) ∧ vec τ 1 ≠ 0 := by
  refine ⟨TensorCat.Pointed.hom_ext (TensorCat.Pointed.scalar_ofScalar _ _).symm, fun h => ?_⟩
  have h1 := congrArg TensorCat.Pointed.scalar h
  simp only [vec, TensorCat.Pointed.scalar_ofScalar] at h1
  exact one_ne_zero h1

/-- All edges coloured by the line of degree one and pointing to the larger vertex. -/
def constLabelling : TetrahedralLabelling Line where
  edgeEnd a b _ := (line 1, decide (a < b))
  edgeEnd_symm a b h := by
    rcases lt_or_gt_of_ne h with h1 | h1 <;> simp [h1, not_lt.2 h1.le]

/-- Non-example: where the degrees at a vertex do not add up to zero there is no vector: at the
vertex `0` three lines of degree one leave. -/
theorem multiplicitySpace_const_eq_zero (φ : constLabelling.multiplicitySpace 1) :
    TensorCat.Pointed.scalar φ = 0 :=
  TensorCat.Pointed.scalar_eq_zero φ (by decide +kernel)

/-- An end reversed, on scalars. -/
theorem scalar_reverseIfIso (r : Bool) (e : Line × Bool) :
    TensorCat.Pointed.scalar (reverseIfIso r e).hom =
      if r && e.2 then ((sign e.1.deg : ℚˣ) : ℚ) else 1 := by
  obtain ⟨V, _ | _⟩ := e <;> cases r <;> rfl

/-- The scalar of the vector transported to an edge reversed: it changes by the pivotal factor at
the vertex which the edge leaves and not at the others. -/
theorem scalar_reverseVectors_flow (x : ∀ τ, flowLabelling.multiplicitySpace τ) :
    TensorCat.Pointed.scalar (flowLabelling.reverseVectors s(0, 2) x (frame 0)) =
        -TensorCat.Pointed.scalar (x (frame 0)) ∧
      TensorCat.Pointed.scalar (flowLabelling.reverseVectors s(0, 2) x (frame 2)) =
        TensorCat.Pointed.scalar (x (frame 2)) ∧
      TensorCat.Pointed.scalar (flowLabelling.reverseVectors s(0, 2) x (frame 1)) =
        TensorCat.Pointed.scalar (x (frame 1)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [reverseVectors]
    change _ * (TensorCat.Pointed.scalar (reverseIfIso _ _).hom *
      (TensorCat.Pointed.scalar (reverseIfIso _ _).hom *
        TensorCat.Pointed.scalar (reverseIfIso _ _).hom)) = _
    rw [scalar_reverseIfIso, scalar_reverseIfIso, scalar_reverseIfIso]
    first
    | refine (congrArg _ (?_ : _ = (-1 : ℚ))).trans (mul_neg_one _)
      decide +kernel
    | refine (congrArg _ (?_ : _ = (1 : ℚ))).trans (mul_one _)
      decide +kernel

/-- A flow that vanishes on the edge from `2` to `0` and on no other. -/
def flowZero : Fin 4 → Fin 4 → ℤ :=
  ![![0, 1, 0, -1], ![-1, 0, -1, 2], ![0, 1, 0, -1], ![1, -2, 1, 0]]

/-- The tetrahedron of lines of that flow. -/
def flowZeroLabelling : TetrahedralLabelling Line where
  edgeEnd a b _ := (line (if a < b then flowZero a b else flowZero b a), decide (a < b))
  edgeEnd_symm a b h := by
    rcases lt_or_gt_of_ne h with h1 | h1 <;> simp [h1, not_lt.2 h1.le]

/-- The ends of that flow at a vertex have total degree zero. -/
theorem deg_ends_flowZero (τ : alternatingGroup (Fin 4)) :
    (rowObj (endRow id (flowZeroLabelling.ends τ))).deg = 0 := by
  revert τ
  decide +kernel

/-- The vectors with the scalar one on that flow. -/
def flowZeroVec (τ : alternatingGroup (Fin 4)) : flowZeroLabelling.multiplicitySpace τ :=
  TensorCat.Pointed.ofScalar 1 (by rw [deg_ends_flowZero]; rfl)

/-- A colour not in `I₀` is not cut: with the function `1` on the generic lines and `0` on the
line of degree zero the symbol of the flow through that line is not zero. -/
theorem modifiedSixJ_flowZero :
    flowZeroLabelling.modifiedSixJ ℚ generic (fun x : Line => if x.deg = 0 then 0 else 1)
      flowZeroVec ≠ 0 := by
  have hrot : flowZeroLabelling.cutRotation generic = ModifiedTrace.rotationThree := by
    simp [cutRotation, cutRotations, flowZeroLabelling, flowZero, generic,
      isGenericSimple_line_iff, ModifiedTrace.rotationThree, Equiv.swap_apply_def]
  rw [modifiedSixJ, hrot]
  dsimp only [MarkedDrawing.cutValue]
  erw [cutEnd_tetrahedralGraph, endScalar_line, scalar_tetraEnd sign
    (fun u v => zpow_add (-1 : ℚˣ) u v)]
  simp only [flowZeroVec]
  decide +kernel

end FlowValues

/-! ### Symmetries in a relative spherical category -/

section Symmetries

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {d : C → k}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Property: carried round three times the first leg is back. -/
theorem cyclicMap_three_eq (L : TetrahedralLabelling C) (τ : alternatingGroup (Fin 4))
    (φ : L.multiplicitySpace τ) :
    HEq (L.cyclicMap (τ * turn * turn) (L.cyclicMap (τ * turn) (L.cyclicMap τ φ))) φ := by
  have h := L.cyclicMap_three τ φ
  conv_rhs => rw [← h]
  exact (comp_eqToHom_heq _ _).symm

/-- Property: the cyclic map is linear. -/
theorem isLinearMap_cyclicMap (L : TetrahedralLabelling C) (τ : alternatingGroup (Fin 4)) :
    IsLinearMap k (L.cyclicMap τ) :=
  (L.cyclicLinearMap τ).isLinear

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Property: the cyclic map is bijective. -/
theorem bijective_cyclicMap (L : TetrahedralLabelling C) (τ : alternatingGroup (Fin 4)) :
    Function.Bijective (L.cyclicMap τ) := by
  have hcongr : ∀ {σ σ' : alternatingGroup (Fin 4)} (h : σ = σ') (φ : L.multiplicitySpace σ),
      L.cyclicMap σ' (φ ≫ eqToHom (congrArg (fun ρ => rowObj (endRow id (L.ends ρ))) h)) =
        L.cyclicMap σ φ ≫
          eqToHom (congrArg (fun ρ => rowObj (endRow id (L.ends (ρ * turn)))) h) := by
    rintro σ _ rfl φ
    simp
  refine ⟨fun φ ψ h => ?_, fun ψ => ⟨_, (hcongr (σ := τ * turn * turn * turn) ?_ _).trans
    (L.cyclicMap_three (τ * turn) ψ)⟩⟩
  · rw [← L.cyclicMap_three τ φ, h, L.cyclicMap_three]
  · rw [mul_assoc τ, mul_assoc τ, (by decide +kernel : turn * turn * turn = 1), mul_one]

omit [Preadditive C] [MonoidalPreadditive C] in
attribute [local instance] leftDualPairing edgePairing in
/-- Property: the cyclic map is natural in the objects of the three ends. -/
theorem cyclicMap_naturality (L L' : TetrahedralLabelling C)
    (f : ∀ a b h, signedEnd id (L.edgeEnd a b h) ⟶ signedEnd id (L'.edgeEnd a b h))
    (τ : alternatingGroup (Fin 4)) (φ : L.multiplicitySpace τ) :
    L'.cyclicMap τ (φ ≫ (f (τ.1 0) (τ.1 1) (τ.1.injective.ne (by decide)) ⊗ₘ
        (f (τ.1 0) (τ.1 3) (τ.1.injective.ne (by decide)) ⊗ₘ
          f (τ.1 0) (τ.1 2) (τ.1.injective.ne (by decide))))) =
      L.cyclicMap τ φ ≫ (f (τ.1 0) (τ.1 3) (τ.1.injective.ne (by decide)) ⊗ₘ
        (f (τ.1 0) (τ.1 2) (τ.1.injective.ne (by decide)) ⊗ₘ
          f (τ.1 0) (τ.1 1) (τ.1.injective.ne (by decide)))) := by
  have ne : ∀ i j : Fin 4, i ≠ j → τ.1 i ≠ τ.1 j := fun i j hij => τ.1.injective.ne hij
  refine (L'.cyclicMap_eq τ _).trans ((rotateFirst_naturality
    (L.edgeObj (τ.1 1) (τ.1 0) (ne 1 0 (by decide))) _ (L.edgePairing_compatible _ _ _)
    (L'.edgePairing_compatible _ _ _) (f _ _ (ne 0 1 (by decide))) (f _ _ (ne 0 3 (by decide)))
    (f _ _ (ne 0 2 (by decide))) φ).trans ?_)
  rw [L.cyclicMap_eq]
  rfl

include k in
/-- Property: a symmetrised family is one arbitrary vector at each vertex, given for any choice of
a first edge there. -/
theorem existsUnique_isSymmetrized (L : TetrahedralLabelling C)
    (t : Fin 4 → alternatingGroup (Fin 4)) (ht : ∀ v, (t v).1 0 = v)
    (y : ∀ v, L.multiplicitySpace (t v)) :
    ∃! x : ∀ τ, L.multiplicitySpace τ, L.IsSymmetrized x ∧ ∀ v, x (t v) = y v := by
  obtain ⟨hi, hs⟩ := L.bijective_symmetrized (k := k) t ht
  obtain ⟨x, hx⟩ := hs y
  exact ⟨x.1, ⟨x.2, congrFun hx⟩, fun z hz =>
    congrArg Subtype.val (@hi ⟨z, hz.1⟩ x ((funext hz.2).trans hx.symm))⟩

/-- Property: the modified 6j-symbol is a linear form on the tensor product of the four symmetrised
multiplicity modules: it is linear in the vector at each vertex. -/
theorem exists_multilinearMap (hC : IsAmbidextrousSpherical k 𝒞 X d) (L : TetrahedralLabelling C)
    (hL : ∀ a b h, IsGenericSimple k 𝒞 X (L.edgeEnd a b h).1)
    (t : Fin 4 → alternatingGroup (Fin 4)) (ht : ∀ v, (t v).1 0 = v) :
    ∃ Φ : MultilinearMap k (fun v => L.multiplicitySpace (t v)) k, ∀ x, L.IsSymmetrized x →
      L.modifiedSixJ k (IsGenericSimple k 𝒞 X) d x = Φ fun v => x (t v) :=
  hC.isPairwiseAmbidextrous.exists_multilinearMap L hL t ht

/-- Property: cut at any edge and any point, in any drawing, the graph of a tetrahedron with
generic simple colours gives its modified 6j-symbol. -/
theorem cutValue_eq_modifiedSixJ (hC : IsAmbidextrousSpherical k 𝒞 X d) (L : TetrahedralLabelling C)
    (hL : ∀ a b h, IsGenericSimple k 𝒞 X (L.edgeEnd a b h).1) (x : ∀ τ, L.multiplicitySpace τ)
    (P : MarkedDrawing C) (hP : IsGenericSimple k 𝒞 X P.edge.1)
    (hG : (L.tetrahedralGraph x).SameGraph P) :
    P.cutValue k d = L.modifiedSixJ k (IsGenericSimple k 𝒞 X) d x :=
  hC.isPairwiseAmbidextrous.cutValue_eq_modifiedSixJ_of_sameGraph hL x hP hG

/-- Property: the rotations of the tetrahedron keep the modified 6j-symbol. -/
theorem modifiedSixJ_relabel (hC : IsAmbidextrousSpherical k 𝒞 X d) (L : TetrahedralLabelling C)
    (hL : ∀ a b h, IsGenericSimple k 𝒞 X (L.edgeEnd a b h).1) (x : ∀ τ, L.multiplicitySpace τ)
    (hx : L.IsSymmetrized x) (σ : alternatingGroup (Fin 4)) :
    (L.relabel σ).modifiedSixJ k (IsGenericSimple k 𝒞 X) d (fun τ => x (σ * τ)) =
      L.modifiedSixJ k (IsGenericSimple k 𝒞 X) d x :=
  hC.isPairwiseAmbidextrous.isRelabelInvariant σ L hL x hx

/-- Property: reversing an edge keeps symmetrised families and the modified 6j-symbol. -/
theorem modifiedSixJ_reverseVectors (hC : IsAmbidextrousSpherical k 𝒞 X d)
    (L : TetrahedralLabelling C) (hL : ∀ a b h, IsGenericSimple k 𝒞 X (L.edgeEnd a b h).1)
    (x : ∀ τ, L.multiplicitySpace τ) (hx : L.IsSymmetrized x) (s : Sym2 (Fin 4)) :
    (L.reverse s).IsSymmetrized (L.reverseVectors s x) ∧
      (L.reverse s).modifiedSixJ k (IsGenericSimple k 𝒞 X) d (L.reverseVectors s x) =
        L.modifiedSixJ k (IsGenericSimple k 𝒞 X) d x :=
  ⟨IsSymmetrized.reverseVectors L hx s,
    hC.isPairwiseAmbidextrous.modifiedSixJ_reverse L hL s x⟩

/-- Property: generic simples are abundant, in the sense of cut independence for arbitrary colours,
when every generic degree has a simple object and products of generic simples are not zero. -/
theorem abundant_of_exists_simple (hC : IsRelativeSpherical k 𝒞 X d)
    (hsimple : ∀ g : G, g ∉ X → ∃ V : C, 𝒞 g V ∧ ModifiedTrace.IsSimple k V)
    (htensor : ∀ V W : C, IsGenericSimple k 𝒞 X V → IsGenericSimple k 𝒞 X W →
      ¬Limits.IsZero (V ⊗ W))
    (g : G) (V : C) (hV : IsGenericSimple k 𝒞 X V) :
    ∃ (e : G) (U : C), g + e ∉ X ∧ 𝒞 e U ∧ IsGenericSimple k 𝒞 X U ∧
      ¬Limits.IsZero ((Uᘁ : C) ⊗ V) := by
  obtain ⟨e, he, hge⟩ := hC.small.exists_notMem_add_notMem g
  obtain ⟨U, heU, hU⟩ := hsimple e he
  exact ⟨e, U, hge, heU, ⟨hU, e, he, heU⟩,
    htensor _ _ (hC.isGenericSimple_rightDual ⟨hU, e, he, heU⟩) hV⟩

end Symmetries

/-! ### One colour in `I₀` -/

section Mixed

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {d : C → k} (hC : IsAmbidextrousSpherical k 𝒞 X d)
  (hdec : ∀ V : C, ∃ (n : ℕ) (g : Fin n → G) (W : Fin n → C) (b : Limits.Bicone W),
    b.pt = V ∧ Nonempty b.IsBilimit ∧ ∀ i, 𝒞 (g i) (W i))
  (hsimple : ∀ g : G, g ∉ X → ∃ V : C, 𝒞 g V ∧ ModifiedTrace.IsSimple k V)
  (htensor : ∀ V W : C, IsGenericSimple k 𝒞 X V → IsGenericSimple k 𝒞 X W →
    ¬Limits.IsZero (V ⊗ W))
  (L : TetrahedralLabelling C) (hL : ∃ a b h, IsGenericSimple k 𝒞 X (L.edgeEnd a b h).1)
  (x : ∀ τ, L.multiplicitySpace τ) (hx : L.IsSymmetrized x)
include hC hdec hsimple htensor hL hx

/-- Property: with arbitrary colours on the other edges, a cut at any edge with a generic simple
colour gives the modified 6j-symbol, so the choice of this edge does not matter. -/
theorem cutValue_eq_modifiedSixJ_of_exists (P : MarkedDrawing C)
    (hP : IsGenericSimple k 𝒞 X P.edge.1) (hG : (L.tetrahedralGraph x).SameGraph P) :
    P.cutValue k d = L.modifiedSixJ k (IsGenericSimple k 𝒞 X) d x :=
  hC.isPairwiseAmbidextrous.cutValue_eq_modifiedSixJ_of_exists (hC.hasShifts hdec hsimple htensor)
    hL hx hP hG

/-- Property: the rotations of the tetrahedron keep the modified 6j-symbol when one colour is
generic simple and the others are arbitrary. -/
theorem modifiedSixJ_relabel_of_exists (σ : alternatingGroup (Fin 4)) :
    (L.relabel σ).modifiedSixJ k (IsGenericSimple k 𝒞 X) d (fun τ => x (σ * τ)) =
      L.modifiedSixJ k (IsGenericSimple k 𝒞 X) d x :=
  hC.isPairwiseAmbidextrous.modifiedSixJ_relabel_of_exists (hC.hasShifts hdec hsimple htensor) hL
    hx σ

/-- Property: so do the reversals of its edges. -/
theorem modifiedSixJ_reverse_of_exists (s : Sym2 (Fin 4)) :
    (L.reverse s).modifiedSixJ k (IsGenericSimple k 𝒞 X) d (L.reverseVectors s x) =
      L.modifiedSixJ k (IsGenericSimple k 𝒞 X) d x :=
  hC.isPairwiseAmbidextrous.modifiedSixJ_reverse_of_exists (hC.hasShifts hdec hsimple htensor) hL
    hx s

end Mixed

/-! ### The symbol of six indices as a number -/

section Numbers

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {d : C → k} {I : Type} {star : I → I} {V : I → C} {D : BasicData star V}

/-- Property: for basic data `V i ≅ (V i*)ᘁ` and compatible vectors in the multiplicity modules
`Hom(𝟙, V a ⊗ V b ⊗ V c)` the modified 6j-symbol of six indices is a number, with the published
symmetries. -/
theorem symbol_eq_symbol (x : D.Choice) (hC : IsAmbidextrousSpherical k 𝒞 X d)
    (hV : ∀ i, IsGenericSimple k 𝒞 X (V i)) (i j e l m n : I) :
    x.symbol k (IsGenericSimple k 𝒞 X) d i j e l m n =
        x.symbol k (IsGenericSimple k 𝒞 X) d j (star e) (star i) m n l ∧
      x.symbol k (IsGenericSimple k 𝒞 X) d i j e l m n =
        x.symbol k (IsGenericSimple k 𝒞 X) d e l m (star n) i (star j) :=
  have h := x.symbol_symm hC hV i j e l m n
  ⟨h.1.symm, h.2.symm⟩

open QuantumGroup.SemiRestricted QuantumGroup.SemiRestricted.WeightRep CGP

/-- Likely misprint, as we read it: the symbols have the published symmetries, but no function with these symmetries takes
the published value for `k = i + j`, `l = n - j`, `m = n + i`. -/
theorem misprint_middle_row {d : WeightRep 3 → ℂ}
    (hC : IsAmbidextrousSpherical ℂ (hasDegree 3) integralDegrees d)
    {D : BasicData dualIndex weightModule} (x : D.Choice) :
    IsTetrahedral (x.symbol ℂ genericModules d) ∧ ¬∃ S : SixIndexFunction, IsTetrahedral S ∧
      ∀ i j k l m n : NonInteger, (k : ℂ) = i + j → (l : ℂ) = n - j → (m : ℂ) = n + i →
        S i j k l m n = -(qPow 3 (i + j - n) + qPow 3 (i - j + n) + qPow 3 (-i + j + n) +
          qPow 3 (i - j - n) + qPow 3 (-i + j - n) + qPow 3 (-i - j + n)) :=
  ⟨isTetrahedral_symbol hC x, fun ⟨_, hS, h⟩ => not_isTetrahedral_mid h hS⟩

/-- Likely misprint, as we read it: the symbols of the chosen vectors satisfy the published orthonormality relation, but
no function with this relation and the published symmetries takes the published value for
`k = i + j`, `l = n - j`, `m = n + i + 2`. -/
theorem misprint_mixed_row {d : WeightRep 3 → ℂ}
    (hC : IsAmbidextrousSpherical ℂ (hasDegree 3) integralDegrees d)
    (hd : ∀ c : NonInteger, d (weightModule c) = (qBrace 3 (c - 1) * qBrace 3 (c - 2))⁻¹) :
    IsOrthonormal (fun c => d (weightModule c)) (slTwoChoice.symbol ℂ genericModules d) ∧
      ¬∃ S : SixIndexFunction, (IsTetrahedral S ∧ IsOrthonormal (fun c => d (weightModule c)) S) ∧
        ∀ i j k l m n : NonInteger, (k : ℂ) = i + j → (l : ℂ) = n - j → (m : ℂ) = n + i + 2 →
          S i j k l m n = qBrace 3 (j + 2) * qBrace 3 (n + 1) := by
  refine ⟨isOrthonormal_slTwoChoice hC fun c h => hd ⟨c, h⟩, fun ⟨_, ⟨hS, ho⟩, h⟩ => ?_⟩
  rw [funext hd] at ho
  exact not_isOrthonormal_top_mid h hS ho

end Numbers

/-! ### The cut graph as a composite, and degrees -/

section Composite

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Every morphism into a product of two is a vector with its last leg bent down. -/
theorem exists_splitLast {A B D : C} (D' : C) [ExactPairing D' D] (f : D' ⟶ A ⊗ B) :
    ∃ x : 𝟙_ C ⟶ A ⊗ (B ⊗ D), Pivotal.splitLast D' x = f := by
  refine ⟨η_ D' D ≫ f ▷ D ≫ (α_ A B D).hom, ?_⟩
  dsimp only [Pivotal.splitLast]
  calc
    _ = 𝟙 _ ⊗≫ η_ D' D ▷ D' ⊗≫ (f ▷ (D ⊗ D') ≫ (A ⊗ B) ◁ ε_ D' D) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (η_ D' D ▷ D' ⊗≫ D' ◁ ε_ D' D) ⊗≫ f ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- Every morphism out of a dual is a vector with its first leg bent down. -/
theorem exists_splitFirst {A W : C} (A' : C) [ExactPairing A A'] (g : A' ⟶ W) :
    ∃ x : 𝟙_ C ⟶ A ⊗ W, Pivotal.splitFirst A' x = g := by
  refine ⟨η_ A A' ≫ A ◁ g, ?_⟩
  dsimp only [Pivotal.splitFirst]
  calc
    _ = 𝟙 _ ⊗≫ A' ◁ η_ A A' ⊗≫ ((A' ⊗ A) ◁ g ≫ ε_ A A' ▷ W) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (A' ◁ η_ A A' ⊗≫ ε_ A A' ▷ A') ⊗≫ g ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

variable [RightRigidCategory C] [PivotalCategoryB C]

attribute [local instance] edgePairing

/-- Two splits and two joins of the ends of a labelled tetrahedron. -/
structure SplitsAndJoins (L : TetrahedralLabelling C) where
  /-- A split at the vertex `0`. -/
  split₀ : L.edgeObj 2 0 (by decide) ⟶ L.edgeObj 0 1 (by decide) ⊗ L.edgeObj 0 3 (by decide)
  /-- A split at the vertex `1`. -/
  split₁ : L.edgeObj 0 1 (by decide) ⟶ L.edgeObj 1 2 (by decide) ⊗ L.edgeObj 1 3 (by decide)
  /-- A join at the vertex `3`. -/
  join₃ : L.edgeObj 1 3 (by decide) ⊗ L.edgeObj 0 3 (by decide) ⟶ L.edgeObj 3 2 (by decide)
  /-- A join at the vertex `2`. -/
  join₂ : L.edgeObj 1 2 (by decide) ⊗ L.edgeObj 3 2 (by decide) ⟶ L.edgeObj 2 0 (by decide)

/-- The composite that compares the two bracketings of a product of three objects. -/
def SplitsAndJoins.composite {L : TetrahedralLabelling C} (F : SplitsAndJoins L) :
    L.edgeObj 2 0 (by decide) ⟶ L.edgeObj 2 0 (by decide) :=
  F.split₀ ≫ F.split₁ ▷ L.edgeObj 0 3 (by decide) ≫ (α_ _ _ _).hom ≫
    L.edgeObj 1 2 (by decide) ◁ F.join₃ ≫ F.join₂

/-- Property: in any pivotal category the tetrahedral graph cut at the edge from `2` to `0` is the
composite that compares the two bracketings of a product of three objects. Every two splits and two
joins come from vectors at the four vertices. -/
theorem exists_vectors_cutEnd_eq_composite (L : TetrahedralLabelling C) (F : SplitsAndJoins L) :
    ∃ φ : ∀ v, L.multiplicitySpace (frame v), ∀ x : ∀ τ, L.multiplicitySpace τ,
      (∀ v, x (frame v) = φ v) → (L.tetrahedralGraph x).cutEnd = F.composite := by
  obtain ⟨f₁, f₂, f₃, f₄⟩ := F
  obtain ⟨φ₀, h₀⟩ := exists_splitLast (D := L.edgeObj 0 2 (vertex_ne rfl))
    (L.edgeObj 2 0 (vertex_ne rfl)) f₁
  obtain ⟨φ₁, h₁⟩ := exists_splitLast (D := L.edgeObj 1 0 (vertex_ne rfl))
    (L.edgeObj 0 1 (vertex_ne rfl)) f₂
  obtain ⟨φ₃, h₃⟩ := exists_splitFirst (A := L.edgeObj 3 0 (vertex_ne rfl))
    (L.edgeObj 0 3 (vertex_ne rfl)) (tensorLeftHomEquiv (L.edgeObj 0 3 (vertex_ne rfl))
      (L.edgeObj 3 1 (vertex_ne rfl)) (L.edgeObj 1 3 (vertex_ne rfl))
      (L.edgeObj 3 2 (vertex_ne rfl)) f₃)
  obtain ⟨φ₂, h₂⟩ := exists_splitLast (D := L.edgeObj 2 1 (vertex_ne rfl))
    (L.edgeObj 1 2 (vertex_ne rfl)) (tensorRightHomEquiv (L.edgeObj 1 2 (vertex_ne rfl))
      (L.edgeObj 3 2 (vertex_ne rfl)) (L.edgeObj 2 3 (vertex_ne rfl))
      (L.edgeObj 2 0 (vertex_ne rfl)) f₄)
  refine ⟨fun v => match v with | 0 => φ₀ | 1 => φ₁ | 2 => φ₂ | 3 => φ₃, fun x hx => ?_⟩
  erw [cutEnd_tetrahedralGraph, hx 0, hx 1, hx 2, hx 3]
  dsimp only [tetraEnd]
  erw [h₀, h₁, h₂, h₃, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

end Composite

section Vanishing

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {d : C → k}

/-- Property: the degrees of the three ends at a vertex must cancel. Where they do not, the modified
6j-symbol is zero, whatever the vectors. -/
theorem modifiedSixJ_eq_zero_of_degree (hC : IsAmbidextrousSpherical k 𝒞 X d)
    (L : TetrahedralLabelling C) (hL : ∀ a b h, IsGenericSimple k 𝒞 X (L.edgeEnd a b h).1)
    (g : Fin 4 → Fin 4 → G) (hg : ∀ a b h, 𝒞 (g a b) (signedEnd id (L.edgeEnd a b h)))
    (v : Fin 4) (hv : ∀ τ : alternatingGroup (Fin 4), τ.1 0 = v →
      g v (τ.1 1) + (g v (τ.1 3) + g v (τ.1 2)) ≠ 0)
    (x : ∀ τ, L.multiplicitySpace τ) :
    L.modifiedSixJ k (IsGenericSimple k 𝒞 X) d x = 0 := by
  obtain ⟨Ψ, hΨ⟩ := hC.isPairwiseAmbidextrous.exists_multilinearMap_frame L hL
  rw [hΨ]
  refine Ψ.map_coord_zero v (hC.grading.eq_zero_of_ne hC.unit_mem
    (hC.grading.tensor_mem (hg _ _ _) (hC.grading.tensor_mem (hg _ _ _) (hg _ _ _))) ?_ _)
  have h := hv (frame v) (frame_apply_zero v)
  rw [frame_apply_zero]
  exact h.symm

end Vanishing

/-- Example: three lines of degree one leave the vertex `0`, so the symbol is zero. -/
theorem modifiedSixJ_const_eq_zero (c : ℚ) (hc : c ≠ 0)
    (x : ∀ τ, constLabelling.multiplicitySpace τ) :
    constLabelling.modifiedSixJ ℚ generic (fun y => c * signDim y) x = 0 :=
  modifiedSixJ_eq_zero_of_degree (isAmbidextrousSpherical_signDim c hc) constLabelling
    (fun _ _ _ => isGenericSimple_line (by simp)) (fun a b => if a < b then 1 else -1)
    (fun a b h => by
      rcases lt_or_gt_of_ne h with h1 | h1
      · simp [constLabelling, signedEnd, degree, h1]
      · simp [constLabelling, signedEnd, degree, not_lt.2 h1.le]
        rfl)
    0 (by decide +kernel) x

/-! ### The graph with six labels -/

section SixLabels

variable {C : Type u}

/-- The ends at the four vertices: the triples `(i, j, e*)`, `(e, l, m*)`, `(n, l*, j*)` and
`(m, n*, i*)` in their cyclic orders, a star marking an edge that goes out. -/
theorem ends_gptLabelling (i j e l m n : C) :
    ∃ τ : Fin 4 → alternatingGroup (Fin 4), (∀ a, (τ a).1 0 = a) ∧
      (gptLabelling i j e l m n).ends (τ 3) = [(i, true), (j, true), (e, false)] ∧
      (gptLabelling i j e l m n).ends (τ 1) = [(e, true), (l, true), (m, false)] ∧
      (gptLabelling i j e l m n).ends (τ 0) = [(n, true), (l, false), (j, false)] ∧
      (gptLabelling i j e l m n).ends (τ 2) = [(m, true), (n, false), (i, false)] :=
  ⟨![frame 0 * turn * turn, frame 1 * turn, frame 2 * turn * turn, frame 3 * turn * turn],
    by decide +kernel, rfl, rfl, rfl, rfl⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Property: the vectors at the vertex of `i`, `j` and `e*` are the morphisms `e ⟶ i ⊗ j` with the
end `e` bent up. -/
theorem bijective_bend (i j e l m n : C) :
    Function.Bijective fun y : e ⟶ i ⊗ j =>
      (show (gptLabelling i j e l m n).multiplicitySpace (frame 3 * turn * turn) from
        η_ e (eᘁ : C) ≫ y ▷ (eᘁ : C) ≫ (α_ i j (eᘁ : C)).hom) := by
  have h : Function.Bijective fun y : e ⟶ i ⊗ j =>
      η_ e (eᘁ : C) ≫ y ▷ (eᘁ : C) ≫ (α_ i j (eᘁ : C)).hom := by
    convert ((Iso.homFromEquiv (λ_ e) (Z := i ⊗ j)).symm.trans
      ((tensorRightHomEquiv (𝟙_ C) e (eᘁ : C) (i ⊗ j)).trans
        (Iso.homToEquiv (α_ i j (eᘁ : C)) (Z := 𝟙_ C)))).bijective using 1
    funext y
    simp [tensorRightHomEquiv, Iso.homToEquiv, Iso.homFromEquiv, ← unitors_inv_equal]
  exact h

/-- The rotation of order three about the vertex of the face of the first three labels. -/
def faceRotation : alternatingGroup (Fin 4) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩

/-- The published rotation of the labels: `(j, e*, i*, m, n, l)` is `(i, j, e, l, m, n)` with the
edges of `i` and `e` reversed and the tetrahedron rotated. -/
theorem gptLabelling_rotate (i j e l m n : C) :
    (((gptLabelling i j e l m n).reverse s(2, 3)).reverse s(1, 3)).relabel faceRotation =
      gptLabelling j (eᘁ : C) (iᘁ : C) m n l := by
  simp only [relabel, gptLabelling, TetrahedralLabelling.mk.injEq]
  funext a b h
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | rfl

/-- The rotation of order three about the vertex of the face of the labels `n, l, j`. -/
def otherRotation : alternatingGroup (Fin 4) :=
  ⟨Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩

/-- The published second rotation of the labels: `(e, l, m, n*, i, j*)` is `(i, j, e, l, m, n)`
with the edges of `n` and `j` reversed and the tetrahedron rotated. -/
theorem gptLabelling_rotate' (i j e l m n : C) :
    (((gptLabelling i j e l m n).reverse s(0, 2)).reverse s(0, 3)).relabel otherRotation =
      gptLabelling e l m (nᘁ : C) i (jᘁ : C) := by
  simp only [relabel, gptLabelling, TetrahedralLabelling.mk.injEq]
  funext a b h
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | rfl

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [PivotalCategoryB C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {G : Type} [AddCommGroup G]
  {𝒞 : G → ObjectProperty C} {X : Set G} {d : C → k}

/-- The vectors after the reversal of the edges of `i` and `e` and the rotation. -/
def faceVectors (L : TetrahedralLabelling C) (x : ∀ τ, L.multiplicitySpace τ)
    (τ : alternatingGroup (Fin 4)) :
    (((L.reverse s(2, 3)).reverse s(1, 3)).relabel faceRotation).multiplicitySpace τ :=
  (L.reverse s(2, 3)).reverseVectors s(1, 3) (L.reverseVectors s(2, 3) x) (faceRotation * τ)

/-- The published symmetry: the symbols of `(j, e*, i*, m, n, l)` and of `(i, j, e, l, m, n)`
agree under the transport of the vectors, for generic simple labels. -/
theorem modifiedSixJ_gptLabelling_rotate (hC : IsAmbidextrousSpherical k 𝒞 X d) (i j e l m n : C)
    (hL : ∀ y ∈ [i, j, e, l, m, n], IsGenericSimple k 𝒞 X y)
    (x : ∀ τ, (gptLabelling i j e l m n).multiplicitySpace τ)
    (hx : (gptLabelling i j e l m n).IsSymmetrized x) :
    TetrahedralLabelling.modifiedSixJ _ k (IsGenericSimple k 𝒞 X) d (faceVectors _ x) =
      TetrahedralLabelling.modifiedSixJ _ k (IsGenericSimple k 𝒞 X) d x := by
  have hp := hC.isPairwiseAmbidextrous
  have hL : ∀ a b h, IsGenericSimple k 𝒞 X ((gptLabelling i j e l m n).edgeEnd a b h).1 := by
    intro a b h
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl h | exact hL _ (by simp [gptLabelling, gptEdge])
  have hrev : ∀ (L : TetrahedralLabelling C) (s : Sym2 (Fin 4)),
      (∀ a b h, IsGenericSimple k 𝒞 X (L.edgeEnd a b h).1) →
        ∀ a b h, IsGenericSimple k 𝒞 X ((L.reverse s).edgeEnd a b h).1 := by
    intro L s hL a b h
    change IsGenericSimple k 𝒞 X (reverseIf _ (L.edgeEnd a b h)).1
    cases decide (s(a, b) = s)
    exacts [hL a b h, hp.dual_mem (hL a b h)]
  have h₁ := modifiedSixJ_reverseVectors hC _ hL x hx s(2, 3)
  have h₂ := modifiedSixJ_reverseVectors hC _ (hrev _ _ hL) _ h₁.1 s(1, 3)
  exact (modifiedSixJ_relabel hC _ (hrev _ _ (hrev _ _ hL)) _ h₂.1 faceRotation).trans
    (h₂.2.trans h₁.2)

end SixLabels

/-! ### Graphs with one four-valent vertex and ambidexterity -/

section Ambidexterity

attribute [local instance] leftDualPairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Property: if the number `d(V)⟨T_V⟩` of a graph does not depend on the edge in `A` at which it
is cut, as for an ambidextrous pair, then `d` satisfies the law of relative spherical categories on
every `V ⊗ W` with `V`, `W` in `A`. -/
theorem ambidextrous_of_cutValue_eq {k : Type w} [Field k] [Preadditive C] [Linear k C]
    {A : ObjectProperty C} {d : C → k} (hA : ∀ V, A V → ModifiedTrace.IsSimple k V)
    (h : ∀ P P' : MarkedDrawing C, A P.edge.1 → A P'.edge.1 → P.SameGraph P' →
      P.cutValue k d = P'.cutValue k d)
    (V W : C) (hV : A V) (hW : A W) (f : V ⊗ W ⟶ V ⊗ W) (a b : k)
    (ha : TensorCat.partialTracePlus pivotalNatIso f = a • 𝟙 V)
    (hb : TensorCat.partialTraceMinus pivotalNatIso f = b • 𝟙 W) :
    d V * a = d W * b := by
  rw [partialTracePlus_eq_ptrRight] at ha
  rw [partialTraceMinus_eq_ptrLeft] at hb
  have h1 := h (cutAtV f) (cutAtW f) hV hW rfl
  dsimp only [MarkedDrawing.cutValue] at h1
  rw [cutEnd_cutAtV, cutEnd_cutAtW, ha, hb] at h1
  change d V * TensorCat.endScalar k (a • 𝟙 V) = d W * TensorCat.endScalar k (b • 𝟙 W) at h1
  rwa [TensorCat.endScalar_smul_id k (hA V hV).id_ne_zero,
    TensorCat.endScalar_smul_id k (hA W hW).id_ne_zero] at h1

/-- Equivalence with the ambidextrous pairs of Costantino, Geer and Patureau-Mirand: in a category
relative spherical for some `d₀`, with the abundance hypotheses, a nowhere zero `d` invariant
under duality makes it relative spherical exactly when the number `d(V)⟨T_V⟩` of every graph is
independent of the generic edge at which it is cut. -/
theorem isRelativeSpherical_iff_cutValue_eq {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {G : Type} [AddCommGroup G]
    {𝒞 : G → ObjectProperty C} {X : Set G} {d₀ d : C → k}
    (h₀ : IsRelativeSpherical k 𝒞 X d₀)
    (hdec : ∀ V : C, ∃ (n : ℕ) (g : Fin n → G) (W : Fin n → C) (b : Limits.Bicone W),
      b.pt = V ∧ Nonempty b.IsBilimit ∧ ∀ i, 𝒞 (g i) (W i))
    (hsimple : ∀ g : G, g ∉ X → ∃ V : C, 𝒞 g V ∧ ModifiedTrace.IsSimple k V)
    (htensor : ∀ V W : C, IsGenericSimple k 𝒞 X V → IsGenericSimple k 𝒞 X W →
      ¬Limits.IsZero (V ⊗ W))
    (hne : ∀ V, IsGenericSimple k 𝒞 X V → d V ≠ 0)
    (hdual : ∀ V, IsGenericSimple k 𝒞 X V → d (Vᘁ : C) = d V) :
    IsRelativeSpherical k 𝒞 X d ↔
      ∀ P P' : MarkedDrawing C, IsGenericSimple k 𝒞 X P.edge.1 →
        IsGenericSimple k 𝒞 X P'.edge.1 → P.SameGraph P' →
          P.cutValue k d = P'.cutValue k d :=
  ⟨fun h _ _ hP hP' hG => (FurtherTheorems.RelativeSpherical.isPairwiseAmbidextrous_of_isGrading
      h.small h.grading h.isSemisimpleClass (fun _ => Iff.rfl) h.isTrivalentAmbidextrous hsimple
        htensor).cutValue_eq_of_sameGraph (h.hasShifts hdec hsimple htensor) hP hP' hG,
    fun h => IsAmbidextrousSpherical.toIsRelativeSpherical <| .of_ambidextrous h₀.unit_simple
      h₀.small h₀.grading h₀.unit_mem h₀.generic_semisimple h₀.generic_hom_eq_zero
        (fun g hg => (h₀.generic_finite g hg).imp fun _ ⟨S, hS⟩ => ⟨S, hS.2⟩)
          hne hdual
            (ambidextrous_of_cutValue_eq (fun _ hU => hU.1) h)⟩

end Ambidexterity

/-! ### The colours of a graph -/

section Colours

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A : ObjectProperty C}

/-- A circle coloured `y` below a circle coloured `x`, marked on the upper one. -/
def twoCircles (x y : C) : MarkedDrawing C where
  before := []
  edge := (x, true)
  after := [(x, false)]
  lower := (cupRight (graphCoupons C) y true ≫ capRight (graphCoupons C) y true) ≫
    cupRight (graphCoupons C) x true
  upper := capRight (graphCoupons C) x true

/-- All colours lie in `A` exactly when no row meets a colour outside `A`. -/
theorem isColouredBy_iff (P : MarkedDrawing C) : P.IsColouredBy A ↔
    ¬ModifiedTrace.HasColoredRow (fun c => ¬A c) (P.lower ≫ P.upper) := by
  constructor
  · rintro h ⟨r, f, g, hfg, e, he, hA⟩
    exact hA (h r f g hfg.symm e he)
  · intro h r f g hfg e he
    by_contra hA
    exact h ⟨r, f, g, hfg.symm, e, he, hA⟩

/-- Two circles are coloured by `A` exactly when both colours lie in it. -/
theorem isColouredBy_twoCircles (x y : C) :
    (twoCircles x y).IsColouredBy A ↔ A x ∧ A y := by
  rw [isColouredBy_iff]
  simp only [twoCircles, ModifiedTrace.hasColoredRow_comp,
    (ModifiedTrace.hasColoredRow_turn _ _).1, (ModifiedTrace.hasColoredRow_turn _ _).2.2.1]
  simp [id]
  tauto

/-- Non-example: one circle of another colour spoils it, although it misses the marked row. -/
theorem not_isColouredBy_twoCircles :
    ¬(twoCircles (line 1) (line 2)).IsColouredBy (fun z => z.deg = 1) := fun h => by
  simpa using ((isColouredBy_twoCircles _ _).1 h).2

/-- Example: two circles side by side may exchange their heights. -/
theorem sameGraph_twoCircles [PivotalCategoryB C] (x y : C) :
    (twoCircles x y).SameGraph (twoCircles y x) :=
  Quot.sound (Or.inl ⟨[], [], [], [],
    cupRight (graphCoupons C) y true ≫ capRight (graphCoupons C) y true,
    cupRight (graphCoupons C) x true ≫ capRight (graphCoupons C) x true,
    [], [], 𝟙 _, 𝟙 _, rfl, rfl⟩)

/-- Property: the six colours of a tetrahedron are all colours of its graph. -/
theorem isColouredBy_tetrahedralGraph (L : TetrahedralLabelling C)
    (hL : ∀ a b h, A (L.edgeEnd a b h).1) (x : ∀ τ, L.multiplicitySpace τ) :
    (L.tetrahedralGraph x).IsColouredBy A :=
  (isColouredBy_iff _).2
    (ModifiedTrace.not_hasColoredRow_tetrahedralGraph (fun a b h hn => hn (hL a b h)) x)

/-- Property: the colours of a graph do not depend on its drawing or on the marked point. -/
theorem isColouredBy_congr [PivotalCategoryB C] {P P' : MarkedDrawing C} (h : P.SameGraph P') :
    P.IsColouredBy A ↔ P'.IsColouredBy A := by
  rw [isColouredBy_iff, isColouredBy_iff,
    ModifiedTrace.hasColoredRow_iff_of_sphereMoves (Quot.eqvGen_exact h)]

end Colours

/-! ### Moves at a vertex and along a strand -/

section VertexMoves

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- A loop at a two-valent vertex with its first end bent round below it. -/
def bentVertexLoop (x : C) (φ : 𝟙_ C ⟶ rowObj (endRow id [(x, true), (x, false)])) :
    MarkedDrawing C where
  before := []
  edge := (x, false)
  after := [(x, true)]
  lower := (leftStrands []).map
    ((rightStrands []).map (bendVertex (graphCoupons C) x true [(x, false)] φ))
  upper := capLeft (graphCoupons C) x true

/-- The loop at that vertex read from its other end, the vector turned. -/
def turnedVertexLoop (x : C) (φ : 𝟙_ C ⟶ rowObj (endRow id [(x, true), (x, false)])) :
    MarkedDrawing C where
  before := []
  edge := (x, false)
  after := [(x, true)]
  lower := (leftStrands []).map ((rightStrands []).map (vertexLayer (graphCoupons C)
    [(x, false), (x, true)]
    ((denote (graphCoupons C)).map (bendVertex (graphCoupons C) x true [(x, false)] φ))))
  upper := capLeft (graphCoupons C) x true

/-- A vertex bent round is the vertex read from its next edge with the turned vector. -/
theorem sameGraph_vertexLoop (x : C) (φ : 𝟙_ C ⟶ rowObj (endRow id [(x, true), (x, false)])) :
    (bentVertexLoop x φ).SameGraph (turnedVertexLoop x φ) :=
  Quot.sound (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, true, [(x, false)], φ, [], [], 𝟙 _,
    capLeft (graphCoupons C) x true, (Category.id_comp _).symm, (Category.id_comp _).symm⟩))))

/-- A circle with a zigzag in the half that runs up. -/
def zigzagCircle (x : C) : MarkedDrawing C where
  before := []
  edge := (x, true)
  after := [(x, false)]
  lower := cupRight (graphCoupons C) x true ≫
    (leftStrands []).map ((rightStrands [(x, false)]).map
      ((rightStrands [(x, true)]).map (cupRight (graphCoupons C) x true) ≫
        (leftStrands [(x, true)]).map (capLeft (graphCoupons C) x true)))
  upper := capRight (graphCoupons C) x true

/-- Straightening a zigzag does not change the graph. -/
theorem sameGraph_zigzagCircle (x : C) : (zigzagCircle x).SameGraph (circleUp x) :=
  Quot.sound (Or.inr (Or.inl ⟨x, true, [], [(x, false)], cupRight (graphCoupons C) x true,
    capRight (graphCoupons C) x true, Category.assoc _ _ _,
    (congrArg (cupRight (graphCoupons C) x true ≫ ·) ((congrArg (· ≫ capRight _ x true)
      ((congrArg (leftStrands []).map ((rightStrands [(x, false)]).map_id _)).trans
        ((leftStrands []).map_id _))).trans (Category.id_comp _))).symm⟩))

omit [PivotalCategoryB C] in
/-- A graph may be cut at a strand that runs down, and several strands may stand beside the
point. -/
theorem exists_edge_down_and_beside :
    (∃ P : MarkedDrawing Line, P.edge.2 = false) ∧
      ∃ P : MarkedDrawing Line, 2 ≤ P.before.length + P.after.length :=
  ⟨⟨circleDown (line 1), rfl⟩, ⟨cutAtV (𝟙 (line 1 ⊗ line 2)), by decide⟩⟩

end VertexMoves

/-! ### The pieces of a drawing -/

section Pieces

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A : ObjectProperty C}

/-- Property: one layer reaches the empty row only by joining two neighbouring ends of one colour
with opposite directions. So a drawing has turning points and vertices with upward ends alone: no
boxes with ends below, no pairings of two colours, no arc changing direction. -/
theorem row_of_upper_length_one (P : MarkedDrawing C) (h : Quiver.Path.length P.upper = 1) :
    ∃ (x : C) (b : Bool), P.before ++ P.edge :: P.after = [(x, b), (x, !b)] := by
  suffices key : ∀ (r : List (C × Bool))
      (u : drawingRow (graphCoupons C) r ⟶ drawingRow (graphCoupons C) []),
      Quiver.Path.length u = 1 → r ≠ [] → ∃ (x : C) (b : Bool), r = [(x, b), (x, !b)] from
    key _ P.upper h (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
  intro r u hu hr
  obtain ⟨s, f, l, hf, rfl⟩ : ∃ (s : Drawings (graphCoupons C))
      (f : drawingRow (graphCoupons C) r ⟶ s) (l : _), Quiver.Path.length f = 0 ∧
        u = Quiver.Path.cons f l := by
    cases u with
    | nil => simp [Quiver.Path.length] at hu
    | cons f l => exact ⟨_, f, l, Nat.succ_injective hu, rfl⟩
  obtain rfl := Quiver.Path.eq_of_length_zero f hf
  obtain ⟨⟨p', piece, q'⟩, hdom, hcod⟩ := l
  dsimp only at hdom hcod
  obtain ⟨hp, hc, hq⟩ : p' = [] ∧ pieceCod (graphCoupons C) piece = [] ∧ q' = [] := by
    simpa [drawingRow] using hcod
  subst hp hq
  simp only [List.nil_append, List.append_nil] at hdom
  rcases piece with ⟨a, φ⟩ | ⟨x, b, _ | _⟩ | z
  · exact absurd hdom.symm hr
  · simp [pieceCod] at hc
  · exact ⟨x, b, hdom.symm⟩
  · exact z.elim

/-- A theta graph with edges of three colours, cut at the middle edge: one vertex below the point
and one above it. -/
def thetaGraph : MarkedDrawing Line :=
  ⟨[(line 1, true)], (line 2, true), [(line 3, false)],
    vertexLayer (graphCoupons Line) [(line 1, true), (line 2, true), (line 3, false)] 0,
    drawingLayer (graphCoupons Line) [(line 1, true), (line 2, true), (line 3, false)]
        (.inl ⟨[(line 3, true), (line 2, false), (line 1, false)], 0⟩) [] _ _ rfl rfl ≫
      (leftStrands [(line 1, true), (line 2, true)]).map
        ((rightStrands [(line 2, false), (line 1, false)]).map
          (capRight (graphCoupons Line) (line 3) false)) ≫
      (leftStrands [(line 1, true)]).map
        ((rightStrands [(line 1, false)]).map (capRight (graphCoupons Line) (line 2) true)) ≫
      capRight (graphCoupons Line) (line 1) true⟩

/-- Example: one vertex may have three ends of three colours, one on either side of the point. -/
theorem exists_trivalent_vertex :
    ∃ P : MarkedDrawing Line, Quiver.Path.length P.lower = 1 ∧
      P.before = [(line 1, true)] ∧ P.edge = (line 2, true) ∧ P.after = [(line 3, false)] :=
  ⟨thetaGraph, rfl, rfl, rfl, rfl⟩

/-- Example: a vertex may have four ends: one layer can reach a row of four. -/
theorem exists_fourValent_vertex :
    ∃ P : MarkedDrawing Line, Quiver.Path.length P.lower = 1 ∧
      (P.before ++ P.edge :: P.after).length = 4 :=
  ⟨cutAtV (𝟙 (line 1 ⊗ line 2)), rfl, rfl⟩

/-- Property: the colour at the marked point is one of the colours of the graph. -/
theorem IsColouredBy.edge_mem {P : MarkedDrawing C} (h : P.IsColouredBy A) : A P.edge.1 :=
  h _ P.lower P.upper rfl _ (List.mem_append_right _ List.mem_cons_self)

/-- Property: the class of all objects restricts nothing, so its graphs are all coloured graphs,
and a larger class allows more graphs. -/
theorem isColouredBy_top_and_mono (P : MarkedDrawing C) :
    P.IsColouredBy (fun _ => True) ∧
      ∀ {A B : ObjectProperty C}, (∀ x, A x → B x) → P.IsColouredBy A → P.IsColouredBy B :=
  ⟨fun _ _ _ _ _ _ => trivial, fun hAB h r f g hfg e he => hAB _ (h r f g hfg e he)⟩

end Pieces

/-! ### A graph is more than its evaluation -/

section MoreThanValue

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- One for a vertex, none for a turning point. -/
def pieceVertices : DrawingPiece (id : C → C) Empty → ℕ
  | .inl _ => 1
  | .inr _ => 0

/-- The number of vertices of a drawing. -/
def vertexCount {a : Drawings (graphCoupons C)} :
    ∀ {b : Drawings (graphCoupons C)}, (a ⟶ b) → ℕ
  | _, .nil => 0
  | _, .cons f l => vertexCount f + pieceVertices l.1.2.1

/-- The vertices of a composite are those of the parts. -/
theorem vertexCount_comp {a b c : Drawings (graphCoupons C)} (f : a ⟶ b) (g : b ⟶ c) :
    vertexCount (f ≫ g) = vertexCount f + vertexCount g := by
  induction g with
  | nil => rfl
  | cons g l ih =>
    change vertexCount (f ≫ g) + _ = vertexCount f + (vertexCount g + _)
    rw [ih, Nat.add_assoc]

/-- Strands beside a drawing add no vertex. -/
theorem vertexCount_strands (p : List (C × Bool)) {a b : Drawings (graphCoupons C)} (f : a ⟶ b) :
    vertexCount ((leftStrands p).map f) = vertexCount f ∧
      vertexCount ((rightStrands p).map f) = vertexCount f := by
  refine Paths.induction (fun {a b} f =>
    vertexCount (C := C) ((leftStrands p).map f) = vertexCount f ∧
      vertexCount ((rightStrands p).map f) = vertexCount f) ?_ ?_ f
  · intro v
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact ⟨rfl, rfl⟩
  · intro x y z d l ih
    rw [Functor.map_comp, Functor.map_comp, vertexCount_comp, vertexCount_comp, vertexCount_comp,
      ih.1, ih.2]
    exact ⟨rfl, rfl⟩

/-- Parts with equally many vertices give drawings with equally many vertices. -/
theorem vertexCount_eq_of_differBy
    {D D' : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) []}
    {a b : List (C × Bool)}
    {d d' : drawingRow (graphCoupons C) a ⟶ drawingRow (graphCoupons C) b}
    (hD : DifferBy (graphCoupons C) D D' d d') (h : vertexCount d = vertexCount d') :
    vertexCount D = vertexCount D' := by
  obtain ⟨p, q, pre, post, rfl, rfl⟩ := hD
  erw [vertexCount_comp, vertexCount_comp, vertexCount_comp, vertexCount_comp,
    (vertexCount_strands p _).1, (vertexCount_strands p _).1, (vertexCount_strands q _).2,
    (vertexCount_strands q _).2, h]
  rfl

variable [PivotalCategoryB C]

/-- A move never makes or removes a vertex. -/
theorem vertexCount_eq_of_sphereMove
    {D D' : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) []}
    (h : SphereMove (graphCoupons C) D D') : vertexCount D = vertexCount D' := by
  obtain ⟨a, a', c, c', d, e, h⟩ | ⟨x, b, h⟩ | ⟨x, b, h⟩ | ⟨x, b, l, φ, h⟩ |
    ⟨x, b, d, rfl, rfl⟩ := h
  · refine vertexCount_eq_of_differBy h ?_
    refine (vertexCount_comp _ _).trans (Eq.trans ?_ (vertexCount_comp _ _).symm)
    erw [(vertexCount_strands _ _).1, (vertexCount_strands _ _).2, (vertexCount_strands _ _).1,
      (vertexCount_strands _ _).2]
    exact Nat.add_comm _ _
  · exact vertexCount_eq_of_differBy h ((vertexCount_comp _ _).trans rfl)
  · exact vertexCount_eq_of_differBy h ((vertexCount_comp _ _).trans rfl)
  · refine vertexCount_eq_of_differBy h ?_
    unfold bendVertex
    refine (vertexCount_comp _ _).trans
      ((congrArg (_ + ·) (vertexCount_comp _ _)).trans ?_)
    erw [(vertexCount_strands _ _).1, (vertexCount_strands _ _).2, (vertexCount_strands _ _).2]
    rfl
  · erw [vertexCount_comp, vertexCount_comp, vertexCount_comp, vertexCount_comp,
      (vertexCount_strands _ _).1, (vertexCount_strands _ _).2]
    rfl

/-- Drawings of one graph have equally many vertices. -/
theorem vertexCount_eq_of_sameGraph {P P' : MarkedDrawing C} (h : P.SameGraph P') :
    vertexCount (P.lower ≫ P.upper) = vertexCount (P'.lower ≫ P'.upper) := by
  have h' := Quot.eqvGen_exact h
  generalize P.lower ≫ P.upper = D, P'.lower ≫ P'.upper = D' at h' ⊢
  induction h' with
  | rel _ _ h => exact vertexCount_eq_of_sphereMove h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [PivotalCategoryB C] in
/-- Example: a closed edge with no vertex is a drawing. -/
theorem exists_no_vertex :
    ∃ P : MarkedDrawing Line, vertexCount (P.lower ≫ P.upper) = 0 :=
  ⟨circleUp (line 1), rfl⟩

omit [PivotalCategoryB C] in
/-- Example: vertices may lie above the point, as in a theta graph cut at its middle edge. -/
theorem exists_vertex_above :
    ∃ P : MarkedDrawing Line, vertexCount P.lower = 1 ∧ vertexCount P.upper = 1 :=
  ⟨thetaGraph, rfl, rfl⟩

/-- A circle through a two-valent vertex that carries the morphism of a lowest point. -/
def vertexCircle (x : C) : MarkedDrawing C where
  before := [(x, false)]
  edge := (x, true)
  after := []
  lower := vertexLayer (graphCoupons C) [(x, false), (x, true)]
    ((denote (graphCoupons C)).map (cupLeft (graphCoupons C) x true))
  upper := capLeft (graphCoupons C) x true

/-- Non-example: two graphs that denote one number and leave one endomorphism when cut need not be
one graph. The moves evaluate no part of a drawing: a vertex with the morphism of a turning point
is still a vertex. -/
theorem not_sameGraph_vertexCircle (x : C) :
    (denote (graphCoupons C)).map ((vertexCircle x).lower ≫ (vertexCircle x).upper) =
        (denote (graphCoupons C)).map ((circleUpLeft x).lower ≫ (circleUpLeft x).upper) ∧
      (vertexCircle x).cutEnd = (circleUpLeft x).cutEnd ∧
      ¬(vertexCircle x).SameGraph (circleUpLeft x) := by
  have hl : (denote (graphCoupons C)).map (vertexCircle x).lower =
      (denote (graphCoupons C)).map (circleUpLeft x).lower :=
    denote_map_vertexLayer _ _
  refine ⟨?_, ?_, fun h => Nat.one_ne_zero (vertexCount_eq_of_sameGraph h)⟩
  · exact ((denote _).map_comp _ _).trans ((congrArg (· ≫ _) hl).trans
      ((denote _).map_comp _ _).symm)
  · exact congrArg (fun t => TensorCat.partialTracePlus pivotalNatIso
      (TensorCat.partialTraceMinus pivotalNatIso ((circleUpLeft x).rowIso.inv ≫
        ((denote (graphCoupons C)).map (circleUpLeft x).upper ≫ t) ≫
          (circleUpLeft x).rowIso.hom))) hl

/-- The graph on the sphere that a drawing `f` gives with the strands `p` on its left and `q` on its
right, between the drawings `pre` below it and `post` above it. -/
def graphAround {p q a b : List (C × Bool)}
    (pre : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) (p ++ (a ++ q)))
    (post : drawingRow (graphCoupons C) (p ++ (b ++ q)) ⟶ drawingRow (graphCoupons C) [])
    (f : drawingRow (graphCoupons C) a ⟶ drawingRow (graphCoupons C) b) :
    Quot (SphereMove (graphCoupons C)) :=
  Quot.mk _ (pre ≫ (leftStrands p).map ((rightStrands q).map f) ≫ post)

/-- Property: at a vertex of a tetrahedron with symmetrised vectors the move is the cyclic
isomorphism of the multiplicity spaces: in any surrounding drawing the vertex with its first leg
bent round is the vertex read from its next edge with the representative there of the same
symmetrised vector. So changing which edge comes first at a vertex keeps the graph. -/
theorem sameGraph_rethicken (L : TetrahedralLabelling C) (x : ∀ τ, L.multiplicitySpace τ)
    (hx : L.IsSymmetrized x) (τ : alternatingGroup (Fin 4)) (p q : List (C × Bool))
    (pre : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) (p ++ ([] ++ q)))
    (post : drawingRow (graphCoupons C) (p ++ (L.ends (τ * turn) ++ q)) ⟶
      drawingRow (graphCoupons C) []) :
    graphAround pre post (bendVertex (graphCoupons C)
        ((L.ends τ).head (List.cons_ne_nil _ _)).1 ((L.ends τ).head (List.cons_ne_nil _ _)).2
          (L.ends τ).tail (x τ)) =
      graphAround pre post
        (vertexLayer (graphCoupons C) (L.ends (τ * turn)) (x (τ * turn))) := by
  rw [hx τ]
  exact Quot.sound (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, (L.ends τ).tail, x τ, p, q, pre, post,
    rfl, rfl⟩))))

end MoreThanValue

section Isotopies

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Property: **drawings of one graph are isotopic**, for any graph: a deformation of the sphere,
the plane with one more point, carries one figure to the other, the strands with their colours and
directions, and the vertices with their ends in cyclic order and their vectors. -/
theorem isotopicDrawings_of_sameGraph {P P' : MarkedDrawing C} (h : P.SameGraph P') :
    IsotopicDrawings (graphCoupons C) (P.lower ≫ P.upper) (P'.lower ≫ P'.upper) :=
  isotopicDrawings_of_eqvGen (Quot.eqvGen_exact h)

/-- Property: **connected graphs are the same exactly when they are isotopic in the sphere.** -/
theorem sameGraph_iff_isotopicDrawings {P P' : MarkedDrawing C}
    (hc : _root_.IsPreconnected (picture (graphCoupons C) (P.lower ≫ P.upper))) :
    P.SameGraph P' ↔
      IsotopicDrawings (graphCoupons C) (P.lower ≫ P.upper) (P'.lower ≫ P'.upper) :=
  ⟨isotopicDrawings_of_sameGraph,
    fun h => Quot.eqvGen_sound (h.eqvGen_sphereMove_of_isPreconnected hc)⟩

/-- Property: **the same graph has the same vertices**, each with the same ends in the same cyclic
order and on the same edges, and with the same vector. -/
theorem exists_sameVertices_of_sameGraph {P P' : MarkedDrawing C} (h : P.SameGraph P')
    {E : Type w} {T : List (NamedVertex id E ⊕ E)}
    (hT : HasNames (graphCoupons C) (P.lower ≫ P.upper) [] [] T) :
    ∃ T', HasNames (graphCoupons C) (P'.lower ≫ P'.upper) [] [] T' ∧
      SameVertices (graphCoupons C) (verticesOf T) (verticesOf T') :=
  hT.exists_of_eqvGen_sphereMove (Quot.eqvGen_exact h)

/-- Property: two connected graphs with vertices are the same exactly when the edges can be named so
that the vertices are the same, each with its ends in cyclic order, their edges and its vector. -/
theorem sameGraph_iff_sameVertices {P P' : MarkedDrawing C}
    (hc : _root_.IsPreconnected (picture (graphCoupons C) (P.lower ≫ P.upper)))
    (hc' : _root_.IsPreconnected (picture (graphCoupons C) (P'.lower ≫ P'.upper)))
    (hv : (vertexPoints (graphCoupons C) (P.lower ≫ P.upper)).Nonempty) :
    P.SameGraph P' ↔ ∃ T T' : List (NamedVertex id ℕ ⊕ ℕ),
      HasNames (graphCoupons C) (P.lower ≫ P.upper) [] [] T ∧
        HasNames (graphCoupons C) (P'.lower ≫ P'.upper) [] [] T' ∧ (vertexEnds T).Nodup ∧
          SameVertices (graphCoupons C) (verticesOf T) (verticesOf T') := by
  constructor
  · intro h
    obtain ⟨T, hT, hn⟩ := exists_hasNames_nodup (P.lower ≫ P.upper)
    obtain ⟨T', hT', hv⟩ := exists_sameVertices_of_sameGraph h hT
    exact ⟨T, T', hT, hT', hn, hv⟩
  · rintro ⟨T, T', hT, hT', hn, h⟩
    refine Quot.eqvGen_sound (eqvGen_sphereMove_of_sameVertices hT hT'
      (isConnectedDrawing_of_isPreconnected hc) (isConnectedDrawing_of_isPreconnected hc') hn
        (hT.verticesOf_ne_nil hv) h)

end Isotopies

/-- A loop at a two-valent vertex with the vector of scalar `c`. -/
def vectorLoop (c : ℚ) : MarkedDrawing Line where
  before := [(line 1, false)]
  edge := (line 1, true)
  after := []
  lower := vertexLayer (graphCoupons Line) [(line 1, false), (line 1, true)]
    (TensorCat.Pointed.ofScalar c rfl)
  upper := capLeft (graphCoupons Line) (line 1) true

/-- Value: cut open, the loop leaves the scalar of its vector, so its number is zero for the vector
zero alone. -/
theorem cutValue_vectorLoop (c : ℚ) : (vectorLoop c).cutValue ℚ signDim = c := by
  have hu : TensorCat.Pointed.scalar ((denote (graphCoupons Line)).map
      (capLeft (graphCoupons Line) (line 1) true)) = 1 :=
    (congrArg TensorCat.Pointed.scalar (denote_map_capLeft_true (line 1))).trans
      (TensorCat.Pointed.scalar_evaluation _)
  exact (cutValue_signDim (vectorLoop c)).trans
    (((congrArg TensorCat.Pointed.scalar ((denote _).map_comp _ _)).trans
      (TensorCat.Pointed.scalar_comp _ _)).trans
      ((congrArg₂ (· * ·) ((congrArg TensorCat.Pointed.scalar (denote_map_vertexLayer _ _)).trans
        (TensorCat.Pointed.scalar_ofScalar _ _)) hu).trans (mul_one c)))

/-- Non-example: the same graph with another vector at its vertex is another coloured graph. -/
theorem not_sameGraph_vectorLoop {c c' : ℚ} (h : c ≠ c') :
    ¬(vectorLoop c).SameGraph (vectorLoop c') := by
  intro hG
  have hg : generic (line 1) := isGenericSimple_line (show (1 : ℤ) ∉ ({0} : Set ℤ) by simp)
  have h1 := cutValue_eq_of_sameGraph_line 1 one_ne_zero _ _ hg hg hG
  simp only [one_mul] at h1
  exact h ((cutValue_vectorLoop c).symm.trans (h1.trans (cutValue_vectorLoop c')))

/-- Property: a marked drawing is no more than the row through its point and its two parts. -/
theorem eq_of_parts (P P' : MarkedDrawing Line) (hb : P.before = P'.before)
    (he : P.edge = P'.edge) (ha : P.after = P'.after) (hl : P.lower ≍ P'.lower)
    (hu : P.upper ≍ P'.upper) : P = P' := by
  obtain ⟨_, _, _, _, _⟩ := P
  obtain ⟨_, _, _, _, _⟩ := P'
  obtain rfl := hb
  obtain rfl := he
  obtain rfl := ha
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hu
  rfl

/-! ### Charges at the vertices -/

section Charges

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A : Type w} [AddCommGroup A] (c : C → A)

/-- The sum of the values of a function at the colours of a row, with a sign for an end that runs
down. -/
def charge (r : List (C × Bool)) : A :=
  (r.map fun e => if e.2 then c e.1 else -c e.1).sum

/-- The sum of the charges of the vertices of a drawing. -/
def totalCharge {a : Drawings (graphCoupons C)} :
    ∀ {b : Drawings (graphCoupons C)}, (a ⟶ b) → A
  | _, .nil => 0
  | _, .cons f l => totalCharge f + Sum.elim (fun φ => charge c φ.1) (fun _ => 0) l.1.2.1

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The charge of a row adds up over its parts. -/
theorem charge_append (r s : List (C × Bool)) : charge c (r ++ s) = charge c r + charge c s := by
  simp [charge]

/-- The charges at the vertices make up the difference of the charges of two rows. -/
theorem charge_eq_add_totalCharge {a b : Drawings (graphCoupons C)} (f : a ⟶ b) :
    charge c (b : List (C × Bool)) = charge c (a : List (C × Bool)) + totalCharge c f := by
  induction f with
  | nil => simp [totalCharge]
  | @cons b' b'' f l ih =>
    obtain ⟨⟨p, x, q⟩, hd, hc⟩ := l
    subst hc
    have hd' : charge c (b' : List (C × Bool)) =
      charge c (p ++ (pieceDom (graphCoupons C) x ++ q)) := congrArg _ hd.symm
    change _ = _ + (totalCharge c f + Sum.elim (fun φ => charge c φ.1) (fun _ => 0) x)
    rw [← add_assoc, ← ih, hd']
    rcases x with φ | ⟨x, b, _ | _⟩ | z
    · simp only [charge_append, pieceDom, pieceCod, Sum.elim_inl]
      simp [charge]
      abel
    · cases b <;> simp [pieceDom, pieceCod, charge]
    · cases b <;> simp [pieceDom, pieceCod, charge]
    · exact z.elim

/-- Property: every edge has two ends, so the charges of the vertices of a coloured graph add up to
zero, and those below the marked point to the charge of its row. -/
theorem totalCharge_eq_zero (P : MarkedDrawing C) :
    totalCharge c (P.lower ≫ P.upper) = 0 ∧
      totalCharge c P.lower = charge c (P.before ++ P.edge :: P.after) := by
  have h (r : List (C × Bool)) (f : drawingRow (graphCoupons C) [] ⟶ drawingRow _ r) :
      totalCharge c f = charge c r := by
    simpa [charge, drawingRow] using (charge_eq_add_totalCharge c f).symm
  exact ⟨(h [] _).trans (by simp [charge]), h _ _⟩

end Charges

section Vectorless

/-- An arrow of a composite path lies in one of the two parts. -/
theorem exists_part_of_comp_eq {V : Type u} [Quiver.{v} V] {a r z x y : V} (p : Quiver.Path a r)
    (q : Quiver.Path r z) (f : Quiver.Path a x) (e : x ⟶ y) (g : Quiver.Path y z)
    (h : p.comp q = (f.cons e).comp g) :
    (∃ g', p = (f.cons e).comp g') ∨ ∃ f', q = Quiver.Path.comp (Quiver.Path.cons f' e) g := by
  induction q with
  | nil => exact Or.inl ⟨g, h⟩
  | cons q e' ih =>
    cases g with
    | nil =>
      cases h
      exact Or.inr ⟨q, rfl⟩
    | cons g e'' =>
      rw [Quiver.Path.comp_cons, Quiver.Path.comp_cons] at h
      obtain rfl := Quiver.Path.obj_eq_of_cons_eq_cons h
      obtain rfl := eq_of_heq (Quiver.Path.hom_heq_of_cons_eq_cons h)
      rcases ih g (eq_of_heq (Quiver.Path.heq_of_cons_eq_cons h)) with h' | ⟨f', h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨f', congrArg (Quiver.Path.cons · e') h'⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RightRigidCategory C] [PivotalCategoryB C]

/-- Property: **a graph with a vertex that has only the vector zero vanishes**, wherever it is cut. -/
theorem cutEnd_eq_zero_of_vertex (P : MarkedDrawing C) {p l q a b : List (C × Bool)}
    (hl : ∀ φ : 𝟙_ C ⟶ rowObj (endRow id l), φ = 0) (φ : 𝟙_ C ⟶ rowObj (endRow id l))
    (ha : p ++ ([] ++ q) = a) (hb : p ++ (l ++ q) = b)
    (f : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) a)
    (g : drawingRow (graphCoupons C) b ⟶ drawingRow (graphCoupons C) [])
    (h : P.lower ≫ P.upper =
      f ≫ drawingLayer (graphCoupons C) p (.inl ⟨l, φ⟩) q a b ha hb ≫ g) :
    P.cutEnd = 0 := by
  have h0 : (denote (graphCoupons C)).map
      (drawingLayer (graphCoupons C) p (.inl ⟨l, φ⟩) q a b ha hb) = 0 := by
    rw [hl φ, denote_map_vertexAmong p q l a b 0 ha hb (by simp [← ha]) (by simp [← hb])]
    simp only [Pivotal.rowLayer, MonoidalPreadditive.zero_whiskerRight,
      MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero]
    rfl
  have key : (denote (graphCoupons C)).map P.upper ≫ (denote (graphCoupons C)).map P.lower = 0 := by
    rcases exists_part_of_comp_eq _ _ f _ g (h.trans (Category.assoc _ _ _).symm) with
      ⟨g', h'⟩ | ⟨f', h'⟩
    · have : P.lower = f ≫ drawingLayer (graphCoupons C) p (.inl ⟨l, φ⟩) q a b ha hb ≫ g' :=
        h'.trans (Category.assoc f (drawingLayer (graphCoupons C) p (.inl ⟨l, φ⟩) q a b ha hb) g')
      rw [this, Functor.map_comp, Functor.map_comp, h0]
      simp
    · have : P.upper = f' ≫ drawingLayer (graphCoupons C) p (.inl ⟨l, φ⟩) q a b ha hb ≫ g :=
        h'.trans (Category.assoc f' (drawingLayer (graphCoupons C) p (.inl ⟨l, φ⟩) q a b ha hb) g)
      rw [this, Functor.map_comp, Functor.map_comp, h0]
      simp
  rw [MarkedDrawing.cutEnd, key]
  simp [TensorCat.partialTracePlus, TensorCat.partialTraceMinus]

end Vectorless

/-- The degree of the object of a row of lines is its charge. -/
theorem deg_rowObj : ∀ l : List (Line × Bool),
    (rowObj (endRow id l)).deg = charge (fun x : Line => x.deg) l
  | [] => rfl
  | [(_, true)] => (add_zero _).symm
  | [(_, false)] => (add_zero _).symm
  | (x, true) :: e :: l => congrArg (x.deg + ·) (deg_rowObj (e :: l))
  | (x, false) :: e :: l => congrArg (-x.deg + ·) (deg_rowObj (e :: l))

/-- Example: a graph of lines vanishes when the degrees at one of its vertices do not cancel,
wherever it is cut. -/
theorem cutEnd_eq_zero_of_charge_ne_zero (P : MarkedDrawing Line) {p l q a b : List (Line × Bool)}
    (hl : charge (fun x : Line => x.deg) l ≠ 0) (φ : 𝟙_ Line ⟶ rowObj (endRow id l))
    (ha : p ++ ([] ++ q) = a) (hb : p ++ (l ++ q) = b)
    (f : drawingRow (graphCoupons Line) [] ⟶ drawingRow (graphCoupons Line) a)
    (g : drawingRow (graphCoupons Line) b ⟶ drawingRow (graphCoupons Line) [])
    (h : P.lower ≫ P.upper =
      f ≫ drawingLayer (graphCoupons Line) p (.inl ⟨l, φ⟩) q a b ha hb ≫ g) :
    P.cutEnd = 0 :=
  cutEnd_eq_zero_of_vertex P (TensorCat.Pointed.eq_zero_of_deg_ne · fun h' =>
    hl ((deg_rowObj l).symm.trans h'.symm)) φ ha hb f g h

end

end CategoryTheory.PivotalCategoryB.ModifiedSixJSanity

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
