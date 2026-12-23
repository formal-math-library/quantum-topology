/-
Tests for `Canon.SurgeredRibbon.Bracket`.
-/
import Canon.SurgeredRibbon.Bracket
import Canon.Lemmas.RibbonDiagram.EmptyFigure
import Canon.Lemmas.SurgeredRibbon.Recolour
import Canon.Lemmas.SurgeredRibbon.LabelledBeside
import Canon.Lemmas.SurgeredRibbon.Encircled
import Canon.Lemmas.SurgeredRibbon.BracketDirections
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Value
import Canon.Lemmas.TensorCat.RibbonDual
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.Hopf.FDRep.RibbonTwist
import Canon.Hopf.QuantumTrace
import Canon.Lemmas.Hopf.FDRepDrinfeld
import Canon.Lemmas.Hopf.FDRepPivotal

/-!
# Tests for the bracket of an extended surgered ribbon graph

* Without surgery ribbons the sum has one term and the bracket is the functor of Reshetikhin
  and Turaev: the values of the bracket are the images of the expressions that draw the graph.
* Real examples with a graph and no surgery ribbon: a graph drawn by an expression has the
  image of the expression as bracket; a vertical strand gives the identity, and an unknot of the
  graph gives the dimension of its colour, without labels or weights.
* The families of labels are the assignments of a label to every surgery ribbon: the ribbons of
  the family of closed ribbons are closed.
* The bracket has one value, for given directions on the surgery ribbons, as soon as the
  functor of Reshetikhin and Turaev has one value on every ribbon graph.
* Independence of the directions: for a closed graph without coupons, and labels closed under
  duals, the bracket is the same for all directions on the surgery ribbons.
* Value: the bracket of the empty extended surgered ribbon graph is the identity of the unit
  object; with the unit object as only label, both `X = 1` and `X = -1` are allowed.
* Uniqueness and failing example: for a twist, the identity of the unit object is the only
  bracket of the empty extended surgered ribbon graph, whatever the labels and `X`, because an
  expression that draws the empty ribbon graph up to isotopy has the identity as image.
* Value: one surgery ribbon, drawn by the closure of an expression `T a` with its two ends
  coloured `a`. The bracket is `∑_{a ∈ L} (dim a / X) tr (T a)`, for the direction of the
  closure and whatever colour is first put on the surgery ribbon. For the closure of a vertical
  strand this is `∑_a (dim a / X) dim a`, which is `X` when the dimensions are scalars, as for
  vector spaces; for the closures of a full turn and of its inverse the sums are
  `∑_a (dim a / X) tr θ_a` and `∑_a (dim a / X) tr θ_a⁻¹`.
* The example is built with nothing assumed, and in the setting of the source: the
  representations of a ribbon Hopf algebra. There the dimensions are scalars, the quantum
  dimensions at the balancing element, and the bracket of an unknotted surgery ribbon is `X`.
* Value with a surgery ribbon linked with the graph: a strand encircled by a surgery unknot,
  built with nothing assumed. The bracket is the sum over the labels `a` of the partial traces
  over `a` of the double braiding with the colour of the strand, with the weights `dim a / X`:
  the strand and the labelled surgery ribbon are evaluated together, as the open Hopf link.
* Law, and value with two surgery ribbons: when the tensor product is bilinear, the bracket of a
  juxtaposition is the tensor product of the brackets. Two surgery ribbons side by side, each
  the closure of a vertical strand, give `X ^ 2` when the dimensions are scalars, as for vector
  spaces: the two ribbons are labelled independently and their weights are multiplied.
* Failing examples: `X` must be a non-zero square root of the sum of the squares of the
  dimensions, so that there is no bracket without labels and `X` is `1` or `-1` when the unit
  object is the only label; the directions must be put on the surgery ribbons themselves.
-/

namespace RibbonGraphB

namespace BracketSanity

open CategoryTheory MonoidalCategory Set TensorCat ESRG.Rep

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {P : Set C}

/-- Without surgery ribbons the bracket is the functor of Reshetikhin and Turaev: the values of
the bracket of `R` are the images of the expressions in elementary graphs that draw a ribbon
diagram isomorphic to the graph of `R`. -/
theorem isBracket_iff_of_ribbons_empty {S T : FreeMonoidalCategory (C × Bool)} {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsRibbon θ)
    (L : Finset C) {X : k} (hX : X ≠ 0) (hX2 : X ^ 2 = ∑ a ∈ L, ribbonScalarDim k θ a ^ 2)
    (R : ESRG.Rep P (RibbonDiagramB.boundary S) (RibbonDiagramB.boundary T))
    (h : R.ribbons = ∅) (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (hΛ : R.graph.IsSurgeryLink R.ribbons Λ)
    (f : RibbonDiagramB.obj S ⟶ RibbonDiagramB.obj T) :
    IsBracket k θ L X R Λ f ↔ ∃ (D : RibbonDiagramB C S T)
      (E : Diagram (RibbonDiagramB.boundary S) (RibbonDiagramB.boundary T)),
      E.figure = D.figure ∧ E.Isomorphic R.graph ∧ RibbonDiagramB.eval θ D = f := by
  have hΛ0 : R.graph.IsSurgeryLink ∅ Λ := h ▸ hΛ
  have : IsEmpty (Fin Λ.graph.ribbons) := by
    rw [hΛ0.ribbons_eq_zero]
    infer_instance
  constructor
  · rintro ⟨-, -, -, -, v, hv, rfl⟩
    obtain ⟨l, -, D, E, hE, hq, hD⟩ := hv isEmptyElim (by
      rw [Fintype.piFinset_of_isEmpty]
      exact Finset.mem_univ _)
    rw [labelled_eq_mk_graph R h l] at hq
    refine ⟨D, E, hE, (Relation.EqvGen.is_equivalence _).eqvGen_iff.1 (Quot.eqvGen_exact hq), ?_⟩
    rw [hD]
    exact (sum_piFinset_prod_smul_of_isEmpty (fun _ => L)
      (fun a => ribbonScalarDim k θ a / X) v).symm
  · rintro ⟨D, E, hE, hiso, rfl⟩
    let l : R.Labelling (L : Set C) := ⟨Λ, hΛ, fun r => isEmptyElim r⟩
    exact ⟨hθ, hX, hX2, hΛ, fun _ => RibbonDiagramB.eval θ D, fun c _ =>
      ⟨l, hΛ0.figure_fst_eq c, D, E, hE,
        (Quot.sound hiso).trans (labelled_eq_mk_graph R h l).symm, rfl⟩,
      (sum_piFinset_prod_smul_of_isEmpty (fun _ => L) (fun a => ribbonScalarDim k θ a / X)
        fun _ => RibbonDiagramB.eval θ D).symm⟩

/-- Real example with a graph. A ribbon graph drawn by an expression `D` in elementary graphs,
which may have coupons, is the graph of a ribbon diagram without surgery ribbons, and its
bracket is the image of `D` under the functor of Reshetikhin and Turaev. -/
theorem exists_isBracket_of_isDrawn {S T : FreeMonoidalCategory (C × Bool)} {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsRibbon θ)
    (L : Finset C) {X : k} (hX : X ≠ 0) (hX2 : X ^ 2 = ∑ a ∈ L, ribbonScalarDim k θ a ^ 2)
    (D : RibbonDiagramB C S T) (hD : D.IsDrawn) :
    ∃ R : ESRG.Rep (univ : Set C) (RibbonDiagramB.boundary S) (RibbonDiagramB.boundary T),
      R.graph.figure = D.figure ∧ R.ribbons = ∅ ∧
      IsBracket k θ L X R (Diagram.void Boundary.empty_pts Boundary.empty_pts)
        (RibbonDiagramB.eval θ D) := by
  obtain ⟨E, hE⟩ := hD
  let R : ESRG.Rep (univ : Set C) (RibbonDiagramB.boundary S) (RibbonDiagramB.boundary T) :=
    ⟨(E, ∅), fun _ => mem_univ _, Diagram.void Boundary.empty_pts Boundary.empty_pts,
      E.isSurgeryLink_void⟩
  exact ⟨R, hE, rfl, (isBracket_iff_of_ribbons_empty k hθ L hX hX2 R rfl _ E.isSurgeryLink_void
    _).2 ⟨D, E, hE, Relation.EqvGen.refl _, rfl⟩⟩

/-- Values with a graph and no surgery ribbon. The bracket of a vertical strand coloured `V` is
the identity of `V`. The bracket of the closure of this strand, an unknot coloured `V` that
belongs to the graph, is the dimension of `V`: no label and no weight enters, unlike for the
same unknot as a surgery ribbon. -/
theorem exists_isBracket_strand {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    (L : Finset C) {X : k} (hX : X ≠ 0)
    (hX2 : X ^ 2 = ∑ a ∈ L, ribbonScalarDim k θ a ^ 2) (V : C) :
    (∃ R : ESRG.Rep (univ : Set C)
        (RibbonDiagramB.boundary (FreeMonoidalCategory.of (V, true)))
        (RibbonDiagramB.boundary (FreeMonoidalCategory.of (V, true))),
      R.graph.figure = (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true)) :
        RibbonDiagramB C _ _).figure ∧ R.ribbons = ∅ ∧
      IsBracket (S := FreeMonoidalCategory.of (V, true)) (T := FreeMonoidalCategory.of (V, true))
        k θ L X R (Diagram.void Boundary.empty_pts Boundary.empty_pts) (𝟙 V)) ∧
    ∃ R : ESRG.Rep (univ : Set C) (Boundary.empty : Boundary C) Boundary.empty,
      R.graph.figure = (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true)) :
        RibbonDiagramB C _ _).closure.figure ∧ R.ribbons = ∅ ∧
      IsBracket (S := FreeMonoidalCategory.unit) (T := FreeMonoidalCategory.unit) k θ L X R
        (Diagram.void Boundary.empty_pts Boundary.empty_pts) (ribbonDim θ V) := by
  refine ⟨exists_isBracket_of_isDrawn k hθ L hX hX2 _ (RibbonDiagramB.isDrawn_id _), ?_⟩
  obtain ⟨R, hR, hr, hb⟩ := exists_isBracket_of_isDrawn k hθ L hX hX2 _
    (RibbonDiagramB.isDrawn_id (FreeMonoidalCategory.of (V, true))).closure
  rw [RibbonDiagramB.eval_closure_eq_ribbonTrace] at hb
  exact ⟨R, hR, hr, hb⟩

/-- The families of labels of the sum are the assignments of a label to every surgery ribbon:
every ribbon of the family `Λ` of a bracket is a closed ribbon. -/
theorem IsBracket.annular {S T : FreeMonoidalCategory (C × Bool)} {θ : 𝟭 C ≅ 𝟭 C}
    {L : Finset C} {X : k}
    {R : ESRG.Rep P (RibbonDiagramB.boundary S) (RibbonDiagramB.boundary T)}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {f : RibbonDiagramB.obj S ⟶ RibbonDiagramB.obj T} (h : IsBracket k θ L X R Λ f)
    (r : Fin Λ.graph.ribbons) : Λ.graph.annular r = true :=
  Λ.annular_of_coupons_eq_zero h.2.2.2.1.1 r

/-- The bracket is well defined as soon as the functor of Reshetikhin and Turaev is well defined
on ribbon graphs: if any two expressions in elementary graphs that draw isomorphic ribbon
diagrams have the same image, then two values of the bracket, for the same directions on the
surgery ribbons, are equal. -/
theorem IsBracket.eq_of_invariant {S T : FreeMonoidalCategory (C × Bool)} {θ : 𝟭 C ≅ 𝟭 C}
    {L : Finset C} {X : k}
    {R : ESRG.Rep P (RibbonDiagramB.boundary S) (RibbonDiagramB.boundary T)}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {f f' : RibbonDiagramB.obj S ⟶ RibbonDiagramB.obj T}
    (hinv : ∀ (D D' : RibbonDiagramB C S T)
      (E E' : Diagram (RibbonDiagramB.boundary S) (RibbonDiagramB.boundary T)),
      E.figure = D.figure → E'.figure = D'.figure → E.Isomorphic E' →
      RibbonDiagramB.eval θ D = RibbonDiagramB.eval θ D')
    (h : IsBracket k θ L X R Λ f) (h' : IsBracket k θ L X R Λ f') : f = f' := by
  obtain ⟨-, -, -, -, v, hv, rfl⟩ := h
  obtain ⟨-, -, -, -, v', hv', rfl⟩ := h'
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨l, hl, D, E, hE, hq, hD⟩ := hv c hc
  obtain ⟨l', hl', D', E', hE', hq', hD'⟩ := hv' c hc
  have hfig : l.link.figure = l'.link.figure :=
    Prod.ext (Eq.trans hl (Eq.symm hl')) ((Diagram.figure_snd_eq_empty l.2.1.1).trans
      (Diagram.figure_snd_eq_empty l'.2.1.1).symm)
  have hiso : E.Isomorphic E' := (Relation.EqvGen.is_equivalence _).eqvGen_iff.1
    (Quot.eqvGen_exact (hq.trans ((labelled_eq_of_figure_eq R l l' hfig).trans hq'.symm)))
  rw [← hD, ← hD', hinv D D' E E' hE hE' hiso]

/-- The functor of Reshetikhin and Turaev of a ribbon structure, on a category with bilinear
tensor product, takes equal values on expressions that draw isomorphic ribbon diagrams. -/
theorem eval_eq_of_isomorphic [MonoidalPreadditive C] {S T : FreeMonoidalCategory (C × Bool)}
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (D D' : RibbonDiagramB C S T)
    (E E' : Diagram (RibbonDiagramB.boundary S) (RibbonDiagramB.boundary T))
    (hE : E.figure = D.figure) (hE' : E'.figure = D'.figure) (h : E.Isomorphic E') :
    RibbonDiagramB.eval θ D = RibbonDiagramB.eval θ D' := by
  have e : E.presentedVal hθ (RibbonDiagramB.isCentred_boundary S)
      (RibbonDiagramB.isCentred_boundary T) = E'.presentedVal hθ
      (RibbonDiagramB.isCentred_boundary S) (RibbonDiagramB.isCentred_boundary T) := by
    clear hE hE'
    induction h with
    | rel _ _ h => exact (isCentredEvaluation_presentedVal hθ).isotopic _ _ h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have h1 := RibbonDiagramB.hasValue_presentedVal hθ D E hE
  have h2 := RibbonDiagramB.hasValue_presentedVal hθ D' E' hE'
  simp only [e, h2] at h1
  exact ((cancel_mono _).1 ((cancel_epi _).1 h1)).symm

/-- Uniqueness. With a bilinear tensor product the bracket is well defined: two values, for the
same directions on the surgery ribbons, are equal, so that the expressions chosen do not
matter. -/
theorem IsBracket.eq [MonoidalPreadditive C] {S T : FreeMonoidalCategory (C × Bool)}
    {θ : 𝟭 C ≅ 𝟭 C} {L : Finset C} {X : k}
    {R : ESRG.Rep P (RibbonDiagramB.boundary S) (RibbonDiagramB.boundary T)}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {f f' : RibbonDiagramB.obj S ⟶ RibbonDiagramB.obj T}
    (h : IsBracket k θ L X R Λ f) (h' : IsBracket k θ L X R Λ f') : f = f' :=
  IsBracket.eq_of_invariant k (eval_eq_of_isomorphic h.1) h h'

/-- Independence of the directions. Let the graph of `R` be closed and without coupons, and let
every label `a` have a dual label: `dual a` is a label whose dual label is `a`, and `a` is
isomorphic to the dual object of `dual a`. Then a bracket for the directions of `Λ` on the surgery
ribbons is one for all other directions `Λ'`: where a surgery ribbon is reversed, the term of a
label is the former term of its dual. -/
theorem IsBracket.of_isSurgeryLink [MonoidalPreadditive C] {θ : 𝟭 C ≅ 𝟭 C} {L : Finset C} {X : k}
    (dual : C → C)
    (hdual : ∀ a ∈ L, dual a ∈ L ∧ dual (dual a) = a ∧ Nonempty (a ≅ (dual a)ᘁ))
    {R : ESRG.Rep P (Boundary.empty : Boundary C) Boundary.empty} (h0 : R.graph.graph.coupons = 0)
    {Λ Λ' : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hΛ' : R.graph.IsSurgeryLink R.ribbons Λ') {f : 𝟙_ C ⟶ 𝟙_ C}
    (h : IsBracket (S := FreeMonoidalCategory.unit) (T := FreeMonoidalCategory.unit) k θ L X R Λ
      f) :
    IsBracket (S := FreeMonoidalCategory.unit) (T := FreeMonoidalCategory.unit) k θ L X R Λ' f := by
  obtain ⟨hθ, hX, hX2, hΛ, v, hv, rfl⟩ := h
  obtain ⟨e, b, he⟩ := Diagram.exists_equiv_of_bands_eq hΛ.1 hΛ'.1 (hΛ.2.2.trans hΛ'.2.2.symm)
  let t (b : Bool) (a : C) : C := bif b then dual a else a
  have htL : ∀ b, ∀ a ∈ L, t b a ∈ L
    | true, a, ha => (hdual a ha).1
    | false, _, ha => ha
  have htt : ∀ b, ∀ a ∈ L, t b (t b a) = a
    | true, a, ha => (hdual a ha).2.1
    | false, _, _ => rfl
  have htd : ∀ b, ∀ a ∈ L, ribbonScalarDim k θ (t b a) = ribbonScalarDim k θ a
    | true, a, ha => by
      obtain ⟨i⟩ := (hdual a ha).2.2
      change ribbonScalarDim k θ (dual a) = _
      rw [ribbonScalarDim_eq_of_iso k θ i, ribbonScalarDim, ribbonScalarDim,
        ribbonDim_eq_of_exactPairing hθ (dual a) (dual a)ᘁ]
    | false, _, _ => rfl
  refine ⟨hθ, hX, hX2, hΛ', fun c => v fun r => t (b r) (c (e r)), fun c hc => ?_, ?_⟩
  · have hcL := Fintype.mem_piFinset.1 hc
    obtain ⟨l, hl, hf⟩ := hv (fun r => t (b r) (c (e r)))
      (Fintype.mem_piFinset.2 fun r => htL _ _ (hcL _))
    exact exists_isLabelling_isValue hθ (t := t) (fun _ => rfl) htL htt
      (fun a ha => (hdual a ha).2.2) h0 hΛ hΛ' hcL (he c) hl hf
  · refine Finset.sum_bij' (fun c _ r => t (b (e.symm r)) (c (e.symm r)))
      (fun c _ r => t (b r) (c (e r))) ?_ ?_ ?_ ?_ ?_ <;> intro c hc <;>
      have hcL := Fintype.mem_piFinset.1 hc
    · exact Fintype.mem_piFinset.2 fun r => htL _ _ (hcL _)
    · exact Fintype.mem_piFinset.2 fun r => htL _ _ (hcL _)
    · simp only [Equiv.symm_apply_apply, htt _ _ (hcL _)]
    · simp only [Equiv.apply_symm_apply, htt _ _ (hcL _)]
    · rw [← Equiv.prod_comp e]
      simp only [Equiv.symm_apply_apply, htd _ _ (hcL _), htt _ _ (hcL _)]

/-- Independence of the directions, as an equation: for a closed graph without coupons, and labels
closed under duals, two values of the bracket are equal, whatever the directions on the surgery
ribbons. -/
theorem IsBracket.eq_of_dual [MonoidalPreadditive C] {θ : 𝟭 C ≅ 𝟭 C} {L : Finset C} {X : k}
    (dual : C → C)
    (hdual : ∀ a ∈ L, dual a ∈ L ∧ dual (dual a) = a ∧ Nonempty (a ≅ (dual a)ᘁ))
    {R : ESRG.Rep P (Boundary.empty : Boundary C) Boundary.empty} (h0 : R.graph.graph.coupons = 0)
    {Λ Λ' : Diagram (Boundary.empty : Boundary C) Boundary.empty} {f f' : 𝟙_ C ⟶ 𝟙_ C}
    (h : IsBracket (S := FreeMonoidalCategory.unit) (T := FreeMonoidalCategory.unit) k θ L X R Λ f)
    (h' : IsBracket (S := FreeMonoidalCategory.unit) (T := FreeMonoidalCategory.unit) k θ L X R Λ'
      f') : f = f' :=
  IsBracket.eq k (IsBracket.of_isSurgeryLink k dual hdual h0 h'.2.2.2.1 h) h'

/-- Value. The bracket of the empty extended surgered ribbon graph is the identity of the unit
object. Here the unit object is the only label; it has dimension `1`, and both `X = 1` and
`X = -1` are allowed. -/
theorem isBracket_void (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsRibbon θ) (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (R : ESRG.Rep P (Boundary.empty : Boundary C) Boundary.empty)
    (hg : R.graph = Diagram.void Boundary.empty_pts Boundary.empty_pts) (h : R.ribbons = ∅)
    (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (hΛ : R.graph.IsSurgeryLink R.ribbons Λ) :
    IsBracket (S := FreeMonoidalCategory.unit) (T := FreeMonoidalCategory.unit) k θ {𝟙_ C} 1 R Λ
        (𝟙 (𝟙_ C)) ∧
      IsBracket (S := FreeMonoidalCategory.unit) (T := FreeMonoidalCategory.unit) k θ {𝟙_ C}
        (-1) R Λ (𝟙 (𝟙_ C)) := by
  have hd : ∑ a ∈ ({𝟙_ C} : Finset C), ribbonScalarDim k θ a ^ 2 = 1 := by
    rw [Finset.sum_singleton, hθ.1.ribbonScalarDim_unit k h1, one_pow]
  have hv : ∃ (D : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
      (E : Diagram (Boundary.empty : Boundary C) Boundary.empty),
      E.figure = D.figure ∧ E.Isomorphic R.graph ∧ RibbonDiagramB.eval θ D = 𝟙 (𝟙_ C) :=
    ⟨RibbonDiagramB.id FreeMonoidalCategory.unit,
      Diagram.void Boundary.empty_pts Boundary.empty_pts,
      (Diagram.void_figure _ _).trans figure_id_unit.symm,
      hg ▸ Relation.EqvGen.refl _, rfl⟩
  exact ⟨(isBracket_iff_of_ribbons_empty (S := FreeMonoidalCategory.unit)
      (T := FreeMonoidalCategory.unit) k hθ _ one_ne_zero (by rw [hd, one_pow]) R h Λ hΛ _).2 hv,
    (isBracket_iff_of_ribbons_empty (S := FreeMonoidalCategory.unit)
      (T := FreeMonoidalCategory.unit) k hθ _ (neg_ne_zero.2 one_ne_zero)
      (by rw [hd, neg_one_sq]) R h Λ hΛ _).2 hv⟩

/-- Failing example and uniqueness. For a twist `θ`, the identity of the unit object is the
only bracket of the empty extended surgered ribbon graph: every expression in elementary graphs
that draws the empty ribbon graph up to isotopy has the identity as image. In particular `0` is
not a bracket of it when the identity of the unit object is not zero. -/
theorem eq_id_of_isBracket_void {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) {L : Finset C} {X : k}
    (R : ESRG.Rep P (Boundary.empty : Boundary C) Boundary.empty)
    (hg : R.graph = Diagram.void Boundary.empty_pts Boundary.empty_pts) (h : R.ribbons = ∅)
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {f : 𝟙_ C ⟶ 𝟙_ C}
    (hb : IsBracket (S := FreeMonoidalCategory.unit) (T := FreeMonoidalCategory.unit) k θ L X R Λ
      f) : f = 𝟙 (𝟙_ C) := by
  have hR : R.graph.figure = ⊥ := by rw [hg, Diagram.void_figure]; rfl
  obtain ⟨D, E, hE, hiso, rfl⟩ := (isBracket_iff_of_ribbons_empty
    (S := FreeMonoidalCategory.unit) (T := FreeMonoidalCategory.unit) k hb.1 L hb.2.1 hb.2.2.1 R h Λ
    hb.2.2.2.1 f).1 hb
  exact RibbonDiagramB.eval_eq_id_of_figure_eq_bot θ hθ.app_unit D
    (hE.symm.trans (hiso.figure_eq_bot_iff.2 hR))

/-- Value, one surgery ribbon. Let `T U` be a family of expressions in elementary graphs, one
for each colour `U` of their two ends, which differ only by the colour, have no coupon and no
point with a horizontal tangent, and are drawn in the cube. Let the graph of `R` be empty and
let its surgery ribbon be the closed ribbon drawn by the closure of `T V₀`, for any colour
`V₀`, stripped of its colour and direction. Then the bracket of `R` is the sum over the labels
`a` of the traces of the images of `T a` under the functor of Reshetikhin and Turaev, with the
weights `dim a / X`. The colour `V₀` plays no role. -/
theorem isBracket_closure_family {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    (L : Finset C) {X : k} (hX : X ≠ 0)
    (hX2 : X ^ 2 = ∑ a ∈ L, ribbonScalarDim k θ a ^ 2)
    (T : ∀ U : C, RibbonDiagramB C (FreeMonoidalCategory.of (U, true))
      (FreeMonoidalCategory.of (U, true)))
    (hT2 : ∀ U, (T U).figure.2 = ∅) (hTh : ∀ U, Figure.horizontal (T U).figure = ∅)
    (hTp : ∀ U X, (T U).figure = Figure.paint U (T X).figure) (hTd : ∀ U, (T U).IsDrawn)
    {V₀ : C} {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hΛ : Λ.figure = (T V₀).closure.figure)
    (R : ESRG.Rep P (Boundary.empty : Boundary C) Boundary.empty)
    (hg : R.graph = Diagram.void Boundary.empty_pts Boundary.empty_pts)
    (hΛR : R.graph.IsSurgeryLink R.ribbons Λ) :
    IsBracket (S := FreeMonoidalCategory.unit) (T := FreeMonoidalCategory.unit) k θ L X R Λ
      (∑ a ∈ L, (ribbonScalarDim k θ a / X) • ribbonTrace θ (RibbonDiagramB.eval θ (T a))) := by
  have := RibbonDiagramB.subsingleton_ribbons_of_figure_eq_closure (T V₀) (hT2 V₀) (hTh V₀) Λ hΛ
  obtain ⟨r₀⟩ := RibbonDiagramB.nonempty_ribbons_of_figure_eq_closure (T V₀) Λ hΛ
  refine ⟨hθ, hX, hX2, hΛR, fun c => ribbonTrace θ (RibbonDiagramB.eval θ (T (c r₀))),
    fun c hc => ?_, ?_⟩
  · obtain ⟨r₁, l, E, hl, hE, hq⟩ := exists_labelling_closure T hT2 hTh hTp hTd hΛ R hg hΛR c
      (fun r => Finset.mem_coe.2 (Fintype.mem_piFinset.1 hc r))
    have hE' : E.figure = (T (c r₀)).closure.figure := by rw [hE, Subsingleton.elim r₁ r₀]
    exact ⟨l, hl, (T (c r₀)).closure, E, hE', hq.symm,
      RibbonDiagramB.eval_closure_eq_ribbonTrace θ _⟩
  · exact (sum_piFinset_prod_smul_of_subsingleton r₀ L (fun a => ribbonScalarDim k θ a / X)
      fun c => ribbonTrace θ (RibbonDiagramB.eval θ (T (c r₀)))).symm

/-- Value. The bracket of the empty graph with the surgery ribbon drawn by the closure of a
vertical strand, an unknot: the sum over the labels `a` of the dimensions `dim a`, as
endomorphisms of the unit object, with the weights `dim a / X`. -/
theorem isBracket_closure_id {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    (L : Finset C) {X : k} (hX : X ≠ 0)
    (hX2 : X ^ 2 = ∑ a ∈ L, ribbonScalarDim k θ a ^ 2) {V₀ : C}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hΛ : Λ.figure = (RibbonDiagramB.id (FreeMonoidalCategory.of (V₀, true)) :
      RibbonDiagramB C _ _).closure.figure)
    (R : ESRG.Rep P (Boundary.empty : Boundary C) Boundary.empty)
    (hg : R.graph = Diagram.void Boundary.empty_pts Boundary.empty_pts)
    (hΛR : R.graph.IsSurgeryLink R.ribbons Λ) :
    IsBracket (S := FreeMonoidalCategory.unit) (T := FreeMonoidalCategory.unit) k θ L X R Λ
      (∑ a ∈ L, (ribbonScalarDim k θ a / X) • ribbonDim θ a) :=
  isBracket_closure_family k hθ L hX hX2
    (fun U => RibbonDiagramB.id (FreeMonoidalCategory.of (U, true)))
    (fun _ => RibbonDiagramB.figure_id_snd _) (fun _ => RibbonDiagramB.horizontal_figure_id _)
    (fun U X => RibbonDiagramB.paint_figure_id U X true) (fun _ => RibbonDiagramB.isDrawn_id _)
    hΛ R hg hΛR

/-- Value. When the dimensions of the labels are scalars, the bracket of the empty graph with
the surgery ribbon drawn by the closure of a vertical strand is `X`. -/
theorem isBracket_closure_id_of_scalar {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    (L : Finset C) {X : k} (hX : X ≠ 0)
    (hX2 : X ^ 2 = ∑ a ∈ L, ribbonScalarDim k θ a ^ 2)
    (hd : ∀ a ∈ L, ribbonDim θ a = ribbonScalarDim k θ a • 𝟙 (𝟙_ C)) {V₀ : C}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hΛ : Λ.figure = (RibbonDiagramB.id (FreeMonoidalCategory.of (V₀, true)) :
      RibbonDiagramB C _ _).closure.figure)
    (R : ESRG.Rep P (Boundary.empty : Boundary C) Boundary.empty)
    (hg : R.graph = Diagram.void Boundary.empty_pts Boundary.empty_pts)
    (hΛR : R.graph.IsSurgeryLink R.ribbons Λ) :
    IsBracket (S := FreeMonoidalCategory.unit) (T := FreeMonoidalCategory.unit) k θ L X R Λ
      (X • 𝟙 (𝟙_ C)) := by
  have hs : ∑ a ∈ L, (ribbonScalarDim k θ a / X) • ribbonDim θ a = X • 𝟙 (𝟙_ C) := by
    have ht : ∀ a ∈ L, (ribbonScalarDim k θ a / X) • ribbonDim θ a =
        (ribbonScalarDim k θ a ^ 2 / X) • 𝟙 (𝟙_ C) := by
      intro a ha
      have e : ribbonScalarDim k θ a / X * ribbonScalarDim k θ a =
          ribbonScalarDim k θ a ^ 2 / X := by ring
      rw [← e, ← smul_smul, ← hd a ha]
    rw [Finset.sum_congr rfl ht, ← Finset.sum_smul, ← Finset.sum_div, ← hX2, sq,
      mul_div_assoc, div_self hX, mul_one]
  rw [← hs]
  exact isBracket_closure_id k hθ L hX hX2 hΛ R hg hΛR

/-- Value. The bracket of the empty graph with the surgery ribbon drawn by the closure of a
full turn: the sum over the labels `a` of the traces of the twists `θ_a`, with the weights
`dim a / X`. -/
theorem isBracket_closure_twist {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    (L : Finset C) {X : k} (hX : X ≠ 0)
    (hX2 : X ^ 2 = ∑ a ∈ L, ribbonScalarDim k θ a ^ 2) {V₀ : C}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hΛ : Λ.figure = (RibbonDiagramB.twist (FreeMonoidalCategory.of (V₀, true)) :
      RibbonDiagramB C _ _).closure.figure)
    (R : ESRG.Rep P (Boundary.empty : Boundary C) Boundary.empty)
    (hg : R.graph = Diagram.void Boundary.empty_pts Boundary.empty_pts)
    (hΛR : R.graph.IsSurgeryLink R.ribbons Λ) :
    IsBracket (S := FreeMonoidalCategory.unit) (T := FreeMonoidalCategory.unit) k θ L X R Λ
      (∑ a ∈ L, (ribbonScalarDim k θ a / X) • ribbonTrace θ (θ.hom.app a)) :=
  isBracket_closure_family k hθ L hX hX2
    (fun U => RibbonDiagramB.twist (FreeMonoidalCategory.of (U, true)))
    (fun _ => RibbonDiagramB.figure_twist_snd _)
    (fun _ => RibbonDiagramB.horizontal_figure_twist _)
    (fun U X => RibbonDiagramB.paint_figure_twist U X true)
    (fun _ => RibbonDiagramB.isDrawn_twist _) hΛ R hg hΛR

/-- Value. The bracket of the empty graph with the surgery ribbon drawn by the closure of a
full turn the other way: the sum over the labels `a` of the traces of the inverse twists
`θ_a⁻¹`, with the weights `dim a / X`. -/
theorem isBracket_closure_twistInv {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    (L : Finset C) {X : k} (hX : X ≠ 0)
    (hX2 : X ^ 2 = ∑ a ∈ L, ribbonScalarDim k θ a ^ 2) {V₀ : C}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hΛ : Λ.figure = (RibbonDiagramB.twistInv (FreeMonoidalCategory.of (V₀, true)) :
      RibbonDiagramB C _ _).closure.figure)
    (R : ESRG.Rep P (Boundary.empty : Boundary C) Boundary.empty)
    (hg : R.graph = Diagram.void Boundary.empty_pts Boundary.empty_pts)
    (hΛR : R.graph.IsSurgeryLink R.ribbons Λ) :
    IsBracket (S := FreeMonoidalCategory.unit) (T := FreeMonoidalCategory.unit) k θ L X R Λ
      (∑ a ∈ L, (ribbonScalarDim k θ a / X) • ribbonTrace θ (θ.inv.app a)) :=
  isBracket_closure_family k hθ L hX hX2
    (fun U => RibbonDiagramB.twistInv (FreeMonoidalCategory.of (U, true)))
    (fun _ => RibbonDiagramB.figure_twistInv_snd _)
    (fun _ => RibbonDiagramB.horizontal_figure_twistInv _)
    (fun U X => RibbonDiagramB.paint_figure_twistInv U X true)
    (fun _ => RibbonDiagramB.isDrawn_twistInv _) hΛ R hg hΛR

/-- Real example, built with nothing assumed. For every colour `V₀` there are the closed ribbon
`Λ` drawn by the closure of a vertical strand coloured `V₀` and the ribbon diagram with
surgery ribbons `R` whose graph is empty and whose surgery ribbon is the ribbon of `Λ`,
stripped of its colour and direction; and `R` has a bracket, the sum over the labels `a` of the
dimensions `dim a` with the weights `dim a / X`. -/
theorem exists_isBracket_closure_id {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    (L : Finset C) {X : k} (hX : X ≠ 0)
    (hX2 : X ^ 2 = ∑ a ∈ L, ribbonScalarDim k θ a ^ 2) (P : Set C) (V₀ : C) :
    ∃ (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
      (R : ESRG.Rep P (Boundary.empty : Boundary C) Boundary.empty),
      Λ.figure = (RibbonDiagramB.id (FreeMonoidalCategory.of (V₀, true)) :
        RibbonDiagramB C _ _).closure.figure ∧
      R.graph = Diagram.void Boundary.empty_pts Boundary.empty_pts ∧
      R.ribbons = Λ.figure.bands ∧
      IsBracket (S := FreeMonoidalCategory.unit) (T := FreeMonoidalCategory.unit) k θ L X R Λ
        (∑ a ∈ L, (ribbonScalarDim k θ a / X) • ribbonDim θ a) := by
  obtain ⟨Λ, R, hΛ, hg, hr, hΛR⟩ := exists_closure
    (RibbonDiagramB.id (FreeMonoidalCategory.of (V₀, true)) : RibbonDiagramB C _ _)
    (RibbonDiagramB.figure_id_snd _) (RibbonDiagramB.isDrawn_id _) P
  exact ⟨Λ, R, hΛ, hg, hr, isBracket_closure_id k hθ L hX hX2 hΛ R hg hΛR⟩

/-- Concrete values. For finite-dimensional vector spaces with the trivial twist, and a finite
set `L` of them as labels, `X` is a non-zero square root of the sum of the squares of their
dimensions, and the bracket of the empty graph with the surgery ribbon drawn by the closure of
a vertical strand is `X`. -/
theorem isBracket_closure_id_fgModuleCat (K : Type u) [Field K] (L : Finset (FGModuleCat.{u} K))
    {X : K} (hX : X ≠ 0) (hX2 : X ^ 2 = ∑ a ∈ L, (Module.finrank K a : K) ^ 2)
    {P : Set (FGModuleCat.{u} K)} {V₀ : FGModuleCat.{u} K}
    {Λ : Diagram (Boundary.empty : Boundary (FGModuleCat.{u} K)) Boundary.empty}
    (hΛ : Λ.figure = (RibbonDiagramB.id (FreeMonoidalCategory.of (V₀, true)) :
      RibbonDiagramB (FGModuleCat.{u} K) _ _).closure.figure)
    (R : ESRG.Rep P (Boundary.empty : Boundary (FGModuleCat.{u} K)) Boundary.empty)
    (hg : R.graph = Diagram.void Boundary.empty_pts Boundary.empty_pts)
    (hΛR : R.graph.IsSurgeryLink R.ribbons Λ) :
    IsBracket (S := FreeMonoidalCategory.unit) (T := FreeMonoidalCategory.unit) K
      (Iso.refl (𝟭 (FGModuleCat.{u} K))) L X R Λ (X • 𝟙 (𝟙_ (FGModuleCat.{u} K))) := by
  refine isBracket_closure_id_of_scalar K isRibbon_refl_of_symmetric L hX ?_ (fun a _ => ?_) hΛ R
    hg hΛR
  · rw [hX2]
    exact Finset.sum_congr rfl fun a _ => by
      rw [ribbonScalarDim, fgModuleCat_endScalar_ribbonDim_refl]
  · rw [ribbonScalarDim, fgModuleCat_endScalar_ribbonDim_refl, fgModuleCat_ribbonDim_refl]

/-- The setting of the source. For a ribbon Hopf algebra `U` over a field, with the braiding of
its universal R-matrix and the twist of its ribbon element on its finite-dimensional
representations, and a finite set `L` of representations as labels: the empty graph with the
surgery ribbon drawn by the closure of a vertical strand has a bracket, the sum over the labels
`a` of the quantum dimensions `dim a` with the weights `dim a / X`. -/
theorem isBracket_closure_id_rep {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]
    {R₀ : TensorProduct k U U} {v : U} (hv : Hopf.IsRibbonElement k R₀ v) :
    letI := Hopf.FDRep.ribbonBraiding hv
    ∀ (L : Finset (Hopf.FDRep k U)) {X : k}, X ≠ 0 →
      X ^ 2 = ∑ a ∈ L, ribbonScalarDim k (Hopf.FDRep.ribbonTwist hv).1 a ^ 2 →
      ∀ (P : Set (Hopf.FDRep k U)) (V₀ : Hopf.FDRep k U),
      ∃ (Λ : Diagram (Boundary.empty : Boundary (Hopf.FDRep k U)) Boundary.empty)
        (R : ESRG.Rep P (Boundary.empty : Boundary (Hopf.FDRep k U)) Boundary.empty),
        Λ.figure = (RibbonDiagramB.id (FreeMonoidalCategory.of (V₀, true)) :
          RibbonDiagramB (Hopf.FDRep k U) _ _).closure.figure ∧
        R.graph = Diagram.void Boundary.empty_pts Boundary.empty_pts ∧
        R.ribbons = Λ.figure.bands ∧
        IsBracket (S := FreeMonoidalCategory.unit) (T := FreeMonoidalCategory.unit) k
          (Hopf.FDRep.ribbonTwist hv).1 L X R Λ
          (∑ a ∈ L, (ribbonScalarDim k (Hopf.FDRep.ribbonTwist hv).1 a / X) •
            ribbonDim (Hopf.FDRep.ribbonTwist hv).1 a) := by
  let := Hopf.FDRep.ribbonBraiding hv
  intro L X hX hX2 P V₀
  exact exists_isBracket_closure_id k (Hopf.FDRep.ribbonTwist hv).2 L hX hX2 P V₀

/-- The setting of the source, values. For a ribbon Hopf algebra `U` over a field with universal
R-matrix `R₀` and ribbon element `v`, the dimension of a finite-dimensional representation for
the twist of `v` is a scalar, its quantum dimension at the balancing element `u v⁻¹`: the trace
of the action of `u v⁻¹`. So `X` is a non-zero square root of the sum of the squares of the
quantum dimensions of the labels, the weight of a label is its quantum dimension divided by
`X`, and the empty graph with the surgery ribbon drawn by the closure of a vertical strand has
the bracket `X`. -/
theorem isBracket_closure_id_rep_quantumDim {k : Type u} {U : Type v} [Field k] [Ring U]
    [HopfAlgebra k U] {R₀ : TensorProduct k U U} {v : U} (hv : Hopf.IsRibbonElement k R₀ v) :
    letI := Hopf.FDRep.ribbonBraiding hv
    (∀ a : Hopf.FDRep k U, ribbonScalarDim k (Hopf.FDRep.ribbonTwist hv).1 a =
      Hopf.quantumDim a.ρ (Hopf.balancingElement k R₀ v)) ∧
    ∀ (L : Finset (Hopf.FDRep k U)) {X : k}, X ≠ 0 →
      X ^ 2 = ∑ a ∈ L, Hopf.quantumDim a.ρ (Hopf.balancingElement k R₀ v) ^ 2 →
      ∀ (P : Set (Hopf.FDRep k U)) (V₀ : Hopf.FDRep k U),
      ∃ (Λ : Diagram (Boundary.empty : Boundary (Hopf.FDRep k U)) Boundary.empty)
        (R : ESRG.Rep P (Boundary.empty : Boundary (Hopf.FDRep k U)) Boundary.empty),
        Λ.figure = (RibbonDiagramB.id (FreeMonoidalCategory.of (V₀, true)) :
          RibbonDiagramB (Hopf.FDRep k U) _ _).closure.figure ∧
        R.graph = Diagram.void Boundary.empty_pts Boundary.empty_pts ∧
        R.ribbons = Λ.figure.bands ∧
        IsBracket (S := FreeMonoidalCategory.unit) (T := FreeMonoidalCategory.unit) k
          (Hopf.FDRep.ribbonTwist hv).1 L X R Λ (X • 𝟙 (𝟙_ (Hopf.FDRep k U))) := by
  let := Hopf.FDRep.ribbonBraiding hv
  have hdim : ∀ a : Hopf.FDRep k U, ribbonDim (Hopf.FDRep.ribbonTwist hv).1 a =
      Hopf.quantumDim a.ρ (Hopf.balancingElement k R₀ v) • 𝟙 (𝟙_ (Hopf.FDRep k U)) := fun a =>
    Hopf.FDRep.ribbonDim_eq_quantumDim_of_braiding R₀ a rfl (Hopf.FDRep.ribbonTwist hv).1
      (Ring.inverse v) rfl
  have hs : ∀ a : Hopf.FDRep k U, ribbonScalarDim k (Hopf.FDRep.ribbonTwist hv).1 a =
      Hopf.quantumDim a.ρ (Hopf.balancingElement k R₀ v) := fun a => by
    rw [ribbonScalarDim, hdim a, endScalar_smul_id k Hopf.FDRep.id_unit_ne_zero]
  refine ⟨hs, fun L X hX hX2 P V₀ => ?_⟩
  have hX2' : X ^ 2 = ∑ a ∈ L, ribbonScalarDim k (Hopf.FDRep.ribbonTwist hv).1 a ^ 2 := by
    rw [hX2]
    exact Finset.sum_congr rfl fun a _ => by rw [hs a]
  obtain ⟨Λ, R, hΛ, hg, hr, hb⟩ :=
    exists_isBracket_closure_id k (Hopf.FDRep.ribbonTwist hv).2 L hX hX2' P V₀
  exact ⟨Λ, R, hΛ, hg, hr, isBracket_closure_id_of_scalar k (Hopf.FDRep.ribbonTwist hv).2 L hX hX2'
    (fun a _ => by rw [hs a, hdim a]) hΛ R hg hb.2.2.2.1⟩

/-- Law. The bracket of a juxtaposition is the tensor product of the brackets, when the tensor
product of the category is bilinear: if `f₁` is a value of the bracket of `R₁` for the
directions `Λ₁` and `f₂` a value of the bracket of `R₂` for the directions `Λ₂`, then `f₁ ⊗ f₂`
is a value of the bracket of a ribbon diagram with surgery ribbons whose graph is a
juxtaposition of the two graphs and whose surgery ribbons are those of `R₁`, retracted into the
half `y < 1 / 2` of the cube, and those of `R₂`, retracted into the half `y > 1 / 2`, for the
directions of `Λ₁` and `Λ₂` side by side. The sum runs over the pairs of assignments of labels
and the weight of a pair is the product of the two weights. -/
theorem exists_isBracket_juxtaposition [MonoidalPreadditive C] [MonoidalLinear k C]
    {S₁ T₁ S₂ T₂ : FreeMonoidalCategory (C × Bool)} {θ : 𝟭 C ≅ 𝟭 C} {L : Finset C} {X : k}
    {R₁ : ESRG.Rep P (RibbonDiagramB.boundary S₁) (RibbonDiagramB.boundary T₁)}
    {R₂ : ESRG.Rep P (RibbonDiagramB.boundary S₂) (RibbonDiagramB.boundary T₂)}
    {Λ₁ Λ₂ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {f₁ : RibbonDiagramB.obj S₁ ⟶ RibbonDiagramB.obj T₁}
    {f₂ : RibbonDiagramB.obj S₂ ⟶ RibbonDiagramB.obj T₂}
    (h₁ : IsBracket k θ L X R₁ Λ₁ f₁) (h₂ : IsBracket k θ L X R₂ Λ₂ f₂) :
    ∃ (R : ESRG.Rep P (RibbonDiagramB.boundary (S₁.tensor S₂))
        (RibbonDiagramB.boundary (T₁.tensor T₂)))
      (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty),
      R₁.graph.IsTensor R₂.graph R.graph ∧
      R.ribbons = Block.lHalf.moveBands R₁.ribbons ∪ Block.rHalf.moveBands R₂.ribbons ∧
      Λ.figure = Λ₁.figure.map (Block.tube fun _ => Block.lHalf) ⊔
        Λ₂.figure.map (Block.tube fun _ => Block.rHalf) ∧
      IsBracket (S := S₁.tensor S₂) (T := T₁.tensor T₂) k θ L X R Λ (f₁ ⊗ₘ f₂) := by
  obtain ⟨hθ, hX, hX2, hs₁, v₁, hv₁, rfl⟩ := h₁
  obtain ⟨-, -, -, hs₂, v₂, hv₂, rfl⟩ := h₂
  obtain ⟨Λ, e, hΛ, hl, hr⟩ := Diagram.exists_juxtaposition_strand Λ₁ Λ₂
  obtain ⟨G, hG⟩ := R₁.graph.exists_isTensor R₂.graph
  have hlink := Diagram.IsSurgeryLink.juxtapose hs₁ hs₂ hG hΛ
  let R : ESRG.Rep P (RibbonDiagramB.boundary (S₁.tensor S₂))
      (RibbonDiagramB.boundary (T₁.tensor T₂)) :=
    ⟨(G, Block.lHalf.moveBands R₁.ribbons ∪ Block.rHalf.moveBands R₂.ribbons),
      Diagram.colour_mem_of_figure_eq_map_sup R₁.graph R₂.graph G hG R₁.colour_mem
        R₂.colour_mem, Λ, hlink⟩
  refine ⟨R, Λ, hG, rfl, hΛ, hθ, hX, hX2, hlink,
    fun c => v₁ (fun r => c (e (Sum.inl r))) ⊗ₘ v₂ (fun r => c (e (Sum.inr r))), ?_, ?_⟩
  · intro c hc
    rw [Fintype.mem_piFinset] at hc
    obtain ⟨l₁, hl₁, D₁, E₁, hE₁, hq₁, hval₁⟩ := hv₁ (fun r => c (e (Sum.inl r)))
      (Fintype.mem_piFinset.2 fun r => hc _)
    obtain ⟨l₂, hl₂, D₂, E₂, hE₂, hq₂, hval₂⟩ := hv₂ (fun r => c (e (Sum.inr r)))
      (Fintype.mem_piFinset.2 fun r => hc _)
    obtain ⟨l, hlab, hfig⟩ :=
      exists_labelling_juxtaposition (R := R) hG rfl e hΛ hl hr c hl₁ hl₂
    obtain ⟨E, hE, hq⟩ := exists_figure_eq_tensor_juxtaposition hG hfig hE₁ hq₁ hE₂ hq₂
    exact ⟨l, hlab, D₁.tensor D₂, E, hE, hq, congrArg₂ (· ⊗ₘ ·) hval₁ hval₂⟩
  · exact (sum_piFinset_prod_smul_sumEquiv e L (fun a => ribbonScalarDim k θ a / X)
      (fun f g => f ⊗ₘ g) (fun s t a b f g => sum_smul_tensorHom_sum_smul k s t a b f g)
      v₁ v₂).symm

/-- Value, two surgery ribbons. When the tensor product is bilinear and the dimensions of the
labels are scalars, the empty graph with two surgery ribbons side by side, each drawn by the
closure of a vertical strand, has the bracket `X ^ 2`: the sum over the pairs of labels
`(a, b)` of `dim a * dim b` with the weights `(dim a / X) * (dim b / X)`. The two surgery
ribbons are labelled independently and the weights are multiplied. -/
theorem exists_isBracket_closure_id_beside [MonoidalPreadditive C] [MonoidalLinear k C]
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (L : Finset C) {X : k} (hX : X ≠ 0)
    (hX2 : X ^ 2 = ∑ a ∈ L, ribbonScalarDim k θ a ^ 2)
    (hd : ∀ a ∈ L, ribbonDim θ a = ribbonScalarDim k θ a • 𝟙 (𝟙_ C)) (P : Set C) (V₀ : C) :
    ∃ (Λ₀ Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
      (R₀ : ESRG.Rep P (Boundary.empty : Boundary C) Boundary.empty)
      (R : ESRG.Rep P
        (RibbonDiagramB.boundary (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit))
        (RibbonDiagramB.boundary (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit))),
      Λ₀.figure = (RibbonDiagramB.id (FreeMonoidalCategory.of (V₀, true)) :
        RibbonDiagramB C _ _).closure.figure ∧
      R₀.graph = Diagram.void Boundary.empty_pts Boundary.empty_pts ∧
      R₀.ribbons = Λ₀.figure.bands ∧
      R₀.graph.IsTensor R₀.graph R.graph ∧
      R.ribbons = Block.lHalf.moveBands R₀.ribbons ∪ Block.rHalf.moveBands R₀.ribbons ∧
      Λ.figure = Λ₀.figure.map (Block.tube fun _ => Block.lHalf) ⊔
        Λ₀.figure.map (Block.tube fun _ => Block.rHalf) ∧
      IsBracket (S := FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit)
        (T := FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit) k θ L X R Λ
        (X ^ 2 • 𝟙 (𝟙_ C ⊗ 𝟙_ C)) := by
  obtain ⟨Λ₀, R₀, hΛ₀, hg, hr, hb⟩ := exists_isBracket_closure_id k hθ L hX hX2 P V₀
  have hb' := isBracket_closure_id_of_scalar k hθ L hX hX2 hd hΛ₀ R₀ hg hb.2.2.2.1
  obtain ⟨R, Λ, hG, hR, hΛ, h⟩ := exists_isBracket_juxtaposition k hb' hb'
  refine ⟨Λ₀, Λ, R₀, R, hΛ₀, hg, hr, hG, hR, hΛ, ?_⟩
  have e : (X • 𝟙 (𝟙_ C)) ⊗ₘ (X • 𝟙 (𝟙_ C)) = X ^ 2 • 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
    simp [MonoidalCategory.tensorHom_def, smul_smul, sq]
  rw [← e]
  exact h

/-- Concrete value, two surgery ribbons. For finite-dimensional vector spaces with the trivial
twist, and a finite set `L` of them as labels, the empty graph with two surgery ribbons side by
side, each drawn by the closure of a vertical strand, has the bracket `X ^ 2`, the sum of the
squares of the dimensions of the labels. -/
theorem exists_isBracket_closure_id_beside_fgModuleCat (K : Type u) [Field K]
    (L : Finset (FGModuleCat.{u} K)) {X : K} (hX : X ≠ 0)
    (hX2 : X ^ 2 = ∑ a ∈ L, (Module.finrank K a : K) ^ 2) (P : Set (FGModuleCat.{u} K))
    (V₀ : FGModuleCat.{u} K) :
    ∃ (Λ₀ Λ : Diagram (Boundary.empty : Boundary (FGModuleCat.{u} K)) Boundary.empty)
      (R₀ : ESRG.Rep P (Boundary.empty : Boundary (FGModuleCat.{u} K)) Boundary.empty)
      (R : ESRG.Rep P
        (RibbonDiagramB.boundary (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit))
        (RibbonDiagramB.boundary (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit))),
      Λ₀.figure = (RibbonDiagramB.id (FreeMonoidalCategory.of (V₀, true)) :
        RibbonDiagramB (FGModuleCat.{u} K) _ _).closure.figure ∧
      R₀.graph = Diagram.void Boundary.empty_pts Boundary.empty_pts ∧
      R₀.ribbons = Λ₀.figure.bands ∧
      R₀.graph.IsTensor R₀.graph R.graph ∧
      R.ribbons = Block.lHalf.moveBands R₀.ribbons ∪ Block.rHalf.moveBands R₀.ribbons ∧
      Λ.figure = Λ₀.figure.map (Block.tube fun _ => Block.lHalf) ⊔
        Λ₀.figure.map (Block.tube fun _ => Block.rHalf) ∧
      IsBracket (S := FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit)
        (T := FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit) K
        (Iso.refl (𝟭 (FGModuleCat.{u} K))) L X R Λ
        ((∑ a ∈ L, (Module.finrank K a : K) ^ 2) •
          𝟙 (𝟙_ (FGModuleCat.{u} K) ⊗ 𝟙_ (FGModuleCat.{u} K))) := by
  rw [← hX2]
  refine exists_isBracket_closure_id_beside K isRibbon_refl_of_symmetric L hX ?_ (fun a _ => ?_) P
    V₀
  · rw [hX2]
    exact Finset.sum_congr rfl fun a _ => by
      rw [ribbonScalarDim, fgModuleCat_endScalar_ribbonDim_refl]
  · rw [ribbonScalarDim, fgModuleCat_endScalar_ribbonDim_refl, fgModuleCat_ribbonDim_refl]

/-- Value, a surgery ribbon linked with the graph. Let the graph of `R` be a strand coloured
`V`, directed upwards, and let its surgery ribbon be the closed ribbon that encircles the strand
in the open Hopf link, stripped of its colour and direction. Then the bracket of `R`, for the
direction of the closed ribbon in the open Hopf link, is the sum over the labels `a` of the
right partial traces over `a` of the double braiding `c_{a,V} ∘ c_{V,a}`, with the weights
`dim a / X`: the strand and the labelled surgery ribbon are evaluated together, as one ribbon
graph, the open Hopf link of the colours `V` and `a`. The colour `W₀` first put on the surgery
ribbon plays no role. -/
theorem isBracket_encircled {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    (L : Finset C) {X : k} (hX : X ≠ 0)
    (hX2 : X ^ 2 = ∑ a ∈ L, ribbonScalarDim k θ a ^ 2) {V W₀ : C}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hΛ : Λ.figure = (RibbonDiagramB.encirclingLoop W₀).figure)
    (R : ESRG.Rep P (RibbonDiagramB.boundary (FreeMonoidalCategory.of (V, true)))
      (RibbonDiagramB.boundary (FreeMonoidalCategory.of (V, true))))
    (hg : R.graph.figure = (RibbonDiagramB.encircledAxis V).figure)
    (hΛR : R.graph.IsSurgeryLink R.ribbons Λ) :
    IsBracket (S := FreeMonoidalCategory.of (V, true)) (T := FreeMonoidalCategory.of (V, true))
      k θ L X R Λ (∑ a ∈ L, (ribbonScalarDim k θ a / X) •
        ModifiedTrace.rightPartialTrace θ a ((β_ V a).hom ≫ (β_ a V).hom)) := by
  have := RibbonDiagramB.subsingleton_ribbons_of_figure_eq_encirclingLoop W₀ Λ hΛ
  obtain ⟨r₀⟩ := RibbonDiagramB.nonempty_ribbons_of_figure_eq_encirclingLoop W₀ Λ hΛ
  refine ⟨hθ, hX, hX2, hΛR, fun c => ModifiedTrace.rightPartialTrace θ (c r₀)
    ((β_ V (c r₀)).hom ≫ (β_ (c r₀) V).hom), fun c hc => ?_, ?_⟩
  · obtain ⟨r₁, l, E, hl, hE, hq⟩ := exists_labelling_encircled hΛ R hg hΛR c
      (fun r => Finset.mem_coe.2 (Fintype.mem_piFinset.1 hc r))
    have hE' : E.figure = (RibbonDiagramB.encircledStrand V (c r₀)).figure := by
      rw [hE, Subsingleton.elim r₁ r₀]
    exact ⟨l, hl, RibbonDiagramB.encircledStrand V (c r₀), E, hE', hq.symm,
      RibbonDiagramB.eval_encircledStrand θ V (c r₀)⟩
  · exact (sum_piFinset_prod_smul_of_subsingleton r₀ L (fun a => ribbonScalarDim k θ a / X)
      fun c => ModifiedTrace.rightPartialTrace θ (c r₀)
        ((β_ V (c r₀)).hom ≫ (β_ (c r₀) V).hom)).symm

/-- Real example with a surgery ribbon linked with the graph, built with nothing assumed. For
a colour `V` of `P` and another colour `W₀` there are the closed ribbon `Λ` of the open Hopf
link, coloured `W₀`, and the ribbon diagram with surgery ribbons `R` whose graph is the strand
of the open Hopf link, coloured `V`, and whose surgery ribbon is the ribbon of `Λ`, stripped
of its colour and direction; and `R` has a bracket for the directions of `Λ`, the sum over the
labels `a` of the right partial traces over `a` of the double braiding of `V` and `a`, with the
weights `dim a / X`. -/
theorem exists_isBracket_encircled {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    (L : Finset C) {X : k} (hX : X ≠ 0)
    (hX2 : X ^ 2 = ∑ a ∈ L, ribbonScalarDim k θ a ^ 2) {V W₀ : C} (hVW : W₀ ≠ V)
    {P : Set C} (hV : V ∈ P) :
    ∃ (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
      (R : ESRG.Rep P (RibbonDiagramB.boundary (FreeMonoidalCategory.of (V, true)))
        (RibbonDiagramB.boundary (FreeMonoidalCategory.of (V, true)))),
      Λ.figure = (RibbonDiagramB.encirclingLoop W₀).figure ∧
      R.graph.figure = (RibbonDiagramB.encircledAxis V).figure ∧
      R.ribbons = Λ.figure.bands ∧
      IsBracket (S := FreeMonoidalCategory.of (V, true))
        (T := FreeMonoidalCategory.of (V, true)) k θ L X R Λ
        (∑ a ∈ L, (ribbonScalarDim k θ a / X) •
          ModifiedTrace.rightPartialTrace θ a ((β_ V a).hom ≫ (β_ a V).hom)) := by
  obtain ⟨Λ, R, hΛ, hg, hr, hΛR⟩ := exists_encircled hVW hV
  exact ⟨Λ, R, hΛ, hg, hr, isBracket_encircled k hθ L hX hX2 hΛ R hg hΛR⟩

/-- Failing example. There is no bracket for an automorphism of the identity functor that is
not a ribbon structure. -/
theorem not_isBracket_of_not_isRibbon {S T : FreeMonoidalCategory (C × Bool)} {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : ¬ IsRibbon θ) (L : Finset C) (X : k)
    (R : ESRG.Rep P (RibbonDiagramB.boundary S) (RibbonDiagramB.boundary T))
    (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (f : RibbonDiagramB.obj S ⟶ RibbonDiagramB.obj T) : ¬ IsBracket k θ L X R Λ f :=
  fun h => hθ h.1

/-- `X` is a non-zero square root of the sum of the squares of the dimensions of the labels,
and the closed ribbons put directions on the surgery ribbons themselves. -/
theorem IsBracket.sq_eq {S T : FreeMonoidalCategory (C × Bool)} {θ : 𝟭 C ≅ 𝟭 C} {L : Finset C}
    {X : k} {R : ESRG.Rep P (RibbonDiagramB.boundary S) (RibbonDiagramB.boundary T)}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {f : RibbonDiagramB.obj S ⟶ RibbonDiagramB.obj T} (h : IsBracket k θ L X R Λ f) :
    X ≠ 0 ∧ X ^ 2 = ∑ a ∈ L, ribbonScalarDim k θ a ^ 2 ∧ Λ.graph.coupons = 0 ∧
      Λ.figure.bands = R.ribbons :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1.1, h.2.2.2.1.2.2⟩

/-- Failing example. There is no bracket without labels. -/
theorem not_isBracket_empty {S T : FreeMonoidalCategory (C × Bool)} (θ : 𝟭 C ≅ 𝟭 C) (X : k)
    (R : ESRG.Rep P (RibbonDiagramB.boundary S) (RibbonDiagramB.boundary T))
    (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (f : RibbonDiagramB.obj S ⟶ RibbonDiagramB.obj T) : ¬ IsBracket k θ ∅ X R Λ f := by
  intro h
  have h2 := h.2.2.1
  rw [Finset.sum_empty] at h2
  exact h.2.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)

/-- Failing example. With the unit object as only label, for a twist, there is a bracket only
for `X = 1` and `X = -1`. -/
theorem eq_or_eq_neg_of_isBracket_unit {S T : FreeMonoidalCategory (C × Bool)} {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsTwist θ) (h1 : 𝟙 (𝟙_ C) ≠ 0) {X : k}
    {R : ESRG.Rep P (RibbonDiagramB.boundary S) (RibbonDiagramB.boundary T)}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {f : RibbonDiagramB.obj S ⟶ RibbonDiagramB.obj T} (h : IsBracket k θ {𝟙_ C} X R Λ f) :
    X = 1 ∨ X = -1 := by
  have h2 := h.2.2.1
  rw [Finset.sum_singleton, hθ.ribbonScalarDim_unit k h1, one_pow] at h2
  exact sq_eq_one_iff.1 h2

/-- Failing example. The closed ribbons must put directions on the surgery ribbons themselves:
a ribbon diagram without surgery ribbons has no bracket for the directions of a family that has
a ribbon. -/
theorem not_isBracket_of_ribbons_empty {S T : FreeMonoidalCategory (C × Bool)} (θ : 𝟭 C ≅ 𝟭 C)
    (L : Finset C) (X : k)
    (R : ESRG.Rep P (RibbonDiagramB.boundary S) (RibbonDiagramB.boundary T)) (h : R.ribbons = ∅)
    (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty) (hΛ : Λ.graph.ribbons ≠ 0)
    (f : RibbonDiagramB.obj S ⟶ RibbonDiagramB.obj T) : ¬ IsBracket k θ L X R Λ f := fun hb =>
  hΛ (Diagram.IsSurgeryLink.ribbons_eq_zero (h ▸ hb.2.2.2.1))

end BracketSanity

end RibbonGraphB
