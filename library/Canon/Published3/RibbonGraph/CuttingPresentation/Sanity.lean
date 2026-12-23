/-
Tests of admissible closed ribbon graphs and of their cutting presentations.
-/
import Canon.Lemmas.RibbonDiagram.AdmissibleCut
import Canon.Lemmas.RibbonDiagram.RowRibbon
import Canon.Lemmas.RibbonDiagram.ZeroColour
import Canon.Lemmas.RibbonGraph.Edge
import Canon.Lemmas.TensorCat.RibbonDual
import Canon.Published3.RibbonGraph.Admissible
import Canon.Published3.RibbonGraph.CuttingPresentation
import Canon.Published3.RibbonGraph.Unknot
import Canon.RibbonDiagram.Basic.Sanity
import Canon.RibbonDiagram.Renormalized

/-!
# Tests for admissible graphs and cutting presentations

The closed graphs used are the unknot, the Hopf link, one closed graph above another, the closure
of a coupon and the empty graph.

* Admissibility is an invariant of isotopy, and it is that of the ribbon graph of space drawn by
  the diagram; the unknot coloured `V` is admissible for `I` if and only if `V` is in `I`, the Hopf
  link and a graph above another if and only if one of the two parts is, and the empty graph never
  is.
* A closed graph is admissible if and only if it has a cutting presentation with section `(V, +)`
  for some `V` in `I`, and equally with section `(V, -)`.
* The closure of `T` is presented by `T`; a graph may be cut at another point, and turned round a
  cutting presentation with section `(V, ε)` becomes one with section `(V, -ε)`.
* In a ribbon category the value of the closed graph is the trace of the value of any cutting
  presentation.
* The colour of the section is the colour of an edge, the empty graph has no cutting presentation,
  and a strand with a full twist does not present the unknot with framing zero.
* The values of the renormalised invariant `RibbonDiagramB.IsRenormalizedValue` are the values of
  the trace on the cutting presentations.
-/

namespace Published3

namespace RibbonGraph

namespace Sanity

universe w v u

open CategoryTheory MonoidalCategory TensorCat TensorCat.Pointed ModifiedTrace.Example
  RibbonDiagramB

section Admissible

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Isotopic closed graphs are admissible together. -/
theorem isAdmissibleDiagram_iff_of_isotopic {I : ObjectProperty C}
    {L L' : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (h : IsotopicB L L') : IsAdmissibleDiagram I L ↔ IsAdmissibleDiagram I L' := by
  rw [IsAdmissibleDiagram, IsAdmissibleDiagram, h.strandColours_eq]

/-- The empty graph has no edge and is admissible for no class. -/
theorem not_isAdmissibleDiagram_empty (I : ObjectProperty C) :
    ¬ IsAdmissibleDiagram I (RibbonDiagramB.id FreeMonoidalCategory.unit) := by
  rintro ⟨V, ⟨a, ha, -⟩, -⟩
  exact List.not_mem_nil ha

/-- The unknot coloured `V` is admissible for `I` if and only if `V` belongs to `I`. -/
theorem isAdmissibleDiagram_unknot_iff (I : ObjectProperty C) (V : C) :
    IsAdmissibleDiagram I (RibbonDiagramB.unknot V) ↔ I V := by
  simp [IsAdmissibleDiagram, RibbonDiagramB.unknot, RibbonDiagramB.closure, nestedCup, nestedCap,
    dualRow, strandColours, endColours_of]

/-- The Hopf link coloured `V` and `W` is admissible for `I` if and only if one of the two colours
belongs to `I`. -/
theorem isAdmissibleDiagram_hopf_iff (I : ObjectProperty C) (V W : C) :
    IsAdmissibleDiagram I (hopf V W) ↔ I V ∨ I W := by
  have h : strandColours (hopf V W) = {V, W} := by
    ext X
    simp only [hopf, encircle, closeRight, capOp, RibbonDiagramB.closure, nestedCup, nestedCap,
      dualRow, strandColours, endColours_of, endColours_tensor, endColours_unit, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_empty_iff_false]
    tauto
  rw [IsAdmissibleDiagram, h]
  simp

/-- A closed graph above another one is admissible if and only if one of the two is. -/
theorem isAdmissibleDiagram_comp_iff (I : ObjectProperty C)
    (L L' : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    IsAdmissibleDiagram I (L.comp L') ↔ IsAdmissibleDiagram I L ∨ IsAdmissibleDiagram I L' := by
  simp only [IsAdmissibleDiagram, strandColours, Set.mem_union]
  grind

/-- The closure of a coupon with an endomorphism of `V` is admissible for `I` if and only if `V`
belongs to `I`: the loop at the coupon is an edge. -/
theorem isAdmissibleDiagram_closure_coupon_iff (I : ObjectProperty C) (V : C) (f : V ⟶ V) :
    IsAdmissibleDiagram I (closure (RibbonDiagramB.coupon (FreeMonoidalCategory.of (V, true))
      (FreeMonoidalCategory.of (V, true)) f)) ↔ I V := by
  simp [IsAdmissibleDiagram, RibbonDiagramB.closure, nestedCup, nestedCap, dualRow,
    strandColours, endColours_of]

/-- Two coupons joined by one edge coloured `V` are an admissible graph for `I` if and only if `V`
belongs to `I`: the edge appears only as a leg of the coupons. -/
theorem isAdmissibleDiagram_coupon_comp_coupon_iff (I : ObjectProperty C) (V : C) (f : 𝟙_ C ⟶ V)
    (g : V ⟶ 𝟙_ C) :
    IsAdmissibleDiagram I ((RibbonDiagramB.coupon FreeMonoidalCategory.unit
      (FreeMonoidalCategory.of (V, true)) f).comp (RibbonDiagramB.coupon
        (FreeMonoidalCategory.of (V, true)) FreeMonoidalCategory.unit g)) ↔ I V := by
  have h : endColours (𝟙_ (FreeMonoidalCategory (C × Bool))) = ∅ := endColours_unit
  simp [IsAdmissibleDiagram, strandColours, endColours_of, h]

/-- A coupon without legs is a graph without edges: it is admissible for no class. -/
theorem not_isAdmissibleDiagram_coupon (I : ObjectProperty C) (f : 𝟙_ C ⟶ 𝟙_ C) :
    ¬ IsAdmissibleDiagram I
      (RibbonDiagramB.coupon FreeMonoidalCategory.unit FreeMonoidalCategory.unit f) := by
  have h : endColours (𝟙_ (FreeMonoidalCategory (C × Bool))) = ∅ := endColours_unit
  simp [IsAdmissibleDiagram, strandColours, h]

/-- **Graphs in space.**  If the diagram `L` draws the ribbon graph `D` of space, then `L` is
admissible if and only if `D`, as a ribbon graph of the 3-sphere, has an edge with a colour in
`I`. -/
theorem isAdmissibleDiagram_iff_isAdmissible_toSphere (I : ObjectProperty C)
    {L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    {D : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty} (h : D.figure = L.figure) :
    IsAdmissibleDiagram I L ↔ IsAdmissible I (toSphere D) := by
  have key : IsAdmissible I (toSphere D) ↔ ∃ z ∈ (toSphere D).strands, I z.2.2.2 := by
    constructor
    · rintro ⟨e, X, he, hX⟩
      obtain ⟨x, hx⟩ := he.nonempty
      obtain ⟨z, hz, -, rfl⟩ := he.exists_mem_strands hx
      exact ⟨z, hz, hX⟩
    · rintro ⟨z, hz, hX⟩
      obtain ⟨e, -, he⟩ := (toSphere D).exists_isEdge_of_mem_strands hz
      exact ⟨e, _, he, hX⟩
  rw [key, IsAdmissibleDiagram, (strandColours_subset_colours_figure L).antisymm
    (colours_figure_subset_strandColours L), ← h]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, hI⟩
    exact ⟨_, ⟨z, hz, rfl⟩, hI⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, hI⟩
    exact ⟨_, ⟨z, hz, rfl⟩, hI⟩

/-- A larger class has more admissible graphs. -/
theorem isAdmissibleDiagram_mono {I J : ObjectProperty C} (h : I ≤ J)
    {L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hL : IsAdmissibleDiagram I L) : IsAdmissibleDiagram J L :=
  let ⟨V, hV, hI⟩ := hL
  ⟨V, hV, h V hI⟩

/-- Admissibility is the condition `RibbonDiagramB.HasAdm` on the rows of the diagram. -/
theorem isAdmissibleDiagram_iff_hasAdm (I : ObjectProperty C)
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    IsAdmissibleDiagram I L ↔ HasAdm I L := by
  have hrow : ∀ X, Adm I X ↔ ∃ V ∈ endColours X, I V := by
    intro X
    induction X with
    | of p => simp [endColours_of]
    | unit => simp [endColours, ends]
    | tensor X Y hX hY =>
      simp only [adm_tensor, hX, hY, endColours_tensor, Set.mem_union, or_and_right, exists_or]
  have key : ∀ {X Y : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y),
      (∃ V ∈ strandColours f, I V) ↔ HasAdm I f := by
    intro X Y f
    induction f with
    | comp f g hf hg =>
      simp only [hasAdm_comp, ← hf, ← hg, strandColours, Set.mem_union, or_and_right, exists_or]
    | tensor f g hf hg =>
      simp only [hasAdm_tensor, ← hf, ← hg, strandColours, Set.mem_union, or_and_right, exists_or]
    | struct s => simp only [hasAdm_struct, ← adm_iff_of_hom I s, or_self, hrow, strandColours]
    | cup V => simp [strandColours, hasAdm_cup]
    | cap V => simp [strandColours, hasAdm_cap]
    | _ =>
      simp only [hasAdm_id, hasAdm_crossing, hasAdm_crossingInv, hasAdm_twist, hasAdm_twistInv,
        hasAdm_coupon, hrow, strandColours, endColours_tensor, Set.mem_union, or_and_right,
        exists_or] <;>
        grind
  exact key L

/-- A closed graph is admissible for `I` if and only if it has a cutting presentation with section
`(V, +)` for some object `V` of `I`. -/
theorem isAdmissibleDiagram_iff_exists_isCuttingPresentation (I : ObjectProperty C)
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    IsAdmissibleDiagram I L ↔ ∃ V, I V ∧ ∃ T, IsCuttingPresentation (V, true) T L := by
  rw [isAdmissibleDiagram_iff_hasAdm]
  constructor
  · intro h
    obtain ⟨V, hV, T, hT⟩ := exists_closure_isotopic_of_hasAdm L h
    exact ⟨V, hV, T, hT⟩
  · rintro ⟨V, hV, T, hT⟩
    exact (hasAdm_iff_of_isotopic hT).1 (Or.inl (Or.inr (Or.inl hV)))

end Admissible

/-! ### Cutting presentations -/

section Cutting

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A graph with the same end at the bottom and at the top is a cutting presentation of its
closure. -/
theorem isCuttingPresentation_closure (p : C × Bool)
    (T : RibbonDiagramB C (FreeMonoidalCategory.of p) (FreeMonoidalCategory.of p)) :
    IsCuttingPresentation p T (closure T) :=
  IsotopicB.refl _

/-- One strand coloured `V` is a cutting presentation of the unknot coloured `V`. -/
theorem isCuttingPresentation_unknot (V : C) :
    IsCuttingPresentation (V, true) (RibbonDiagramB.id _) (RibbonDiagramB.unknot V) :=
  IsotopicB.refl _

/-- A strand encircled by a loop is a cutting presentation of the Hopf link. -/
theorem isCuttingPresentation_hopf (V W : C) :
    IsCuttingPresentation (V, true) (encircle V W) (hopf V W) :=
  IsotopicB.refl _

/-- The graph and the closed graph may be moved by isotopies. -/
theorem isCuttingPresentation_iff_of_isotopic {p : C × Bool}
    {T T' : RibbonDiagramB C (FreeMonoidalCategory.of p) (FreeMonoidalCategory.of p)}
    {L L' : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hT : IsotopicB T T') (hL : IsotopicB L L') :
    IsCuttingPresentation p T L ↔ IsCuttingPresentation p T' L' :=
  ⟨fun h => (isotopic_closure hT).symm.trans (h.trans hL),
    fun h => (isotopic_closure hT).trans (h.trans hL.symm)⟩

/-- The graph may be cut at another point: if `T` followed by `T'` presents `L`, so does `T'`
followed by `T`, whose section is the signed colour between the two. -/
theorem isCuttingPresentation_comp_comm {p p' : C × Bool}
    (T : RibbonDiagramB C (FreeMonoidalCategory.of p) (FreeMonoidalCategory.of p'))
    (T' : RibbonDiagramB C (FreeMonoidalCategory.of p') (FreeMonoidalCategory.of p))
    {L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (h : IsCuttingPresentation p (T.comp T') L) : IsCuttingPresentation p' (T'.comp T) L :=
  (isotopic_closure_comp_comm T' T).trans h

/-- A cutting presentation may be turned round: a closed graph that is cut at a strand coloured `V`
has a cutting presentation with section `(V, +)` and one with section `(V, -)`. -/
theorem exists_isCuttingPresentation_not {V : C} {s : Bool}
    {T : RibbonDiagramB C (FreeMonoidalCategory.of (V, s)) (FreeMonoidalCategory.of (V, s))}
    {L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (h : IsCuttingPresentation (V, s) T L) : ∃ T', IsCuttingPresentation (V, !s) T' L := by
  let _ := Row.rightRigid (C := C)
  cases s with
  | true =>
    obtain ⟨T', hT'⟩ := Row.mk_surjective (X := Row.neg V) (Y := Row.neg V)
      (rightAdjointMate (Row.mk (X := Row.pos V) (Y := Row.pos V) T))
    exact ⟨T', (Row.isotopic ((Row.mk_closure T').trans ((congrArg _ hT').trans
      ((ribbonTrace_rightAdjointMate Row.isRibbon _).trans (Row.mk_closure T).symm)))).trans h⟩
  | false =>
    obtain ⟨T', hT'⟩ := Row.mk_surjective (X := Row.pos V) (Y := Row.pos V)
      (rightAdjointMate (Row.mk (X := Row.neg V) (Y := Row.neg V) T))
    exact ⟨T', (Row.isotopic ((Row.mk_closure T').trans ((congrArg _ hT').trans
      ((ribbonTrace_rightAdjointMate Row.isRibbon _).trans (Row.mk_closure T).symm)))).trans h⟩

/-- A closed graph is admissible for `I` if and only if it has a cutting presentation with section
`(V, -)` for some object `V` of `I`. -/
theorem isAdmissibleDiagram_iff_exists_isCuttingPresentation_neg (I : ObjectProperty C)
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    IsAdmissibleDiagram I L ↔ ∃ V, I V ∧ ∃ T, IsCuttingPresentation (V, false) T L := by
  rw [isAdmissibleDiagram_iff_exists_isCuttingPresentation]
  exact ⟨fun ⟨V, hV, _, h⟩ => ⟨V, hV, exists_isCuttingPresentation_not h⟩,
    fun ⟨V, hV, _, h⟩ => ⟨V, hV, exists_isCuttingPresentation_not h⟩⟩

/-- The colour of the section is the colour of an edge of the closed graph. -/
theorem mem_strandColours_of_isCuttingPresentation {p : C × Bool}
    {T : RibbonDiagramB C (FreeMonoidalCategory.of p) (FreeMonoidalCategory.of p)}
    {L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (h : IsCuttingPresentation p T L) : p.1 ∈ strandColours L := by
  rw [← IsotopicB.strandColours_eq h]
  exact Or.inr (Or.inl (Or.inl (Or.inl
    (strandColours_source T ⟨p, List.mem_singleton_self p, rfl⟩))))

/-- The colours of the edges are exactly the colours at which the closed graph can be cut. -/
theorem mem_strandColours_iff (V : C)
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    V ∈ strandColours L ↔ ∃ T, IsCuttingPresentation (V, true) T L := by
  constructor
  · intro h
    obtain ⟨W, rfl, T, hT⟩ :=
      (isAdmissibleDiagram_iff_exists_isCuttingPresentation (fun X => X = V) L).1 ⟨V, h, rfl⟩
    exact ⟨T, hT⟩
  · rintro ⟨T, hT⟩
    exact mem_strandColours_of_isCuttingPresentation hT

/-- The empty graph has no cutting presentation. -/
theorem not_isCuttingPresentation_empty (p : C × Bool)
    (T : RibbonDiagramB C (FreeMonoidalCategory.of p) (FreeMonoidalCategory.of p)) :
    ¬ IsCuttingPresentation p T (RibbonDiagramB.id FreeMonoidalCategory.unit) := by
  intro h
  obtain ⟨a, ha, -⟩ := mem_strandColours_of_isCuttingPresentation h
  exact List.not_mem_nil ha

/-- The unknot coloured `V` has a cutting presentation with section `(W, ε)` only for `W = V`. -/
theorem eq_of_isCuttingPresentation_unknot {V : C} {p : C × Bool}
    {T : RibbonDiagramB C (FreeMonoidalCategory.of p) (FreeMonoidalCategory.of p)}
    (h : IsCuttingPresentation p T (RibbonDiagramB.unknot V)) : p.1 = V := by
  have h1 := mem_strandColours_of_isCuttingPresentation h
  simpa [RibbonDiagramB.unknot, RibbonDiagramB.closure, nestedCup, nestedCap, dualRow,
    strandColours, endColours_of] using h1

variable [BraidedCategory C]

/-- In a ribbon category the value of a closed graph is the trace of the value of any of its
cutting presentations. -/
theorem eval_eq_of_isCuttingPresentation {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) {p : C × Bool}
    {T : RibbonDiagramB C (FreeMonoidalCategory.of p) (FreeMonoidalCategory.of p)}
    {L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (h : IsCuttingPresentation p T L) : eval θ L = ribbonTrace θ (eval θ T) :=
  (eval_eq_of_isotopic hθ h).symm.trans (eval_closure_row_eq_ribbonTrace hθ T)

variable {k : Type w} [CommRing k] [Preadditive C] [Linear k C]

/-- The values of the renormalised invariant of a trace `t` on an ideal `I` are the values
`t_V (F(T))` on the cutting presentations `T` with section `(V, +)`, for `V` in `I`. -/
theorem isRenormalizedValue_iff (θ : 𝟭 C ≅ 𝟭 C) (I : ObjectProperty C)
    (t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) (x : k) :
    IsRenormalizedValue θ I t L x ↔ ModifiedTrace.IsRightTrace θ I t ∧
      ∃ (V : C) (hV : I V) (T : _), IsCuttingPresentation (V, true) T L ∧
        t ⟨V, hV⟩ (eval θ T) = x :=
  Iff.rfl

end Cutting

/-- In the pointed example, a strand of degree `1` with a full twist is not a cutting presentation
of the unknot of degree `1`: the framings differ, and so do the values `3 * 4 = 2` and `4`. -/
theorem not_isCuttingPresentation_twist :
    ¬ IsCuttingPresentation (ob 1, true) (RibbonDiagramB.twist _) (RibbonDiagramB.unknot (ob 1)) :=
  fun h => absurd (congrArg scalar (eval_eq_of_isotopic isRibbon_signTwist h)) (by decide)

end Sanity

end RibbonGraph

end Published3
