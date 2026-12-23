/-
Tests for the complex of markings.
-/
import Canon.Surface.MarkingComplex
import Canon.Surface.Marking.Sanity
import Canon.Lemmas.Surface.PlanarType
import Canon.Surface.Basic.Witnesses.TypeUnique
import Canon.Surface.Basic.Witnesses.Genus
import Canon.Lemmas.Surface.Puncture
import Canon.Lemmas.Surface.PantsType
import Canon.Surface.MarkingComplex.Witnesses.FusionType
import Canon.Surface.LegoGraph.Sanity
import Canon.Surface.MarkingComplex.Witnesses.TwoPantsMoves
import Canon.Surface.MarkingComplex.Witnesses.AdjacentPants
import Canon.Lemmas.BordismPresentation.Markings.CellWitnesses
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PieceType
import Canon.Lemmas.BordismPresentation.Markings.Lego.MoveEdges
import Canon.Lemmas.FurtherTheory.Markings.Blocks
import Canon.Lemmas.FurtherTheory.Markings.Rotation

/-!
# Tests for the complex of markings

* The interior of the standard pair of pants is adapted to each of its markings without curves,
  and any two of them agree outside it; a set which meets the boundary is adapted to none.
* A move changes nothing outside its support, and agreement outside a support is symmetric and
  transitive.
* The two standard markings of the pair of pants which differ by a half twist are joined by a
  move, and so are the standard seams to those around both holes; the three form a triangle
  which is a cell, and so is the path back and forth along any edge.
* An edge and a cell may change the cut system, as a fusion does.
* A cell may need a piece with two curves inside, as on the sphere with five holes, and a square
  may have sides with a curve inside, as on the sphere with six.
* The two markings of the standard fusion agree outside the open four-holed sphere, which is a
  place of moves and has the curve of each inside.
* Changes of seams in two adjacent pairs of pants, which share a curve, form a commutation
  square.
* A relation between named moves supported in one piece is a cell.
* The bracketings of four holes give the pentagon on the sphere with five holes: five different
  standard markings, each step changing the curve in one four-holed sphere, and it is a cell.
* A sphere with three or four points removed carries moves, one with five only relations and one
  with six neither; a torus with two points removed carries relations, and no closed surface of
  genus two does.
-/

namespace Surface.MarkingComplexSanity

open scoped Manifold ContDiff
open Metric Set

open PantsModel

/-- The interior is the only piece of a marking without curves. -/
theorem isAdapted_interior {M : Marking eSurface} :
    M.IsAdapted (lift '' pants.inner) :=
  ⟨∅, empty_subset _, isCutComponent_lift⟩

/-- Non-example. Without curves nothing else is adapted: no proper part of the interior is. -/
theorem eq_interior_of_isAdapted {M : Marking eSurface} (hM : M.curves = ∅) {U : Set Pants}
    (h : M.IsAdapted U) : U = lift '' pants.inner := by
  obtain ⟨D, hD, x, hx, rfl⟩ := h
  rw [hM, subset_empty_iff] at hD
  subst hD
  obtain ⟨x₀, hx₀, e⟩ := isCutComponent_lift
  rw [e]
  refine (connectedComponentIn_eq ?_).symm
  rw [← e, lift_image pants.inner_subset_carrier, ← sdiff_boundary]
  exact hx

/-- Any two markings without curves and points agree outside the interior. -/
theorem agreeOutside_interior :
    Marking.AgreeOutside (lift '' pants.inner) MarkingSanity.standardMarking
      MarkingSanity.braidedMarking := by
  refine ⟨isAdapted_interior, isAdapted_interior, rfl, rfl, ?_⟩
  have h : ∀ M : Marking eSurface, M.curves = ∅ → ∀ A ∈ M.seams,
      (A ∩ lift '' pants.inner).Nonempty := by
    intro M hM A hA
    obtain ⟨q, hqA, hq⟩ := M.seam_meets A hA
    refine ⟨q, hqA, ?_⟩
    rw [hM, sdiff_boundary] at hq
    exact ⟨q, hq, lift_val q⟩
  ext A
  exact ⟨fun hA => (hA.2 ⟨hA.1, h _ rfl A hA.1⟩).elim,
    fun hA => (hA.2 ⟨hA.1, h _ rfl A hA.1⟩).elim⟩

/-- Example. The braiding is an edge: the standard marking and its image under the half twist
differ by a move supported in the whole pair of pants. -/
theorem moveGraph_adj_braided :
    (moveGraph eSurface).Adj MarkingSanity.standardMarking.toClass
      MarkingSanity.braidedMarking.toClass :=
  ⟨MarkingSanity.toClass_braidedMarking_ne, .inl ⟨_, _, _, rfl, rfl,
    .inl isOfType_pantsInterior, agreeOutside_interior⟩⟩

/-- Example. An edge of the graph of elementary moves, the braiding of the pair of pants, is an
edge of the graph of moves. -/
theorem moveGraph_adj_of_legoGraph :
    ∃ a b : StandardMarkingClass eSurface, (legoGraph eSurface).Adj a b ∧
      (moveGraph eSurface).Adj a.toMarkingClass b.toMarkingClass :=
  ⟨_, _, LegoGraphSanity.legoGraph_adj.1, moveGraph_adj_braided⟩

/-- Example. Going forth and back along a move is a cell, supported in the pair of pants. -/
theorem braided_backtrack_mem_moveCells :
    (SimpleGraph.Walk.cons moveGraph_adj_braided
      (SimpleGraph.Walk.cons moveGraph_adj_braided.symm SimpleGraph.Walk.nil)) ∈
      moveCells eSurface MarkingSanity.standardMarking.toClass := by
  refine .inr ⟨_, [MarkingSanity.standardMarking, MarkingSanity.braidedMarking,
    MarkingSanity.standardMarking], .inl ⟨3, by norm_num, isOfType_pantsInterior⟩, rfl, ?_⟩
  have hs : Marking.AgreeOutside (lift '' pants.inner) MarkingSanity.braidedMarking
      MarkingSanity.standardMarking := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := agreeOutside_interior
    exact ⟨h2, h1, h3.symm, h4.symm, h5.symm⟩
  intro M hM M' hM'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hM hM'
  rcases hM with rfl | rfl | rfl <;> rcases hM' with rfl | rfl | rfl <;>
    first
    | exact agreeOutside_interior
    | exact hs
    | exact ⟨isAdapted_interior, isAdapted_interior, rfl, rfl, rfl⟩

/-- Example. Not every cell is a commutation square: some cell has two edges. -/
theorem exists_cell_length_two :
    ∃ (a : MarkingClass eSurface) (p : (moveGraph eSurface).Walk a a),
      p.length = 2 ∧ p ∈ moveCells eSurface a :=
  ⟨_, _, rfl, braided_backtrack_mem_moveCells⟩

/-- Any two markings without curves of the pair of pants agree outside the interior. -/
theorem agreeOutside_marking {T T' : Set (Set ℂ)} (hT : Planar.IsPantsSeams T)
    (hT' : Planar.IsPantsSeams T') :
    Marking.AgreeOutside (lift '' pants.inner) (MarkingSanity.marking T hT)
      (MarkingSanity.marking T' hT') := by
  refine ⟨isAdapted_interior, isAdapted_interior, rfl, rfl, ?_⟩
  have h : ∀ M : Marking eSurface, M.curves = ∅ → ∀ A ∈ M.seams,
      (A ∩ lift '' pants.inner).Nonempty := by
    intro M hM A hA
    obtain ⟨q, hqA, hq⟩ := M.seam_meets A hA
    refine ⟨q, hqA, ?_⟩
    rw [hM, sdiff_boundary] at hq
    exact ⟨q, hq, lift_val q⟩
  ext A
  exact ⟨fun hA => (hA.2 ⟨hA.1, h _ rfl A hA.1⟩).elim,
    fun hA => (hA.2 ⟨hA.1, h _ rfl A hA.1⟩).elim⟩

/-- The marking by encircling seams has another class than every standard marking. -/
theorem toClass_encircling_ne {M : Marking eSurface} (hM : M.IsStandard) :
    M.toClass ≠ (MarkingSanity.marking _ Planar.isPantsSeams_encirclingSeams).toClass :=
  fun e => MarkingSanity.encircling_ne_isStandard e hM

/-- Example. An edge may join a standard marking to one which is not standard: the standard
seams of the pair of pants and those around both holes are joined. -/
theorem exists_adj_standard_nonstandard :
    ∃ a b : MarkingClass eSurface, (moveGraph eSurface).Adj a b ∧
      (∀ M : Marking eSurface, M.toClass = a → M.IsStandard) ∧
      ∀ M : Marking eSurface, M.toClass = b → ¬ M.IsStandard :=
  ⟨MarkingSanity.standardMarking.toClass, _,
    ⟨toClass_encircling_ne MarkingSanity.isStandard_standardMarking, .inl ⟨_, _, _, rfl, rfl,
      .inl isOfType_pantsInterior, agreeOutside_marking _ _⟩⟩,
    fun _ h => (MarkingSanity.isStandard_iff_of_toClass_eq h).2
      MarkingSanity.isStandard_standardMarking,
    fun _ h => MarkingSanity.encircling_ne_isStandard h⟩

/-- Example. A cell may have three edges: the triangle of standard, braided and encircling seams
on the pair of pants. -/
theorem exists_cell_length_three :
    ∃ (a : MarkingClass eSurface) (p : (moveGraph eSurface).Walk a a),
      p.length = 3 ∧ p ∈ moveCells eSurface a := by
  have hs := Planar.isPantsSeams_standardSeams
  have he := Planar.isPantsSeams_encirclingSeams
  have hb : (moveGraph eSurface).Adj MarkingSanity.braidedMarking.toClass
      (MarkingSanity.marking _ he).toClass :=
    ⟨toClass_encircling_ne MarkingSanity.isStandard_braidedMarking, .inl ⟨_, _, _, rfl, rfl,
      .inl isOfType_pantsInterior, agreeOutside_marking hs.halfTwist he⟩⟩
  have hc : (moveGraph eSurface).Adj (MarkingSanity.marking _ he).toClass
      MarkingSanity.standardMarking.toClass :=
    ⟨(toClass_encircling_ne MarkingSanity.isStandard_standardMarking).symm, .inl ⟨_, _, _, rfl,
      rfl, .inl isOfType_pantsInterior, agreeOutside_marking he hs⟩⟩
  refine ⟨_, .cons moveGraph_adj_braided (.cons hb (.cons hc .nil)), rfl, .inr ⟨_,
    [MarkingSanity.standardMarking, MarkingSanity.braidedMarking, MarkingSanity.marking _ he,
      MarkingSanity.standardMarking], .inl ⟨3, by norm_num, isOfType_pantsInterior⟩, rfl, ?_⟩⟩
  intro M hM M' hM'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hM hM'
  rcases hM with rfl | rfl | rfl | rfl <;> rcases hM' with rfl | rfl | rfl | rfl <;>
    exact agreeOutside_marking _ _

/-- The sphere with the points of `V` removed, as a subset of the sphere. -/
def punctured {g : ℕ} (V : Finset (standard g)) : Set (standard g) :=
  {x | x ∉ V}

/-- It has genus `g` and one puncture for each point removed. -/
theorem isOfType_punctured {g : ℕ} (V : Finset (standard g)) :
    IsOfType (punctured V) g 0 V.card :=
  IsOfType.compl_finset_of_closed (isOfType_standard_iff.2 rfl) V

/-- A punctured standard surface is a place of moves exactly for the three types. -/
theorem isMovePiece_punctured {g : ℕ} (V : Finset (standard g)) :
    Marking.IsMovePiece (punctured V) ↔
      (g = 0 ∧ (V.card = 3 ∨ V.card = 4)) ∨ (g = 1 ∧ V.card = 1) := by
  simp only [Marking.IsMovePiece, isOfType_iff_of_isOfType (isOfType_punctured V)]
  grind

/-- A punctured standard surface is a place of relations exactly for genus zero with at most
five punctures and genus one with at most two. -/
theorem isRelationPiece_punctured {g : ℕ} (V : Finset (standard g)) :
    Marking.IsRelationPiece (punctured V) ↔
      (g = 0 ∧ V.card ≤ 5) ∨ (g = 1 ∧ V.card ≤ 2) := by
  simp only [Marking.IsRelationPiece, isOfType_iff_of_isOfType (isOfType_punctured V)]
  grind

/-- Example. The sphere carries relations and no moves; non-example: a closed surface of genus
two carries neither. -/
theorem isRelationPiece_sphere_not_genus_two :
    Marking.IsRelationPiece (punctured (∅ : Finset (standard 0))) ∧
      ¬ Marking.IsMovePiece (punctured (∅ : Finset (standard 0))) ∧
      ¬ Marking.IsRelationPiece (punctured (∅ : Finset (standard 2))) := by
  simp [isRelationPiece_punctured, isMovePiece_punctured]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S}

/-- Non-example. An adapted set contains no boundary point. -/
theorem disjoint_boundary_of_isAdapted {M : Marking X} {U : Set S} (h : M.IsAdapted U) :
    Disjoint U (I.boundary S) := by
  obtain ⟨D, -, x, -, rfl⟩ := h
  exact disjoint_left.2 fun y hy hb => connectedComponentIn_subset _ _ hy (Or.inl hb)

/-- An adapted set is a connected set. -/
theorem isConnected_of_isAdapted {M : Marking X} {U : Set S} (h : M.IsAdapted U) :
    IsConnected U := by
  obtain ⟨D, -, x, hx, rfl⟩ := h
  exact ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩

/-- A curve of the marking is either inside an adapted set or disjoint from it. -/
theorem curve_cases {M : Marking X} {U : Set S} (h : M.IsAdapted U) {c : Set S}
    (hc : c ∈ M.curves) (hne : (c ∩ U).Nonempty) : c ⊆ U := by
  obtain ⟨D, hD, x, hx, rfl⟩ := h
  obtain ⟨y, hyc, hyU⟩ := hne
  have hcD : c ∉ D := fun hcD => connectedComponentIn_subset _ _ hyU (Or.inr ⟨c, hcD, hyc⟩)
  have hsub : c ⊆ (I.boundary S ∪ ⋃₀ D)ᶜ := by
    rintro z hz (hzb | ⟨d, hd, hzd⟩)
    · exact disjoint_left.1 (M.disjoint_boundary c hc) hz hzb
    · exact disjoint_left.1 (M.pairwise_disjoint hc (hD hd) fun e => hcD (e ▸ hd)) hz hzd
  obtain ⟨γ, hγ, rfl⟩ := M.isSimpleClosedCurve c hc
  rw [connectedComponentIn_eq hyU]
  exact (isPreconnected_range hγ.continuous).subset_connectedComponentIn hyc hsub

/-- Agreement outside is symmetric. -/
theorem agreeOutside_symm {U : Set S} {M M' : Marking X} (h : Marking.AgreeOutside U M M') :
    Marking.AgreeOutside U M' M :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩

/-- Agreement outside is transitive. -/
theorem agreeOutside_trans {U : Set S} {M M' M'' : Marking X}
    (h : Marking.AgreeOutside U M M') (h' : Marking.AgreeOutside U M' M'') :
    Marking.AgreeOutside U M M'' :=
  ⟨h.1, h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.1.trans h'.2.2.2.1,
    h.2.2.2.2.trans h'.2.2.2.2⟩

/-- A seam which does not meet the support of a move stays. -/
theorem seam_stays {U : Set S} {M M' : Marking X} (h : Marking.AgreeOutside U M M') {A : Set S}
    (hA : A ∈ M.seams) (hU : Disjoint A U) : A ∈ M'.seams := by
  have hmem : A ∈ M.seams \ seamsIn M.seams U :=
    ⟨hA, fun h' => h'.2.ne_empty (disjoint_iff_inter_eq_empty.1 hU)⟩
  rw [h.2.2.2.2] at hmem
  exact hmem.1

/-- A curve outside the support of a move stays. -/
theorem curve_stays {U : Set S} {M M' : Marking X} (h : Marking.AgreeOutside U M M') {c : Set S}
    (hc : c ∈ M.curves) (hU : ¬ c ⊆ U) : c ∈ M'.curves := by
  have hmem : c ∈ {c ∈ M.curves | ¬ c ⊆ U} := ⟨hc, hU⟩
  rw [h.2.2.1] at hmem
  exact hmem.1

open BordismPresentation in
/-- A seam which meets an adapted set lies in its closure, the subsurface with its boundary. -/
theorem seam_subset_closure {U : Set S} {M : Marking X} (hU : M.IsAdapted U) {A : Set S}
    (hA : A ∈ seamsIn M.seams U) : A ⊆ closure U := by
  obtain ⟨P, hP, hPU, hAP⟩ := (Markings.mem_seamsIn_iff_exists_isPants hU).1 hA
  exact (Markings.seam_pants hP hAP).2.trans (closure_mono (inter_subset_right.trans hPU))

/-- Property. Markings which agree outside `U` have one seam graph outside the closed subsurface,
although the definition compares only the seams which do not meet `U`. -/
theorem seamGraph_diff_closure_eq {U : Set S} {M M' : Marking X}
    (h : Marking.AgreeOutside U M M') : ⋃₀ M.seams \ closure U = ⋃₀ M'.seams \ closure U := by
  have key : ∀ {M M' : Marking X}, Marking.AgreeOutside U M M' →
      ⋃₀ M.seams \ closure U ⊆ ⋃₀ M'.seams := fun {M M'} h x ⟨⟨A, hA, hxA⟩, hx⟩ => by
    have hmem : A ∈ M.seams \ seamsIn M.seams U :=
      ⟨hA, fun hAU => hx (seam_subset_closure h.1 hAU hxA)⟩
    rw [h.2.2.2.2] at hmem
    exact ⟨A, hmem.1, hxA⟩
  exact (subset_inter (key h) (fun _ hx => hx.2)).antisymm
    (subset_inter (key (agreeOutside_symm h)) (fun _ hx => hx.2))

open BordismPresentation in
/-- A change outside which two markings agree leaves what is inside a disjoint adapted set. -/
theorem inside_eq {U U' : Set S} {M M' : Marking X} (hd : Disjoint U U')
    (h : Marking.AgreeOutside U' M M') (hM : M.IsAdapted U) (hM' : M'.IsAdapted U) :
    seamsIn M.seams U = seamsIn M'.seams U ∧
      {c ∈ M.curves | c ⊆ U} = {c ∈ M'.curves | c ⊆ U} ∧ M.points ∩ U = M'.points ∩ U := by
  have key : ∀ {M M' : Marking X}, Marking.AgreeOutside U' M M' → M.IsAdapted U →
      seamsIn M.seams U ⊆ seamsIn M'.seams U ∧
        {c ∈ M.curves | c ⊆ U} ⊆ {c ∈ M'.curves | c ⊆ U} ∧ M.points ∩ U ⊆ M'.points ∩ U := by
    intro M M' h hM
    refine ⟨fun A hA => ⟨?_, hA.2⟩, fun c ⟨hc, hcU⟩ => ⟨curve_stays h hc fun hc' => ?_, hcU⟩,
      fun p ⟨hp, hpU⟩ => ⟨?_, hpU⟩⟩
    · obtain ⟨P, hP, hPU, hAP⟩ := (Markings.mem_seamsIn_iff_exists_isPants hM).1 hA
      have hmem : A ∈ M.seams \ seamsIn M.seams U' := ⟨hA.1, fun hA' => by
        obtain ⟨Q, hQ, hQU, hAQ⟩ := (Markings.mem_seamsIn_iff_exists_isPants h.1).1 hA'
        obtain rfl : P = Q :=
          (Markings.existsUnique_pants_of_seam M hA.1).unique ⟨hP, hAP.2⟩ ⟨hQ, hAQ.2⟩
        obtain ⟨x, hx⟩ := (Markings.isConnected_of_isCutComponent hP).nonempty
        exact disjoint_left.1 hd (hPU hx) (hQU hx)⟩
      rw [h.2.2.2.2] at hmem
      exact hmem.1
    · obtain ⟨x, hx⟩ := (M.isSimpleClosedCurve c hc).isConnected.nonempty
      exact disjoint_left.1 hd (hcU hx) (hc' hx)
    · have hmem : p ∈ M.points \ U' := ⟨hp, disjoint_left.1 hd hpU⟩
      rw [h.2.2.2.1] at hmem
      exact hmem.1
  obtain ⟨a1, a2, a3⟩ := key h hM
  obtain ⟨b1, b2, b3⟩ := key (agreeOutside_symm h) hM'
  exact ⟨a1.antisymm b1, a2.antisymm b2, a3.antisymm b3⟩

/-- Property. The parallel steps of a commutation square make one change: inside the first piece
`M₂` is as `M` and the far corner `M₁₂` as `M₁`, so `M₂ → M₁₂` changes there just what `M → M₁`
does. -/
theorem square_parallel_steps {U₁ U₂ : Set S} {M M₁ M₁₂ M₂ : Marking X} (hd : Disjoint U₁ U₂)
    (h₁ : Marking.AgreeOutside U₁ M M₁) (h₁' : Marking.AgreeOutside U₁ M₂ M₁₂)
    (h₂ : Marking.AgreeOutside U₂ M M₂) (h₂' : Marking.AgreeOutside U₂ M₁ M₁₂) :
    (seamsIn M.seams U₁ = seamsIn M₂.seams U₁ ∧
        {c ∈ M.curves | c ⊆ U₁} = {c ∈ M₂.curves | c ⊆ U₁} ∧ M.points ∩ U₁ = M₂.points ∩ U₁) ∧
      seamsIn M₁.seams U₁ = seamsIn M₁₂.seams U₁ ∧
        {c ∈ M₁.curves | c ⊆ U₁} = {c ∈ M₁₂.curves | c ⊆ U₁} ∧
          M₁.points ∩ U₁ = M₁₂.points ∩ U₁ :=
  ⟨inside_eq hd h₂ h₁.1 h₁'.1, inside_eq hd h₂' h₁.2.1 h₁'.2.1⟩

/-- Every pair of pants of a marking is adapted to it: it is cut off by all curves. -/
theorem exists_isAdapted_pants (M : Marking X) {x : S} (hx : x ∈ (I.boundary S ∪ ⋃₀ M.curves)ᶜ) :
    ∃ U, x ∈ U ∧ M.IsAdapted U ∧ Disjoint U (⋃₀ M.curves) := by
  obtain ⟨φ, _, hφ, hxφ, -, -⟩ := M.exists_pants x hx
  obtain ⟨y, hy, hU⟩ := hφ.2.2.1
  exact ⟨_, hxφ, ⟨M.curves, subset_rfl, y, hy, hU⟩, hU ▸ disjoint_left.2 fun z hz hz' =>
    connectedComponentIn_subset _ _ hz (Or.inr hz')⟩

open BordismPresentation in
/-- Property. The support of an edge has at most one curve of either marking inside: it is one pair
of pants of the marking or two. -/
theorem ncard_curves_inside_le_one [FiniteDimensional ℝ E] {U : Set S} {M M' : Marking X}
    (hU : Marking.IsMovePiece U) (h : Marking.AgreeOutside U M M') :
    {c ∈ M.curves | c ⊆ U}.ncard ≤ 1 ∧ {c ∈ M'.curves | c ⊆ U}.ncard ≤ 1 :=
  ⟨((Markings.isPieceCount X).movePiece_iff M U h.1).1 hU,
    ((Markings.isPieceCount X).movePiece_iff M' U h.2.1).1 hU⟩

open BordismPresentation in
/-- A place of moves is a place of relations. -/
theorem isRelationPiece_of_isMovePiece {U : Set S} (h : Marking.IsMovePiece U) :
    Marking.IsRelationPiece U := by
  rcases h with h | h | h
  exacts [.inl ⟨3, by norm_num, h⟩, .inl ⟨4, by norm_num, h⟩, .inr ⟨1, by norm_num, h⟩]

/-- Going forth and back along any edge is a cell. -/
theorem backtrack_mem_moveCells {a b : MarkingClass X} (h : (moveGraph X).Adj a b) :
    (.cons h (.cons h.symm .nil)) ∈ moveCells X a := by
  have key : ∀ {M M' : Marking X} {U : Set S}, M.toClass = a → M'.toClass = b →
      Marking.IsMovePiece U → Marking.AgreeOutside U M M' →
      (.cons h (.cons h.symm .nil)) ∈ moveCells X a := fun {M M' U} e e' hU hA =>
    .inr ⟨U, [M, M', M], isRelationPiece_of_isMovePiece hU, by simp [e, e'], fun N hN N' hN' => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hN hN'
      rcases hN with rfl | rfl | rfl <;> rcases hN' with rfl | rfl | rfl <;>
        first
        | exact hA
        | exact agreeOutside_symm hA
        | exact agreeOutside_trans hA (agreeOutside_symm hA)
        | exact agreeOutside_trans (agreeOutside_symm hA) hA⟩
  rcases h.2 with ⟨M, M', U, e, e', hU, hA⟩ | ⟨M, M', U, e, e', hU, hA⟩
  exacts [key e e' hU hA, key e' e hU (agreeOutside_symm hA)]

open FusionWitness in
/-- Example. On the four-holed sphere the pair of pants of the fusion marking inside its curve is
adapted, cut off by that curve, and it is not the whole interior. -/
theorem isAdapted_fusion_pants :
    ∃ U, fusionMarking.IsAdapted U ∧ Disjoint U (⋃₀ fusionMarking.curves) ∧
      U ≠ FusionWitness.lift '' sphere4.inner := by
  obtain ⟨x, hx, hU⟩ := (isPieceChart isCut_fusion isPiece_inner).2.2.1
  have hdis : Disjoint
      ((FusionWitness.lift ∘ innerChart) '' Planar.openHoledDisc 2 Planar.pantsHoles)
      (⋃₀ fusionMarking.curves) := hU ▸ disjoint_left.2 fun z hz hz' =>
    connectedComponentIn_subset _ _ hz (Or.inr hz')
  refine ⟨_, ⟨fusionMarking.curves, subset_rfl, x, hx, hU⟩, hdis, fun e => ?_⟩
  exact disjoint_left.1 hdis (e ▸ mem_image_of_mem _ (isCut_fusion.1 FusionWitness.fusionPoint_mem))
    (mem_sUnion_of_mem (mem_image_of_mem _ FusionWitness.fusionPoint_mem) rfl)

/-- Non-example. The closed pair of pants and the empty set are adapted to no marking. -/
theorem not_isAdapted_univ_empty (M : Marking eSurface) :
    ¬ M.IsAdapted univ ∧ ¬ M.IsAdapted ∅ := by
  refine ⟨fun h => ?_, fun h => (isConnected_of_isAdapted h).nonempty.ne_empty rfl⟩
  obtain ⟨p, hp⟩ : ((𝓡∂ 2).boundary Pants).Nonempty := by
    obtain ⟨-, hb⟩ := injOn_vertices isPieceChart_lift
    exact ⟨_, hb (mem_insert _ _)⟩
  exact disjoint_left.1 (disjoint_boundary_of_isAdapted h) (mem_univ p) hp

open FusionWitness in
/-- Example. The two markings of a fusion agree outside the whole open four-holed sphere, which
is a place of moves and has the curve of each marking inside. -/
theorem agreeOutside_fusion : Marking.IsMovePiece (FusionWitness.lift '' sphere4.inner) ∧
    Marking.AgreeOutside (FusionWitness.lift '' sphere4.inner) fusionMarking mirrorMarking ∧
    ∀ c ∈ fusionMarking.curves, c ⊆ FusionWitness.lift '' sphere4.inner := by
  have had : ∀ M : Marking FusionWitness.eSurface,
      M.IsAdapted (FusionWitness.lift '' sphere4.inner) := fun M => by
    obtain ⟨-, -, hcut, -⟩ := isPieceChart_whole (V := eSurface.markedPoints) subset_rfl
    exact ⟨∅, empty_subset _, FusionWitness.inner_eq ▸ hcut⟩
  have hin : ∀ {c : Set ℂ}, c ⊆ sphere4.inner →
      FusionWitness.lift '' c ⊆ FusionWitness.lift '' sphere4.inner := fun h => image_mono h
  have hcA : ∀ c ∈ fusionMarking.curves, c ⊆ FusionWitness.lift '' sphere4.inner := by
    rintro _ rfl
    exact hin isCut_fusion.1
  have hcB : ∀ c ∈ mirrorMarking.curves, c ⊆ FusionWitness.lift '' sphere4.inner := by
    rintro _ rfl
    exact hin isCut_mirror.1
  have hp : ∀ M : Marking FusionWitness.eSurface,
      (∀ c ∈ M.curves, c ⊆ FusionWitness.lift '' sphere4.inner) →
        M.points \ FusionWitness.lift '' sphere4.inner = ∅ ∧
          {c ∈ M.curves | ¬ c ⊆ FusionWitness.lift '' sphere4.inner} = ∅ ∧
            M.seams \ seamsIn M.seams (FusionWitness.lift '' sphere4.inner) = ∅ := fun M hM => by
    refine ⟨sdiff_eq_empty.2 (M.points_subset.trans (sUnion_subset hM)),
      eq_empty_of_forall_notMem fun c hc => hc.2 (hM c hc.1),
      sdiff_eq_empty.2 fun A hA => ⟨hA, ?_⟩⟩
    obtain ⟨q, hq, hq'⟩ := M.seam_meets A hA
    refine ⟨q, hq, ?_⟩
    rw [FusionWitness.lift_image sphere4.inner_subset_carrier, mem_preimage]
    by_contra h
    exact hq' (Or.inl (by rw [FusionWitness.boundary_eq]; exact ⟨q.2, h⟩))
  obtain ⟨a1, a2, a3⟩ := hp _ hcA
  obtain ⟨b1, b2, b3⟩ := hp _ hcB
  exact ⟨Or.inr (Or.inl FusionWitness.isOfType_sphere4Interior),
    ⟨had _, had _, a2.trans b2.symm, a1.trans b1.symm, a3.trans b3.symm⟩, hcA⟩

/-- The places of moves are the stable types of level at most one, those of relations the stable
types of level at most two. -/
theorem piece_iff_level {g : ℕ} (V : Finset (standard g)) (hst : 2 < 2 * g + V.card)
    (hV : 0 < V.card) :
    (Marking.IsMovePiece (punctured V) ↔ 3 * g + V.card ≤ 3 + 1) ∧
      (Marking.IsRelationPiece (punctured V) ↔ 3 * g + V.card ≤ 3 + 2) := by
  rw [isMovePiece_punctured, isRelationPiece_punctured]
  omega

open Planar in
omit [NormedSpace ℝ E] in
/-- The seams of a fusion and their mirror images pass through the open four-holed sphere. -/
theorem fusionSeams_meet {s : Set ℂ} (hs : s ∈ fusionSeams) :
    (s ∩ openHoledDisc 4 fourHoles).Nonempty ∧
      (mirror '' s ∩ openHoledDisc 4 fourHoles).Nonempty := by
  have key : ∀ z ∈ s, z ∈ FusionWitness.sphere4.inner → (s ∩ openHoledDisc 4 fourHoles).Nonempty ∧
      (mirror '' s ∩ openHoledDisc 4 fourHoles).Nonempty := fun z hz hzi =>
    ⟨⟨z, hz, FusionWitness.inner_eq ▸ hzi⟩, mirror z, mem_image_of_mem _ hz,
      FusionWitness.inner_eq ▸ FusionWitness.mirror_mem_inner.2 hzi⟩
  rw [FusionWitness.fusionSeams_eq] at hs
  rcases hs with ⟨A, hA, rfl⟩ | ⟨A, hA, rfl⟩
  · obtain ⟨z, hz, hzi⟩ := (seams_subset isPantsSeams_standardSeams hA).2
    exact key _ (mem_image_of_mem _ hz) (FusionWitness.isCut_fusion.2.2.2.2.2.2.2.symm.subset
      (Or.inl (FusionWitness.image_open FusionWitness.isPiece_inner ▸
        mem_image_of_mem _ (inner_eq ▸ hzi)))).1
  · obtain ⟨z, hz, hzi⟩ := (seams_subset FusionWitness.isPantsSeams_outerSeams hA).2
    exact key _ (mem_image_of_mem _ hz) (FusionWitness.isCut_fusion.2.2.2.2.2.2.2.symm.subset
      (Or.inr (FusionWitness.image_open FusionWitness.isPiece_outer ▸
        mem_image_of_mem _ (inner_eq ▸ hzi)))).1

open FusionWitness in
/-- Example. An adapted set may have curves of its marking inside, as the open four-holed sphere
of the fusion has: it is not only one pair of pants. -/
theorem not_forall_disjoint_curves :
    ¬ ∀ (E H S : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
      (I : ModelWithCorners ℝ E H) [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
      (X : ESurface I S) (M : Marking X) (U : Set S),
      M.IsAdapted U → Disjoint U (⋃₀ M.curves) := by
  intro h
  obtain ⟨-, ⟨hA, -, -⟩, hc⟩ := agreeOutside_fusion
  have hmem : FusionWitness.lift '' Planar.fusionCurve ∈ fusionMarking.curves := rfl
  exact disjoint_left.1 (h _ _ _ _ _ fusionMarking _ hA)
    (hc _ hmem (mem_image_of_mem _ FusionWitness.fusionPoint_mem))
    (mem_sUnion_of_mem (mem_image_of_mem _ FusionWitness.fusionPoint_mem) hmem)

section Moves

open BordismPresentation in
/-- A braiding move between different classes is an edge: it changes nothing outside one pair of
pants. -/
theorem moveGraph_adj_of_isBraidingMove {M M' : Marking X} (h : M.IsBraidingMove M')
    (hne : M.toClass ≠ M'.toClass) : (moveGraph X).Adj M.toClass M'.toClass := by
  obtain ⟨φ, ⟨hφ, -⟩, hc, hp, hs⟩ := h
  refine SimpleGraph.Adj.symm ?_
  have hmeet : ∀ A ∈ (fun s => φ '' (Planar.halfTwist '' s)) '' Planar.standardSeams,
      (A ∩ φ '' Planar.openHoledDisc 2 Planar.pantsHoles).Nonempty := by
    rintro _ ⟨s, hs', rfl⟩
    obtain ⟨z, hz, hzi⟩ := (seams_subset Planar.isPantsSeams_standardSeams.halfTwist
      (mem_image_of_mem _ hs')).2
    exact ⟨φ z, mem_image_of_mem _ hz, mem_image_of_mem _ (inner_eq ▸ hzi)⟩
  have hT : IsOfType (φ '' Planar.openHoledDisc 2 Planar.pantsHoles) 0 0 3 :=
    Markings.IsPants.isOfType (M := M') hφ.2.2.1
  refine ⟨hne.symm, .inl ⟨M', M, _, rfl, rfl, .inl hT, ⟨M'.curves, subset_rfl, hφ.2.2.1⟩,
    ⟨M'.curves, hc.symm.subset, hφ.2.2.1⟩, by rw [hc], by rw [hp], ?_⟩⟩
  ext A
  constructor
  · rintro ⟨hA, hAU⟩
    exact ⟨by rw [hs]; exact Or.inl ⟨hA, hAU⟩, fun h => hAU ⟨hA, h.2⟩⟩
  · rintro ⟨hA, hAU⟩
    rw [hs] at hA
    rcases hA with ⟨hA', hA''⟩ | hA
    · exact ⟨hA', hA''⟩
    · exact absurd ⟨by rw [hs]; exact Or.inr hA, hmeet A hA⟩ hAU

open BordismPresentation in
/-- A fusion move between different classes is an edge: it changes nothing outside the piece of
its curve, which is a four-holed sphere or, in any case, a place of moves. -/
theorem moveGraph_adj_of_isFusionMove {M M' : Marking X} (h : M.IsFusionMove M')
    (hne : M.toClass ≠ M'.toClass) : (moveGraph X).Adj M.toClass M'.toClass := by
  obtain ⟨c, hc, φ, hφ, hφc, -, -, hc', hp', hs'⟩ := h
  set U := φ '' Planar.openHoledDisc 4 Planar.fourHoles with hU
  have hcU : c ⊆ U := hφc ▸ image_mono (FusionWitness.inner_eq ▸
    FusionWitness.fusionCurve_subset_inner)
  have hmir : φ '' (Planar.mirror '' Planar.fusionCurve) ⊆ U := image_mono (by
    rw [← FusionWitness.inner_eq]
    rintro _ ⟨z, hz, rfl⟩
    exact FusionWitness.mirror_mem_inner.2 (FusionWitness.fusionCurve_subset_inner hz))
  have hadM : M.IsAdapted U := ⟨_, sdiff_subset, hφ.2.2.1⟩
  have hadM' : M'.IsAdapted U :=
    ⟨_, hc' ▸ subset_insert _ _, hφ.2.2.1⟩
  have hin : ∀ d ∈ M.curves, d ⊆ U → d = c := by
    intro d hd hdU
    by_contra hdc
    obtain ⟨x, -, e⟩ := hφ.2.2.1
    obtain ⟨y, hy⟩ := (M.isSimpleClosedCurve d hd).isConnected.nonempty
    have hyU : y ∈ connectedComponentIn _ x := e.subset (hdU hy)
    exact connectedComponentIn_subset _ _ hyU (Or.inr ⟨d, ⟨hd, hdc⟩, hy⟩)
  have hmove : Marking.IsMovePiece U := Markings.isMovePiece_of_ncard_eq_one hadM (by
    rw [show Markings.inner M U = {c} from ext fun d =>
      ⟨fun hd => hin d hd.1 hd.2, fun hd => hd.symm ▸ ⟨hc, hcU⟩⟩, ncard_singleton])
  refine ⟨hne, .inl ⟨M, M', U, rfl, rfl, hmove, hadM, hadM', ?_, ?_, ?_⟩⟩
  · ext d
    rw [hc']
    simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hd, hdU⟩
      exact ⟨Or.inr ⟨hd, fun e => hdU (e ▸ hcU)⟩, hdU⟩
    · rintro ⟨rfl | hd, hdU⟩
      exacts [absurd hmir hdU, ⟨hd.1, hdU⟩]
  · ext p
    rw [hp']
    simp only [mem_insert_iff, mem_sdiff]
    constructor
    · rintro ⟨hp, hpU⟩
      exact ⟨Or.inr ⟨hp, fun e => hpU (hcU e)⟩, hpU⟩
    · rintro ⟨rfl | hp, hpU⟩
      · exact absurd
          (hmir (mem_image_of_mem _ (mem_image_of_mem _ FusionWitness.fusionPoint_mem))) hpU
      · exact ⟨hp.1, hpU⟩
  · ext A
    constructor
    · rintro ⟨hA, hAU⟩
      exact ⟨by rw [hs']; exact Or.inl ⟨hA, hAU⟩, fun h => hAU ⟨hA, h.2⟩⟩
    · rintro ⟨hA, hAU⟩
      rw [hs'] at hA
      rcases hA with ⟨hA', hA''⟩ | ⟨s, hs, rfl⟩
      · exact ⟨hA', hA''⟩
      · obtain ⟨z, hz, hzi⟩ := (fusionSeams_meet hs).2
        exact absurd ⟨by rw [hs']; exact Or.inr (mem_image_of_mem _ hs),
          φ z, mem_image_of_mem _ hz, mem_image_of_mem _ hzi⟩ hAU

open BordismPresentation in
/-- Every edge of the graph of elementary moves, twist, braiding, fusion or S-move, is an edge of
the graph of moves. -/
theorem moveGraph_adj_of_legoGraph_adj [FiniteDimensional ℝ E] [T2Space S]
    {a b : StandardMarkingClass X} (h : (legoGraph X).Adj a b) :
    (moveGraph X).Adj a.toMarkingClass b.toMarkingClass := by
  have key : ∀ {M M' : Marking X}, M.toClass ≠ M'.toClass →
      (M.IsTwistMove M' ∨ M.IsBraidingMove M' ∨ M.IsFusionMove M' ∨ M.IsSMove M') →
      (moveGraph X).Adj M.toClass M'.toClass := fun hne h => by
    rcases h with h | h | h | h
    exacts [Markings.moveGraph_adj_of_isTwistMove h hne, moveGraph_adj_of_isBraidingMove h hne,
      moveGraph_adj_of_isFusionMove h hne, Markings.moveGraph_adj_of_isSMove h hne]
  have hne : a.1 ≠ b.1 := fun e => h.1 (Subtype.ext e)
  rcases h.2 with ⟨M, M', hM, hM', hmove⟩ | ⟨M, M', hM, hM', hmove⟩
  · rw [StandardMarkingClass.toMarkingClass, StandardMarkingClass.toMarkingClass, ← hM, ← hM']
    exact key (by rwa [hM, hM']) hmove
  · rw [StandardMarkingClass.toMarkingClass, StandardMarkingClass.toMarkingClass, ← hM, ← hM']
    exact (key (by rw [hM, hM']; exact hne.symm) hmove).symm

end Moves

/-- Example. An edge may change the cut system: a fusion joins two classes whose markings never
have the same curves. -/
theorem exists_moveGraph_adj_changing_curves : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S)
    (X : ESurface (𝓡∂ 2) S) (a b : MarkingClass X), (moveGraph X).Adj a b ∧
      ∀ M M' : Marking X, M.toClass = a → M'.toClass = b → M.curves ≠ M'.curves := by
  obtain ⟨M₀, N₀, -, -, h, hne, hk⟩ :=
    BordismPresentation.FusionEdge.exists_fusion_changing_curves
  refine ⟨_, _, _, _, _, M₀.toClass, N₀.toClass, moveGraph_adj_of_isFusionMove h hne,
    fun M M' hM hM' e => ?_⟩
  obtain ⟨k₁, -, h₁⟩ := Quotient.exact hM.symm
  obtain ⟨k₂, -, h₂⟩ := Quotient.exact hM'
  refine hk _ (mul_mem k₂.2 k₁.2) ?_
  rw [h₂.1, ← e, h₁.1, image_image]
  exact image_congr fun c _ =>
    (image_image (k₂ : FusionWitness.Sphere4 ≃ₜ FusionWitness.Sphere4)
      (k₁ : FusionWitness.Sphere4 ≃ₜ FusionWitness.Sphere4) c).symm

/-- Example. A cell may pass through different cut systems: a fusion and back. -/
theorem exists_cell_changing_curves : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S)
    (X : ESurface (𝓡∂ 2) S) (a b : MarkingClass X) (p : (moveGraph X).Walk a a),
      p.length = 2 ∧ p ∈ moveCells X a ∧ b ∈ p.support ∧
      ∀ M M' : Marking X, M.toClass = a → M'.toClass = b → M.curves ≠ M'.curves := by
  obtain ⟨S, _, _, _, X, a, b, h, hne⟩ := exists_moveGraph_adj_changing_curves
  exact ⟨S, _, _, _, X, a, b, _, rfl, backtrack_mem_moveCells h, by simp, hne⟩

open BordismPresentation in
open TwoPants in
/-- Example and non-example. Side by side each pair of pants is adapted and the two together are
not: an adapted set is one piece. -/
theorem isAdapted_twoPants (t u : Bool) :
    (∀ b, (TwoPants.marking t u).IsAdapted (piece b)) ∧
      ¬ (TwoPants.marking t u).IsAdapted (piece false ∪ piece true) := by
  refine ⟨isAdapted_piece t u, fun h => ?_⟩
  obtain ⟨D, hD, hU⟩ := h
  obtain rfl : D = ∅ := subset_empty_iff.1 hD
  obtain ⟨c, hc⟩ := exists_eq_piece hU
  obtain ⟨x, hx⟩ := (isConnected_of_isAdapted (isAdapted_piece t u (!c))).nonempty
  have hxc : x ∈ piece c := by
    rw [← hc]
    cases c
    exacts [Or.inr hx, Or.inl hx]
  cases c
  exacts [disjoint_left.1 disjoint_piece hxc hx, disjoint_left.1 disjoint_piece hx hxc]

open BordismPresentation in
open TwoPants in
/-- Example. A change of seams in one of two pairs of pants is an edge. -/
theorem moveGraph_adj_twoPants (u : Bool) :
    (moveGraph TwoPants.eSurface).Adj (TwoPants.marking false u).toClass
        (TwoPants.marking true u).toClass ∧
      (moveGraph TwoPants.eSurface).Adj (TwoPants.marking u false).toClass
        (TwoPants.marking u true).toClass := by
  have key : ∀ (t' u' b : Bool), Marking.AgreeOutside (piece b) (TwoPants.marking t' u')
      (TwoPants.marking t' u') := fun t' u' b =>
    ⟨isAdapted_piece _ _ _, isAdapted_piece _ _ _, rfl, rfl, rfl⟩
  have hne : piece false ≠ piece true := fun e => by
    have := disjoint_piece
    rw [e, disjoint_self] at this
    exact (isConnected_of_isAdapted (isAdapted_piece u u true)).nonempty.ne_empty this
  refine ⟨⟨fun e => ?_, .inl ⟨_, _, _, rfl, rfl, .inl (isOfType_piece false),
    agreeOutside_left _ _ _⟩⟩, ⟨fun e => ?_, .inl ⟨_, _, _, rfl, rfl, .inl (isOfType_piece true),
    agreeOutside_right _ _ _⟩⟩⟩
  · exact hne ((side_eq_of_agreeOutside e.symm rfl (key true u true)).1 (by simp)).symm
  · exact hne ((side_eq_of_agreeOutside e.symm rfl (key u true false)).2 (by simp))

open BordismPresentation in
open TwoPants in
/-- Non-example. A change of seams in both pairs of pants at once is no edge. -/
theorem not_moveGraph_adj_twoPants :
    ¬ (moveGraph TwoPants.eSurface).Adj (TwoPants.marking false false).toClass
        (TwoPants.marking true true).toClass := by
  intro h
  have key : ∀ {t t' : Bool} {M M' : Marking TwoPants.eSurface} {U : Set Pair},
      M.toClass = (TwoPants.marking t t).toClass →
      M'.toClass = (TwoPants.marking t' t').toClass → t ≠ t' →
      ¬ Marking.AgreeOutside U M M' := fun {t t' M M' U} h h' hne hU => by
    obtain ⟨h1, h2⟩ := side_eq_of_agreeOutside h h' hU
    have := disjoint_piece
    rw [← h1 hne, ← h2 hne, disjoint_self] at this
    exact (isConnected_of_isAdapted hU.1).nonempty.ne_empty this
  rcases h.2 with ⟨M, M', U, h1, h2, -, hU⟩ | ⟨M, M', U, h1, h2, -, hU⟩
  exacts [key h1 h2 (by simp) hU, key h1 h2 (by simp) hU]

open BordismPresentation in
open TwoPants in
/-- Example. The commutation square of the changes in the two pairs of pants is a cell. -/
theorem square_mem_moveCells :
    (.cons (moveGraph_adj_twoPants false).1 (.cons (moveGraph_adj_twoPants true).2
        (.cons (moveGraph_adj_twoPants true).1.symm
          (.cons (moveGraph_adj_twoPants false).2.symm .nil)))) ∈
      moveCells TwoPants.eSurface (TwoPants.marking false false).toClass :=
  .inl ⟨_, _, _, _, piece false, piece true, .inl (isOfType_piece false),
    .inl (isOfType_piece true), disjoint_piece, agreeOutside_left _ true false,
    agreeOutside_left false true true, agreeOutside_right _ _ true,
    agreeOutside_right true false true, rfl⟩

open BordismPresentation in
open TwoPants in
/-- Example. Some cell changes both pairs of pants: it is no path inside one piece. -/
theorem exists_square_mem_moveCells :
    ∃ (a : MarkingClass TwoPants.eSurface) (p : (moveGraph TwoPants.eSurface).Walk a a),
      p ∈ moveCells TwoPants.eSurface a ∧
        (TwoPants.marking false false).toClass ∈ p.support ∧
        (TwoPants.marking true true).toClass ∈ p.support :=
  ⟨_, _, square_mem_moveCells, by simp, by simp⟩

/-- Example. A change of seams in one of two adjacent pairs of pants is an edge. -/
theorem moveGraph_adj_adjacentPants (u : Bool) :
    (moveGraph FusionWitness.eSurface).Adj (AdjacentPants.marking false u).toClass
        (AdjacentPants.marking true u).toClass ∧
      (moveGraph FusionWitness.eSurface).Adj (AdjacentPants.marking u false).toClass
        (AdjacentPants.marking u true).toClass :=
  ⟨⟨(AdjacentPants.toClass_ne u).1, .inl ⟨_, _, _, rfl, rfl,
      .inl (BordismPresentation.Markings.IsPants.isOfType
        (AdjacentPants.isPants_piece false u false)),
      AdjacentPants.agreeOutside_inner false true u⟩⟩,
    ⟨(AdjacentPants.toClass_ne u).2, .inl ⟨_, _, _, rfl, rfl,
      .inl (BordismPresentation.Markings.IsPants.isOfType
        (AdjacentPants.isPants_piece u false true)),
      AdjacentPants.agreeOutside_outer u false true⟩⟩⟩

/-- Example. The two pieces of a commutation square may share a curve: the changes of seams in
two adjacent pairs of pants, whose closures meet, form a square of four different markings, and
it is a cell through the clause for squares. -/
theorem adjacent_square_mem_moveCells :
    (.cons (moveGraph_adj_adjacentPants false).1 (.cons (moveGraph_adj_adjacentPants true).2
        (.cons (moveGraph_adj_adjacentPants true).1.symm
          (.cons (moveGraph_adj_adjacentPants false).2.symm .nil)))) ∈
      moveCells FusionWitness.eSurface (AdjacentPants.marking false false).toClass ∧
    ∃ U₁ U₂ : Set FusionWitness.Sphere4, Marking.IsMovePiece U₁ ∧ Marking.IsMovePiece U₂ ∧
      Disjoint U₁ U₂ ∧ ¬ Disjoint (closure U₁) (closure U₂) ∧
      Marking.AgreeOutside U₁ (AdjacentPants.marking false false)
        (AdjacentPants.marking true false) ∧
      Marking.AgreeOutside U₂ (AdjacentPants.marking true false)
        (AdjacentPants.marking true true) := by
  have hT : ∀ b, Marking.IsMovePiece (AdjacentPants.piece b) := fun b =>
    .inl (BordismPresentation.Markings.IsPants.isOfType (AdjacentPants.isPants_piece false false b))
  exact ⟨.inl ⟨_, _, _, _, _, _, hT false, hT true, AdjacentPants.disjoint_piece,
    AdjacentPants.agreeOutside_inner false true false,
    AdjacentPants.agreeOutside_inner false true true,
    AdjacentPants.agreeOutside_outer false false true,
    AdjacentPants.agreeOutside_outer true false true, rfl⟩,
    _, _, hT false, hT true, AdjacentPants.disjoint_piece,
    AdjacentPants.not_disjoint_closure_piece, AdjacentPants.agreeOutside_inner false true false,
    AdjacentPants.agreeOutside_outer true false true⟩

open BordismPresentation in
open TwoPants in
/-- Non-example. Changing both and undoing the changes in the opposite order is no cell: it is
no commutation square and lies in no piece. -/
theorem exists_not_mem_moveCells :
    ∃ (a : MarkingClass TwoPants.eSurface)
      (p : (moveGraph TwoPants.eSurface).Walk a a),
      p ∉ moveCells TwoPants.eSurface a := by
  refine ⟨_, .cons (moveGraph_adj_twoPants false).1 (.cons (moveGraph_adj_twoPants true).2
    (.cons (moveGraph_adj_twoPants true).2.symm
      (.cons (moveGraph_adj_twoPants false).1.symm .nil))), ?_⟩
  rintro (⟨M, M₁, M₁₂, M₂, U₁, U₂, -, -, hd, h1, -, h2, -, hs⟩ | ⟨U, l, -, hs, hl⟩)
  · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.cons.injEq,
      and_true] at hs
    obtain ⟨e, e₁, -, e₂, -⟩ := hs
    have hU₁ := (side_eq_of_agreeOutside e.symm e₁.symm h1).1 (by simp)
    have hU₂ := (side_eq_of_agreeOutside e.symm e₂.symm h2).1 (by simp)
    rw [hU₁, hU₂, disjoint_self] at hd
    exact (isConnected_of_isAdapted (isAdapted_piece true true false)).nonempty.ne_empty hd
  · have mem : ∀ a ∈ l.map Marking.toClass, ∃ M ∈ l, M.toClass = a := fun a ha =>
      List.mem_map.1 ha
    obtain ⟨M, hM, e⟩ := mem (TwoPants.marking false false).toClass (hs ▸ by simp)
    obtain ⟨M', hM', e'⟩ := mem (TwoPants.marking true true).toClass (hs ▸ by simp)
    obtain ⟨h1, h2⟩ := side_eq_of_agreeOutside e e' (hl M hM M' hM')
    obtain ⟨x, hx⟩ := (isConnected_of_isAdapted (hl M hM M' hM').1).nonempty
    have hx1 : x ∈ piece false := h1 (by simp) ▸ hx
    have hx2 : x ∈ piece true := h2 (by simp) ▸ hx
    exact disjoint_left.1 disjoint_piece hx1 hx2

open BordismPresentation in
/-- Example. A cell may need a piece with two curves inside: on the sphere with five holes some
closed path of length six is a cell and lies in no place of moves. -/
theorem exists_cell_no_movePiece :
    ∃ (a : MarkingClass (HoledSphere.eSurface 4))
      (p : (moveGraph (HoledSphere.eSurface 4)).Walk a a),
      p ∈ moveCells (HoledSphere.eSurface 4) a ∧ p.length = 6 ∧
      ∀ (U : Set (HoledSphere.Body 4)) (l : List (Marking (HoledSphere.eSurface 4))),
        Marking.IsMovePiece U → p.support = l.map Marking.toClass →
        ¬ ∀ M ∈ l, ∀ M' ∈ l, Marking.AgreeOutside U M M' :=
  Markings.exists_loopCell_no_movePiece

open BordismPresentation in
/-- Example. The sides of a square may have a curve inside: on the sphere with six holes some
square is a cell, lies in no place of relations, and its first side is no change in a pair of
pants. -/
theorem exists_square_no_pants_side :
    ∃ (a b c d : MarkingClass (HoledSphere.eSurface 5))
      (p : (moveGraph (HoledSphere.eSurface 5)).Walk a a),
      p ∈ moveCells (HoledSphere.eSurface 5) a ∧ p.support = [a, b, c, d, a] ∧
      (∀ (U : Set (HoledSphere.Body 5)) (l : List (Marking (HoledSphere.eSurface 5))),
        Marking.IsRelationPiece U → p.support = l.map Marking.toClass →
        ¬ ∀ M ∈ l, ∀ M' ∈ l, Marking.AgreeOutside U M M') ∧
      ∀ (U : Set (HoledSphere.Body 5)) (M M' : Marking (HoledSphere.eSurface 5)),
        M.toClass = a → M'.toClass = b → IsOfType U 0 0 3 → ¬ Marking.AgreeOutside U M M' :=
  Markings.exists_squareCell_no_pantsSide


section Relations

variable [FiniteDimensional ℝ E] [T2Space S]

/-- Property, giving the relations of the source back. A closed path of named moves whose
markings agree outside one sphere with at most five or torus with at most two holes, as in every
relation among the named moves, is a cell. -/
theorem map_legoGraph_walk_mem_moveCells {a : StandardMarkingClass X}
    (p : (legoGraph X).Walk a a) {U : Set S} (hU : Marking.IsRelationPiece U)
    (l : List (Marking X)) (hl : p.support.map StandardMarkingClass.toMarkingClass =
      l.map Marking.toClass) (hagree : ∀ M ∈ l, ∀ M' ∈ l, Marking.AgreeOutside U M M') :
    p.map ⟨StandardMarkingClass.toMarkingClass, fun h => moveGraph_adj_of_legoGraph_adj h⟩ ∈
      moveCells X a.toMarkingClass :=
  .inr ⟨U, l, hU, (SimpleGraph.Walk.support_map ..).trans hl, hagree⟩

end Relations

open BordismPresentation GenusZero GenusZero.Bracketing in
/-- Example, the pentagon. On the sphere with five holes the five bracketings of four holes give
five different standard markings; each step changes the curve of a piece with one curve, and the
pentagon is a cell. -/
theorem exists_pentagon_mem_moveCells :
    ∃ (a : MarkingClass (HoledSphere.eSurface 4))
      (p : (moveGraph (HoledSphere.eSurface 4)).Walk a a),
      p ∈ moveCells (HoledSphere.eSurface 4) a ∧ p.length = 5 ∧ p.support.tail.Nodup ∧
      ∀ d ∈ p.darts, ∃ (M N : Marking (HoledSphere.eSurface 4))
        (U : Set (HoledSphere.Body 4)),
        M.IsStandard ∧ N.IsStandard ∧ Marking.AgreeOutside U M N ∧
          Markings.inner M U ≠ Markings.inner N U ∧
          (M.toClass = d.fst ∧ N.toClass = d.snd ∨ M.toClass = d.snd ∧ N.toClass = d.fst) := by
  let o : Bracketing Unit := .leaf ()
  let t₁ := join (join (join o o) o) o
  let t₂ := join (join o (join o o)) o
  let t₃ := join o (join (join o o) o)
  let t₄ := join o (join o (join o o))
  let t₅ := join (join o o) (join o o)
  have hS := HoledSphere.isOfType 4
  obtain ⟨Φ, M₁, hΦ, hM₁⟩ := HoledSphere.exists_isTreeMarking 4 (by norm_num) t₁ rfl
  obtain ⟨M₂, hM₂, s₂⟩ := GenusZero.exists_isTreeMarking (t := t₂) hΦ rfl (by norm_num)
  obtain ⟨M₃, hM₃, s₃⟩ := GenusZero.exists_isTreeMarking (t := t₃) hΦ rfl (by norm_num)
  obtain ⟨M₄, hM₄, s₄⟩ := GenusZero.exists_isTreeMarking (t := t₄) hΦ rfl (by norm_num)
  obtain ⟨M₅, hM₅, s₅⟩ := GenusZero.exists_isTreeMarking (t := t₅) hΦ rfl (by norm_num)
  obtain ⟨M, hM, sM⟩ := GenusZero.exists_isTreeMarking (t := t₁) hΦ rfl (by norm_num)
  obtain rfl := hM.unique hM₁
  have ne : ∀ {t t' : Bracketing Unit} {A B : Marking (HoledSphere.eSurface 4)},
      IsTreeMarking _ Φ t A → IsTreeMarking _ Φ t' B → size t = 4 → size t' = 4 →
      ¬ (∀ x ∈ (pieces 0 t).tail,
        (x.1, x.2.1 + x.2.2) ∈ (pieces 0 t').tail.map fun y => (y.1, y.2.1 + y.2.2)) →
      A.toClass ≠ B.toClass := fun hA hB ht ht' hb e => hb fun _ hx =>
    FurtherTheory.Markings.blocks_mem_of_toClass_eq hΦ (by norm_num) ht ht' hA hB e hx
  have rot : ∀ {t t' : Bracketing Unit} {A B : Marking (HoledSphere.eSurface 4)},
      IsTreeMarking _ Φ t A → IsTreeMarking _ Φ t' B → size t = 4 → t.Rotates t' →
      A.toClass ≠ B.toClass → (moveGraph (HoledSphere.eSurface 4)).Adj A.toClass B.toClass ∧
        ∃ U, Marking.AgreeOutside U A B ∧ Markings.inner A U ≠ Markings.inner B U :=
    fun {t t' A B} hA hB ht hr hne => by
      obtain ⟨U, hU, hag, hin⟩ :=
        FurtherTheory.Markings.exists_movePiece_of_rotates hΦ (by norm_num) ht hr hA hB
      exact ⟨⟨hne, .inl ⟨A, B, U, rfl, rfl, hU, hag⟩⟩, U, hag, hin⟩
  have n12 := ne hM hM₂ rfl rfl (by decide)
  have n23 := ne hM₂ hM₃ rfl rfl (by decide)
  have n34 := ne hM₃ hM₄ rfl rfl (by decide)
  have n54 := ne hM₅ hM₄ rfl rfl (by decide)
  have n15 := ne hM hM₅ rfl rfl (by decide)
  obtain ⟨e₁₂, U₂, a₂, i₂⟩ := rot hM hM₂ rfl (.left _ (.root _ _ _)) n12
  obtain ⟨e₂₃, U₃, a₃, i₃⟩ := rot hM₂ hM₃ rfl (.root _ _ _) n23
  obtain ⟨e₃₄, U₄, a₄, i₄⟩ := rot hM₃ hM₄ rfl (.right _ (.root _ _ _)) n34
  obtain ⟨e₅₄, U₄', a₄', i₄'⟩ := rot hM₅ hM₄ rfl (.root _ _ _) n54
  obtain ⟨e₁₅, U₅, a₅, i₅⟩ := rot hM hM₅ rfl (.root _ _ _) n15
  refine ⟨_, .cons e₁₂ (.cons e₂₃ (.cons e₃₄ (.cons e₅₄.symm (.cons e₁₅.symm .nil)))),
    Or.inr ⟨(𝓡∂ 2).interior (HoledSphere.Body 4), [M, M₂, M₃, M₄, M₅, M],
      .inl ⟨5, le_rfl, hS.interior _ finrank_euclideanSpace_fin⟩, rfl, fun A _ B _ =>
        BordismPresentation.agreeOutside_interior
          (BordismPresentation.isConnected_interior (HoledSphere.eSurface 4) hS) A B⟩, rfl, ?_, ?_⟩
  · have n13 := ne hM hM₃ rfl rfl (by decide)
    have n14 := ne hM hM₄ rfl rfl (by decide)
    have n24 := ne hM₂ hM₄ rfl rfl (by decide)
    have n25 := ne hM₂ hM₅ rfl rfl (by decide)
    have n35 := ne hM₃ hM₅ rfl rfl (by decide)
    simp [n23, n24, n25, n34, n35, n54.symm, n12.symm, n13.symm, n14.symm, n15.symm]
  · intro d hd
    simp only [SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    exacts [⟨_, _, _, sM, s₂, a₂, i₂, .inl ⟨rfl, rfl⟩⟩, ⟨_, _, _, s₂, s₃, a₃, i₃, .inl ⟨rfl, rfl⟩⟩,
      ⟨_, _, _, s₃, s₄, a₄, i₄, .inl ⟨rfl, rfl⟩⟩, ⟨_, _, _, s₅, s₄, a₄', i₄', .inr ⟨rfl, rfl⟩⟩,
      ⟨_, _, _, sM, s₅, a₅, i₅, .inr ⟨rfl, rfl⟩⟩]

end Surface.MarkingComplexSanity
