/-
Tests for boundary ordered tangle diagrams.
-/
import Canon.Skein.BoundaryOrderedDiagram
import Canon.Lemmas.Skein.TangleDiagram.CrossingChange
import Canon.Lemmas.Skein.TangleDiagram.Isotopy

/-!
# Tests for boundary ordered tangle diagrams

A boundary ordered diagram (`Skein.BoundaryOrderedDiagram`) is presented by a tangle in diagram
position together with a total order of its boundary points on every boundary edge
(`Skein.BoundaryOrderedDiagram.Presentation`); two presentations that differ by the heights of
the tangle only present the same diagram.  Isotopy of boundary ordered diagrams
(`Skein.BoundaryOrderedDiagram.IsIsotopic`) moves the surface and keeps the boundary order.

## Main statements

* `exists_tangle_eq`: every tangle in diagram position carries a boundary order.
* `mem_edgePoints_uTurn`, `exists_order_uTurn`, `order_uTurn`: the diagram of the U-turn of the
  half-plane has two boundary points on the one boundary edge, and exactly two boundary orders,
  which both occur.
* `exists_order_archPair`: two crossing arches form a boundary ordered diagram with one double
  point.
* `subsingleton_edgePoints_stripTangle`: the two ends of the arc across the strip lie on
  different boundary edges, and are not compared.
* `not_exists_tangle_eq_teardrop`: the teardrop is the tangle of no boundary ordered diagram.
* `equivalence_isIsotopic`: isotopy of boundary ordered diagrams is an equivalence relation.
* `exists_homeomorph_of_isIsotopic`: an isotopy carries the curves, the double points and the
  boundary orders of one diagram to those of the other.
* `isIsotopic_uTurn`, `exists_isIsotopic_uTurn_ne`, `not_isIsotopic_uTurn`: up to isotopy there
  are exactly two boundary ordered diagrams over the U-turn, one for each order of its two
  boundary points; the heights of the ends do not matter.
* `isIsotopic_shiftedUTurn`, `exists_isIsotopic_shiftedUTurn`: the U-turn moved along the
  boundary line is isotopic to the U-turn, by an isotopy that moves the half-plane.
* `exists_diagram_eq`, `diagram_eq_iff`, `picture_eq_of_diagram_eq`: every boundary ordered
  diagram has a presentation, and the presentations of one diagram have the same curves, the
  same double points and the same ordered boundary points.
* `exists_diagram_empty`: the empty diagram is a boundary ordered diagram, the only one without
  curves.
* `isIsotopic_diagram_iff`, `equivalence_isIsotopic_diagram`: isotopy of diagrams does not
  depend on the presentations, and is an equivalence relation.
* `exists_diagram_eq_uTurn_ne`: U-turns with different heights are different tangles and
  present one boundary ordered diagram.
* `exists_diagram_ne_uTurn`, `exists_diagram_ne_shiftedUTurn`: the two boundary orders of the
  U-turn are two boundary ordered diagrams, which are not isotopic; the U-turn and the moved
  U-turn are two boundary ordered diagrams, which are isotopic.
* `exists_diagram_ne_archPair`: two crossing arches and the same arches with the crossing
  switched have the same curves and the same boundary order, and are two boundary ordered
  diagrams.
-/

namespace Skein.BoundaryOrderedDiagramSanity

open scoped Manifold ContDiff

open Set Skein.HalfPlaneBoundary Skein.LevelHomeomorph

/-! ### Every surface -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **Every tangle diagram can be boundary ordered.**  Every tangle in diagram position is the
tangle of a boundary ordered diagram: every set carries a total order. -/
theorem exists_tangle_eq (T : StatedTangle I (I.boundary S) Unit) (hT : T.IsInDiagramPosition) :
    ∃ D : BoundaryOrderedDiagram.Presentation I S, D.tangle = T := by
  refine ⟨⟨⟨T, hT⟩, fun b =>
    (IsWellOrder.linearOrder (WellOrderingRel (α := T.edgePoints b))).le, fun b => ?_⟩, rfl⟩
  let _ := IsWellOrder.linearOrder (WellOrderingRel (α := T.edgePoints b))
  exact (inferInstance : IsLinearOrder (T.edgePoints b) (· ≤ ·))

/-- A boundary point under the tangle of a boundary ordered diagram is a point of the diagram
on exactly one boundary edge, the connected component of the boundary through it. -/
theorem mem_edgePoints_iff (D : BoundaryOrderedDiagram.Presentation I S)
    (b : ConnectedComponents (I.boundary S)) (z : I.boundary S)
    (hz : (z : S) ∈ Prod.fst '' D.tangle.1.1) :
    z ∈ D.tangle.edgePoints b ↔ b = ConnectedComponents.mk z :=
  ⟨fun h => h.2.symm, fun h => ⟨hz, h.symm⟩⟩

/-- A boundary ordered diagram has finitely many points on every boundary edge. -/
theorem finite_edgePoints (D : BoundaryOrderedDiagram.Presentation I S)
    (b : ConnectedComponents (I.boundary S)) : (D.tangle.edgePoints b).Finite := by
  obtain ⟨n, m, c, a, σ, h, e⟩ := D.isInDiagramPosition
  have hfin : (Prod.fst '' D.tangle.1.1 ∩ I.boundary S).Finite := by
    rw [e, h.1.fst_image_inter_boundary]
    exact finite_range _
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  rintro z ⟨hz, -⟩
  exact ⟨hz, z.2⟩

/-- The diagram of a boundary ordered diagram has finitely many double points. -/
theorem finite_doublePoints (D : BoundaryOrderedDiagram.Presentation I S) :
    D.tangle.doublePoints.Finite :=
  D.isInDiagramPosition.finite_doublePoints

/-- No double point of a boundary ordered diagram lies on the boundary of the surface. -/
theorem notMem_boundary_of_mem_doublePoints (D : BoundaryOrderedDiagram.Presentation I S) {z : S}
    (hz : z ∈ D.tangle.doublePoints) : z ∉ I.boundary S :=
  D.isInDiagramPosition.notMem_boundary_of_mem_doublePoints hz

/-! ### Isotopy -/

/-- Every boundary ordered diagram is isotopic to itself. -/
theorem isIsotopic_refl (D : BoundaryOrderedDiagram.Presentation I S) : D.IsIsotopic D := by
  refine ⟨Homeomorph.refl _, Homeomorph.refl _, fun _ _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl,
    fun _ _ => rfl, fun _ => strictMono_id, image_id _, ?_⟩
  intro b x y x' y' ex ey
  have hx : x' = x := Subtype.ext (Subtype.ext ex)
  have hy : y' = y := Subtype.ext (Subtype.ext ey)
  rw [hx, hy]

omit [IsManifold I ∞ S] in
/-- Let `h` be an isotopy of the surface with boundary `S`, and `Φ` a homeomorphism of `S × ℝ`
over its last stage `h₁` that carries the bands of the tangle `T` onto those of the tangle `T'`.
Then `h₁` sends every point of the diagram of `T` on a boundary edge to a point of the diagram
of `T'` on the same edge: a boundary point moves along its edge. -/
theorem exists_edgePoint_stage {T T' : StatedTangle I (I.boundary S) Unit}
    {h : unitInterval × S ≃ₜ unitInterval × S} {Φ : S × ℝ ≃ₜ S × ℝ}
    (h0 : ∀ x, (h (0, x)).2 = x)
    (hbd : ∀ t x, (h (t, x)).2 ∈ I.boundary S ↔ x ∈ I.boundary S)
    (hΦ : ∀ x z, (Φ (x, z)).1 = (h (1, x)).2) (himg : Φ '' T.1.1 = T'.1.1)
    (b : ConnectedComponents (I.boundary S)) (x : T.edgePoints b) :
    ∃ x' : T'.edgePoints b, x'.1.1 = (h (1, x.1.1)).2 := by
  obtain ⟨p, hp, e⟩ := x.2.1
  have hmem : (h (1, x.1.1)).2 ∈ I.boundary S := (hbd 1 _).2 x.1.2
  refine ⟨⟨⟨(h (1, x.1.1)).2, hmem⟩, ⟨Φ p, ?_, ?_⟩, ?_⟩, rfl⟩
  · rw [← himg]
    exact mem_image_of_mem Φ hp
  · exact (hΦ p.1 p.2).trans (congrArg (fun y => (h (1, y)).2) e)
  · have hm := mk_stage_eq h0 (fun t x hx => (hbd t x).2 hx) 1 x.1.2
    exact hm.trans x.2.2

/-- Isotopy of boundary ordered diagrams is symmetric. -/
theorem isIsotopic_symm {D D' : BoundaryOrderedDiagram.Presentation I S} (hD : D.IsIsotopic D') :
    D'.IsIsotopic D := by
  obtain ⟨h, Φ, hlev, h0, hbd, hΦ, hmono, himg, hord⟩ := hD
  refine ⟨h.symm, Φ.symm, symm_fst hlev, ?_, ?_, over_symm hlev hΦ,
    strictMono_over_symm hlev hΦ hmono, ?_, ?_⟩
  · intro x
    have := symm_stage hlev 0 x
    rwa [h0 x] at this
  · intro t y
    have := hbd t (h.symm (t, y)).2
    rw [stage_symm hlev t y] at this
    exact this.symm
  · rw [← himg, image_image]
    simp
  · intro b x' y' x y ex ey
    refine (hord b x y x' y' ?_ ?_).symm
    · rw [ex, stage_symm hlev]
    · rw [ey, stage_symm hlev]

/-- Isotopy of boundary ordered diagrams is transitive. -/
theorem isIsotopic_trans {D D' D'' : BoundaryOrderedDiagram.Presentation I S} (hD : D.IsIsotopic D')
    (hD' : D'.IsIsotopic D'') : D.IsIsotopic D'' := by
  obtain ⟨h, Φ, hlev, h0, hbd, hΦ, hmono, himg, hord⟩ := hD
  obtain ⟨h', Φ', hlev', h0', hbd', hΦ', hmono', himg', hord'⟩ := hD'
  have hst : ∀ x, (h' (h (1, x))).2 = (h' (1, (h (1, x)).2)).2 := fun x => by
    rw [← apply_eq hlev 1 x]
  refine ⟨h.trans h', Φ.trans Φ', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t x
    change (h' (h (t, x))).1 = t
    rw [apply_eq hlev t x, hlev']
  · intro x
    change (h' (h (0, x))).2 = x
    rw [apply_eq hlev 0 x, h0 x, h0' x]
  · intro t x
    change (h' (h (t, x))).2 ∈ I.boundary S ↔ x ∈ I.boundary S
    rw [apply_eq hlev t x, hbd', hbd]
  · intro x z
    change (Φ' (Φ (x, z))).1 = (h' (h (1, x))).2
    rw [over_apply hΦ x z, hΦ', hst]
  · intro x z z' hz
    change (Φ' (Φ (x, z))).2 < (Φ' (Φ (x, z'))).2
    rw [over_apply hΦ x z, over_apply hΦ x z']
    exact hmono' _ (hmono x hz)
  · change (Φ' ∘ Φ) '' D.tangle.1.1 = D''.tangle.1.1
    rw [image_comp, himg, himg']
  · intro b x y x'' y'' ex ey
    obtain ⟨x', ex'⟩ := exists_edgePoint_stage h0 hbd hΦ himg b x
    obtain ⟨y', ey'⟩ := exists_edgePoint_stage h0 hbd hΦ himg b y
    refine (hord b x y x' y' ex' ey').trans (hord' b x' y' x'' y'' ?_ ?_)
    · rw [ex', ← hst]
      exact ex
    · rw [ey', ← hst]
      exact ey

/-- **Isotopy is an equivalence relation** on the boundary ordered diagrams of a surface. -/
theorem equivalence_isIsotopic :
    Equivalence (BoundaryOrderedDiagram.Presentation.IsIsotopic (I := I) (S := S)) :=
  ⟨isIsotopic_refl, isIsotopic_symm, isIsotopic_trans⟩

/-- **An isotopy carries the picture.**  If two boundary ordered diagrams are isotopic, a
homeomorphism of the surface carries the boundary onto the boundary, the curves of the first
diagram onto those of the second, its double points onto the double points, and, on every
boundary edge, its points on the edge bijectively onto those of the second, the first order
onto the second. -/
theorem exists_homeomorph_of_isIsotopic {D D' : BoundaryOrderedDiagram.Presentation I S}
    (hD : D.IsIsotopic D') :
    ∃ φ : S ≃ₜ S, φ '' I.boundary S = I.boundary S ∧
      φ '' (Prod.fst '' D.tangle.1.1) = Prod.fst '' D'.tangle.1.1 ∧
      φ '' D.tangle.doublePoints = D'.tangle.doublePoints ∧
      ∀ b, ∃ e : D.tangle.edgePoints b ≃ D'.tangle.edgePoints b,
        (∀ x, (e x).1.1 = φ x.1.1) ∧ ∀ x y, D.le b x y ↔ D'.le b (e x) (e y) := by
  obtain ⟨h, Φ, hlev, h0, hbd, hΦ, hmono, himg, hord⟩ := hD
  have h0s : ∀ x, (h.symm (0, x)).2 = x := fun x => by
    have := symm_stage hlev 0 x
    rwa [h0 x] at this
  have hbds : ∀ t y, (h.symm (t, y)).2 ∈ I.boundary S ↔ y ∈ I.boundary S := fun t y => by
    have := hbd t (h.symm (t, y)).2
    rw [stage_symm hlev t y] at this
    exact this.symm
  have himgs : Φ.symm '' D'.tangle.1.1 = D.tangle.1.1 := by
    rw [← himg, image_image]
    simp
  refine ⟨stage h hlev 1, ?_, ?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hbd 1 x).2 hx
    · intro hy
      exact ⟨(h.symm (1, y)).2, (hbds 1 y).2 hy, stage_symm hlev 1 y⟩
  · rw [← himg, image_image, image_image]
    exact image_congr fun p _ => (hΦ p.1 p.2).symm
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_doublePoints_of_image hΦ hmono himg hx
    · intro hy
      exact ⟨(h.symm (1, y)).2, mem_doublePoints_of_image (over_symm hlev hΦ)
        (strictMono_over_symm hlev hΦ hmono) himgs hy, stage_symm hlev 1 y⟩
  · intro b
    choose f hf using exists_edgePoint_stage h0 hbd hΦ himg b
    choose g hg using exists_edgePoint_stage h0s hbds (over_symm hlev hΦ) himgs b
    refine ⟨⟨f, g, fun x => ?_, fun x' => ?_⟩, hf, fun x y => hord b x y (f x) (f y) (hf x) (hf y)⟩
    · refine Subtype.ext (Subtype.ext ?_)
      rw [hg, hf, symm_stage hlev]
    · refine Subtype.ext (Subtype.ext ?_)
      rw [hf, hg, stage_symm hlev]

/-! ### Diagrams and their presentations -/

/-- Every boundary ordered diagram has a presentation. -/
theorem exists_diagram_eq (D : BoundaryOrderedDiagram I S) :
    ∃ P : BoundaryOrderedDiagram.Presentation I S, P.diagram = D :=
  Quotient.exists_rep D

/-- Two presentations present one boundary ordered diagram exactly when a change of the heights
that keeps their order on every vertical line carries the first tangle onto the second, and the
orders of the boundary points agree. -/
theorem diagram_eq_iff (P P' : BoundaryOrderedDiagram.Presentation I S) :
    P.diagram = P'.diagram ↔ P.HasSameDiagram P' :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- **The empty diagram.**  On every surface the empty tangle presents a boundary ordered
diagram, and this is the only one without curves: a presentation presents it exactly when its
tangle has no bands. -/
theorem exists_diagram_empty :
    ∃ D : BoundaryOrderedDiagram I S, ∀ P : BoundaryOrderedDiagram.Presentation I S,
      P.diagram = D ↔ P.tangle.1.1 = ∅ := by
  obtain ⟨P₀, hP₀⟩ := exists_tangle_eq (StatedTangle.empty I (I.boundary S) Unit)
    isInDiagramPosition_empty
  have h₀ : P₀.tangle.1.1 = ∅ := by
    rw [hP₀]
    rfl
  refine ⟨P₀.diagram, fun P => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨Φ, -, -, himg, -⟩ := (diagram_eq_iff _ _).1 h
    rw [h₀] at himg
    exact image_eq_empty.1 himg
  · refine (diagram_eq_iff _ _).2
      ⟨Homeomorph.refl _, fun _ _ => rfl, fun _ => strictMono_id, ?_, ?_⟩
    · rw [h, h₀]
      exact image_empty _
    · intro b x
      obtain ⟨p, hp, -⟩ := x.2.1
      rw [h] at hp
      exact absurd hp (notMem_empty p)

/-- **A boundary ordered diagram has its curves, its double points and its ordered boundary
points.**  Two presentations of one diagram have tangles with the same projection to the
surface and the same double points, and on every boundary edge they have the same points, in
the same order. -/
theorem picture_eq_of_diagram_eq {P P' : BoundaryOrderedDiagram.Presentation I S}
    (h : P.diagram = P'.diagram) :
    Prod.fst '' P.tangle.1.1 = Prod.fst '' P'.tangle.1.1 ∧
      P.tangle.doublePoints = P'.tangle.doublePoints ∧
      ∀ b, P.tangle.edgePoints b = P'.tangle.edgePoints b ∧
        ∀ (x y : P.tangle.edgePoints b) (x' y' : P'.tangle.edgePoints b),
          x'.1 = x.1 → y'.1 = y.1 → (P.le b x y ↔ P'.le b x' y') := by
  have hs := (diagram_eq_iff P P').1 h
  have hs' := hs.symm
  refine ⟨hs.image_fst_eq, ?_, fun b => ⟨hs.edgePoints_eq b, ?_⟩⟩
  · obtain ⟨Φ, hΦ, hmono, himg, -⟩ := hs
    obtain ⟨Ψ, hΨ, hmonoΨ, himgΨ, -⟩ := hs'
    exact Subset.antisymm
      (fun z hz => mem_doublePoints_of_image (φ := id) hΦ hmono himg hz)
      (fun z hz => mem_doublePoints_of_image (φ := id) hΨ hmonoΨ himgΨ hz)
  · obtain ⟨Φ, -, -, -, hord⟩ := hs
    exact hord b

/-- The constant isotopy carries a presentation to every presentation of the same diagram. -/
theorem isIsotopic_of_hasSameDiagram {P P' : BoundaryOrderedDiagram.Presentation I S}
    (h : P.HasSameDiagram P') : P.IsIsotopic P' := by
  obtain ⟨Φ, hΦ, hmono, himg, hord⟩ := h
  refine ⟨Homeomorph.refl _, Φ, fun _ _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl, hΦ, hmono,
    himg, ?_⟩
  intro b x y x' y' ex ey
  exact hord b x y x' y' (Subtype.ext ex) (Subtype.ext ey)

/-- **Isotopy does not depend on the presentations.**  Two boundary ordered diagrams are
isotopic exactly when an ambient isotopy of the surface carries a presentation of the first to
a presentation of the second, whichever presentations are taken. -/
theorem isIsotopic_diagram_iff (P P' : BoundaryOrderedDiagram.Presentation I S) :
    P.diagram.IsIsotopic P'.diagram ↔ P.IsIsotopic P' := by
  constructor
  · rintro ⟨Q, Q', hQ, hQ', hiso⟩
    exact isIsotopic_trans (isIsotopic_of_hasSameDiagram ((diagram_eq_iff _ _).1 hQ.symm))
      (isIsotopic_trans hiso (isIsotopic_of_hasSameDiagram ((diagram_eq_iff _ _).1 hQ')))
  · exact fun h => ⟨P, P', rfl, rfl, h⟩

/-- **Isotopy is an equivalence relation** on the boundary ordered diagrams of a surface. -/
theorem equivalence_isIsotopic_diagram :
    Equivalence (BoundaryOrderedDiagram.IsIsotopic (I := I) (S := S)) := by
  refine ⟨fun D => ?_, fun {D D'} h => ?_, fun {D D' D''} h h' => ?_⟩
  · obtain ⟨P, rfl⟩ := exists_diagram_eq D
    exact (isIsotopic_diagram_iff P P).2 (isIsotopic_refl P)
  · obtain ⟨P, rfl⟩ := exists_diagram_eq D
    obtain ⟨P', rfl⟩ := exists_diagram_eq D'
    exact (isIsotopic_diagram_iff _ _).2 (isIsotopic_symm ((isIsotopic_diagram_iff _ _).1 h))
  · obtain ⟨P, rfl⟩ := exists_diagram_eq D
    obtain ⟨P', rfl⟩ := exists_diagram_eq D'
    obtain ⟨P'', rfl⟩ := exists_diagram_eq D''
    exact (isIsotopic_diagram_iff _ _).2 (isIsotopic_trans ((isIsotopic_diagram_iff _ _).1 h)
      ((isIsotopic_diagram_iff _ _).1 h'))

end General

/-! ### The U-turn of the half-plane -/

section UTurn

variable {h₀ h₁ : ℝ}

/-- **The boundary points of the U-turn.**  A boundary ordered diagram over the U-turn of the
half-plane has two points on the boundary line, the one boundary edge of the half-plane: the
points `(0, 0)` and `(0, 1)`. -/
theorem mem_edgePoints_uTurn (hh : 1 < |h₀ - h₁|)
    (D : BoundaryOrderedDiagram.Presentation (𝓡∂ 2) (EuclideanHalfSpace 2))
    (hD : D.tangle = uTurnTangle h₀ h₁ hh () ())
    (b : ConnectedComponents ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)))
    (z : (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :
    z ∈ D.tangle.edgePoints b ↔
      (z : EuclideanHalfSpace 2) = bpt 0 ∨ (z : EuclideanHalfSpace 2) = bpt 1 := by
  have := connectedSpace_boundary_halfPlane
  have hset := fst_image_uTurnTangle_inter_boundary hh () ()
  rw [hD]
  constructor
  · rintro ⟨hz, -⟩
    have hmem : (z : EuclideanHalfSpace 2) ∈ ({bpt 0, bpt 1} : Set (EuclideanHalfSpace 2)) := by
      rw [← hset]
      exact ⟨hz, z.2⟩
    exact hmem
  · intro hz
    have hmem : (z : EuclideanHalfSpace 2) ∈ ({bpt 0, bpt 1} : Set (EuclideanHalfSpace 2)) := hz
    rw [← hset] at hmem
    exact ⟨hmem.1, Subsingleton.elim _ _⟩

/-- Two boundary points of the half-plane with the same second coordinate are equal. -/
theorem eq_of_val_one_eq {p q : (𝓡∂ 2).boundary (EuclideanHalfSpace 2)}
    (h : p.1.1 1 = q.1.1 1) : p = q := by
  apply Subtype.ext
  rw [eq_bpt ((Manifold.mem_boundary_euclideanHalfSpace_iff _).1 p.2),
    eq_bpt ((Manifold.mem_boundary_euclideanHalfSpace_iff _).1 q.2), h]

/-- On every set of boundary points of the half-plane the order of increasing second
coordinate is a total order. -/
theorem isLinearOrder_increasing (s : Set ((𝓡∂ 2).boundary (EuclideanHalfSpace 2))) :
    IsLinearOrder s fun p q => p.1.1.1 1 ≤ q.1.1.1 1 :=
  { refl := fun _ => le_rfl
    trans := fun _ _ _ h h' => le_trans h h'
    antisymm := fun _ _ h h' => Subtype.ext (eq_of_val_one_eq (le_antisymm h h'))
    total := fun _ _ => le_total _ _ }

/-- On every set of boundary points of the half-plane the order of decreasing second
coordinate is a total order. -/
theorem isLinearOrder_decreasing (s : Set ((𝓡∂ 2).boundary (EuclideanHalfSpace 2))) :
    IsLinearOrder s fun p q => q.1.1.1 1 ≤ p.1.1.1 1 :=
  { refl := fun _ => le_rfl
    trans := fun _ _ _ h h' => le_trans h' h
    antisymm := fun _ _ h h' => Subtype.ext (eq_of_val_one_eq (le_antisymm h' h))
    total := fun _ _ => le_total _ _ }

/-- **Both boundary orders of the U-turn occur.**  The diagram of the U-turn is boundary
ordered by the order in which `(0, 0)` comes before `(0, 1)`, the order of increasing second
coordinate, and also by the opposite order. -/
theorem exists_order_uTurn (hh : 1 < |h₀ - h₁|) :
    (∃ D : BoundaryOrderedDiagram.Presentation (𝓡∂ 2) (EuclideanHalfSpace 2),
      D.tangle = uTurnTangle h₀ h₁ hh () () ∧
        ∀ b (p q : D.tangle.edgePoints b), D.le b p q ↔ p.1.1.1 1 ≤ q.1.1.1 1) ∧
    ∃ D : BoundaryOrderedDiagram.Presentation (𝓡∂ 2) (EuclideanHalfSpace 2),
      D.tangle = uTurnTangle h₀ h₁ hh () () ∧
        ∀ b (p q : D.tangle.edgePoints b), D.le b p q ↔ q.1.1.1 1 ≤ p.1.1.1 1 := by
  exact ⟨⟨⟨⟨_, isInDiagramPosition_uTurn hh () ()⟩, fun _ p q => p.1.1.1 1 ≤ q.1.1.1 1,
      fun _ => isLinearOrder_increasing _⟩, rfl, fun _ _ _ => Iff.rfl⟩,
    ⟨⟨⟨_, isInDiagramPosition_uTurn hh () ()⟩, fun _ p q => q.1.1.1 1 ≤ p.1.1.1 1,
      fun _ => isLinearOrder_decreasing _⟩, rfl, fun _ _ _ => Iff.rfl⟩⟩

/-- **The U-turn has exactly two boundary orders.**  In a boundary ordered diagram over the
U-turn, either `(0, 0)` comes before `(0, 1)`, and the order is that of increasing second
coordinate, or `(0, 1)` comes before `(0, 0)`, and the order is the opposite one. -/
theorem order_uTurn (hh : 1 < |h₀ - h₁|)
    (D : BoundaryOrderedDiagram.Presentation (𝓡∂ 2) (EuclideanHalfSpace 2))
    (hD : D.tangle = uTurnTangle h₀ h₁ hh () ()) :
    (∀ b (p q : D.tangle.edgePoints b), D.le b p q ↔ p.1.1.1 1 ≤ q.1.1.1 1) ∨
      ∀ b (p q : D.tangle.edgePoints b), D.le b p q ↔ q.1.1.1 1 ≤ p.1.1.1 1 := by
  have := connectedSpace_boundary_halfPlane
  have hb0 : bpt 0 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
    (Manifold.mem_boundary_euclideanHalfSpace_iff _).2 (bpt_val_zero 0)
  have hb1 : bpt 1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
    (Manifold.mem_boundary_euclideanHalfSpace_iff _).2 (bpt_val_zero 1)
  have hval : ∀ b (p : D.tangle.edgePoints b), p.1.1.1 1 = 0 ∨ p.1.1.1 1 = 1 := by
    intro b p
    rcases (mem_edgePoints_uTurn hh D hD b p.1).1 p.2 with h | h
    · exact Or.inl (by rw [h, bpt_val_one])
    · exact Or.inr (by rw [h, bpt_val_one])
  have hext : ∀ b (p q : D.tangle.edgePoints b), p.1.1.1 1 = q.1.1.1 1 → p = q :=
    fun b p q h => Subtype.ext (eq_of_val_one_eq h)
  let b₀ : ConnectedComponents ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :=
    ConnectedComponents.mk ⟨bpt 0, hb0⟩
  let p₀ : D.tangle.edgePoints b₀ :=
    ⟨⟨bpt 0, hb0⟩, (mem_edgePoints_uTurn hh D hD b₀ _).2 (Or.inl rfl)⟩
  let p₁ : D.tangle.edgePoints b₀ :=
    ⟨⟨bpt 1, hb1⟩, (mem_edgePoints_uTurn hh D hD b₀ _).2 (Or.inr rfl)⟩
  have hp₀ : p₀.1.1.1 1 = 0 := bpt_val_one 0
  have hp₁ : p₁.1.1.1 1 = 1 := bpt_val_one 1
  have hne : p₀ ≠ p₁ := fun h => by
    have := congrArg (fun p : D.tangle.edgePoints b₀ => p.1.1.1 1) h
    simp only [hp₀, hp₁] at this
    exact zero_ne_one this
  have := D.isLinearOrder b₀
  rcases total_of (D.le b₀) p₀ p₁ with h01 | h10
  · left
    intro b p q
    obtain rfl : b = b₀ := Subsingleton.elim _ _
    rcases hval b₀ p with hp | hp <;> rcases hval b₀ q with hq | hq
    · rw [hext b₀ p q (hp.trans hq.symm)]
      exact iff_of_true (refl_of (D.le b₀) q) le_rfl
    · rw [hext b₀ p p₀ (hp.trans hp₀.symm), hext b₀ q p₁ (hq.trans hp₁.symm), hp₀, hp₁]
      exact iff_of_true h01 zero_le_one
    · rw [hext b₀ p p₁ (hp.trans hp₁.symm), hext b₀ q p₀ (hq.trans hp₀.symm), hp₀, hp₁]
      exact iff_of_false (fun h => hne (antisymm_of (D.le b₀) h01 h)) (by norm_num)
    · rw [hext b₀ p q (hp.trans hq.symm)]
      exact iff_of_true (refl_of (D.le b₀) q) le_rfl
  · right
    intro b p q
    obtain rfl : b = b₀ := Subsingleton.elim _ _
    rcases hval b₀ p with hp | hp <;> rcases hval b₀ q with hq | hq
    · rw [hext b₀ p q (hp.trans hq.symm)]
      exact iff_of_true (refl_of (D.le b₀) q) le_rfl
    · rw [hext b₀ p p₀ (hp.trans hp₀.symm), hext b₀ q p₁ (hq.trans hp₁.symm), hp₀, hp₁]
      exact iff_of_false (fun h => hne (antisymm_of (D.le b₀) h h10)) (by norm_num)
    · rw [hext b₀ p p₁ (hp.trans hp₁.symm), hext b₀ q p₀ (hq.trans hp₀.symm), hp₀, hp₁]
      exact iff_of_true h10 zero_le_one
    · rw [hext b₀ p q (hp.trans hq.symm)]
      exact iff_of_true (refl_of (D.le b₀) q) le_rfl

end UTurn

/-! ### The two isotopy classes over the U-turn -/

section UTurnIsotopy

variable {h₀ h₁ k₀ k₁ : ℝ}

/-- **The heights do not matter.**  Two boundary ordered diagrams over U-turns of the
half-plane, with any heights of the ends, are isotopic as soon as their boundary points are
ordered in the same way: a shear of the thickened half-plane over the identity of the
half-plane carries one tangle onto the other. -/
theorem isIsotopic_uTurn (hh : 1 < |h₀ - h₁|) (hk : 1 < |k₀ - k₁|)
    (D D' : BoundaryOrderedDiagram.Presentation (𝓡∂ 2) (EuclideanHalfSpace 2))
    (hD : D.tangle = uTurnTangle h₀ h₁ hh () ()) (hD' : D'.tangle = uTurnTangle k₀ k₁ hk () ())
    (hle : ∀ b (p q : D.tangle.edgePoints b) (p' q' : D'.tangle.edgePoints b),
      p'.1.1 = p.1.1 → q'.1.1 = q.1.1 → (D.le b p q ↔ D'.le b p' q')) :
    D.IsIsotopic D' := by
  refine ⟨Homeomorph.refl _, heightShear (k₀ - h₀) (k₁ - k₀ - (h₁ - h₀)), fun _ _ => rfl,
    fun _ => rfl, fun _ _ => Iff.rfl, fun _ _ => rfl, ?_, ?_, hle⟩
  · intro x z z' hz
    simp only [heightShear_apply]
    linarith
  · rw [hD, hD']
    exact heightShear_image_uTurnTangle hh hk () ()

/-- **Two tangles, one diagram.**  U-turns whose ends over `(0, 0)` have different heights are
different tangles, and with the order of increasing second coordinate on their boundary points
they are isotopic boundary ordered diagrams. -/
theorem exists_isIsotopic_uTurn_ne (hh : 1 < |h₀ - h₁|) (hk : 1 < |k₀ - k₁|) (hne : h₀ ≠ k₀) :
    ∃ D D' : BoundaryOrderedDiagram.Presentation (𝓡∂ 2) (EuclideanHalfSpace 2),
      D.tangle = uTurnTangle h₀ h₁ hh () () ∧ D'.tangle = uTurnTangle k₀ k₁ hk () () ∧
      D.tangle.1.1 ≠ D'.tangle.1.1 ∧ D.IsIsotopic D' := by
  refine ⟨⟨⟨_, isInDiagramPosition_uTurn hh () ()⟩, fun _ p q => p.1.1.1 1 ≤ q.1.1.1 1,
      fun _ => isLinearOrder_increasing _⟩,
    ⟨⟨_, isInDiagramPosition_uTurn hk () ()⟩, fun _ p q => p.1.1.1 1 ≤ q.1.1.1 1,
      fun _ => isLinearOrder_increasing _⟩, rfl, rfl, ?_, ?_⟩
  · intro e
    have e' : (uTurnTangle h₀ h₁ hh () ()).1.1 = (uTurnTangle k₀ k₁ hk () ()).1.1 := e
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (bpt 0, h₀ - 1 / 2) ∈ (uTurnTangle h₀ h₁ hh () ()).1.1 :=
        (bpt_zero_mem_uTurnTangle_iff hh () () _).2 (by rw [abs_le]; constructor <;> linarith)
      rw [e', bpt_zero_mem_uTurnTangle_iff, abs_le] at h1
      linarith [h1.1]
    · have h1 : (bpt 0, h₀ + 1 / 2) ∈ (uTurnTangle h₀ h₁ hh () ()).1.1 :=
        (bpt_zero_mem_uTurnTangle_iff hh () () _).2 (by rw [abs_le]; constructor <;> linarith)
      rw [e', bpt_zero_mem_uTurnTangle_iff, abs_le] at h1
      linarith [h1.2]
  · refine isIsotopic_uTurn hh hk _ _ rfl rfl ?_
    intro b p q p' q' ep eq
    change p.1.1.1 1 ≤ q.1.1.1 1 ↔ p'.1.1.1 1 ≤ q'.1.1.1 1
    rw [ep, eq]

/-- **The order matters.**  A boundary ordered diagram over a U-turn of the half-plane in which
`(0, 0)` comes before `(0, 1)`, the order of increasing second coordinate, is not isotopic to
any boundary ordered diagram whose boundary points are in the order of decreasing second
coordinate, so not to a diagram over a U-turn in which `(0, 1)` comes before `(0, 0)`, whatever
the heights of the ends are: an isotopy of the half-plane cannot exchange two points of the
boundary line. -/
theorem not_isIsotopic_uTurn (hh : 1 < |h₀ - h₁|)
    (D D' : BoundaryOrderedDiagram.Presentation (𝓡∂ 2) (EuclideanHalfSpace 2))
    (hD : D.tangle = uTurnTangle h₀ h₁ hh () ())
    (hle : ∀ b (p q : D.tangle.edgePoints b), D.le b p q ↔ p.1.1.1 1 ≤ q.1.1.1 1)
    (hle' : ∀ b (p q : D'.tangle.edgePoints b), D'.le b p q ↔ q.1.1.1 1 ≤ p.1.1.1 1) :
    ¬ D.IsIsotopic D' := by
  rintro ⟨h, Φ, hlev, h0, hbd, hΦ, hmono, himg, hord⟩
  have hb0 : bpt 0 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
    (Manifold.mem_boundary_euclideanHalfSpace_iff _).2 (bpt_val_zero 0)
  have hb1 : bpt 1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
    (Manifold.mem_boundary_euclideanHalfSpace_iff _).2 (bpt_val_zero 1)
  let b₀ : ConnectedComponents ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :=
    ConnectedComponents.mk ⟨bpt 0, hb0⟩
  let p₀ : D.tangle.edgePoints b₀ :=
    ⟨⟨bpt 0, hb0⟩, (mem_edgePoints_uTurn hh D hD b₀ _).2 (Or.inl rfl)⟩
  let p₁ : D.tangle.edgePoints b₀ :=
    ⟨⟨bpt 1, hb1⟩, (mem_edgePoints_uTurn hh D hD b₀ _).2 (Or.inr rfl)⟩
  obtain ⟨p₀', e₀⟩ := exists_edgePoint_stage h0 hbd hΦ himg b₀ p₀
  obtain ⟨p₁', e₁⟩ := exists_edgePoint_stage h0 hbd hΦ himg b₀ p₁
  have hlt := stage_val_one_lt hlev h0 (fun t x hx =>
    (Manifold.mem_boundary_euclideanHalfSpace_iff _).1 ((hbd t x).2
      ((Manifold.mem_boundary_euclideanHalfSpace_iff _).2 hx))) zero_lt_one 1
  have hiff := hord b₀ p₀ p₁ p₀' p₁' e₀ e₁
  rw [hle, hle', e₀, e₁] at hiff
  have h01 : p₀.1.1.1 1 ≤ p₁.1.1.1 1 := by
    change (bpt 0).1 1 ≤ (bpt 1).1 1
    rw [bpt_val_one, bpt_val_one]
    exact zero_le_one
  exact absurd (hiff.1 h01) (not_le.2 hlt)

/-- **An isotopy that moves the diagram.**  A boundary ordered diagram over the U-turn of the
half-plane and one over the U-turn moved along the boundary line by `c` are isotopic when the
translation by `c` carries the order of the boundary points of the first to that of the second:
the half-plane is moved along its boundary line by `t c` at the time `t`. -/
theorem isIsotopic_shiftedUTurn (c : ℝ) (hh : 1 < |h₀ - h₁|)
    (D D' : BoundaryOrderedDiagram.Presentation (𝓡∂ 2) (EuclideanHalfSpace 2))
    (hD : D.tangle = uTurnTangle h₀ h₁ hh () ())
    (hD' : D'.tangle = shiftedUTurnTangle c h₀ h₁ hh () ())
    (hle : ∀ b (p q : D.tangle.edgePoints b) (p' q' : D'.tangle.edgePoints b),
      p'.1.1.1 1 = p.1.1.1 1 + c → q'.1.1.1 1 = q.1.1.1 1 + c → (D.le b p q ↔ D'.le b p' q')) :
    D.IsIsotopic D' := by
  have h1 : ∀ x : EuclideanHalfSpace 2, (shiftIsotopy c (1, x)).2 = shift c x := fun x => by
    rw [shiftIsotopy_apply]
    simp
  refine ⟨shiftIsotopy c, shiftLift c, fun _ _ => rfl, ?_, ?_, ?_, fun _ => strictMono_id, ?_, ?_⟩
  · intro x
    rw [shiftIsotopy_apply]
    apply Subtype.ext
    simp [shift]
  · intro t x
    rw [shiftIsotopy_apply, Manifold.mem_boundary_euclideanHalfSpace_iff,
      Manifold.mem_boundary_euclideanHalfSpace_iff, shift_val_zero]
  · intro x z
    rw [h1, shiftLift_apply]
  · rw [hD, hD']
    exact shiftLift_image_uTurnTangle c hh () ()
  · intro b x y x' y' ex ey
    refine hle b x y x' y' ?_ ?_
    · rw [ex, h1, shift_val_one]
    · rw [ey, h1, shift_val_one]

/-- **Two diagrams with different curves that are isotopic.**  The U-turn and the U-turn moved
along the boundary line by `3`, each with its boundary points in the order of increasing second
coordinate, are isotopic boundary ordered diagrams, and their curves are different: the boundary
point `(0, 3)` lies on the second one only. -/
theorem exists_isIsotopic_shiftedUTurn (hh : 1 < |h₀ - h₁|) :
    ∃ D D' : BoundaryOrderedDiagram.Presentation (𝓡∂ 2) (EuclideanHalfSpace 2),
      D.tangle = uTurnTangle h₀ h₁ hh () () ∧
      D'.tangle = shiftedUTurnTangle 3 h₀ h₁ hh () () ∧
      bpt 3 ∉ Prod.fst '' D.tangle.1.1 ∧ bpt 3 ∈ Prod.fst '' D'.tangle.1.1 ∧
      D.IsIsotopic D' := by
  refine ⟨⟨⟨_, isInDiagramPosition_uTurn hh () ()⟩, fun _ p q => p.1.1.1 1 ≤ q.1.1.1 1,
      fun _ => isLinearOrder_increasing _⟩,
    ⟨⟨_, isInDiagramPosition_shiftedUTurn 3 hh () ()⟩, fun _ p q => p.1.1.1 1 ≤ q.1.1.1 1,
      fun _ => isLinearOrder_increasing _⟩, rfl, rfl, ?_, ?_, ?_⟩
  · rintro ⟨p, hp, e⟩
    obtain ⟨t, ht, s, hs, -, e1, -⟩ := (mem_uTurnTangle_iff hh () () p).1 hp
    have e3 : p.1.1 1 = 3 := by rw [e, bpt_val_one]
    have : t = 3 := e1.symm.trans e3
    linarith [ht.2]
  · refine ⟨(bpt 3, h₀), (mem_shiftedUTurnTangle_iff hh () () _).2
      ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_⟩, rfl⟩
    · rw [bpt_val_zero]
      ring
    · rw [bpt_val_one]
      ring
    · simp
  · refine isIsotopic_shiftedUTurn 3 hh _ _ rfl rfl ?_
    intro b p q p' q' ep eq
    change p.1.1.1 1 ≤ q.1.1.1 1 ↔ p'.1.1.1 1 ≤ q'.1.1.1 1
    rw [ep, eq]
    exact (add_le_add_iff_right 3).symm

/-- **Two tangles, one diagram.**  U-turns whose ends over `(0, 0)` have different heights are
different tangles, and with the order of increasing second coordinate on their boundary points
they present the same boundary ordered diagram: a shear of the thickened half-plane changes the
heights of the first into those of the second. -/
theorem exists_diagram_eq_uTurn_ne (hh : 1 < |h₀ - h₁|) (hk : 1 < |k₀ - k₁|) (hne : h₀ ≠ k₀) :
    ∃ P P' : BoundaryOrderedDiagram.Presentation (𝓡∂ 2) (EuclideanHalfSpace 2),
      P.tangle = uTurnTangle h₀ h₁ hh () () ∧ P'.tangle = uTurnTangle k₀ k₁ hk () () ∧
      P.tangle.1.1 ≠ P'.tangle.1.1 ∧ P.diagram = P'.diagram := by
  obtain ⟨P, P', hP, hP', hne', -⟩ := exists_isIsotopic_uTurn_ne hh hk hne
  refine ⟨⟨⟨_, isInDiagramPosition_uTurn hh () ()⟩, fun _ p q => p.1.1.1 1 ≤ q.1.1.1 1,
      fun _ => isLinearOrder_increasing _⟩,
    ⟨⟨_, isInDiagramPosition_uTurn hk () ()⟩, fun _ p q => p.1.1.1 1 ≤ q.1.1.1 1,
      fun _ => isLinearOrder_increasing _⟩, rfl, rfl, ?_, ?_⟩
  · intro e
    exact hne' ((congrArg (fun T => T.1.1) hP).trans (e.trans (congrArg (fun T => T.1.1) hP').symm))
  · refine (diagram_eq_iff _ _).2 ⟨heightShear (k₀ - h₀) (k₁ - k₀ - (h₁ - h₀)), fun _ _ => rfl,
      fun x z z' hz => ?_, heightShear_image_uTurnTangle hh hk () (), ?_⟩
    · simp only [heightShear_apply]
      linarith
    · intro b p q p' q' ep eq
      change p.1.1.1 1 ≤ q.1.1.1 1 ↔ p'.1.1.1 1 ≤ q'.1.1.1 1
      rw [ep, eq]

/-- **The order is part of the diagram.**  The two boundary orders of the U-turn are two
different boundary ordered diagrams over the same tangle, and these are not isotopic. -/
theorem exists_diagram_ne_uTurn (hh : 1 < |h₀ - h₁|) :
    ∃ P P' : BoundaryOrderedDiagram.Presentation (𝓡∂ 2) (EuclideanHalfSpace 2),
      P.tangle = uTurnTangle h₀ h₁ hh () () ∧ P'.tangle = P.tangle ∧
      P.diagram ≠ P'.diagram ∧ ¬ P.diagram.IsIsotopic P'.diagram := by
  let P : BoundaryOrderedDiagram.Presentation (𝓡∂ 2) (EuclideanHalfSpace 2) :=
    ⟨⟨_, isInDiagramPosition_uTurn hh () ()⟩, fun _ p q => p.1.1.1 1 ≤ q.1.1.1 1,
      fun _ => isLinearOrder_increasing _⟩
  let P' : BoundaryOrderedDiagram.Presentation (𝓡∂ 2) (EuclideanHalfSpace 2) :=
    ⟨⟨_, isInDiagramPosition_uTurn hh () ()⟩, fun _ p q => q.1.1.1 1 ≤ p.1.1.1 1,
      fun _ => isLinearOrder_decreasing _⟩
  have hnot : ¬ P.IsIsotopic P' :=
    not_isIsotopic_uTurn hh P P' rfl (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
  exact ⟨P, P', rfl, rfl,
    fun e => hnot (isIsotopic_of_hasSameDiagram ((diagram_eq_iff _ _).1 e)),
    fun h => hnot ((isIsotopic_diagram_iff _ _).1 h)⟩

/-- **The curves are part of the diagram.**  The U-turn and the U-turn moved along the boundary
line by `3`, each with its boundary points in the order of increasing second coordinate, are two
different boundary ordered diagrams, and they are isotopic. -/
theorem exists_diagram_ne_shiftedUTurn (hh : 1 < |h₀ - h₁|) :
    ∃ P P' : BoundaryOrderedDiagram.Presentation (𝓡∂ 2) (EuclideanHalfSpace 2),
      P.tangle = uTurnTangle h₀ h₁ hh () () ∧
      P'.tangle = shiftedUTurnTangle 3 h₀ h₁ hh () () ∧
      P.diagram ≠ P'.diagram ∧ P.diagram.IsIsotopic P'.diagram := by
  obtain ⟨P, P', hP, hP', h3, h3', hiso⟩ := exists_isIsotopic_shiftedUTurn hh
  refine ⟨P, P', hP, hP', fun e => h3 ?_, (isIsotopic_diagram_iff _ _).2 hiso⟩
  rw [(picture_eq_of_diagram_eq e).1]
  exact h3'

end UTurnIsotopy

/-! ### Two crossing arches -/

section ArchPair

open ArchPair

/-- **A boundary ordered diagram with a crossing.**  The two crossing arches of the half-plane
form a boundary ordered diagram with one double point, the crossing point of the arches, and
with its boundary points ordered by decreasing second coordinate. -/
theorem exists_order_archPair :
    ∃ D : BoundaryOrderedDiagram.Presentation (𝓡∂ 2) (EuclideanHalfSpace 2),
      D.tangle = tangle (fun _ _ => ()) ∧ D.tangle.doublePoints = {crossPoint} ∧
        ∀ b (p q : D.tangle.edgePoints b), D.le b p q ↔ q.1.1.1 1 ≤ p.1.1.1 1 :=
  ⟨⟨⟨tangle fun _ _ => (), isInDiagramPosition_tangle _⟩, fun _ p q => q.1.1.1 1 ≤ p.1.1.1 1,
    fun _ => isLinearOrder_decreasing _⟩, rfl, doublePoints_tangle _, fun _ _ _ => Iff.rfl⟩

/-- **The crossings are part of the diagram.**  The two crossing arches, of which the first
passes over the second, and the same arches with the crossing switched have the same curves, and
with their boundary points in the same order they are two different boundary ordered diagrams: a
change of the heights that keeps their order on the vertical line over the crossing point
cannot move the strand of the first arch from above the strand of the second to below it. -/
theorem exists_diagram_ne_archPair :
    ∃ P P' : BoundaryOrderedDiagram.Presentation (𝓡∂ 2) (EuclideanHalfSpace 2),
      P.tangle = tangle (fun _ _ => ()) ∧ P'.tangle = mirror (fun _ _ => ()) ∧
      Prod.fst '' P.tangle.1.1 = Prod.fst '' P'.tangle.1.1 ∧
      (∀ b (p q : P.tangle.edgePoints b) (p' q' : P'.tangle.edgePoints b),
        p'.1 = p.1 → q'.1 = q.1 → (P.le b p q ↔ P'.le b p' q')) ∧
      P.diagram ≠ P'.diagram := by
  refine ⟨⟨⟨tangle fun _ _ => (), isInDiagramPosition_tangle _⟩,
      fun _ p q => q.1.1.1 1 ≤ p.1.1.1 1, fun _ => isLinearOrder_decreasing _⟩,
    ⟨⟨mirror fun _ _ => (), isInDiagramPosition_mirror _⟩,
      fun _ p q => q.1.1.1 1 ≤ p.1.1.1 1, fun _ => isLinearOrder_decreasing _⟩,
    rfl, rfl, (fst_image_mirror _).symm, ?_, fun e => ?_⟩
  · intro b p q p' q' ep eq
    change q.1.1.1 1 ≤ p.1.1.1 1 ↔ q'.1.1.1 1 ≤ p'.1.1.1 1
    rw [ep, eq]
  · obtain ⟨Φ, hΦ, hmono, himg, -⟩ := (diagram_eq_iff _ _).1 e
    refine not_image_tangle_subset_mirror (fun _ _ => ()) (fun _ _ => ())
      (f := fun p => (Φ p).2) (continuous_snd.comp Φ.continuous) (hmono crossPoint) ?_
    rintro _ ⟨p, hp, rfl⟩
    have e' : Φ p = (p.1, (Φ p).2) := Prod.ext (hΦ p.1 p.2) rfl
    have hmem : Φ p ∈ (mirror fun _ _ => ()).1.1 := himg.subset (mem_image_of_mem Φ hp)
    rw [e'] at hmem
    exact hmem

end ArchPair

/-! ### The arc across the strip -/

section Strip

variable {h₀ h₁ r : ℝ}

/-- **Ends on different boundary edges are not compared.**  The two ends of the arc across the
strip lie on the two boundary lines of the strip: a boundary ordered diagram over this arc has
at most one point on every boundary edge. -/
theorem subsingleton_edgePoints_stripTangle (hr : 0 < r)
    (D : BoundaryOrderedDiagram.Presentation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
    (hD : D.tangle = stripTangle h₀ h₁ r hr () ())
    (b : ConnectedComponents (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))) :
    (D.tangle.edgePoints b).Subsingleton := by
  rw [hD]
  have hset := fst_image_stripTangle_inter_boundary (h₀ := h₀) (h₁ := h₁) hr () ()
  have hmem : ∀ z ∈ (stripTangle h₀ h₁ r hr () ()).edgePoints b,
      (z : Icc (0 : ℝ) 1 × ℝ) = stripPath 0 ∨ (z : Icc (0 : ℝ) 1 × ℝ) = stripPath 1 := by
    rintro z ⟨hz, -⟩
    have h : (z : Icc (0 : ℝ) 1 × ℝ) ∈
        ({stripPath 0, stripPath 1} : Set (Icc (0 : ℝ) 1 × ℝ)) := by
      rw [← hset]
      exact ⟨hz, z.2⟩
    exact h
  have hne : ∀ z z' : ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ),
      (z : Icc (0 : ℝ) 1 × ℝ) = stripPath 0 → (z' : Icc (0 : ℝ) 1 × ℝ) = stripPath 1 →
      ConnectedComponents.mk z ≠ ConnectedComponents.mk z' := by
    rintro ⟨z, hz⟩ ⟨z', hz'⟩ e e'
    dsimp only at e e'
    subst e e'
    exact mk_stripPath_zero_ne hz hz'
  intro z hz z' hz'
  rcases hmem z hz with e | e <;> rcases hmem z' hz' with e' | e'
  · exact Subtype.ext (e.trans e'.symm)
  · exact absurd (hz.2.trans hz'.2.symm) (hne z z' e e')
  · exact absurd (hz'.2.trans hz.2.symm) (hne z' z e' e)
  · exact Subtype.ext (e.trans e'.symm)

/-- The arc across the strip is the tangle of a boundary ordered diagram. -/
theorem exists_tangle_eq_stripTangle (hr : 0 < r) :
    ∃ D : BoundaryOrderedDiagram.Presentation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
      D.tangle = stripTangle h₀ h₁ r hr () () :=
  exists_tangle_eq _ (isInDiagramPosition_stripTangle hr () ())

end Strip

/-! ### The teardrop -/

/-- **A tangle without a diagram.**  The teardrop tangle of the half-plane leaves a boundary
point and comes back to it: it does not stand in diagram position, and it is the tangle of no
boundary ordered diagram. -/
theorem not_exists_tangle_eq_teardrop :
    ¬ ∃ D : BoundaryOrderedDiagram.Presentation (𝓡∂ 2) (EuclideanHalfSpace 2),
      D.tangle = teardropTangle () () := by
  rintro ⟨D, hD⟩
  have := D.isInDiagramPosition
  rw [hD] at this
  exact not_isInDiagramPosition_teardrop () () this

end Skein.BoundaryOrderedDiagramSanity
