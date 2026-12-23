/-
Tests for `Canon.SurgeredRibbon.Labelled`.
-/
import Canon.SurgeredRibbon.Labelled
import Canon.Lemmas.SurgeredRibbon.Isotopy
import Canon.Lemmas.SurgeredRibbon.Loop
import Canon.Lemmas.SurgeredRibbon.Translate
import Canon.Hopf.FDRep.Dual

/-!
# Tests for the labelled ribbon graph of an extended surgered ribbon graph

* The choice made in the definition is harmless: `(t; l)` is the class of every ribbon diagram
  whose figure is the union of the figure of the graph and of the figure of the closed ribbons,
  and there is such a diagram.
* Real example and value: on the surgery unknot, every direction and every label `X` of `L` can
  be chosen, and `(t; l)` is the class of the annulus of colour `X` with that direction.  It is
  not the class of the empty diagram: the surgery ribbon is adjoined.
* The example is built with nothing assumed: the surgery unknot with a label and a direction,
  and its `(t; l)`.
* The labels are part of `(t; l)`: two different labels on the surgery unknot give different
  classes.  The directions are part of the data: the two directions give two different diagrams.
  A colour outside `L` is no label, so that an annulus of such a colour is not `(t; l)` when
  the graph is empty, and a family of closed ribbons on other circles is no labelling.
* Without surgery ribbons `(t; l)` is the class of the graph.
* The ribbons of `(t; l)` have their colours among those allowed on the graph and the labels.
* Transport: an isotopy between two representatives with their directed and labelled surgery
  ribbons carries the directions and labels of the first to those of the second, and the two
  give the same `(t; l)`.  Built example: a round surgery ribbon with a label and a direction,
  slid across the cube.
* The setting of the source: labels that are representations of a Hopf algebra.
-/

namespace RibbonGraphB

namespace LabelledSanity

open CategoryTheory MonoidalCategory Set FurtherNotions.CouponTurn

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {P L : Set C}

/-- The choice in the definition is harmless: `(t; l)` is the class of every ribbon diagram
whose figure is the union of the figure of the graph and of the figure of the surgery ribbons
with their directions and labels. -/
theorem labelled_eq_mk (R : ESRG.Rep P A B) (l : R.Labelling L) (E : Diagram A B)
    (hE : E.figure = R.graph.figure ⊔ l.link.figure) : R.labelled l = Quot.mk _ E :=
  Quot.sound (Relation.EqvGen.rel _ _ (Diagram.isotopic_of_figure_eq
    (hE.trans (Classical.indefiniteDescription
      (fun E : Diagram A B => E.figure = R.graph.figure ⊔ l.link.figure)
      (R.graph.exists_figure_eq_sup l.link l.2.1.2.1)).2.symm)))

/-- There is such a diagram: the surgery ribbons, with their directions and labels, can be
adjoined to the graph. -/
theorem exists_figure_eq (R : ESRG.Rep P A B) (l : R.Labelling L) :
    ∃ E : Diagram A B, E.figure = R.graph.figure ⊔ l.link.figure :=
  R.graph.exists_figure_eq_sup l.link l.2.1.2.1

/-- Real example. On the surgery unknot, whose graph is empty and whose one surgery ribbon is
the annulus on the circle of radius `1 / 4`, every label `X` of `L` and every direction `ε` can
be chosen: the annulus of colour `X` and direction `ε` is a labelling. -/
theorem exists_labelling_loop (hA : A.pts = ∅) (hB : B.pts = ∅) (R : ESRG.Rep P A B)
    (hg : R.graph = Diagram.void hA hB) (X₀ : C) (ε₀ : Bool)
    (hr : R.ribbons = (Diagram.loop Boundary.empty_pts Boundary.empty_pts X₀ ε₀ :
      Diagram (Boundary.empty : Boundary C) Boundary.empty).figure.bands)
    (X : C) (hX : X ∈ L) (ε : Bool) :
    ∃ l : R.Labelling L, l.link = Diagram.loop Boundary.empty_pts Boundary.empty_pts X ε := by
  refine ⟨⟨Diagram.loop Boundary.empty_pts Boundary.empty_pts X ε, ⟨rfl, ?_, ?_⟩,
    fun _ => hX⟩, rfl⟩
  · rw [hg, Diagram.void_support]
    exact empty_disjoint _
  · rw [hr]
    exact Diagram.bands_figure_loop_eq _ _ _ _ X X₀ ε ε₀

/-- Value. On the surgery unknot, for the label `X` and the direction `ε`, the labelled ribbon
graph `(t; l)` is the class of the annulus of colour `X` and direction `ε`. -/
theorem labelled_loop (hA : A.pts = ∅) (hB : B.pts = ∅) (R : ESRG.Rep P A B)
    (hg : R.graph = Diagram.void hA hB) (l : R.Labelling L) (X : C) (ε : Bool)
    (hl : l.link = Diagram.loop Boundary.empty_pts Boundary.empty_pts X ε) :
    R.labelled l = Quot.mk _ (Diagram.loop hA hB X ε) := by
  refine labelled_eq_mk R l _ ?_
  have e1 : R.graph.figure = ⊥ := by rw [hg, Diagram.void_figure]; rfl
  have e2 : l.link.figure = (Diagram.loop hA hB X ε : Diagram A B).figure := by rw [hl]; rfl
  rw [e1, e2, bot_sup_eq]

/-- The surgery ribbon is adjoined: on the surgery unknot `(t; l)` is not the class of the
empty diagram. -/
theorem labelled_loop_ne_void (hA : A.pts = ∅) (hB : B.pts = ∅) (R : ESRG.Rep P A B)
    (hg : R.graph = Diagram.void hA hB) (l : R.Labelling L) (X : C) (ε : Bool)
    (hl : l.link = Diagram.loop Boundary.empty_pts Boundary.empty_pts X ε) :
    R.labelled l ≠ Quot.mk _ (Diagram.void hA hB) := by
  rw [labelled_loop hA hB R hg l X ε hl]
  intro e
  have h := (Relation.EqvGen.is_equivalence _).eqvGen_iff.1 (Quot.eqvGen_exact e)
  have h2 : X ∈ range (Diagram.loop hA hB X ε : Diagram A B).colouring.ribbon :=
    ⟨(0 : Fin 1), rfl⟩
  rw [Diagram.Isomorphic.range_colouring_ribbon_eq h] at h2
  obtain ⟨r, -⟩ := h2
  exact r.elim0

/-- The labels are part of `(t; l)`: two different labels on the surgery unknot give different
labelled ribbon graphs, whatever the directions. -/
theorem labelled_loop_ne (hA : A.pts = ∅) (hB : B.pts = ∅) (R : ESRG.Rep P A B)
    (hg : R.graph = Diagram.void hA hB) (l l' : R.Labelling L) (X Y : C) (hXY : X ≠ Y)
    (ε ε' : Bool) (hl : l.link = Diagram.loop Boundary.empty_pts Boundary.empty_pts X ε)
    (hl' : l'.link = Diagram.loop Boundary.empty_pts Boundary.empty_pts Y ε') :
    R.labelled l ≠ R.labelled l' := by
  rw [labelled_loop hA hB R hg l X ε hl, labelled_loop hA hB R hg l' Y ε' hl']
  intro e
  have h := (Relation.EqvGen.is_equivalence _).eqvGen_iff.1 (Quot.eqvGen_exact e)
  have h2 : X ∈ range (Diagram.loop hA hB X ε : Diagram A B).colouring.ribbon :=
    ⟨(0 : Fin 1), rfl⟩
  rw [Diagram.Isomorphic.range_colouring_ribbon_eq h] at h2
  obtain ⟨r, hr⟩ := h2
  exact hXY hr.symm

/-- The chosen directions are part of the data. On the surgery unknot with the label `X`, the
two directions give the classes of the annulus labelled `X` with its two directions; the two
labellings have different figures, and so have these two annuli. -/
theorem labelled_loop_dir (hA : A.pts = ∅) (hB : B.pts = ∅) (R : ESRG.Rep P A B)
    (hg : R.graph = Diagram.void hA hB) (l l' : R.Labelling L) (X : C)
    (hl : l.link = Diagram.loop Boundary.empty_pts Boundary.empty_pts X true)
    (hl' : l'.link = Diagram.loop Boundary.empty_pts Boundary.empty_pts X false) :
    R.labelled l = Quot.mk _ (Diagram.loop hA hB X true) ∧
      R.labelled l' = Quot.mk _ (Diagram.loop hA hB X false) ∧
      l.link.figure ≠ l'.link.figure ∧
      (Diagram.loop hA hB X true : Diagram A B).figure ≠
        (Diagram.loop hA hB X false : Diagram A B).figure := by
  refine ⟨labelled_loop hA hB R hg l X true hl, labelled_loop hA hB R hg l' X false hl', ?_,
    Diagram.loop_figure_ne_of_dir hA hB X⟩
  rw [hl, hl']
  exact Diagram.loop_figure_ne_of_dir _ _ X

/-- Failing example. A colour outside `L` is no label: the annulus of a colour that is not in
`L` is not a labelling. -/
theorem not_exists_labelling_loop (R : ESRG.Rep P A B) (X : C) (hX : X ∉ L) (ε : Bool) :
    ¬ ∃ l : R.Labelling L, l.link = Diagram.loop Boundary.empty_pts Boundary.empty_pts X ε := by
  rintro ⟨l, hl⟩
  have hc : ∀ r, (Diagram.loop Boundary.empty_pts Boundary.empty_pts X ε :
      Diagram (Boundary.empty : Boundary C) Boundary.empty).colouring.ribbon r ∈ L :=
    hl ▸ l.2.2
  exact hX (hc (0 : Fin 1))

/-- Failing example. A labelling puts directions and labels on the surgery ribbons themselves:
without surgery ribbons, an annulus is not a labelling. -/
theorem not_exists_labelling_of_ribbons_empty (R : ESRG.Rep P A B) (h : R.ribbons = ∅)
    (X : C) (ε : Bool) :
    ¬ ∃ l : R.Labelling L, l.link = Diagram.loop Boundary.empty_pts Boundary.empty_pts X ε := by
  rintro ⟨l, hl⟩
  have hb : (Diagram.loop Boundary.empty_pts Boundary.empty_pts X ε :
      Diagram (Boundary.empty : Boundary C) Boundary.empty).figure.bands = ∅ :=
    (congrArg (fun Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty => Λ.figure.bands)
      hl).symm.trans (l.2.1.2.2.trans h)
  have hz : (Diagram.loopStrand 0, (1 : ℝ) • deriv Diagram.loopStrand 0,
      (1 : ℝ) • ((1, 0, 0) : ℝ × ℝ × ℝ) + (0 : ℝ) • deriv Diagram.loopStrand 0) ∈
      (Diagram.loop Boundary.empty_pts Boundary.empty_pts X ε :
        Diagram (Boundary.empty : Boundary C) Boundary.empty).figure.bands :=
    (Diagram.mem_bands_figure_loop _ _ X ε _).2 ⟨0, by simp, 1, one_ne_zero, 1, one_pos, 0, rfl⟩
  rw [hb] at hz
  exact hz

/-- Without surgery ribbons there is nothing to adjoin: `(t; l)` is the class of the graph. -/
theorem labelled_of_ribbons_empty (R : ESRG.Rep P A B) (h : R.ribbons = ∅)
    (l : R.Labelling L) : R.labelled l = Quot.mk _ R.graph := by
  refine labelled_eq_mk R l _ ?_
  rw [l.link.figure_eq_bot (l.2.1.2.2.trans h) l.2.1.1]
  exact (sup_bot_eq _).symm

/-- The colours of `(t; l)`: every ribbon of a ribbon diagram in the class `(t; l)` has its
colour in `P`, as the ribbons of the graph have, or in `L`, as the surgery ribbons have with
their labels. -/
theorem colour_mem_of_labelled_eq (R : ESRG.Rep P A B) (l : R.Labelling L)
    (E : Diagram A B) (hE : R.labelled l = Quot.mk _ E) (r : Fin E.graph.ribbons) :
    E.colouring.ribbon r ∈ P ∪ L := by
  obtain ⟨E₀, h₀⟩ := exists_figure_eq R l
  rw [labelled_eq_mk R l E₀ h₀] at hE
  have h := (Relation.EqvGen.is_equivalence _).eqvGen_iff.1 (Quot.eqvGen_exact hE)
  have hr : E.colouring.ribbon r ∈ range E₀.colouring.ribbon := by
    rw [Diagram.Isomorphic.range_colouring_ribbon_eq h]
    exact mem_range_self r
  rw [E₀.range_colouring_ribbon, h₀] at hr
  obtain ⟨w, hw | hw, hwr⟩ := hr
  · have hm : w.2.2.2 ∈ range R.graph.colouring.ribbon := by
      rw [R.graph.range_colouring_ribbon]
      exact ⟨w, hw, rfl⟩
    obtain ⟨r', hr'⟩ := hm
    have hw' : w.2.2.2 = E.colouring.ribbon r := hwr
    rw [← hw', ← hr']
    exact Or.inl (R.colour_mem r')
  · have hm : w.2.2.2 ∈ range l.link.colouring.ribbon := by
      rw [l.link.range_colouring_ribbon]
      exact ⟨w, hw, rfl⟩
    obtain ⟨r', hr'⟩ := hm
    have hw' : w.2.2.2 = E.colouring.ribbon r := hwr
    rw [← hw', ← hr']
    exact Or.inr (l.2.2 r')

/-- Only labels occur on the surgery ribbons: when the graph is empty, every ribbon of a ribbon
diagram in the class `(t; l)` has its colour in `L`. -/
theorem colour_mem_of_labelled_void (hA : A.pts = ∅) (hB : B.pts = ∅) (R : ESRG.Rep P A B)
    (hg : R.graph = Diagram.void hA hB) (l : R.Labelling L) (E : Diagram A B)
    (hE : R.labelled l = Quot.mk _ E) (r : Fin E.graph.ribbons) :
    E.colouring.ribbon r ∈ L := by
  obtain ⟨E₀, h₀⟩ := exists_figure_eq R l
  rw [labelled_eq_mk R l E₀ h₀] at hE
  have h := (Relation.EqvGen.is_equivalence _).eqvGen_iff.1 (Quot.eqvGen_exact hE)
  have hr : E.colouring.ribbon r ∈ range E₀.colouring.ribbon := by
    rw [Diagram.Isomorphic.range_colouring_ribbon_eq h]
    exact mem_range_self r
  have e1 : R.graph.figure = ⊥ := by rw [hg, Diagram.void_figure]; rfl
  rw [E₀.range_colouring_ribbon, h₀, e1, bot_sup_eq, ← Diagram.range_colouring_ribbon] at hr
  obtain ⟨r', hr'⟩ := hr
  rw [← hr']
  exact l.2.2 r'

/-- Failing example. A colour outside `L` is no label: when the graph is empty, the class of the
annulus of a colour that is not in `L` is not `(t; l)`, whatever directions and labels `l` are
chosen on the surgery ribbons. -/
theorem labelled_ne_loop_of_notMem (hA : A.pts = ∅) (hB : B.pts = ∅) (R : ESRG.Rep P A B)
    (hg : R.graph = Diagram.void hA hB) (l : R.Labelling L) (X : C) (hX : X ∉ L) (ε : Bool) :
    R.labelled l ≠ Quot.mk _ (Diagram.loop hA hB X ε) := fun e =>
  hX (colour_mem_of_labelled_void hA hB R hg l _ e (0 : Fin 1))

/-- Real example, built with nothing assumed. For a label `X` of `L` and a direction `ε`, the
surgery unknot has the labelling that puts `X` and `ε` on its surgery ribbon, and its labelled
ribbon graph `(t; l)` is the class of the annulus of colour `X` and direction `ε`. -/
theorem exists_labelled_loop (hA : A.pts = ∅) (hB : B.pts = ∅) (P : Set C) (X : C) (hX : X ∈ L)
    (ε : Bool) :
    ∃ (R : ESRG.Rep P A B) (l : R.Labelling L), R.graph = Diagram.void hA hB ∧
      l.link = Diagram.loop Boundary.empty_pts Boundary.empty_pts X ε ∧
      R.labelled l = Quot.mk _ (Diagram.loop hA hB X ε) := by
  have hd : Disjoint (Diagram.void hA hB : Diagram A B).support
      (Diagram.loop Boundary.empty_pts Boundary.empty_pts X ε :
        Diagram (Boundary.empty : Boundary C) Boundary.empty).support := by
    rw [Diagram.void_support]
    exact empty_disjoint _
  let R : ESRG.Rep P A B := ⟨(Diagram.void hA hB, _), fun r => r.elim0,
    Diagram.loop Boundary.empty_pts Boundary.empty_pts X ε, rfl, hd, rfl⟩
  obtain ⟨l, hl⟩ := exists_labelling_loop hA hB R rfl X ε rfl X hX ε
  exact ⟨R, l, rfl, hl, labelled_loop hA hB R rfl l X ε hl⟩

/-- Transport along several isotopies in succession: if the ribbon diagram formed by one
representative with its directed and labelled surgery ribbons is isomorphic to the one formed
by another, the two representatives have the same labelled ribbon graph. -/
theorem labelled_eq_of_isomorphic (R R' : ESRG.Rep P A B) (l : R.Labelling L)
    (l' : R'.Labelling L) (E E' : Diagram A B) (hE : E.figure = R.graph.figure ⊔ l.link.figure)
    (hE' : E'.figure = R'.graph.figure ⊔ l'.link.figure) (h : E.Isomorphic E') :
    R.labelled l = R'.labelled l' := by
  rw [labelled_eq_mk R l E hE, labelled_eq_mk R' l' E' hE']
  exact Quot.sound h

/-- Transport along an isotopy. Let the deformation `H` be an isotopy of ribbon diagrams from the
graph of `R` with the closed ribbons of `l` adjoined to the graph of `R'` with the closed
ribbons of `l'` adjoined, which carries the graph of `R` onto the graph of `R'`, up to the
parameters of the coupons. Then `H` is an
isotopy from `R` to `R'`, so that both represent the same extended surgered ribbon graph; the
directions and labels of `l'` are those of `l` carried by `H`; and the two labelled ribbon
graphs are equal. -/
theorem labelled_eq_of_isIsotopy (R R' : ESRG.Rep P A B) (l : R.Labelling L)
    (l' : R'.Labelling L) (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (E E' : Diagram A B)
    (hE : E.figure = R.graph.figure ⊔ l.link.figure)
    (hE' : E'.figure = R'.graph.figure ⊔ l'.link.figure) (hH : E.IsIsotopy H E')
    (hg : forgetParameters R'.graph.figure = forgetParameters (R.graph.figure.map (H 1))) :
    R.IsIsotopy H R' ∧ @Eq (ESRG P A B) (Quot.mk _ R) (Quot.mk _ R') ∧
      l'.link.figure = l.link.figure.map (H 1) ∧ R.labelled l = R'.labelled l' := by
  have hiso : R.IsIsotopy H R' := ⟨l.link, l'.link, E, E', l.2.1, l'.2.1, hE, hE', hH, hg⟩
  refine ⟨hiso, ESRG.Rep.esrg_eq_iff.2 (Relation.EqvGen.rel _ _ (.inl ⟨H, hiso⟩)),
    ESRG.Rep.figure_link_eq l.2.1 l'.2.1 hE hE' hH hg, ?_⟩
  rw [labelled_eq_mk R l E hE, labelled_eq_mk R' l' E' hE']
  exact Quot.sound (Relation.EqvGen.rel _ _ (.inl ⟨H, hH⟩))

/-- Real example of transport, built with nothing assumed. The empty ribbon graph with the round
surgery ribbon of radius `1 / 16` and framing number `k` around `(1 / 8, 1 / 2, 1 / 2)`, and
with the same ribbon around `(7 / 8, 1 / 2, 1 / 2)`, are two representatives of one extended
surgered ribbon graph. A label `X` of `L` and a direction `ε` on the first ribbon are carried
by the translation by `(3 / 4, 0, 0)` to a direction and a label on the second ribbon, and the
two labelled ribbon graphs `(t; l)` are equal. -/
theorem exists_labelled_round_left_right (hA : A.pts = ∅) (hB : B.pts = ∅) (P : Set C) (X : C)
    (hX : X ∈ L) (ε : Bool) (k : ℤ) :
    ∃ (R R' : ESRG.Rep P A B) (l : R.Labelling L) (l' : R'.Labelling L),
      R.graph = Diagram.void hA hB ∧ R'.graph = Diagram.void hA hB ∧
      R.ribbons =
        roundBand (((1 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16) k ∧
      R'.ribbons =
        roundBand (((7 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16) k ∧
      (∀ r, l.link.colouring.ribbon r = X) ∧ (∀ r, l.link.graph.dir r = ε) ∧
      l'.link.figure =
        l.link.figure.map (fun p => p + (((3 / 4 : ℝ), (0 : ℝ), (0 : ℝ)) : ℝ × ℝ × ℝ)) ∧
      @Eq (ESRG P A B) (Quot.mk _ R) (Quot.mk _ R') ∧ R.labelled l = R'.labelled l' := by
  have hρ : (0 : ℝ) < 1 / 16 := by norm_num
  have hd : ∀ Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      Disjoint (Diagram.void hA hB : Diagram A B).support Λ.support := fun Λ => by
    rw [Diagram.void_support]
    exact empty_disjoint _
  let Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty :=
    Diagram.twistLoop Boundary.empty_pts Boundary.empty_pts _ hρ
      ESRG.Rep.closedBall_left_subset k X ε
  let Λ' : Diagram (Boundary.empty : Boundary C) Boundary.empty :=
    Diagram.twistLoop Boundary.empty_pts Boundary.empty_pts _ hρ
      ESRG.Rep.closedBall_right_subset k X ε
  let R : ESRG.Rep P A B :=
    ⟨(Diagram.void hA hB, Λ.figure.bands), fun r => r.elim0, Λ, rfl, hd Λ, rfl⟩
  let R' : ESRG.Rep P A B :=
    ⟨(Diagram.void hA hB, Λ'.figure.bands), fun r => r.elim0, Λ', rfl, hd Λ', rfl⟩
  let l : R.Labelling L := ⟨Λ, ⟨rfl, hd Λ, rfl⟩, fun _ => hX⟩
  let l' : R'.Labelling L := ⟨Λ', ⟨rfl, hd Λ', rfl⟩, fun _ => hX⟩
  obtain ⟨H, hΓ, hH⟩ := (Diagram.void hA hB : Diagram A B).exists_isIsotopy_round_left_right
    fun p hp => by
      rw [Diagram.void_support] at hp
      exact absurd hp (notMem_empty p)
  obtain ⟨E, hE⟩ := exists_figure_eq R l
  obtain ⟨E', hE'⟩ := exists_figure_eq R' l'
  have h := labelled_eq_of_isIsotopy R R' l l' H E E' hE hE' (hH k X ε E E' hE hE')
    (congrArg _ hΓ.symm)
  exact ⟨R, R', l, l', rfl, rfl, Diagram.bands_figure_twistLoop _ _ _ hρ _ k X ε,
    Diagram.bands_figure_twistLoop _ _ _ hρ _ k X ε, fun _ => rfl, fun _ => rfl,
    (Diagram.figure_twistLoop_map_add Boundary.empty_pts Boundary.empty_pts _ _ hρ
      ESRG.Rep.closedBall_left_subset ESRG.Rep.closedBall_right_subset k X ε (3 / 4)
      (by norm_num)).symm, h.2.1, h.2.2.2⟩

/-- The setting of the source. For a Hopf algebra `U` over a field, a set `L` of
finite-dimensional representations of `U` and any set `P` of them as the colours allowed on the
graph, every member `X` of `L` can be chosen as label of the surgery unknot, with either
direction, and then `(t; l)` is the class of the annulus labelled `X`. -/
theorem labelled_loop_rep {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]
    (L P : Set (Hopf.FDRep k U)) {A B : Boundary (Hopf.FDRep k U)} (hA : A.pts = ∅)
    (hB : B.pts = ∅) :
    ∀ X ∈ L, ∀ ε : Bool, ∃ (R : ESRG.Rep P A B) (l : R.Labelling L),
      R.graph = Diagram.void hA hB ∧
      l.link = Diagram.loop Boundary.empty_pts Boundary.empty_pts X ε ∧
      R.labelled l = Quot.mk _ (Diagram.loop hA hB X ε) :=
  fun X hX ε => exists_labelled_loop hA hB P X hX ε

end LabelledSanity

end RibbonGraphB
