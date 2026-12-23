import Canon.PlanarAlgebra.AnnularTL.Compose
import Canon.PlanarAlgebra.AnnularTL.Diagram.Sanity
import Canon.PlanarAlgebra.AnnularTL.Witnesses.Turnbacks
import Canon.Lemmas.PlanarAlgebra.Annular.Winding.Laws
import Canon.Lemmas.PlanarAlgebra.Annular.Shading.Closure
import Canon.Lemmas.PlanarAlgebra.Annular.Structure.Elementary
import Canon.Lemmas.PlanarAlgebra.Annular.Structure.Finite

/-!
# Tests of the composition of annular diagrams

Gluing a cup to a cap gives a circle bounding a disc, or one around the hole when the cap is
turned by one point; a circle may run through more middle points; rotations add; composition is associative with the radial diagrams as
identities and is reversed by the reflection. A composite has no more through strings than
either factor, and Jones's tangles `ε_i` and `F_i` satisfy their relations, and the products `F_i ⋯ F_{i±k}` Jones's Remark.
-/

namespace AnnularTL.ComposeSanity

open Sum DiagramSanity Gluing

/-- A cup and the same cap bound a disc: one circle is erased and no curve is left. -/
theorem circle_bounds_disc :
    cup.adjoint.circles cup = 1 ∧ (cup.adjoint.comp cup).loops = 0 := by decide

/-- A diagram with the short arc from `0` to `1` and its reflection close up to one circle, which
is counted once, although it passes two points of the middle circle. -/
theorem one_circle_of_short_arc :
    ∀ D : Diagram 0 2, D.arc (inr (0, 0)) = inr (0, 1) → D.adjoint.circles D = 1 := by
  intro D h
  have h₁ : D.arc (inr (0, 1)) = inr (0, 0) := by rw [← h, D.arc_arc]
  have e : D = { cup with loops := D.loops, loops_eq_zero := fun x => x.2.elim0 } := by
    ext1
    · funext x
      rcases x with x | ⟨q, i⟩; · exact x.2.elim0
      have t := D.arc_translate q (inr (0, i))
      fin_cases i
      · simpa [Boundary.translate, Point.translate, h, cup] using t
      · simpa [Boundary.translate, Point.translate, h₁, cup] using t
    · rfl
  rw [e]
  exact circle_bounds_disc.1

/-- The cap turned by one point closes the cup to a curve around the hole. -/
theorem circle_around_hole :
    (cup.adjoint.shiftInner 1).circles cup = 0 ∧
      ((cup.adjoint.shiftInner 1).comp cup).loops = 1 := by decide

/-- Two diagrams without closed curves may compose, with nothing erased, to a curve around the
hole. -/
theorem exists_circle_around_hole :
    ∃ (D : Diagram 0 2) (E : Diagram 2 0),
      D.loops = 0 ∧ E.loops = 0 ∧ E.circles D = 0 ∧ (E.comp D).loops = 1 :=
  ⟨cup, cup.adjoint.shiftInner 1, rfl, rfl, circle_around_hole.1, circle_around_hole.2⟩

/-- The cap turned by two points bounds a disc again. -/
theorem circle_after_turn :
    (cup.adjoint.shiftInner 2).circles cup = 1 ∧
      ((cup.adjoint.shiftInner 2).comp cup).loops = 0 := by decide

/-- The closed curves of the factors remain. -/
theorem loops_concentric (e f : ℕ) :
    ((Diagram.concentric e).comp (Diagram.concentric f)).loops = f + e ∧
      (Diagram.concentric e).circles (Diagram.concentric f) = 0 := by
  simp [Diagram.comp, Diagram.circles, Diagram.concentric, Gluing.essentialCircles,
    Gluing.contractibleCircles]

/-- A cap followed by a cup: the inner points are joined and so are the outer ones, with no
closed curve. -/
theorem cup_comp_cap :
    (cup.comp cup.adjoint).arc (inl (0, 0)) = inl (0, 1) ∧
      (cup.comp cup.adjoint).arc (inr (0, 1)) = inr (0, 0) ∧
      cup.circles cup.adjoint = 0 ∧ (cup.comp cup.adjoint).loops = 0 := by decide

/-- In `E ∘ D` the diagram `D` is the inner one. -/
theorem comp_order :
    (cup.comp (cup.adjoint.shiftInner 1)).arc (inl (0, 1)) = inl (1, 0) ∧
      (cup.comp (cup.adjoint.shiftInner 1)).arc (inr (0, 1)) = inr (0, 0) ∧
      (cup.comp (cup.adjoint.shiftInner 1)).arc (inr (0, 0)) = inr (0, 1) := by decide

/-- Rotations add, and carry into the next period. -/
theorem rotation_comp :
    ((Diagram.rotation 4 1).comp (Diagram.rotation 4 2)).arc (inl (0, 0)) = inr (0, 3) ∧
      ((Diagram.rotation 4 3).comp (Diagram.rotation 4 2)).arc (inl (0, 1)) = inr (1, 2) ∧
      ((Diagram.rotation 4 1).comp (Diagram.rotation 4 2)).arc (inr (0, 0)) = inl (-1, 1) := by
  decide

/-- A rotation follows the arcs of the turnbacks before it: the outer arcs move, the inner ones
stay. -/
theorem rotation_comp_turnbacks :
    ((Diagram.rotation 4 1).comp (Witnesses.turnbacks 1 2 0)).arc (inr (0, 1)) = inr (0, 2) ∧
      ((Diagram.rotation 4 1).comp (Witnesses.turnbacks 1 2 0)).arc (inl (0, 0)) =
        inl (0, 1) ∧
      ((Diagram.rotation 4 1).comp (Witnesses.turnbacks 1 2 0)).arc (inr (0, 3)) =
        inr (1, 0) := by
  decide

/-- Two pairs of turnbacks meet in two circles, or in one when the upper pair is turned. -/
theorem two_circles :
    (Witnesses.turnbacks 2 0 0).circles (Witnesses.turnbacks 0 2 0) = 2 ∧
      ((Witnesses.turnbacks 2 0 0).shiftInner 1).circles (Witnesses.turnbacks 0 2 0) = 0 ∧
      (((Witnesses.turnbacks 2 0 0).shiftInner 1).comp
        (Witnesses.turnbacks 0 2 0)).loops = 1 := by
  decide

/-- The radial diagrams are identities and create no circles. -/
theorem id_laws {n p : ℕ} (D : Diagram n p) :
    (Diagram.id p).comp D = D ∧ D.comp (Diagram.id n) = D ∧
      (Diagram.id p).circles D = 0 ∧ D.circles (Diagram.id n) = 0 :=
  ⟨Diagram.id_comp D, Diagram.comp_id D, Diagram.circles_id_left D, Diagram.circles_id_right D⟩

/-- Composition is associative, the numbers of erased circles agreeing. -/
theorem assoc {n p s q : ℕ} (F : Diagram s q) (E : Diagram p s) (D : Diagram n p) :
    (F.comp E).comp D = F.comp (E.comp D) ∧
      E.circles D + F.circles (E.comp D) = F.circles E + (F.comp E).circles D :=
  ⟨Diagram.comp_assoc F E D, Diagram.circles_assoc F E D⟩

/-- The reflection reverses composites. -/
theorem adjoint_comp {n p s : ℕ} (E : Diagram p s) (D : Diagram n p) :
    (E.comp D).adjoint = D.adjoint.comp E.adjoint ∧
      D.adjoint.circles E.adjoint = E.circles D :=
  ⟨Diagram.adjoint_comp E D, Diagram.circles_adjoint E D⟩

/-- Composition descends to Jones's diagrams, taken up to whole turns of either circle: turned
factors give a turned composite and erase as many circles. -/
theorem comp_up_to_twists {n p s : ℕ} (E : Diagram p s) (D : Diagram n p) (a b : ℤ) :
    (E.comp D).LooselyEquivalent ((E.twist a).comp (D.twist b)) ∧
      (E.twist a).circles (D.twist b) = E.circles D :=
  Diagram.LooselyEquivalent.comp ⟨a, rfl⟩ ⟨b, rfl⟩

/-- So the product is well defined on the classes up to whole turns. -/
theorem comp_classes {n p s : ℕ} {E E' : Diagram p s} {D D' : Diagram n p}
    (hE : E.LooselyEquivalent E') (hD : D.LooselyEquivalent D') :
    (E.comp D).LooselyEquivalent (E'.comp D') ∧ E'.circles D' = E.circles D :=
  Diagram.LooselyEquivalent.comp hE hD

/-- Up to whole turns there are finitely many diagrams with given points and a bounded number of
curves around the hole, so that only those curves make the algebras infinite. -/
theorem finite_classes (n p L : ℕ) :
    ∃ S : Set (Diagram n p), S.Finite ∧
      ∀ D : Diagram n p, D.loops ≤ L → ∃ D' ∈ S, D.LooselyEquivalent D' := by
  refine ⟨_, Diagram.finite_bounded n p L, fun D hD => ?_⟩
  obtain ⟨c, hc⟩ := D.exists_twist_bounded
  exact ⟨D.twist c, ⟨hc, hD⟩, c, rfl⟩

/-- `k` turns by two of `2k` points are a whole turn, the radial diagram up to twists: gluing two
turns of a circle with four points gives the identity of the category. -/
theorem rho_squared :
    ((Diagram.rotation 4 2).comp (Diagram.rotation 4 2)).LooselyEquivalent (Diagram.id 4) ∧
      (Diagram.rotation 4 2).comp (Diagram.rotation 4 2) ≠ Diagram.id 4 := by
  refine ⟨?_, fun h => ?_⟩
  · rw [(Diagram.rotation_comp_rotation 2 2).1, ← Diagram.rotation_zero (n := 4)]
    exact Diagram.rotation_looselyEquivalent (by decide)
  · have := congrArg (fun D : Diagram 4 4 => D.arc (inl (0, 0))) h
    revert this
    decide

/-- The objects `±` are respected: glued shaded diagrams are shaded, and one curve around the hole
after another leads from an empty circle back to the one of the same shading, as two curves. -/
theorem comp_shaded :
    (∀ (x y z : ShadedObj) (E : ShadedDiagram y z) (D : ShadedDiagram x y),
      Diagram.IsShaded x z (E.1.comp D.1)) ∧
    ∀ s : Bool,
      (ShadedDiagram.singleLoop (!s)).1.comp (ShadedDiagram.singleLoop s).1 =
          (ShadedDiagram.doubleLoop s).1 ∧
        Diagram.IsShaded (.empty s) (.empty !!s)
          ((ShadedDiagram.singleLoop (!s)).1.comp (ShadedDiagram.singleLoop s).1) :=
  ⟨fun _ _ _ E D => E.2.comp D.2, fun s =>
    ⟨(Diagram.concentric_comp_concentric 1 1).1,
      (ShadedDiagram.singleLoop (!s)).2.comp (ShadedDiagram.singleLoop s).2⟩⟩

/-- A curve through both annuli with no turn back at the middle circle runs straight on. -/
theorem comp_arc_direct {n p s : ℕ} (E : Diagram p s) (D : Diagram n p) {a : Point n}
    {v : Point p} {t : Point s} (hD : D.arc (inl a) = inr v) (hE : E.arc (inl v) = inr t) :
    (E.comp D).arc (inl a) = inr t := by
  have hp : 0 < p := Fin.pos v.2
  obtain ⟨k, hk⟩ : ∃ k, 2 * p = k + 1 := ⟨2 * p - 1, by omega⟩
  simp only [Diagram.comp, Gluing.arc, Gluing.start, hD, hk]
  rw [show Gluing.walk E D (k + 1) (inr (v, true)) = Gluing.walk E D k (inl (inr t)) by
    simp [Gluing.walk, Gluing.step, hE], Gluing.walk_inl]
  rfl

/-- Two nested turnbacks on four points: `0` is joined to `3` and `1` to `2`. -/
def nested : Diagram 0 4 where
  arc := Sum.elim (fun x => x.2.elim0) fun x => inr (x.1, Fin.rev x.2)
  arc_arc x := by
    rcases x with x | x
    · exact x.2.elim0
    · simp
  arc_ne x := by
    rcases x with x | ⟨q, i⟩; · exact x.2.elim0
    fin_cases i <;> simp [Fin.rev, Fin.ext_iff]
  arc_translate c x := by
    rcases x with x | x
    · exact x.2.elim0
    · rfl
  noncrossing x y h₁ h₂ h₃ := by
    rcases x with x | ⟨q, i⟩; · exact x.2.elim0
    rcases y with y | ⟨r, j⟩; · exact y.2.elim0
    simp [Boundary.Before, Point.pos, Fin.val_rev] at h₁ h₂ h₃
    have hi := i.isLt
    have hj := j.isLt
    omega
  loops := 0
  loops_eq_zero x := x.2.elim0

/-- Nested turnbacks glued to their reflection bound two discs; with the reflection turned by two
points the same gluing gives two curves around the hole, both kept. -/
theorem two_essential_circles :
    nested.adjoint.circles nested = 2 ∧ (nested.adjoint.comp nested).loops = 0 ∧
      (nested.adjoint.shiftInner 2).circles nested = 0 ∧
      ((nested.adjoint.shiftInner 2).comp nested).loops = 2 := by
  decide

/-- A single gluing may create two curves around the hole: there are diagrams without closed curves whose composite has two. -/
theorem exists_two_circles_around_hole :
    ∃ (D : Diagram 0 4) (E : Diagram 4 0),
      D.loops = 0 ∧ E.loops = 0 ∧ E.circles D = 0 ∧ (E.comp D).loops = 2 :=
  ⟨nested, nested.adjoint.shiftInner 2, rfl, rfl, two_essential_circles.2.2.1,
    two_essential_circles.2.2.2⟩

/-- Nested turnbacks glued to neighbouring ones bound one disc: the circle runs through all four
middle points and is counted once. -/
theorem one_circle_of_four_points :
    ∀ (D : Diagram 0 4) (E : Diagram 4 0),
      D.arc (inr (0, 0)) = inr (0, 3) → D.arc (inr (0, 1)) = inr (0, 2) →
      E.arc (inl (0, 0)) = inl (0, 1) → E.arc (inl (0, 2)) = inl (0, 3) →
      E.circles D = 1 := by
  intro D E h₀ h₁ k₀ k₂
  have h₃ : D.arc (inr (0, 3)) = inr (0, 0) := by rw [← h₀, D.arc_arc]
  have h₂ : D.arc (inr (0, 2)) = inr (0, 1) := by rw [← h₁, D.arc_arc]
  have k₁ : E.arc (inl (0, 1)) = inl (0, 0) := by rw [← k₀, E.arc_arc]
  have k₃ : E.arc (inl (0, 3)) = inl (0, 2) := by rw [← k₂, E.arc_arc]
  have eD : D.arc = nested.arc := funext fun x => by
    rcases x with x | ⟨q, i⟩; · exact x.2.elim0
    have t := D.arc_translate q (inr (0, i))
    fin_cases i <;>
      simpa [Boundary.translate, Point.translate, h₀, h₁, h₂, h₃, nested] using t
  have eE : E.arc = (Witnesses.turnbacks 2 0 0).arc := funext fun x => by
    rcases x with ⟨q, i⟩ | x; swap; · exact x.2.elim0
    have t := E.arc_translate q (inl (0, i))
    fin_cases i <;>
      simpa [Boundary.translate, Point.translate, k₀, k₁, k₂, k₃, Witnesses.turnbacks,
        Witnesses.flipPoint] using t
  rw [show D = { nested with loops := D.loops, loops_eq_zero := fun x => x.2.elim0 } from
      Diagram.ext eD rfl,
    show E = { Witnesses.turnbacks 2 0 0 with
      loops := E.loops, loops_eq_zero := fun _ h => by simp [Witnesses.turnbacks] at h } from
      Diagram.ext eE rfl]
  show (Witnesses.turnbacks 2 0 0).circles nested = 1
  decide

variable {n p s : ℕ}

/-- If every inner point of the outer factor has a through string, nothing is erased. -/
theorem circles_eq_zero_of_through (E : Diagram p s) (D : Diagram n p)
    (h : ∀ x, (E.arc (inl x)).isRight) : E.circles D = 0 := by
  show contractibleCircles E D = 0
  refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ hi => ?_)
  obtain ⟨y, hy⟩ := Sum.isRight_iff.1 (h (0, i))
  obtain ⟨m, hm⟩ : ∃ m, 2 * p = m + 1 := ⟨2 * p - 1, by have := i.pos; omega⟩
  have h1 := hi.1
  simp [IsClosedAt, hm, walk_succ', step, hy, walk_inl] at h1

/-- As many curves cross a diagram seen from outside as from inside. -/
theorem throughCount_adjoint_le (D : Diagram n p) :
    D.throughCount ≤ D.adjoint.throughCount := by
  classical
  choose b hb using fun i : {i : Fin n // (D.arc (inl (0, i))).isRight} => Sum.isRight_iff.1 i.2
  have hkey : ∀ i, D.arc (inr (0, (b i).2)) = inl (-(b i).1, i.1) := by
    intro i
    have h1 := congrArg D.arc (hb i)
    rw [D.arc_arc] at h1
    have h2 := D.arc_translate (-(b i).1) (inr (b i))
    rw [← h1] at h2
    simpa [Boundary.translate, Point.translate] using h2
  have hinj : Function.Injective fun i => (b i).2 := fun i j he => by
    have h : D.arc (inr (0, (b i).2)) = D.arc (inr (0, (b j).2)) := by rw [show (b i).2 = (b j).2 from he]
    rw [hkey, hkey] at h
    exact Subtype.ext (congrArg Prod.snd (Sum.inl_injective h))
  unfold Diagram.throughCount
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_le_of_injective
    (fun i => (⟨(b i).2, by show ((D.arc (inr (0, (b i).2))).swap).isRight; rw [hkey]; rfl⟩ :
      {j : Fin p // (D.adjoint.arc (inl (0, j))).isRight}))
    fun i j he => hinj (congrArg Subtype.val he)

theorem throughCount_adjoint (D : Diagram n p) : D.adjoint.throughCount = D.throughCount :=
  le_antisymm ((throughCount_adjoint_le D.adjoint).trans_eq
      (by rw [Diagram.adjoint_adjoint])) (throughCount_adjoint_le D)

/-- The ideal property: a composite has no more through strings than either factor. -/
theorem throughCount_comp_le :
    ∀ (n p s : ℕ) (E : Diagram p s) (D : Diagram n p),
      (E.comp D).throughCount ≤ D.throughCount ∧ (E.comp D).throughCount ≤ E.throughCount := by
  have h : ∀ {n p s : ℕ} (E : Diagram p s) (D : Diagram n p),
      (E.comp D).throughCount ≤ D.throughCount := by
    intro n p s E D
    refine Finset.card_le_card fun i hi => ?_
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, ?_⟩
    rcases hD : D.arc (inl (0, i)) with b | v
    · have : (E.comp D).arc (inl (0, i)) = inl b :=
        (eq_arc_of_walk (k := 0) (by simp [start, hD, walk_zero])).symm
      rw [this] at hi
      exact absurd hi.2 nofun
    · rfl
  intro n p s E D
  refine ⟨h E D, ?_⟩
  rw [← throughCount_adjoint (E.comp D), Diagram.adjoint_comp E D, ← throughCount_adjoint E]
  exact h _ _

/-- `ε₁` followed by its reflection erases one circle and leaves the radial diagram. -/
theorem eps_comp_adjoint (n : ℕ) :
    (eps n).circles (eps n).adjoint = 1 ∧ (eps n).comp (eps n).adjoint = Diagram.id n := by
  have hs : ∀ (q : ℤ) (r : Fin (n + 2)) (hr : r.val < 2) (m : ℕ) ,
      walk (eps n) (eps n).adjoint m (inr ((q, r), true)) = inr ((q, r), true) ∨
        walk (eps n) (eps n).adjoint m (inr ((q, r), true)) =
          inr ((q, ⟨1 - r.val, by omega⟩), false) := by
    intro q r hr m
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rw [walk_succ]
      rcases ih with e | e <;> rw [e]
      · exact Or.inr (by simp [step, eps, show ¬ 2 ≤ r.val by omega])
      · exact Or.inl (by simp [step, Diagram.adjoint, eps, show ¬ 2 ≤ 1 - r.val by omega,
          show 1 - (1 - r.val) = r.val by omega])
  have hret : ∀ r : Fin (n + 2), r.val < 2 →
      walk (eps n) (eps n).adjoint 2 (inr ((0, r), true)) = inr ((0, r), true) := fun r hr => by
    simp [walk_succ', walk_zero, step, Diagram.adjoint, eps, show ¬ 2 ≤ r.val by omega,
      show ¬ 2 ≤ 1 - r.val by omega, show 1 - (1 - r.val) = r.val by omega]
  have hclosed : ∀ i, IsClosedAt (eps n) (eps n).adjoint i → i.val < 2 := by
    intro i h
    by_contra hr
    simp [IsClosedAt, show 2 * (n + 2) = 2 * n + 3 + 1 by ring, walk_succ', step, eps,
      show 2 ≤ i.val by omega, walk_inl] at h
  constructor
  · show contractibleCircles (eps n) (eps n).adjoint = 1
    refine Finset.card_eq_one.2 ⟨0, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hc, -, hf⟩
      have hi := hclosed i hc
      have h1 := hf ⟨1, by omega⟩
      have e : step (eps n) (eps n).adjoint ((0, i), true) = inr ((0, ⟨1 - i.val, by omega⟩), false) := by
        simp [step, eps, show ¬ 2 ≤ i.val by omega]
      rw [show ((⟨1, by omega⟩ : Fin (2 * (n + 2))) : ℕ) = 0 + 1 from rfl, walk_succ', e, walk_zero] at h1
      have h2 : i.val ≤ 1 - i.val := h1
      exact Fin.ext (show i.val = 0 by omega)
    · rintro rfl
      refine ⟨?_, ⟨⟨1, by omega⟩, hret 0 (by simp)⟩, fun m => ?_⟩
      · unfold IsClosedAt
        rcases hs 0 0 (by simp) (2 * (n + 2)) with e | e <;> rw [e] <;> rfl
      · rcases hs 0 0 (by simp) m with e | e <;> rw [e] <;> simp
  · refine Diagram.ext (funext fun x => ?_) ?_
    · rcases x with ⟨q, r⟩ | ⟨q, r⟩
      · refine (eq_arc_of_walk (k := 1) ?_).symm
        simp [start, walk_succ', walk_zero, step, Diagram.adjoint, eps, Diagram.id]
      · refine (eq_arc_of_walk (k := 1) ?_).symm
        simp [start, walk_succ', walk_zero, step, Diagram.adjoint, eps, Diagram.id]
    · show 0 + 0 + essentialCircles (eps n) (eps n).adjoint = 0
      rw [zero_add, zero_add]
      exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ hi =>
        hi.2.1 ⟨⟨1, by omega⟩, hret i (hclosed i hi.1)⟩)

/-- The reflection of `ε₁` followed by it is the tangle with two turnbacks, nothing being
erased. -/
theorem adjoint_comp_eps (n : ℕ) :
    (eps n).adjoint.circles (eps n) = 0 ∧ (eps n).adjoint.comp (eps n) = twoTurnbacks n := by
  have hth : ∀ x, ((eps n).adjoint.arc (inl x)).isRight := fun x => by simp [Diagram.adjoint, eps]
  refine ⟨circles_eq_zero_of_through _ _ hth, Diagram.ext (funext fun x => ?_) ?_⟩
  · rcases x with ⟨q, r⟩ | ⟨q, r⟩ <;> by_cases h : 2 ≤ r.val
    · refine (eq_arc_of_walk (k := 1) ?_).symm
      simp [start, walk_succ', walk_zero, step, Diagram.adjoint, eps, twoTurnbacks, h,
        show r.val - 2 + 2 = r.val by omega]
    · refine (eq_arc_of_walk (k := 0) ?_).symm
      simp [start, walk_zero, eps, twoTurnbacks, h,
        Nat.mod_eq_of_lt (show 1 - r.val < n + 2 by omega)]
    · refine (eq_arc_of_walk (k := 1) ?_).symm
      simp [start, walk_succ', walk_zero, step, Diagram.adjoint, eps, twoTurnbacks, h,
        show r.val - 2 + 2 = r.val by omega]
    · refine (eq_arc_of_walk (k := 0) ?_).symm
      simp [start, walk_zero, Diagram.adjoint, eps, twoTurnbacks, h,
        Nat.mod_eq_of_lt (show 1 - r.val < n + 2 by omega)]
  · show 0 + 0 + essentialCircles (eps n).adjoint (eps n) = 0
    rw [zero_add, zero_add]
    exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ hi => by
      have h1 := hi.1
      obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by have := i.pos; omega⟩
      simp [IsClosedAt, hm, walk_succ', step, Diagram.adjoint, eps, walk_inl] at h1)

/-- `ε_i`: `ε₁` turned to join the inner points `i` and `i + 1`. -/
def epsAt (n : ℕ) (i : ℤ) : Diagram (n + 2) n :=
  (eps n).shiftInner (-i)

/-- Jones's tangle `F_i`. -/
def efAt (n : ℕ) (i : ℤ) : Diagram (n + 2) (n + 2) :=
  (epsAt n i).adjoint.comp (epsAt n i)

/-- `ε_i` reflected has all its inner points on through strings. -/
theorem epsAt_adjoint_through (n : ℕ) (i : ℤ) (x : Point n) :
    ((epsAt n i).adjoint.arc (inl x)).isRight := by
  simp [epsAt, Diagram.adjoint, Diagram.shiftInner, Boundary.shiftInner, eps]

/-- `ε_i` is `ε₁` after a rotation. -/
theorem epsAt_eq (n : ℕ) (i : ℤ) :
    epsAt n i = (eps n).comp (Diagram.rotation (n + 2) (-i)) ∧
      (epsAt n i).adjoint = (Diagram.rotation (n + 2) i).comp (eps n).adjoint := by
  have h := (Diagram.comp_rotation (eps n) (-i)).1.symm
  refine ⟨h, ?_⟩
  rw [epsAt, h, Diagram.adjoint_comp, (DiagramSanity.adjoint_rotation _ _).1, neg_neg]

/-- Turning both of two neighbours changes nothing in `ε_i ε̄_j`. -/
theorem epsAt_comp_adjoint_eq (n : ℕ) (i j : ℤ) :
    (epsAt n i).comp (epsAt n j).adjoint = (epsAt n 0).comp (epsAt n (j - i)).adjoint ∧
      (epsAt n i).circles (epsAt n j).adjoint =
        (epsAt n 0).circles (epsAt n (j - i)).adjoint := by
  set R := Diagram.rotation (n + 2)
  have h0 : epsAt n 0 = eps n := by rw [epsAt, neg_zero, Diagram.shiftInner_zero]
  obtain ⟨hr, hr'⟩ := Diagram.rotation_comp_rotation (n := n + 2) j (-i)
  rw [(epsAt_eq n i).1, (epsAt_eq n j).2, (epsAt_eq n (j - i)).2, h0]
  have hrd : ∀ a, (R a).circles (eps n).adjoint = 0 := fun a => circles_eq_zero_of_through _ _
    fun x => by simp [R, Diagram.rotation, Diagram.shiftInner, Diagram.id, Boundary.shiftInner]
  have e : (R (-i)).comp ((R j).comp (eps n).adjoint) = (R (j - i)).comp (eps n).adjoint := by
    rw [← Diagram.comp_assoc, hr, show -i + j = j - i by ring]
  refine ⟨by rw [Diagram.comp_assoc, e], ?_⟩
  have h1 := Diagram.circles_assoc (eps n) (R (-i)) ((R j).comp (eps n).adjoint)
  rw [e, (Diagram.comp_rotation (eps n) (-i)).2] at h1
  have h2 := Diagram.circles_assoc (R (-i)) (R j) (eps n).adjoint
  rw [hr, hr', hrd, hrd] at h2
  simp only [R] at h1 h2 ⊢
  omega

/-- `ε_i ε̄_i = δ`. -/
theorem epsAt_comp_self (n : ℕ) (i : ℤ) :
    (epsAt n i).circles (epsAt n i).adjoint = 1 ∧
      (epsAt n i).comp (epsAt n i).adjoint = Diagram.id n := by
  obtain ⟨h, h'⟩ := epsAt_comp_adjoint_eq n i i
  rw [h, h', sub_self, epsAt, neg_zero, Diagram.shiftInner_zero]
  exact eps_comp_adjoint n

/-- Turned by one point the reflection meets `ε₁` in no circle and leaves a rotation by one. -/
theorem eps_comp_adjoint_next :
    ∀ n : ℕ, 1 ≤ n → (eps n).circles ((eps n).shiftInner (-1)).adjoint = 0 ∧
      (eps n).comp ((eps n).shiftInner (-1)).adjoint = Diagram.rotation n 1 := by
  intro n hn
  have hE : ∀ (u : Point (n + 2)) (q : ℤ) (r : ℕ), 2 ≤ r → (hr : r < n + 2) →
      u = (q, ⟨r, hr⟩) → (eps n).arc (inl u) = inr (q, ⟨r - 2, by omega⟩) := by
    rintro u q r h hr rfl
    simp [eps, h]
  have sh : ∀ (q : ℤ) (r : Fin (n + 2)) (c : ℤ) (q' : ℤ) (r' : Fin (n + 2)),
      q * (n + 2) + r.val + c = q' * (n + 2) + r'.val → Point.shift c (q, r) = (q', r') :=
    fun q r c q' r' h => Point.pos_injective (by
      rw [Point.pos_shift]; simp [Point.pos]; linarith)
  have key : ∀ (q : ℤ) (r : Fin n) , ∃ k,
      walk (eps n) ((eps n).shiftInner (-1)).adjoint k
        (start (eps n) ((eps n).shiftInner (-1)).adjoint (inl (q, r))) =
          inl (inr (Point.shift 1 (q, r))) := by
    intro q r
    have hst : start (eps n) ((eps n).shiftInner (-1)).adjoint (inl (q, r)) =
        inr (Point.shift 1 (q, ⟨r.val + 2, by omega⟩), true) := by
      simp [start, Diagram.adjoint, Diagram.shiftInner, Boundary.shiftInner, eps]
    rw [hst]
    by_cases h : r.val + 1 < n
    · refine ⟨1, ?_⟩
      rw [sh q ⟨r.val + 2, by omega⟩ 1 q ⟨r.val + 3, by omega⟩ (by push_cast; ring)]
      rw [walk_succ', walk_zero, step, hE _ q (r.val + 3) (by omega) (by omega) rfl]
      refine congrArg (inl ∘ inr) (Point.pos_injective ?_)
      rw [Point.pos_shift]
      simp [Point.pos, show r.val + 3 - 2 = r.val + 1 by omega]
      ring
    · refine ⟨3, ?_⟩
      have hr : (r.val : ℤ) = (n : ℤ) - 1 := by omega
      rw [sh q ⟨r.val + 2, by omega⟩ 1 (q + 1) 0 (by simp; linear_combination hr)]
      have h1 : step (eps n) ((eps n).shiftInner (-1)).adjoint ((q + 1, 0), true) =
          inr ((q + 1, ⟨1, by omega⟩), false) := by simp [step, eps]
      have h2 : step (eps n) ((eps n).shiftInner (-1)).adjoint
          ((q + 1, ⟨1, by omega⟩), false) = inr ((q + 1, ⟨2, by omega⟩), true) := by
        simp [step, Diagram.adjoint, Diagram.shiftInner, Boundary.shiftInner,
          sh (q + 1) 1 (-1) (q + 1) 0 (by simp), eps,
          sh (q + 1) 1 1 (q + 1) ⟨2, by omega⟩ (by simp; ring)]
      rw [walk_succ', h1, walk_succ', h2, walk_succ', walk_zero, step,
        hE _ (q + 1) 2 le_rfl (by omega) rfl]
      refine congrArg (inl ∘ inr) (Point.pos_injective ?_)
      rw [Point.pos_shift]
      simp [Point.pos]
      linear_combination -hr
  have harc : ∀ x, ((eps n).comp ((eps n).shiftInner (-1)).adjoint).arc (inl x) =
      inr (Point.shift 1 x) := by
    rintro ⟨q, r⟩
    obtain ⟨k, hk⟩ := key q r
    exact (eq_arc_of_walk hk).symm
  constructor
  · show contractibleCircles (eps n) ((eps n).shiftInner (-1)).adjoint = 0
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ hi => ?_)
    have h := hi.1
    obtain ⟨m, hm⟩ : ∃ m, 2 * (n + 2) = m + 3 := ⟨2 * n + 1, by omega⟩
    rcases (show i.val = 0 ∨ i.val = 1 ∨ 2 ≤ i.val by omega) with e | e | e
    · have ei : i = 0 := Fin.ext e
      subst ei
      simp [IsClosedAt, hm, walk_succ', step, Diagram.adjoint, Diagram.shiftInner,
        Boundary.shiftInner, eps, sh 0 1 (-1) 0 0 (by simp),
        sh 0 1 1 0 ⟨2, by omega⟩ (by simp), walk_inl] at h
    · have ei : i = ⟨1, by omega⟩ := Fin.ext e
      rw [ei] at h
      simp [IsClosedAt, hm, walk_succ', step, Diagram.adjoint, Diagram.shiftInner,
        Boundary.shiftInner, eps, show 2 ≤ n + 1 by omega,
        sh 0 0 (-1) (-1) ⟨n + 1, by omega⟩ (by simp), walk_inl] at h
    · simp [IsClosedAt, hm, walk_succ', step, eps, e, walk_inl] at h
  · refine Diagram.ext (funext fun x => ?_) ?_
    · rcases x with x | x
      · exact harc x
      · have h := congrArg ((eps n).comp ((eps n).shiftInner (-1)).adjoint).arc
          (harc (x.shift (-1)))
        rw [Diagram.arc_arc, Point.shift_shift, neg_add_cancel, Point.shift_zero] at h
        exact h.symm
    · exact Diagram.loops_eq_zero _ ((0, ⟨0, hn⟩) : Point n) (by rw [harc]; rfl)

/-- `ε_i ε̄_{i+1}` and `ε_{i+1} ε̄_i` are rotations, inverse to each other. -/
theorem epsAt_comp_next (n : ℕ) (hn : 1 ≤ n) (i : ℤ) :
    (epsAt n i).circles (epsAt n (i + 1)).adjoint = 0 ∧
      (epsAt n i).comp (epsAt n (i + 1)).adjoint = Diagram.rotation n 1 ∧
      (epsAt n (i + 1)).circles (epsAt n i).adjoint = 0 ∧
      (epsAt n (i + 1)).comp (epsAt n i).adjoint = Diagram.rotation n (-1) := by
  obtain ⟨h, h'⟩ := epsAt_comp_adjoint_eq n i (i + 1)
  obtain ⟨e, e'⟩ := eps_comp_adjoint_next n hn
  have h0 : epsAt n 0 = eps n := by rw [epsAt, neg_zero, Diagram.shiftInner_zero]
  rw [h0, add_sub_cancel_left, epsAt] at h h'
  refine ⟨h'.trans e, h.trans e', ?_, ?_⟩
  · rw [← Diagram.circles_adjoint, Diagram.adjoint_adjoint]
    exact h'.trans e
  · have := congrArg Diagram.adjoint (h.trans e')
    rw [Diagram.adjoint_comp, Diagram.adjoint_adjoint,
      (DiagramSanity.adjoint_rotation _ _).1] at this
    exact this

/-- Two tangles `F` erase as many circles as their inner turnbacks. -/
theorem circles_efAt (n : ℕ) (i j : ℤ) :
    (efAt n i).circles (efAt n j) = (epsAt n i).circles (epsAt n j).adjoint ∧
      (efAt n i).comp (efAt n j) = (epsAt n i).adjoint.comp
        (((epsAt n i).comp (epsAt n j).adjoint).comp (epsAt n j)) := by
  have z : ∀ {m : ℕ} (D : Diagram m n) (l : ℤ), (epsAt n l).adjoint.circles D = 0 :=
    fun D l => circles_eq_zero_of_through _ _ (epsAt_adjoint_through n l)
  refine ⟨?_, by simp only [efAt, Diagram.comp_assoc]⟩
  have h1 := Diagram.circles_assoc (epsAt n i).adjoint (epsAt n i) (efAt n j)
  have h2 := Diagram.circles_assoc (epsAt n i) (epsAt n j).adjoint (epsAt n j)
  have h3 : ((epsAt n i).comp (epsAt n j).adjoint).circles (epsAt n j) = 0 := by
    rw [← Diagram.circles_adjoint]
    exact circles_eq_zero_of_through _ _ (epsAt_adjoint_through n j)
  rw [z, z] at h1
  rw [z, h3] at h2
  simp only [efAt] at h1 h2 ⊢
  omega

/-- `F_i F_i = δ F_i`. -/
theorem efAt_sq (n : ℕ) (i : ℤ) :
    (efAt n i).circles (efAt n i) = 1 ∧ (efAt n i).comp (efAt n i) = efAt n i := by
  refine ⟨(circles_efAt n i i).1.trans (epsAt_comp_self n i).1, ?_⟩
  rw [(circles_efAt n i i).2, (epsAt_comp_self n i).2, Diagram.id_comp, efAt]

/-- `F_i F_{i±1} F_i = F_i`, no circle being erased. -/
theorem efAt_neighbours (n : ℕ) (hn : 1 ≤ n) (i : ℤ) :
    (efAt n i).comp ((efAt n (i + 1)).comp (efAt n i)) = efAt n i ∧
      (efAt n (i + 1)).comp ((efAt n i).comp (efAt n (i + 1))) = efAt n (i + 1) ∧
      (efAt n (i + 1)).circles (efAt n i) = 0 ∧ (efAt n i).circles (efAt n (i + 1)) = 0 := by
  obtain ⟨hc, h, hc', h'⟩ := epsAt_comp_next n hn i
  refine ⟨?_, ?_, (circles_efAt n _ _).1.trans hc', (circles_efAt n _ _).1.trans hc⟩
  · rw [(circles_efAt n (i + 1) i).2, h', efAt, Diagram.comp_assoc,
      ← Diagram.comp_assoc (epsAt n i) (epsAt n (i + 1)).adjoint, h,
      ← Diagram.comp_assoc (Diagram.rotation n 1), (Diagram.rotation_comp_rotation _ _).1,
      add_neg_cancel, Diagram.rotation_zero, Diagram.id_comp]
  · rw [(circles_efAt n i (i + 1)).2, h, efAt, Diagram.comp_assoc,
      ← Diagram.comp_assoc (epsAt n (i + 1)) (epsAt n i).adjoint, h',
      ← Diagram.comp_assoc (Diagram.rotation n (-1)), (Diagram.rotation_comp_rotation _ _).1,
      neg_add_cancel, Diagram.rotation_zero, Diagram.id_comp]

/-- A diagram with the number of circles erased in forming it: the product records both. -/
def monoMul {a b c : ℕ} (x : ℕ × Diagram b c) (y : ℕ × Diagram a b) : ℕ × Diagram a c :=
  (x.1 + y.1 + x.2.circles y.2, x.2.comp y.2)

/-- These products associate. -/
theorem monoMul_assoc {a b c d : ℕ} (x : ℕ × Diagram c d) (y : ℕ × Diagram b c)
    (z : ℕ × Diagram a b) : monoMul (monoMul x y) z = monoMul x (monoMul y z) := by
  refine Prod.ext ?_ (Diagram.comp_assoc x.2 y.2 z.2)
  have := Diagram.circles_assoc x.2 y.2 z.2
  simp only [monoMul]
  omega

/-- The product `F_i F_{i+d} ⋯ F_{i+kd}` of Jones's tangles with its number of circles. -/
def efProd (n : ℕ) (i d : ℤ) : ℕ → ℕ × Diagram (n + 2) (n + 2)
  | 0 => (0, efAt n i)
  | k + 1 => monoMul (efProd n i d k) (0, efAt n (i + (k + 1) * d))

/-- A neighbour between two copies of `F_i` disappears and erases nothing. -/
theorem efAt_triple (n : ℕ) (hn : 1 ≤ n) (i j : ℤ) (h : j = i + 1 ∨ i = j + 1) :
    monoMul (0, efAt n i) (monoMul (0, efAt n j) (0, efAt n i)) = (0, efAt n i) := by
  obtain ⟨hE, r, hr, hF, hcF⟩ : (epsAt n i).circles (epsAt n j).adjoint = 0 ∧
      ∃ r, (epsAt n i).comp (epsAt n j).adjoint = Diagram.rotation n r ∧
      (efAt n i).comp ((efAt n j).comp (efAt n i)) = efAt n i ∧
      (efAt n j).circles (efAt n i) = 0 := by
    rcases h with rfl | rfl
    · obtain ⟨a, b, -, -⟩ := epsAt_comp_next n hn i
      obtain ⟨A, -, B, -⟩ := efAt_neighbours n hn i
      exact ⟨a, 1, b, A, B⟩
    · obtain ⟨-, -, a, b⟩ := epsAt_comp_next n hn j
      obtain ⟨-, A, -, B⟩ := efAt_neighbours n hn j
      exact ⟨a, -1, b, A, B⟩
  refine Prod.ext ?_ hF
  set Y := ((epsAt n j).comp (epsAt n i).adjoint).comp (epsAt n i)
  have z : ∀ {m : ℕ} (D : Diagram m n) (l : ℤ), (epsAt n l).adjoint.circles D = 0 :=
    fun D l => circles_eq_zero_of_through _ _ (epsAt_adjoint_through n l)
  have hrot : (Diagram.rotation n r).circles Y = 0 := circles_eq_zero_of_through _ _ fun x => by
    simp [Diagram.rotation, Diagram.shiftInner, Diagram.id, Boundary.shiftInner]
  have h₁ := Diagram.circles_assoc (epsAt n i) (epsAt n j).adjoint Y
  have h₂ := Diagram.circles_assoc (epsAt n i).adjoint (epsAt n i) ((epsAt n j).adjoint.comp Y)
  rw [hE, hr, hrot, z] at h₁
  rw [z, z] at h₂
  simp only [monoMul, hcF, (circles_efAt n j i).2]
  simp only [efAt, Y] at h₁ h₂ ⊢
  omega

/-- Jones's Remark on his presentation: `(F_i ⋯ F_{i±k})(F_i ⋯ F_{i±k})* = δ F_i`, one circle
being erased in all, and none in forming either product. -/
theorem efProd_mul_adjoint :
    ∀ (n : ℕ), 1 ≤ n → ∀ (i d : ℤ), d = 1 ∨ d = -1 → ∀ k : ℕ,
      (efProd n i d k).1 = 0 ∧
      monoMul (efProd n i d k) ((efProd n i d k).1, (efProd n i d k).2.adjoint) =
        (1, efAt n i) := by
  intro n hn i d hd k
  have star : ∀ x y : ℕ × Diagram (n + 2) (n + 2),
      ((monoMul x y).1, (monoMul x y).2.adjoint) =
        monoMul (y.1, y.2.adjoint) (x.1, x.2.adjoint) := fun x y => by
    refine Prod.ext ?_ (Diagram.adjoint_comp x.2 y.2)
    simp only [monoMul, Diagram.circles_adjoint]
    omega
  have sadj : ∀ j, (efAt n j).adjoint = efAt n j := fun j => by
    rw [efAt, Diagram.adjoint_comp, Diagram.adjoint_adjoint]
  have sq : ∀ j, monoMul (0, efAt n j) (0, efAt n j) = (1, efAt n j) := fun j =>
    Prod.ext (by simp [monoMul, (efAt_sq n j).1]) (efAt_sq n j).2
  have tri : ∀ j, monoMul (0, efAt n j) (monoMul (0, efAt n (j + d)) (0, efAt n j)) =
      (0, efAt n j) := fun j => efAt_triple n hn j (j + d) (by omega)
  suffices H : monoMul (efProd n i d k) (monoMul (0, efAt n (i + (k + 1) * d))
        ((efProd n i d k).1, (efProd n i d k).2.adjoint)) = (0, efAt n i) ∧
      monoMul (efProd n i d k) ((efProd n i d k).1, (efProd n i d k).2.adjoint) =
        (1, efAt n i) by
    refine ⟨?_, H.2⟩
    have := congrArg Prod.fst H.1
    simp only [monoMul] at this
    omega
  induction k with
  | zero => simpa [efProd, sadj] using And.intro (tri i) (sq i)
  | succ k ih =>
    obtain ⟨A, B⟩ := ih
    simp only [efProd, star, sadj]
    constructor
    · rw [monoMul_assoc, ← monoMul_assoc (0, efAt n (i + ((k + 1 : ℕ) + 1) * d)),
        ← monoMul_assoc (0, efAt n (i + ((k : ℤ) + 1) * d)),
        show i + (((k + 1 : ℕ) : ℤ) + 1) * d = (i + ((k : ℤ) + 1) * d) + d by push_cast; ring,
        tri, A]
    · rw [monoMul_assoc, ← monoMul_assoc (0, efAt n (i + ((k : ℤ) + 1) * d)), sq]
      have := congrArg Prod.fst A
      have A₂ := congrArg Prod.snd A
      simp only [monoMul] at A₂
      refine Prod.ext ?_ A₂
      simp only [monoMul] at this ⊢
      omega

/-- Diagrams that agree on one period and in their closed curves are equal. -/
theorem ext_period {D D' : Diagram n p} (hl : ∀ i, D.arc (inl (0, i)) = D'.arc (inl (0, i)))
    (hr : ∀ i, D.arc (inr (0, i)) = D'.arc (inr (0, i))) (h : D.loops = D'.loops) : D = D' := by
  refine Diagram.ext (funext fun x => ?_) h
  rcases x with ⟨q, i⟩ | ⟨q, i⟩
  · have e : (inl (q, i) : Boundary n p) = Boundary.translate q (inl (0, i)) := by
      simp [Boundary.translate, Point.translate]
    rw [e, D.arc_translate, D'.arc_translate, hl]
  · have e : (inr (q, i) : Boundary n p) = Boundary.translate q (inr (0, i)) := by
      simp [Boundary.translate, Point.translate]
    rw [e, D.arc_translate, D'.arc_translate, hr]

/-- The tangles on six points whose turnbacks do not meet commute. -/
theorem efAt_far :
    (efAt 4 0).comp (efAt 4 2) = (efAt 4 2).comp (efAt 4 0) ∧
      (efAt 4 0).comp (efAt 4 3) = (efAt 4 3).comp (efAt 4 0) ∧
      (efAt 4 0).comp (efAt 4 1) ≠ (efAt 4 1).comp (efAt 4 0) ∧
      (efAt 4 0).circles (efAt 4 2) = 0 ∧ (efAt 4 0).circles (efAt 4 3) = 0 := by
  refine ⟨ext_period (by decide) (by decide) (by decide),
    ext_period (by decide) (by decide) (by decide), fun h => ?_, by decide, by decide⟩
  have := congrArg (fun D : Diagram 6 6 => D.arc (inl (0, 0))) h
  revert this
  decide

end AnnularTL.ComposeSanity
