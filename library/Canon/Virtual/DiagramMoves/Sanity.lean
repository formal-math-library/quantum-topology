/-
Tests for the moves of virtual link diagrams.
-/
import Canon.Virtual.DiagramMoves
import Canon.Virtual.ArrowPolynomial.Sanity
import Canon.Lemmas.Checks.Virtual.PlanePictures
import Canon.Lemmas.FurtherTheory.SawollekSplit
import Canon.Lemmas.Virtual.DiagramExamples
import Canon.Lemmas.Virtual.Arrow.LinkBounds
import Canon.Lemmas.Virtual.Arrow.LinkInvariance
import Canon.Lemmas.Virtual.UnknotDiagrams

/-!
# Tests: moves and equivalence of virtual link diagrams

Among other things, an isotopy of the plane gives isotopic diagrams, and the directions of circles
without crossings, which the relation of isotopy does not compare, do not matter for virtual links.
-/

namespace Virtual.DiagramMovesSanity

open Witnesses OrientedDiagram Checks.VirtualPicture FurtherTheory.Sawollek
open scoped ContDiff Manifold

/-- A curl of either sign is a classical first move on a circle, in both directions. -/
theorem curl_classical :
    IsClassicalMove1 (circles 1) kinkPositive ∧ IsClassicalMove1 kinkNegative (circles 1) := by
  decide +kernel

/-- A virtual curl is a virtual move and no classical one. -/
theorem curl_virtual :
    IsVirtualMove (circles 1) kinkVirtual ∧ ¬ IsClassicalMove1 (circles 1) kinkVirtual ∧
      IsVirtualMove kinkVirtual (circles 1) ∧ ¬ IsVirtualMove (circles 1) kinkPositive ∧
      ¬ IsClassicalMove1 (circles 2) kinkPositive := by
  decide +kernel

/-- Two circles pushed over each other are unlinked by a classical second move. -/
theorem bigon_classical :
    IsClassicalMove2 (circles 2) bigon ∧ IsClassicalMove2 bigon (circles 2) ∧
      ¬ IsVirtualMove (circles 2) bigon := by
  decide +kernel

/-- The second move with strands running in opposite directions: the only bigon of the finger on a
circle has a boundary that is coherently directed. -/
theorem bigon_antiparallel :
    (∀ a b : fingerCircle.code.Dart, IsBigon fingerCircle a b →
        fingerCircle.orientation.out (fingerCircle.code.rot a) =
          fingerCircle.orientation.out (fingerCircle.code.rot b)) ∧
      IsClassicalMove2 (circles 1) fingerCircle ∧ IsClassicalMove2 fingerCircle (circles 1) := by
  decide +kernel

/-- The Hopf link is not undone by a second move: neither strand is over at both crossings. -/
theorem hopf_not_move :
    ¬ IsClassicalMove2 (circles 2) hopf ∧ ¬ IsVirtualMove (circles 2) hopf := by
  decide +kernel

/-- Two virtual crossings are undone by a virtual move; one classical and one virtual crossing,
as in the virtual Hopf link, by no move. -/
theorem bigon_virtual :
    IsVirtualMove (circles 2) bigonVirtual ∧ ¬ IsClassicalMove2 (circles 2) bigonVirtual ∧
      ¬ IsVirtualMove (circles 2) mixedBigon ∧ ¬ IsClassicalMove2 (circles 2) mixedBigon ∧
      ¬ IsVirtualMove (circles 2) virtualHopf := by
  decide +kernel

/-- A strand moves across a classical crossing over, under or between the two others. -/
theorem triangle_classical :
    IsClassicalMove3 triangleBefore triangleAfter ∧
      IsClassicalMove3 triangleAfter triangleBefore ∧
      ¬ IsVirtualMove triangleBefore triangleAfter := by
  decide +kernel

/-- No third move when the three strands lie in no layers. -/
theorem triangle_cyclic : ¬ IsClassicalMove3 cyclicBefore cyclicAfter := by
  decide +kernel

/-- The third move in an orientation that no braid has, every triangle of the diagram having a
boundary that is coherently directed. -/
theorem triangle_coherent :
    (∀ a b c : coherentTriangleBefore.code.Dart, IsTriangle coherentTriangleBefore a b c →
        coherentTriangleBefore.orientation.out (coherentTriangleBefore.code.rot a) =
            coherentTriangleBefore.orientation.out (coherentTriangleBefore.code.rot b) ∧
          coherentTriangleBefore.orientation.out (coherentTriangleBefore.code.rot b) =
            coherentTriangleBefore.orientation.out (coherentTriangleBefore.code.rot c)) ∧
      IsClassicalMove3 coherentTriangleBefore coherentTriangleAfter ∧
      IsClassicalMove3 coherentTriangleAfter coherentTriangleBefore := by
  decide +kernel

/-- The purely virtual third move. -/
theorem triangle_virtual :
    IsVirtualMove virtualTriangleBefore virtualTriangleAfter ∧
      ¬ IsClassicalMove3 virtualTriangleBefore virtualTriangleAfter := by
  decide +kernel

/-- The mixed move. -/
theorem triangle_mixed :
    IsVirtualMove mixedBefore mixedAfter ∧ IsVirtualMove mixedAfter mixedBefore ∧
      ¬ IsClassicalMove3 mixedBefore mixedAfter := by
  decide +kernel

/-- The forbidden move, a strand sliding over a virtual crossing, is no move. -/
theorem triangle_forbidden :
    ¬ IsVirtualMove forbiddenBefore forbiddenAfter ∧
      ¬ IsClassicalMove3 forbiddenBefore forbiddenAfter := by
  decide +kernel

/-- At a virtual crossing no strand is over: the labels there may be turned by a quarter.  A
classical crossing differs from a virtual one. -/
theorem isotopic_examples :
    IsPlanarIsotopic virtualHopf virtualHopfTurned ∧
      ¬ IsPlanarIsotopic virtualHopf mixedBigon ∧ ¬ IsPlanarIsotopic kinkPositive kinkVirtual := by
  decide +kernel

/-- Directions are kept: the Hopf link with one circle reversed is not isotopic to the positive
one, while a diagram is isotopic to itself. -/
theorem isotopic_directions :
    ¬ IsPlanarIsotopic hopf hopfReversed ∧ IsPlanarIsotopic virtualTrefoil virtualTrefoil := by
  decide +kernel

/-- The three crossings in the order 1, 2, 0. -/
def turn3 : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

/-- Five crossings, the first three in the order 1, 2, 0 and the last two exchanged. -/
def turn5 : Equiv.Perm (Fin 5) :=
  ⟨![1, 2, 0, 4, 3], ![2, 0, 1, 4, 3], by decide, by decide⟩

/-- A diagram is isotopic to itself with the crossings renumbered and the labels of their darts
turned, and not to its mirror image. -/
theorem isotopic_relabelled :
    IsPlanarIsotopic trefoil trefoilRelabelled ∧
      IsPlanarIsotopic virtualTrefoil virtualTrefoilRelabelled ∧
      ¬ IsPlanarIsotopic trefoil trefoilLeft :=
  ⟨⟨rfl, Equiv.refl _, fun x => ![3, 1, 2] x, by decide +kernel⟩,
    ⟨rfl, turn3, fun x => ![1, 2, 3] x, by decide +kernel⟩,
    by decide +kernel⟩

/-- Isotopy is a symmetric and transitive relation. -/
theorem isotopic_symm {X Y : OrientedDiagram} (h : IsPlanarIsotopic X Y) :
    IsPlanarIsotopic Y X := by
  obtain ⟨hl, e, r, he, h1, h2, h3⟩ := h
  refine ⟨hl.symm, e.symm, fun y => -r (e.symm y), fun y i => ?_, fun y => ?_, fun y i hy => ?_,
    fun y i => ?_⟩
  · have := he (e.symm y) (i + -r (e.symm y))
    simp only [Equiv.apply_symm_apply, neg_add_cancel_right] at this
    simp [this]
  · simpa using (h1 (e.symm y)).symm
  · have := h2 (e.symm y) (i + -r (e.symm y)) (by rw [← h1, e.apply_symm_apply]; exact hy)
    simp only [Equiv.apply_symm_apply, neg_add_cancel_right] at this
    exact this.symm
  · have := h3 (e.symm y) (i + -r (e.symm y))
    simp only [Equiv.apply_symm_apply, neg_add_cancel_right] at this
    exact this.symm

theorem isotopic_trans {X Y Z : OrientedDiagram} (h : IsPlanarIsotopic X Y)
    (h' : IsPlanarIsotopic Y Z) : IsPlanarIsotopic X Z := by
  obtain ⟨hl, e, r, he, h1, h2, h3⟩ := h
  obtain ⟨hl', e', r', he', g1, g2, g3⟩ := h'
  refine ⟨hl.trans hl', e.trans e', fun x => r x + r' (e x), fun x i => ?_, fun x => ?_,
    fun x i hx => ?_, fun x i => ?_⟩
  · have := he' (e x) (i + r x)
    rw [he x i] at this
    simpa [add_assoc] using this
  · exact (g1 (e x)).trans (h1 x)
  · have := g2 (e x) (i + r x) ((h1 x).trans hx)
    rw [h2 x i hx] at this
    simpa [add_assoc] using this
  · have := g3 (e x) (i + r x)
    rw [h3 x i] at this
    simpa [add_assoc] using this

/-- **Isotopic diagrams are the codes of one picture** of closed curves in the plane. -/
theorem isotopic_iff_exists_picture (X Y : OrientedDiagram) :
    X.IsPlanarIsotopic Y ↔ ∃ (k : ℕ) (W : Picture k), IsCode X W ∧ IsCode Y W := by
  refine ⟨fun h => ?_, fun ⟨_, _, hX, hY⟩ => hX.isPlanarIsotopic hY⟩
  obtain ⟨k, W, hX⟩ := exists_picture X
  exact ⟨k, W, hX, hX.of_isPlanarIsotopic h⟩

/-- **An isotopy of the plane** that carries a picture to another, with its virtual crossings and
the branches that pass over, makes their codes isotopic. -/
theorem isotopic_of_isotopy {k : ℕ} {W W' : Picture k} {X Y : OrientedDiagram} (hX : IsCode X W)
    (hY : IsCode Y W') (ψ : ℝ → EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2))
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) => ψ p.1 p.2)
    (hψ0 : ψ 0 = Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∞)
    (hc : ∀ i t, W'.curve i t = ψ 1 (W.curve i t))
    (hv : W'.virtualCrossings = ψ 1 '' W.virtualCrossings)
    (ho : ∀ i t, W'.IsOver i t ↔ W.IsOver i t) : X.IsPlanarIsotopic Y :=
  (hX.of_isotopy ψ hψ hψ0 hc hv ho).isPlanarIsotopic hY

/-- A diagram may be replaced by an isotopic one in an erasure. -/
theorem erases_of_isPlanarIsotopic {X Y Z : OrientedDiagram} {cs : List Z.code.Crossing}
    (h : Erases Z cs X) (h' : X.IsPlanarIsotopic Y) : Erases Z cs Y := by
  obtain ⟨hl, f, r, hf, hcs, he, h1, h2, h3⟩ := h
  obtain ⟨hl', e, s, he', g1, g2, g3⟩ := h'
  have hr : ∀ x i, i + (r x - s x) = (i - s x) + r x := fun _ _ => by ring
  have hs : ∀ x (i : ZMod 4), i - s x + s x = i := fun _ _ => sub_add_cancel _ _
  refine ⟨hl'.symm.trans hl, f ∘ e.symm, fun y => r (e.symm y) - s (e.symm y),
    hf.comp e.symm.injective, fun b => (hcs b).trans
      ⟨fun h y => h _, fun h x => by simpa using h (e x)⟩, fun y i => ?_, fun y => ?_,
    fun y i hy => ?_, fun y i => ?_⟩
  all_goals obtain ⟨x, rfl⟩ := e.surjective y
  · have := he' x (i - s x)
    rw [hs] at this
    simp only [Function.comp_apply, e.symm_apply_apply, hr, he, this]
    exact Prod.ext rfl (by ring)
  · simpa using (h1 x).trans (g1 x).symm
  · have := g2 x (i - s x) ((g1 x).symm.trans hy)
    rw [hs] at this
    simp only [Function.comp_apply, e.symm_apply_apply, hr, this]
    exact h2 x _ ((g1 x).symm.trans hy)
  · have := g3 x (i - s x)
    rw [hs] at this
    simp only [Function.comp_apply, e.symm_apply_apply, hr, this]
    exact h3 x _

/-- Isotopy that also keeps the directions of the circles without crossings. -/
def IsDirectedIsotopic (X Y : OrientedDiagram) : Prop :=
  X.IsPlanarIsotopic Y ∧ ∃ σ : Fin X.code.loops ≃ Fin Y.code.loops,
    ∀ i, Y.orientation.loopDir (σ i) = X.orientation.loopDir i

/-- The two directions of a circle: they are isotopic when directions of circles are not compared,
and not otherwise, and a first move takes both to one circle with a curl. -/
theorem circle_directions :
    (circles 1).IsPlanarIsotopic (reversed (circles 1)) ∧
      ¬ IsDirectedIsotopic (circles 1) (reversed (circles 1)) ∧
      IsClassicalMove1 (circles 1) kinkPositive ∧
      IsClassicalMove1 kinkPositive (reversed (circles 1)) :=
  ⟨by decide +kernel, fun ⟨_, _, h⟩ => Bool.false_ne_true (h (0 : Fin 1)), by decide +kernel,
    by decide +kernel⟩

/-- **The directions of circles without crossings do not matter.** A circle of either direction is a
figure eight with one of its two loops pulled straight. So diagrams that differ in these
directions are joined by two first moves. -/
theorem isDirectedIsotopic_or_moves {X Y : OrientedDiagram} (h : X.IsPlanarIsotopic Y) :
    IsDirectedIsotopic X Y ∨ ∃ Z, IsClassicalMove1 X Z ∧ IsClassicalMove1 Z Y := by
  rcases Nat.eq_zero_or_pos X.code.loops with hl | hl
  · have : IsEmpty (Fin X.code.loops) := by rw [hl]; exact Fin.isEmpty
    exact .inl ⟨h, finCongr h.1, fun i => isEmptyElim i⟩
  right
  let X' : OrientedDiagram :=
    { code := { X.code with loops := X.code.loops - 1 }
      isVirtual := X.isVirtual
      oddOver_of_isVirtual := X.oddOver_of_isVirtual
      orientation := ⟨X.orientation.out, X.orientation.out_edge, X.orientation.out_opp,
        fun _ => true⟩ }
  have hiso : X.IsPlanarIsotopic (splitUnion X' (circles 1)) := by
    refine ⟨(show X.code.loops = X.code.loops - 1 + 1 by omega), Equiv.refl _, fun _ => 0,
      fun c i => ?_, fun c => isVirtual_inlCrossing X' (circles 1) c, fun c i _ => ?_,
      fun c i => ?_⟩
    · simp only [add_zero]
      exact edge_inlDart (D₁ := X'.code) (D₂ := (circles 1).code) (c, i)
    · simp only [add_zero]
      exact isOver_inlDart (D₁ := X'.code) (D₂ := (circles 1).code) (c, i)
    · simp only [add_zero]
      exact out_inlDart X' (circles 1) (c, i)
  obtain ⟨d, hd, hv, he⟩ := addsCurl_splitUnion X'
  have hX := erases_of_isPlanarIsotopic he (isotopic_symm hiso)
  exact ⟨_, .inl ⟨d, hd, hv, hX⟩, .inr ⟨d, hd, hv, erases_of_isPlanarIsotopic hX h⟩⟩

/-- The moves and the isotopies that keep all directions generate the same virtual links. -/
theorem equivalent_iff_directed (X Y : OrientedDiagram) :
    X.Equivalent Y ↔ Relation.EqvGen (fun U V => IsDirectedIsotopic U V ∨ IsClassicalMove1 U V ∨
      IsClassicalMove2 U V ∨ IsClassicalMove3 U V ∨ IsVirtualMove U V) X Y := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ i₁ i₂ => exact .trans _ _ _ i₁ i₂
    | rel U V h =>
      rcases h with h | h
      · rcases isDirectedIsotopic_or_moves h with h | ⟨Z, h₁, h₂⟩
        · exact .rel _ _ (.inl h)
        · exact .trans _ Z _ (.rel _ _ (.inr (.inl h₁))) (.rel _ _ (.inr (.inl h₂)))
      · exact .rel _ _ (.inr h)
  · exact fun h => h.mono fun _ _ h => h.imp_left And.left

/-- The map of crossings that sends the crossing number `x` to the crossing number `l[x]`. -/
def renum {D E : Diagram.PD} (l : List ℕ) (h : 0 < E.numCrossings) (x : D.Crossing) : E.Crossing :=
  ⟨l.getD x.val 0 % E.numCrossings, Nat.mod_lt _ h⟩

/-- A curl of either kind on the trefoil is undone by a first move; the strands are joined through
the erased crossing, and the labels of the other crossings may change. -/
theorem curl_on_trefoil :
    IsClassicalMove1 trefoilRelabelled curledTrefoil ∧
      IsVirtualMove trefoilRelabelled virtuallyCurledTrefoil ∧
      ¬ IsClassicalMove1 trefoilLeft curledTrefoil :=
  ⟨.inl ⟨(⟨3, by decide⟩, 3), by decide, by decide, by decide +kernel,
      renum [0, 1, 2] (by decide), fun x => ![1, 3, 2] x,
      by decide +kernel⟩,
    .inl (.inl ⟨(⟨3, by decide⟩, 3), by decide, by decide, by decide +kernel,
      renum [0, 1, 2] (by decide), fun x => ![1, 3, 2] x,
      by decide +kernel⟩),
    by decide +kernel⟩

/-- The loop of a curl may lie on either side of the strand, whatever its sign: the only monogon
of the curled trefoils runs one way, that of their reverses the other way, and all four are first
moves. -/
theorem curl_either_side :
    (∀ d : curledTrefoil.code.Dart, curledTrefoil.code.edge d = curledTrefoil.code.rot d →
        curledTrefoil.orientation.out d = false) ∧
      (∀ d : (reversed curledTrefoil).code.Dart,
        (reversed curledTrefoil).code.edge d = (reversed curledTrefoil).code.rot d →
          (reversed curledTrefoil).orientation.out d = true) ∧
      IsClassicalMove1 (reversed trefoilRelabelled) (reversed curledTrefoil) ∧
      IsClassicalMove1 trefoilRelabelled positivelyCurledTrefoil ∧
      IsClassicalMove1 (reversed trefoilRelabelled) (reversed positivelyCurledTrefoil) :=
  ⟨by decide +kernel, by decide +kernel,
    .inl ⟨(⟨3, by decide⟩, 3), by decide, by decide, by decide +kernel,
      renum [0, 1, 2] (by decide), fun x => ![1, 3, 2] x, by decide +kernel⟩,
    .inl ⟨(⟨3, by decide⟩, 3), by decide, by decide, by decide +kernel,
      renum [0, 1, 2] (by decide), fun x => ![1, 3, 2] x, by decide +kernel⟩,
    .inl ⟨(⟨3, by decide⟩, 3), by decide, by decide, by decide +kernel,
      renum [0, 1, 2] (by decide), fun x => ![1, 3, 2] x, by decide +kernel⟩⟩

/-- A strand of the virtual trefoil pushed over another, or across it by two virtual crossings, is
pulled back by a second move. -/
theorem bigon_on_virtualTrefoil :
    IsClassicalMove2 virtualTrefoilRelabelled pushedVirtualTrefoil ∧
      IsVirtualMove virtualTrefoilRelabelled crossedVirtualTrefoil :=
  ⟨.inl ⟨(⟨0, by decide⟩, 2), (⟨4, by decide⟩, 0), by decide, by decide, by decide, by decide,
      by decide +kernel, renum [2, 3, 1] (by decide), fun x => ![1, 3, 2] x,
      by decide +kernel⟩,
    .inr (.inl (.inl ⟨(⟨2, by decide⟩, 0), (⟨3, by decide⟩, 2), by decide, by decide, by decide,
      by decide +kernel, renum [4, 0, 1] (by decide), fun x => ![1, 3, 2] x,
      by decide +kernel⟩))⟩

/-- Circles without crossings are counted. -/
theorem isotopic_circles : ¬ IsPlanarIsotopic (circles 1) (circles 2) := by
  decide +kernel

/-- A first move erases no crossing but that of the curl. -/
theorem erases_only_curl :
    ¬ IsClassicalMove1 (circles 0) curledTrefoil ∧ ¬ IsClassicalMove1 (circles 0) hopf := by
  decide +kernel

/-- Every move takes a diagram to one of the same virtual link, and the relation is an
equivalence. -/
theorem equivalent_of_move {X Y : OrientedDiagram}
    (h : IsPlanarIsotopic X Y ∨ IsClassicalMove1 X Y ∨ IsClassicalMove2 X Y ∨
      IsClassicalMove3 X Y ∨ IsVirtualMove X Y) : X.Equivalent Y :=
  .rel _ _ h

theorem equivalent_equivalence : Equivalence OrientedDiagram.Equivalent :=
  Relation.EqvGen.is_equivalence _

/-- A positive and a virtual curl give the same virtual knot. -/
theorem equivalent_kinks : kinkPositive.Equivalent kinkVirtual :=
  .trans _ _ _ (.symm _ _ (equivalent_of_move (.inr (.inl curl_classical.1))))
    (equivalent_of_move (.inr (.inr (.inr (.inr curl_virtual.1)))))

/-- The virtual crossing number is at most the number of virtual crossings of every diagram of
the link and is attained by one of them. -/
theorem virtualCrossingNumber_spec (X : OrientedDiagram) :
    (∀ Y, X.Equivalent Y → X.virtualCrossingNumber ≤ Y.numVirtual) ∧
      ∃ Y, X.Equivalent Y ∧ Y.numVirtual = X.virtualCrossingNumber :=
  ⟨fun Y h => Nat.sInf_le ⟨Y, h, rfl⟩,
    Nat.sInf_mem (s := {k | ∃ Y, X.Equivalent Y ∧ Y.numVirtual = k}) ⟨_, X, .refl _, rfl⟩⟩

/-- A diagram with virtual crossings may represent a classical link. -/
theorem virtualCrossingNumber_kinkVirtual : kinkVirtual.virtualCrossingNumber = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  have h := (virtualCrossingNumber_spec kinkVirtual).1 (circles 1)
    (equivalent_of_move (.inr (.inr (.inr (.inr curl_virtual.2.2.1)))))
  exact h

/-- Diagrams of one link have one virtual crossing number. -/
theorem virtualCrossingNumber_congr {X Y : OrientedDiagram} (h : X.Equivalent Y) :
    X.virtualCrossingNumber = Y.virtualCrossingNumber := by
  refine congrArg sInf (Set.ext fun k => ?_)
  exact ⟨fun ⟨Z, hZ, hk⟩ => ⟨Z, .trans _ _ _ (.symm _ _ h) hZ, hk⟩,
    fun ⟨Z, hZ, hk⟩ => ⟨Z, .trans _ _ _ h hZ, hk⟩⟩

/-- Classical diagrams have virtual crossing number `0`, however many crossings they have: the
trefoil with three crossings is one. -/
theorem virtualCrossingNumber_trefoil :
    (∀ X : OrientedDiagram, X.numVirtual = 0 → X.virtualCrossingNumber = 0) ∧
      trefoil.virtualCrossingNumber = 0 ∧ trefoil.code.numCrossings = 3 := by
  have h : ∀ X : OrientedDiagram, X.numVirtual = 0 → X.virtualCrossingNumber = 0 := fun X hX =>
    Nat.eq_zero_of_le_zero (hX ▸ (virtualCrossingNumber_spec X).1 X (.refl _))
  exact ⟨h, h _ (by decide +kernel), rfl⟩

/-- The diagram has a curve. -/
def HasCurve (X : OrientedDiagram) : Prop := 0 < X.code.numCrossings ∨ 0 < X.code.loops

/-- Two strands through a crossing all of whose four ends are joined among themselves close up. -/
theorem closes {α : Type*} [DecidableEq α] (φ : ZMod 4 → α) (hφ : Function.Injective φ)
    (e : α → α) (g : ZMod 4 → ZMod 4) (he : ∀ i, e (φ i) = φ (g i))
    (hg : ∀ i, g (g i) = i ∧ g i ≠ i) :
    e (φ 0) = φ 2 ∨ Diagram.detach e (φ 0) (φ 2) (φ 1) = φ 3 := by
  have key : ∀ g : ZMod 4 → ZMod 4, (∀ i, g (g i) = i ∧ g i ≠ i) →
      g 0 = 2 ∨ Diagram.detach g 0 2 1 = 3 := by
    unfold Diagram.detach; decide +kernel
  rcases key g hg with h | h
  · exact .inl (by rw [he, h])
  · refine .inr ?_
    rw [← h]
    simp only [Diagram.detach, he, hφ.swap_apply]

theorem detach_involution {α : Type*} [DecidableEq α] {e : α → α}
    (he : ∀ x, e (e x) = x ∧ e x ≠ x) (a b : α) (x : α) :
    Diagram.detach e a b (Diagram.detach e a b x) = x ∧ Diagram.detach e a b x ≠ x := by
  constructor
  · simp [Diagram.detach, (he _).1]
  · intro h
    apply (he (Equiv.swap a (e b) x)).2
    have := congrArg (Equiv.swap a (e b)) h
    simpa [Diagram.detach] using this

theorem detach_pair {α : Type*} [DecidableEq α] {e : α → α} (he : ∀ x, e (e x) = x ∧ e x ≠ x)
    {a b : α} (hab : a ≠ b) : Diagram.detach e a b a = b := by
  simp [Diagram.detach, (he b).1, Equiv.swap_apply_of_ne_of_ne hab.symm (he b).2.symm]

theorem detach_keeps {α : Type*} [DecidableEq α] {e : α → α} (he : ∀ x, e (e x) = x ∧ e x ≠ x)
    {a b c d : α} (h : e a = b) (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) :
    Diagram.detach e c d a = b := by
  have h1 : e d ≠ a := fun h' => hdb (by rw [← h, ← h', (he d).1])
  have h2 : e d ≠ b := fun h' => hda (by rw [← (he d).1, h', ← h, (he a).1])
  simp [Diagram.detach, h, Equiv.swap_apply_of_ne_of_ne hca.symm h1.symm,
    Equiv.swap_apply_of_ne_of_ne hcb.symm h2.symm]

/-- When all the crossings of a diagram are erased, a curl or a bigon leaves a circle. -/
theorem closedStrands_pos (D : Diagram.PD) (a : D.Crossing) :
    (∀ c, c = a) → 0 < D.closedStrands [a] := by
  intro h
  have := closes (fun i => ((a, i) : D.Dart)) (fun _ _ e => congrArg Prod.snd e) D.edge
    (fun i => (D.edge (a, i)).2) (fun i => Prod.ext (h _) rfl) fun i => by
      refine ⟨?_, fun e => D.edge_ne (a, i) (Prod.ext (h _) e)⟩
      show (D.edge (a, (D.edge (a, i)).2)).2 = i
      rw [show ((a, (D.edge (a, i)).2) : D.Dart) = D.edge (a, i) from Prod.ext (h _).symm rfl,
        D.edge_edge]
  rcases this with e | e <;> simp [Diagram.PD.closedStrands, Diagram.PD.straightened, e]

theorem closedStrands_pair_pos (D : Diagram.PD) (a b : D.Crossing) (hab : a ≠ b)
    (h : ∀ c, c = a ∨ c = b) : 0 < D.closedStrands [a, b] := by
  have h0 : ∀ x, D.edge (D.edge x) = x ∧ D.edge x ≠ x := fun x => ⟨D.edge_edge x, D.edge_ne x⟩
  have h1 := detach_involution h0 (b, 0) (b, 2)
  set e₁ := Diagram.detach D.edge (b, 0) (b, 2)
  have h2 := detach_involution h1 (b, 1) (b, 3)
  set e₂ := Diagram.detach e₁ (b, 1) (b, 3) with he₂
  have k02 : e₂ (b, 0) = (b, 2) :=
    detach_keeps h1 (detach_pair h0 (by simp; decide)) (by simp; decide) (by simp; decide)
      (by simp; decide) (by simp; decide)
  have k13 : e₂ (b, 1) = (b, 3) := detach_pair h1 (by simp; decide)
  have kb : ∀ i, (e₂ (b, i)).1 = b := by
    have k20 : e₂ (b, 2) = (b, 0) := by rw [← k02, (h2 _).1]
    have k31 : e₂ (b, 3) = (b, 1) := by rw [← k13, (h2 _).1]
    intro i
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
    · rw [k02]
    · rw [k13]
    · rw [k20]
    · rw [k31]
  have ka : ∀ i, (e₂ (a, i)).1 = a := fun i => by
    rcases h (e₂ (a, i)).1 with e | e
    · exact e
    · have := kb (e₂ (a, i)).2
      rw [show ((b, (e₂ (a, i)).2) : D.Dart) = e₂ (a, i) from Prod.ext e.symm rfl, (h2 _).1]
        at this
      exact absurd this hab
  have := closes (fun i => ((a, i) : D.Dart)) (fun _ _ e => congrArg Prod.snd e) e₂
    (fun i => (e₂ (a, i)).2) (fun i => Prod.ext (ka i) rfl) fun i => by
      refine ⟨?_, fun e => (h2 (a, i)).2 (Prod.ext (ka i) e)⟩
      show (e₂ (a, (e₂ (a, i)).2)).2 = i
      rw [show ((a, (e₂ (a, i)).2) : D.Dart) = e₂ (a, i) from Prod.ext (ka i).symm rfl, (h2 _).1]
  rw [he₂] at this
  rcases this with e | e <;> simp [Diagram.PD.closedStrands, Diagram.PD.straightened, e₁, e]

theorem hasCurve_of_erases {X Y : OrientedDiagram} {cs : List Y.code.Crossing} (h : Erases Y cs X)
    (hpos : (∀ c, c ∈ cs) → 0 < Y.code.closedStrands cs) : HasCurve X := by
  obtain ⟨hl, f, r, -, hcs, -⟩ := h
  rcases Nat.eq_zero_or_pos X.code.numCrossings with h0 | h0
  · refine .inr ?_
    have := hpos fun c => (hcs c).2 fun x => absurd x.isLt (by omega)
    omega
  · exact .inl h0

theorem hasCurve_curl {v : Bool} {X Y : OrientedDiagram} (h : AddsCurl v X Y) :
    HasCurve X ∧ HasCurve Y := by
  obtain ⟨d, -, -, he⟩ := h
  exact ⟨hasCurve_of_erases he fun hall =>
    closedStrands_pos _ _ fun c => by simpa using hall c, .inl (Fin.pos d.1)⟩

theorem hasCurve_bigon {X Y : OrientedDiagram} {a b : Y.code.Dart} (h : IsBigon Y a b)
    (he : Erases Y [a.1, b.1] X) : HasCurve X ∧ HasCurve Y :=
  ⟨hasCurve_of_erases he fun hall =>
    closedStrands_pair_pos _ _ _ h.1 fun c => by simpa using hall c, .inl (Fin.pos a.1)⟩

/-- Isotopies and moves keep the property of having a curve. -/
theorem hasCurve_congr {X Y : OrientedDiagram} (h : X.Equivalent Y) :
    HasCurve X ↔ HasCurve Y := by
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
  | rel U V h =>
    have same : ∀ {U V : OrientedDiagram}, U.code.loops = V.code.loops →
        (U.code.Crossing ≃ V.code.Crossing) → (HasCurve U ↔ HasCurve V) := fun hl e => by
      rw [HasCurve, HasCurve, hl, show _ = _ from (Fintype.card_fin _).symm.trans
        ((Fintype.card_congr e).trans (Fintype.card_fin _))]
    have both : ∀ {U V : OrientedDiagram}, HasCurve U ∧ HasCurve V → (HasCurve U ↔ HasCurve V) :=
      fun h => iff_of_true h.1 h.2
    rcases h with ⟨hl, e, -⟩ | (h | h) | (⟨a, b, hb, -, -, -, h⟩ | ⟨a, b, hb, -, -, -, h⟩) |
      (⟨a, b, c, -, -, -, -, -, hl, e, -⟩ | ⟨a, b, c, -, -, -, -, -, hl, e, -⟩) |
      ((h | h) | (⟨a, b, hb, -, -, h⟩ | ⟨a, b, hb, -, -, h⟩) |
        (⟨a, b, c, -, -, -, -, hl, e, -⟩ | ⟨a, b, c, -, -, -, -, hl, e, -⟩) |
        (⟨a, b, c, -, -, -, -, hl, e, -⟩ | ⟨a, b, c, -, -, -, -, hl, e, -⟩))
    · exact same hl e
    · exact both (hasCurve_curl h)
    · exact (both (hasCurve_curl h)).symm
    · exact both (hasCurve_bigon hb h)
    · exact (both (hasCurve_bigon hb h)).symm
    · exact same hl e
    · exact (same hl e).symm
    · exact both (hasCurve_curl h)
    · exact (both (hasCurve_curl h)).symm
    · exact both (hasCurve_bigon hb h)
    · exact (both (hasCurve_bigon hb h)).symm
    · exact same hl e
    · exact (same hl e).symm
    · exact same hl e
    · exact (same hl e).symm

/-- Not all diagrams are equivalent: no diagram with a curve represents the empty link. -/
theorem not_equivalent_empty : ¬ virtualHopf.Equivalent (circles 0) := fun h => by
  rcases (hasCurve_congr h).1 (.inl (by decide)) with h | h <;> exact absurd h (by decide)

/-- A detour: a strand whose crossings are all virtual is taken round a classical crossing, by a
mixed move and two virtual second moves. -/
theorem equivalent_detour : detour.Equivalent detourDone :=
  .trans _ detourFlipped _
    (equivalent_of_move (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨(⟨2, by decide⟩, 0), (⟨4, by decide⟩, 2), (⟨3, by decide⟩, 1), by decide +kernel, by decide,
        by decide, by decide, by decide, turn5,
        0, by decide +kernel⟩))))))))) <|
  .trans _ detourHalf _
    (equivalent_of_move (.inr (.inr (.inr (.inr (.inr (.inl (.inr
      ⟨(⟨2, by decide⟩, 0), (⟨3, by decide⟩, 2), by decide, by decide, by decide, by decide +kernel,
        renum [0, 1, 4] (by decide), 0, by decide +kernel⟩))))))))
    (equivalent_of_move (.inr (.inr (.inr (.inr (.inr (.inl (.inr
      ⟨(⟨1, by decide⟩, 0), (⟨2, by decide⟩, 2), by decide, by decide, by decide, by decide +kernel,
        renum [0] (by decide), 0, by decide +kernel⟩))))))))

/-- The diagrams of one virtual link have one arrow polynomial, and so one `k`-degree. -/
theorem arrowPolynomial_congr {X Y : OrientedDiagram} (h : X.Equivalent Y)
    (hX : 0 < X.code.numComponentsB) :
    X.arrowPolynomial = Y.arrowPolynomial ∧
      kDegree X.arrowPolynomial = kDegree Y.arrowPolynomial :=
  ⟨(Arrow.invariant_of_equivalent h).2 hX,
    congrArg kDegree ((Arrow.invariant_of_equivalent h).2 hX)⟩

/-- Each of the moves keeps the arrow polynomial. -/
theorem arrowPolynomial_of_move {X Y : OrientedDiagram}
    (h : IsPlanarIsotopic X Y ∨ IsClassicalMove1 X Y ∨ IsClassicalMove2 X Y ∨
      IsClassicalMove3 X Y ∨ IsVirtualMove X Y) (hX : 0 < X.code.numComponentsB) :
    X.arrowPolynomial = Y.arrowPolynomial :=
  (arrowPolynomial_congr (equivalent_of_move h) hX).1

/-- The source's lower bound: the `k`-degree is at most the virtual crossing number. -/
theorem kDegree_le_virtualCrossingNumber {X : OrientedDiagram} (hX : 0 < X.code.numComponentsB) :
    kDegree X.arrowPolynomial ≤ X.virtualCrossingNumber :=
  kDegree_le_virtualCrossingNumber_of_invariant X X
    (fun _ hZ => (arrowPolynomial_congr hZ hX).1) (.refl _)

/-- The virtual Hopf link has virtual crossing number 1, as the source computes. -/
theorem virtualCrossingNumber_virtualHopf : virtualHopf.virtualCrossingNumber = 1 := by
  refine le_antisymm (((virtualCrossingNumber_spec virtualHopf).1 virtualHopf (.refl _)).trans
    (by decide)) ?_
  have h := kDegree_le_virtualCrossingNumber_of_invariant virtualHopf virtualHopf
    (fun Z hZ => (Arrow.invariant_of_equivalent hZ).2 (by decide +kernel)) (.refl _)
  rwa [ArrowPolynomialSanity.kDegree_virtualHopf] at h

/-- The virtual Hopf link is not the link of two circles. -/
theorem not_equivalent_virtualHopf_circles : ¬ virtualHopf.Equivalent (circles 2) := fun h => by
  have h1 := virtualCrossingNumber_congr h
  have h2 := (virtualCrossingNumber_spec (circles 2)).1 (circles 2) (.refl _)
  rw [← h1, virtualCrossingNumber_virtualHopf] at h2
  exact absurd h2 (by decide)

/-- **A circle with one virtual crossing is the unknot**, and the virtual trefoil is not. -/
theorem equivalent_circle_examples :
    kinkVirtual.Equivalent (circles 1) ∧ ¬ virtualTrefoil.Equivalent (circles 1) :=
  ⟨equivalent_kinkVirtual_circle, not_equivalent_virtualTrefoil_circle⟩

/-- The evaluation at `A = 2`, `K₂ = 1` and the other `Kᵢ = 0`. -/
noncomputable def evalTwo : MvPolynomial ℕ+ (LaurentPolynomial ℤ) →+* ℚ :=
  MvPolynomial.eval₂Hom (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero))
    fun k => if k = 2 then 1 else 0

theorem evalTwo_C (n : ℤ) : evalTwo (MvPolynomial.C (LaurentPolynomial.T n)) = 2 ^ n := by
  simp [evalTwo]

theorem evalTwo_writheFactor (X : OrientedDiagram) :
    evalTwo (MvPolynomial.C (X.writheFactor : LaurentPolynomial ℤ)) = (-8) ^ (-X.writhe) := by
  have h : Units.map (evalTwo.comp MvPolynomial.C).toMonoidHom
      (-(LaurentPolynomial.isUnit_T (R := ℤ) 3).unit) = Units.mk0 (-8 : ℚ) (by norm_num) := by
    ext
    simp [evalTwo_C]
    norm_num
  rw [ArrowPolynomialSanity.writheFactor_eq]
  show ((Units.map (evalTwo.comp MvPolynomial.C).toMonoidHom _ : ℚˣ) : ℚ) = _
  rw [map_zpow, h, Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- A circle has arrow polynomial 1. -/
theorem arrowPolynomial_circle : (circles 1).arrowPolynomial = 1 := by
  have hd : ArrowPolynomialSanity.stateData (circles 1) = {(0, 1, 0)} := by decide +kernel
  have hw : (circles 1).writhe = 0 := by decide +kernel
  rw [OrientedDiagram.arrowPolynomial, ArrowPolynomialSanity.writheFactor_eq,
    ArrowPolynomialSanity.arrowBracket_eq_stateData, hd, hw]
  simp

/-- The knot of Kishino is a virtual knot that is no unknot, as its arrow polynomial shows. -/
theorem not_equivalent_kishino : ¬ kishino.Equivalent (circles 1) := fun h => by
  have h1 := congrArg evalTwo ((Arrow.invariant_of_equivalent h).2 (by decide +kernel))
  rw [arrowPolynomial_circle, ArrowPolynomialSanity.arrowPolynomial_kishino] at h1
  simp [evalTwo, delta] at h1
  norm_num at h1

/-- The virtualised trefoil has the bracket of the unknot and is no unknot: the arrow polynomial
changes under virtualisation. -/
theorem not_equivalent_virtualisedTrefoil :
    ¬ virtualisedTrefoil.Equivalent (circles 1) := fun h => by
  have h1 := congrArg evalTwo ((Arrow.invariant_of_equivalent h).2 (by decide +kernel))
  rw [arrowPolynomial_circle, ArrowPolynomialSanity.arrowPolynomial_virtualisedTrefoil] at h1
  simp [evalTwo] at h1
  norm_num at h1

/-- The two virtual torus links of the source are the same picture with different directions and
are different virtual links. -/
theorem not_equivalent_virtualTorus : ¬ virtualTorus.Equivalent virtualTorusReversed := fun h => by
  have h1 := congrArg evalTwo ((Arrow.invariant_of_equivalent h).2 (by decide +kernel))
  rw [OrientedDiagram.arrowPolynomial, OrientedDiagram.arrowPolynomial, map_mul, map_mul,
    evalTwo_writheFactor, evalTwo_writheFactor,
    ArrowPolynomialSanity.arrowBracket_virtualTorus.1,
    ArrowPolynomialSanity.arrowBracket_virtualTorus.2,
    show virtualTorus.writhe = 3 by decide +kernel,
    show virtualTorusReversed.writhe = -3 by decide +kernel] at h1
  simp [evalTwo] at h1
  norm_num at h1

end Virtual.DiagramMovesSanity
