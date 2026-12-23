/-
Tests for nonpositively curved and special cube complexes.
-/
import Canon.Topology.SpecialCubeComplex
import Canon.Lemmas.Topology.CubeComplex.Examples
import Canon.Lemmas.Topology.CubeComplex.HypercubeBoundary
import Canon.Lemmas.Topology.CubeComplex.Labelling.Hyperplanes
import Canon.Lemmas.Topology.CubeComplex.MobiusThree
import Canon.Lemmas.Topology.CubeComplex.Salvetti
import Canon.Lemmas.Topology.CubeComplex.SpecialCovering
import Canon.Lemmas.Topology.CubeComplex.StandardCube
import Canon.Lemmas.Topology.CubeComplex.StandardCubeHyperplanes

/-!
# Tests for nonpositively curved and special cube complexes

* For complexes of dimension at most two the link condition is: the sides at a corner differ,
  corners are determined by their ends, and no three ends are pairwise adjacent.
* Special: the circle, the torus and two tori glued along a circle (the Salvetti complexes of a
  point, of an edge and of a path on three vertices), and the
  cube of every dimension, whose vertex links are simplices.
* Not nonpositively curved: a square with two adjacent sides folded together, two squares glued
  along their boundaries, and the boundary of the 3-cube.
* Not nonpositively curved either: the boundary of the 4-cube, whose vertex links are empty
  tetrahedra with all their triangles.
* In a special complex two ends at one vertex lie on different oriented hyperplanes, and span a
  square exactly when their hyperplanes cross: the local condition of Theorem 5.7 of
  Aschenbrenner, Friedl and Wilton. A complex with finitely many cubes has finitely many
  hyperplanes.
* The cube has one hyperplane for each direction, however many edges it has; the Möbius band of
  three squares is not special, which only a chain of parallel edges shows.
* A cube complex that covers a special one by a combinatorial map is special.
* A nonpositively curved complex is special exactly when its ends can be typed in a Salvetti
  complex so that each vertex link maps onto a full subcomplex: Theorem 5.7 of Aschenbrenner,
  Friedl and Wilton.
* The Salvetti complex of every finite graph is compact, connected and special, and its
  hyperplanes are the vertices of the graph, two crossing when they are joined.
* Nonpositively curved with exactly one of the four pathologies of hyperplanes: the Möbius band
  made of one square (one-sided), a square with bottom glued to right side (self-intersection),
  the Möbius band made of two squares (direct self-osculation), five squares of the 4-cube
  (inter-osculation).
-/

namespace CubeComplex.SpecialSanity

open SquareTable SquareTable.Example

universe u

variable (D : SquareTable)

/-- The ends at a corner of a square are its two ends. -/
theorem endsAt_square (q : D.Q) (c : Fin 2 → Bool) :
    D.complex.endsAt (n := 2) q c = {D.squareEnd q c 0, D.squareEnd q c 1} := by
  ext a
  exact Fin.exists_fin_two.trans
    (or_congr (D.isEdgeAt_square q c 0 a) (D.isEdgeAt_square q c 1 a))

/-- The end at a corner of an edge is that end. -/
theorem endsAt_edge (e : D.E) (c : Fin 1 → Bool) :
    D.complex.endsAt (n := 1) e c = {(e, c 0)} := by
  ext a
  exact ⟨fun ⟨i, hi⟩ => (D.isEdgeAt_edge e c i a).1 hi,
    fun ha => ⟨0, (D.isEdgeAt_edge e c 0 a).2 ha⟩⟩

/-- Adjacency in a square complex is adjacency in its table. -/
theorem adjacent_iff (a b : D.E × Bool) : D.complex.Adjacent a b ↔ D.TableAdjacent a b := by
  refine and_congr Iff.rfl (exists_congr fun q => exists_congr fun c => ?_)
  rw [endsAt_square D q c]
  constructor
  · intro h
    rcases Set.pair_eq_pair_iff.1 h with h | h
    · exact Or.inl h
    · exact Or.inr h
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · rw [h0, h1]
      rfl
    · rw [h0, h1]
      exact Set.pair_comm _ _

/-- Opposition in a square complex is opposition in its table. -/
theorem isOpposite_iff (a b : D.E × Bool) : D.complex.IsOpposite a b ↔ D.TableOpposite a b := by
  refine exists_congr fun q => exists_congr fun c => exists_congr fun i => exists_congr fun j =>
    and_congr Iff.rfl ?_
  exact and_congr ((D.isEdgeAt_square _ _ _ _).trans eq_comm)
    ((D.isEdgeAt_square _ _ _ _).trans eq_comm)

/-- The start of an oriented edge is the vertex of the table at that end. -/
theorem origin_eq_iff (a b : D.E × Bool) :
    End.origin (K := D.complex) a = End.origin (K := D.complex) b ↔
      D.endVertex a = D.endVertex b := by
  refine (D.cubeMap_eq_iff (n := 1) (m := 1) a.1 b.1 _ _).trans ?_
  simp [position, edgePosition_endPoint, endVertex]

/-- A labelling is constant on parallel oriented edges. -/
theorem eq_of_parallel {α : Type} {cls : D.E × Bool → α} (h : D.IsLabelling cls)
    {a b : D.E × Bool} (hab : D.complex.Parallel a b) : cls a = cls b := by
  induction hab with
  | rel a b hab => exact h a b ((isOpposite_iff D a b).1 hab)
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- The link condition in dimension at most two. -/
theorem isNonpositivelyCurved_of_table (h0 : D.CornersEmbedded) (h1 : D.CornersDetermined)
    (h2 : D.TriangleFree) : D.complex.IsNonpositivelyCurved := by
  refine ⟨fun n e c i j a hi hj => ?_, fun n e e' c c' h => ?_, fun s hs hp => ?_⟩
  · match n, e with
    | 0, _ => exact i.elim0
    | 1, _ => exact Subsingleton.elim _ _
    | 2, e =>
      have h' : D.squareEnd e c i = D.squareEnd e c j :=
        ((D.isEdgeAt_square e c i a).1 hi).symm.trans ((D.isEdgeAt_square e c j a).1 hj)
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd h' (h0 e c) | exact absurd h'.symm (h0 e c)
    | (_ + 3), e => exact (e : Empty).elim
  · match n, e, e' with
    | 0, e, e' =>
      rw [endsAt_edge D e c, endsAt_edge D e' c'] at h
      have h' : ((e, c 0) : D.E × Bool) = (e', c' 0) := Set.singleton_eq_singleton_iff.1 h
      obtain ⟨he, hc⟩ := Prod.mk.injEq _ _ _ _ ▸ h'
      exact ⟨he, funext fun i => by rw [show i = 0 from Fin.fin_one_eq_zero i]; exact hc⟩
    | 1, e, e' =>
      rw [endsAt_square D e c, endsAt_square D e' c'] at h
      exact h1 e c e' c' (Set.pair_eq_pair_iff.1 h)
    | (_ + 2), e, _ => exact (e : Empty).elim
  · obtain ⟨a, ha⟩ := hs
    by_cases hb : ∃ b ∈ s, b ≠ a
    · obtain ⟨b, hb, hba⟩ := hb
      obtain ⟨hne, q, c, hqc⟩ := hp ha hb hba.symm
      refine ⟨2, q, c, hqc.trans (Set.Subset.antisymm ?_ ?_)⟩
      · rintro d (rfl | rfl) <;> assumption
      · intro d hd
        by_contra hd'
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hd'
        exact h2 a b ((adjacent_iff D a b).1 ⟨hne, q, c, hqc⟩) d
          ((adjacent_iff D b d).1 (hp hb hd (Ne.symm hd'.2)))
          ((adjacent_iff D a d).1 (hp ha hd (Ne.symm hd'.1)))
    · push Not at hb
      refine ⟨1, a.1, fun _ => a.2, (endsAt_edge D a.1 _).trans ?_⟩
      exact Set.Subset.antisymm (fun d hd => Set.mem_singleton_iff.1 hd ▸ ha)
        fun d hd => hb d hd

/-- A labelling that tells every oriented edge from its reverse shows two-sidedness. -/
theorem twoSided_of_label {α : Type} {cls : D.E × Bool → α} (hl : D.IsLabelling cls)
    (h : ∀ a : D.E × Bool, cls a ≠ cls (a.1, !a.2)) : D.complex.HyperplanesTwoSided :=
  fun a ha => h a (eq_of_parallel D hl ha)

/-- A labelling that tells adjacent edges apart excludes self-intersection. -/
theorem noSelfIntersection_of_label {α : Type} {cls : D.E × Bool → α} (hl : D.IsLabelling cls)
    (h : ∀ a b, D.TableAdjacent a b → ¬D.Related cls a b) :
    ¬D.complex.HasSelfIntersection := by
  rintro ⟨a, b, hab, hs⟩
  exact h a b ((adjacent_iff D a b).1 hab)
    (hs.imp (eq_of_parallel D hl) (eq_of_parallel D hl))

/-- A labelling that tells nonadjacent edges at one vertex apart excludes direct
self-osculation. -/
theorem noDirectSelfOsculation_of_label {α : Type} {cls : D.E × Bool → α}
    (hl : D.IsLabelling cls)
    (h : ∀ a b, a ≠ b → D.endVertex a = D.endVertex b → cls a = cls b → D.TableAdjacent a b) :
    ¬D.complex.HasDirectSelfOsculation := by
  rintro ⟨a, b, hne, ho, hp, hn⟩
  exact hn ((adjacent_iff D a b).2
    (h a b hne ((origin_eq_iff D a b).1 ho) (eq_of_parallel D hl hp)))

/-- A labelling without crossing osculations excludes inter-osculation. -/
theorem noInterOsculation_of_label {α : Type} {cls : D.E × Bool → α} (hl : D.IsLabelling cls)
    (h : D.NoCrossingOsculation cls) : ¬D.complex.HasInterOsculation := by
  rintro ⟨a, b, a', b', hab, ⟨hadj, ha, hb⟩, ho, hn⟩
  rcases h a b ((origin_eq_iff D a b).1 ho) (fun hx => hn ((adjacent_iff D a b).2 hx)) with
    (hs | hs | hs | hs) | hs
  · exact hab (Or.inl (hs ▸ Relation.EqvGen.refl a))
  · subst hs
    refine hab (Or.inr ?_)
    change Relation.EqvGen _ a (a.1, !(!a.2))
    rw [Bool.not_not]
    exact Relation.EqvGen.refl a
  · exact hab (Or.inl (Relation.EqvGen.rel _ _ ((isOpposite_iff D _ _).2 hs)))
  · exact hab (Or.inr (Relation.EqvGen.rel _ _ ((isOpposite_iff D _ _).2 hs)))
  · exact hs a' b' ((adjacent_iff D a' b').1 hadj)
      ⟨ha.imp (eq_of_parallel D hl) (eq_of_parallel D hl),
        hb.imp (eq_of_parallel D hl) (eq_of_parallel D hl)⟩

/-- The circle with one vertex and one edge is special. -/
theorem isSpecial_loop : loop.complex.IsSpecial := by
  have hl : loop.IsLabelling (id : loop.E × Bool → _) := fun a b ⟨q, _⟩ => q.elim0
  refine ⟨isNonpositivelyCurved_of_table _ (fun q => q.elim0) (fun q => q.elim0)
    (fun a b ⟨_, q, _⟩ => q.elim0), twoSided_of_label _ hl ?_,
    noSelfIntersection_of_label _ hl ?_, noDirectSelfOsculation_of_label _ hl ?_,
    noInterOsculation_of_label _ hl ?_⟩
  · intro a
    simp [Prod.ext_iff]
  · rintro a b ⟨_, q, _⟩
    exact q.elim0
  · exact fun a b hne _ h => absurd h hne
  · refine fun a b _ _ => Or.inr ?_
    rintro a' b' ⟨_, q, _⟩
    exact q.elim0

/-- The torus with one vertex, two edges and one square is special. -/
theorem isSpecial_torus : torus.complex.IsSpecial :=
  have hl : torus.IsLabelling (id : Fin 2 × Bool → _) := by decide +kernel
  ⟨isNonpositivelyCurved_of_table _ (by decide +kernel) (by decide +kernel) (by decide +kernel),
    twoSided_of_label _ hl (by decide +kernel),
    noSelfIntersection_of_label _ hl (by decide +kernel),
    noDirectSelfOsculation_of_label _ hl (by decide +kernel),
    noInterOsculation_of_label _ hl (by decide +kernel)⟩

/-- The labels of the hyperplanes of the one-square Möbius band. -/
def mobiusOneClass (a : Fin 3 × Bool) : Fin 3 :=
  if a.1 = 0 then 0 else if a.2 then 1 else 2

/-- The Möbius band of one square is nonpositively curved, has a one-sided hyperplane and no
other pathology, so it is not special. -/
theorem mobiusOne_oneSided :
    mobiusOne.complex.IsNonpositivelyCurved ∧ ¬mobiusOne.complex.HyperplanesTwoSided ∧
      ¬mobiusOne.complex.HasSelfIntersection ∧ ¬mobiusOne.complex.HasDirectSelfOsculation ∧
      ¬mobiusOne.complex.HasInterOsculation ∧ ¬mobiusOne.complex.IsSpecial := by
  have hl : mobiusOne.IsLabelling mobiusOneClass := by decide +kernel
  have h : ¬mobiusOne.complex.HyperplanesTwoSided := fun h =>
    h ((0, false) : Fin 3 × Bool)
      (Relation.EqvGen.rel _ _ ((isOpposite_iff mobiusOne ((0, false) : Fin 3 × Bool)
        ((0, true) : Fin 3 × Bool)).2 (show mobiusOne.TableOpposite ((0, false) : Fin 3 × Bool)
          ((0, true) : Fin 3 × Bool) by decide +kernel)))
  exact ⟨isNonpositivelyCurved_of_table _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel), h, noSelfIntersection_of_label _ hl (by decide +kernel),
    noDirectSelfOsculation_of_label _ hl (by decide +kernel),
    noInterOsculation_of_label _ hl (by decide +kernel), fun hs => h hs.2.1⟩

/-- The label of the single hyperplane, with orientation, of the crossed square. -/
def crossedClass (a : Fin 3 × Bool) : Bool :=
  a.2

/-- A square with bottom glued to right side is nonpositively curved, its hyperplane intersects
itself and has no other pathology, so it is not special. -/
theorem crossed_selfIntersection :
    crossed.complex.IsNonpositivelyCurved ∧ crossed.complex.HyperplanesTwoSided ∧
      crossed.complex.HasSelfIntersection ∧ ¬crossed.complex.HasDirectSelfOsculation ∧
      ¬crossed.complex.HasInterOsculation ∧ ¬crossed.complex.IsSpecial := by
  have hl : crossed.IsLabelling crossedClass := by decide +kernel
  have h01 : crossed.complex.Parallel ((0, false) : Fin 3 × Bool) ((1, false) : Fin 3 × Bool) :=
    Relation.EqvGen.rel _ _ ((isOpposite_iff _ _ _).2 (by decide +kernel))
  have h02 : crossed.complex.Parallel ((0, false) : Fin 3 × Bool) ((2, false) : Fin 3 × Bool) :=
    Relation.EqvGen.rel _ _ ((isOpposite_iff _ _ _).2 (by decide +kernel))
  have h : crossed.complex.HasSelfIntersection :=
    ⟨((0, false) : Fin 3 × Bool), ((1, false) : Fin 3 × Bool),
      (adjacent_iff _ _ _).2 (by decide +kernel), Or.inl h01⟩
  have hrev : ∀ a b, crossed.complex.Parallel a b →
      crossed.complex.Parallel (a.1, !a.2) (b.1, !b.2) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      refine Relation.EqvGen.rel _ _ ((isOpposite_iff _ _ _).2 ?_)
      have key : ∀ x y : Fin 3 × Bool, crossed.TableOpposite x y →
          crossed.TableOpposite (x.1, !x.2) (y.1, !y.2) := by decide +kernel
      exact key a b ((isOpposite_iff crossed a b).1 hab)
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans _ _ _ ih'
  have hall : ∀ a : Fin 3, crossed.complex.Parallel ((0, false) : Fin 3 × Bool)
      ((a, false) : Fin 3 × Bool) := by
    intro a
    match a with
    | 0 => exact Relation.EqvGen.refl _
    | 1 => exact h01
    | 2 => exact h02
  refine ⟨isNonpositivelyCurved_of_table _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel), twoSided_of_label _ hl (by decide +kernel), h,
    noDirectSelfOsculation_of_label _ hl (by decide +kernel), ?_, fun hs => hs.2.2.1 h⟩
  rintro ⟨⟨a, x⟩, ⟨b, y⟩, _, _, hab, -, -, -⟩
  refine hab ?_
  have hp := (hall a).symm.trans _ _ _ (hall b)
  cases x <;> cases y
  · exact Or.inl hp
  · exact Or.inr hp
  · exact Or.inr (hrev _ _ hp)
  · exact Or.inl (hrev _ _ hp)

/-- The labels of the hyperplanes, with orientation, of the two-square Möbius band. -/
def mobiusTwoClass (a : Fin 5 × Bool) : Bool × Bool :=
  (decide ((a.1 : ℕ) < 2), a.2)

/-- The Möbius band of two squares is nonpositively curved, a hyperplane directly osculates
itself, and there is no other pathology, so it is not special. -/
theorem mobiusTwo_directSelfOsculation :
    mobiusTwo.complex.IsNonpositivelyCurved ∧ mobiusTwo.complex.HyperplanesTwoSided ∧
      ¬mobiusTwo.complex.HasSelfIntersection ∧ mobiusTwo.complex.HasDirectSelfOsculation ∧
      ¬mobiusTwo.complex.HasInterOsculation ∧ ¬mobiusTwo.complex.IsSpecial := by
  have hl : mobiusTwo.IsLabelling mobiusTwoClass := by decide +kernel
  have h : mobiusTwo.complex.HasDirectSelfOsculation :=
    ⟨((0, false) : Fin 5 × Bool), ((1, false) : Fin 5 × Bool),
      (show ((0, false) : Fin 5 × Bool) ≠ (1, false) by decide +kernel),
      (origin_eq_iff _ _ _).2 (by decide +kernel),
      Relation.EqvGen.rel _ _ ((isOpposite_iff _ _ _).2 (by decide +kernel)),
      fun hx => absurd ((adjacent_iff _ _ _).1 hx) (by decide +kernel)⟩
  exact ⟨isNonpositivelyCurved_of_table _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel), twoSided_of_label _ hl (by decide +kernel),
    noSelfIntersection_of_label _ hl (by decide +kernel), h,
    noInterOsculation_of_label _ hl (by decide +kernel), fun hs => hs.2.2.2.1 h⟩

/-- The hyperplane of each edge of the five squares: the coordinate in which it moves and the
crossed class. -/
def fiveSquaresClass (a : Fin 16 × Bool) : Fin 16 × Bool :=
  ((![0, 1, 0, 1, 4, 1, 4, 7, 1, 7, 10, 0, 10, 13, 0, 13] : Fin 16 → Fin 16) a.1, a.2)

/-- The finite facts about the table of the five squares. -/
theorem fiveSquares_table :
    fiveSquares.CornersEmbedded ∧ fiveSquares.CornersDetermined ∧ fiveSquares.TriangleFree :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The labels of the five squares are constant on opposite sides. -/
theorem isLabelling_fiveSquaresClass : fiveSquares.IsLabelling fiveSquaresClass := by
  decide +kernel

/-- The labels of the five squares tell reversed edges, and adjacent edges, apart. -/
theorem fiveSquaresClass_apart :
    (∀ a : Fin 16 × Bool, fiveSquaresClass a ≠ fiveSquaresClass (a.1, !a.2)) ∧
      ∀ a b, fiveSquares.TableAdjacent a b → ¬fiveSquares.Related fiveSquaresClass a b :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- The labels of the five squares tell nonadjacent edges at one vertex apart. -/
theorem fiveSquaresClass_osculation : ∀ a b : Fin 16 × Bool, a ≠ b →
    fiveSquares.endVertex a = fiveSquares.endVertex b →
    fiveSquaresClass a = fiveSquaresClass b → fiveSquares.TableAdjacent a b := by
  decide +kernel

/-- Five squares of the 4-cube are nonpositively curved, two hyperplanes inter-osculate, and
there is no other pathology, so the complex is not special. -/
theorem fiveSquares_interOsculation :
    fiveSquares.complex.IsNonpositivelyCurved ∧ fiveSquares.complex.HyperplanesTwoSided ∧
      ¬fiveSquares.complex.HasSelfIntersection ∧
      ¬fiveSquares.complex.HasDirectSelfOsculation ∧
      fiveSquares.complex.HasInterOsculation ∧ ¬fiveSquares.complex.IsSpecial := by
  have hl : fiveSquares.IsLabelling fiveSquaresClass := isLabelling_fiveSquaresClass
  have h : fiveSquares.complex.HasInterOsculation := by
    refine ⟨((14, false) : Fin 16 × Bool), ((8, false) : Fin 16 × Bool),
      ((0, false) : Fin 16 × Bool), ((1, false) : Fin 16 × Bool), ?_,
      ⟨(adjacent_iff _ _ _).2 (by decide +kernel), Or.inl ?_, Or.inl ?_⟩,
      (origin_eq_iff _ _ _).2 (by decide +kernel),
      fun hx => absurd ((adjacent_iff _ _ _).1 hx) (by decide +kernel)⟩
    · rintro (hp | hp) <;> exact absurd (eq_of_parallel _ hl hp) (by decide +kernel)
    · exact (Relation.EqvGen.rel _ _ ((isOpposite_iff fiveSquares ((14, false) : Fin 16 × Bool)
        ((11, false) : Fin 16 × Bool)).2 (by decide +kernel))).trans _ _ _
          (Relation.EqvGen.rel _ _ ((isOpposite_iff fiveSquares ((11, false) : Fin 16 × Bool)
            ((0, false) : Fin 16 × Bool)).2 (by decide +kernel)))
    · exact (Relation.EqvGen.rel _ _ ((isOpposite_iff fiveSquares ((8, false) : Fin 16 × Bool)
        ((5, false) : Fin 16 × Bool)).2 (by decide +kernel))).trans _ _ _
          (Relation.EqvGen.rel _ _ ((isOpposite_iff fiveSquares ((5, false) : Fin 16 × Bool)
            ((1, false) : Fin 16 × Bool)).2 (by decide +kernel)))
  exact ⟨isNonpositivelyCurved_of_table _ fiveSquares_table.1 fiveSquares_table.2.1
      fiveSquares_table.2.2, twoSided_of_label _ hl fiveSquaresClass_apart.1,
    noSelfIntersection_of_label _ hl fiveSquaresClass_apart.2,
    noDirectSelfOsculation_of_label _ hl fiveSquaresClass_osculation, h, fun hs => hs.2.2.2.2 h⟩

/-- A square with two adjacent sides folded together is not nonpositively curved. -/
theorem not_isNonpositivelyCurved_folded : ¬folded.complex.IsNonpositivelyCurved := fun h =>
  absurd (h.1 2 (0 : Fin 1) (fun _ => false) 0 1 ((0, false) : Fin 3 × Bool)
    ((folded.isEdgeAt_square _ _ _ _).2 (by decide +kernel))
    ((folded.isEdgeAt_square _ _ _ _).2 (by decide +kernel))) (show (0 : Fin 2) ≠ 1 by decide)

/-- Two squares glued along their boundaries are not nonpositively curved. -/
theorem not_isNonpositivelyCurved_pillow : ¬pillow.complex.IsNonpositivelyCurved := fun h =>
  absurd (h.2.1 1 (0 : Fin 2) (1 : Fin 2) (fun _ => false) (fun _ => false) (by
    rw [endsAt_square pillow (0 : Fin 2), endsAt_square pillow (1 : Fin 2)]
    rfl)).1 (show (0 : Fin 2) ≠ 1 by decide)

/-- The boundary of the 3-cube is not nonpositively curved: its vertex links are empty
triangles. -/
theorem not_isNonpositivelyCurved_cubeBoundary :
    ¬cubeBoundary.complex.IsNonpositivelyCurved := by
  intro h
  let t : Finset (Fin 12 × Bool) := {(0, false), (1, false), (8, false)}
  have hadj : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → cubeBoundary.TableAdjacent a b := by decide +kernel
  obtain ⟨n, e, c, he⟩ := h.2.2 (t : Finset (Fin 12 × Bool))
    ⟨((0, false) : Fin 12 × Bool), (show ((0, false) : Fin 12 × Bool) ∈ t by decide +kernel)⟩
    fun a ha b hb hne => (adjacent_iff cubeBoundary a b).2 (hadj a ha b hb hne)
  have hcard : t.card = 3 := by decide +kernel
  match n, e with
  | 0, e =>
    have hz : ((0, false) : Fin 12 × Bool) ∈ cubeBoundary.complex.endsAt (n := 0) e c := by
      rw [he]
      exact (show ((0, false) : Fin 12 × Bool) ∈ t by decide +kernel)
    obtain ⟨i, -⟩ := hz
    exact i.elim0
  | 1, e =>
    have he' : ({(e, c 0)} : Set (Fin 12 × Bool)) = (t : Set (Fin 12 × Bool)) :=
      (endsAt_edge cubeBoundary e c).symm.trans he
    have h1 : t = {(e, c 0)} :=
      Finset.coe_injective (he'.symm.trans (Finset.coe_singleton _).symm)
    have : t.card = 1 := (congrArg Finset.card h1).trans (Finset.card_singleton _)
    omega
  | 2, e =>
    have he' : ({cubeBoundary.squareEnd e c 0, cubeBoundary.squareEnd e c 1} :
        Set (Fin 12 × Bool)) = (t : Set (Fin 12 × Bool)) :=
      (endsAt_square cubeBoundary e c).symm.trans he
    have h1 : t = {cubeBoundary.squareEnd e c 0, cubeBoundary.squareEnd e c 1} :=
      Finset.coe_injective (he'.symm.trans (Finset.coe_pair).symm)
    have h2 : t.card ≤ 2 := h1 ▸ Finset.card_le_two
    omega
  | (_ + 3), e => exact (e : Empty).elim

/-- Being a cube complex and being nonpositively curved are two things, so that the link
condition says something: the circle is a cube complex that satisfies it, and the boundary of the
3-cube is a cube complex that does not. -/
theorem cubeComplex_curved_and_not :
    (∃ K : CubeComplex loop.Space, K.IsNonpositivelyCurved) ∧
      ∃ K : CubeComplex cubeBoundary.Space, ¬K.IsNonpositivelyCurved :=
  ⟨⟨loop.complex, isSpecial_loop.1⟩,
    ⟨cubeBoundary.complex, not_isNonpositivelyCurved_cubeBoundary⟩⟩

/-- A special complex is nonpositively curved. -/
theorem isNonpositivelyCurved_of_isSpecial {X : Type*} [TopologicalSpace X] {K : CubeComplex X}
    (h : K.IsSpecial) : K.IsNonpositivelyCurved :=
  h.1

/-- In a special complex different ends at one vertex are never parallel, so the vertex link
maps injectively to the oriented hyperplanes. -/
theorem eq_of_parallel_of_isSpecial {X : Type*} [TopologicalSpace X] {K : CubeComplex X}
    (h : K.IsSpecial) {a b : K.End} (ho : a.origin = b.origin) (hp : K.Parallel a b) : a = b := by
  by_contra hne
  by_cases hadj : K.Adjacent a b
  · exact h.2.2.1 ⟨a, b, hadj, Or.inl hp⟩
  · exact h.2.2.2.1 ⟨a, b, hne, ho, hp, hadj⟩

/-- In a special complex two ends at one vertex span a square exactly when their hyperplanes are
different and cross somewhere. -/
theorem adjacent_iff_of_isSpecial {X : Type*} [TopologicalSpace X] {K : CubeComplex X}
    (h : K.IsSpecial) {a b : K.End} (ho : a.origin = b.origin) :
    K.Adjacent a b ↔ ¬K.SameHyperplane a b ∧
      ∃ a' b', K.Adjacent a' b' ∧ K.SameHyperplane a a' ∧ K.SameHyperplane b b' := by
  constructor
  · exact fun hadj => ⟨fun hs => h.2.2.1 ⟨a, b, hadj, hs⟩, a, b, hadj,
      Or.inl (Relation.EqvGen.refl a), Or.inl (Relation.EqvGen.refl b)⟩
  · rintro ⟨hne, a', b', hcross⟩
    by_contra hadj
    exact h.2.2.2.2 ⟨a, b, a', b', hne, hcross, ho, hadj⟩

/-- A complex with finitely many cubes has finitely many hyperplanes. -/
theorem exists_finset_sameHyperplane {X : Type*} [TopologicalSpace X] (K : CubeComplex X)
    [Finite (Σ n, K.cell n)] : ∃ s : Finset K.End, ∀ a, ∃ b ∈ s, K.SameHyperplane a b := by
  have : Finite (K.cell 1) := Finite.of_injective (fun e => (⟨1, e⟩ : Σ n, K.cell n))
    fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  have := Fintype.ofFinite K.End
  exact ⟨Finset.univ, fun a => ⟨a, Finset.mem_univ a, Or.inl (Relation.EqvGen.refl a)⟩⟩

/-- The Salvetti complex of the path on three vertices: two tori glued along a circle. -/
abbrev pathSalvetti : SquareTable where
  V := Fin 1
  E := Fin 3
  Q := Fin 2
  vert _ _ := 0
  side q i _ := if i = 0 then (1, false) else (if q = 0 then 0 else 2, false)
  compat := by decide

/-- The Salvetti complex of the path on three vertices is special, and not every pair of its
loops spans a square. -/
theorem isSpecial_pathSalvetti :
    pathSalvetti.complex.IsSpecial ∧
      ¬pathSalvetti.complex.Adjacent ((0, false) : Fin 3 × Bool) ((2, false) : Fin 3 × Bool) :=
  have hl : pathSalvetti.IsLabelling (id : Fin 3 × Bool → _) := by decide +kernel
  ⟨⟨isNonpositivelyCurved_of_table _ (by decide +kernel) (by decide +kernel) (by decide +kernel),
    twoSided_of_label _ hl (by decide +kernel),
    noSelfIntersection_of_label _ hl (by decide +kernel),
    noDirectSelfOsculation_of_label _ hl (by decide +kernel),
    noInterOsculation_of_label _ hl (by decide +kernel)⟩,
    fun h => absurd ((adjacent_iff pathSalvetti ((0, false) : Fin 3 × Bool)
      ((2, false) : Fin 3 × Bool)).1 h) (by decide +kernel)⟩

/-- The Möbius band of three squares is nonpositively curved and not special: following opposite
sides through its three squares leads from an edge to its reverse. -/
theorem mobiusThree_not_isSpecial :
    mobiusThree.complex.IsNonpositivelyCurved ∧ ¬mobiusThree.complex.IsSpecial := by
  refine ⟨isNonpositivelyCurved_of_table _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel), fun h => h.2.1 ((0, false) : Fin 9 × Bool) ?_⟩
  have step : ∀ a b : Fin 9 × Bool, mobiusThree.TableOpposite a b →
      mobiusThree.complex.Parallel a b :=
    fun a b hab => Relation.EqvGen.rel _ _ ((isOpposite_iff mobiusThree a b).2 hab)
  exact ((step (0, false) (1, false) (by decide +kernel)).trans _ _ _
    (step (1, false) (2, false) (by decide +kernel))).trans _ _ _
      (step (2, false) (0, true) (by decide +kernel))

/-- The Salvetti complex of every finite graph is a compact connected special cube complex; its
hyperplanes correspond to the vertices of the graph, and two of them cross exactly when the
vertices are joined by an edge. -/
theorem isSpecial_salvetti {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) :
    CompactSpace (Salvetti.Space G) ∧ PathConnectedSpace (Salvetti.Space G) ∧
      (Salvetti.complex G).IsSpecial ∧
      ∀ v w, ((Salvetti.complex G).SameHyperplane (Salvetti.endOf v false)
          (Salvetti.endOf w false) ↔ v = w) ∧
        ((∃ a b, (Salvetti.complex G).Adjacent a b ∧
          (Salvetti.complex G).SameHyperplane (Salvetti.endOf v false) a ∧
          (Salvetti.complex G).SameHyperplane (Salvetti.endOf w false) b) ↔ G.Adj v w) :=
  ⟨Salvetti.compactSpace G, Salvetti.pathConnectedSpace G, Salvetti.isSpecial G, fun v w =>
    ⟨by rw [Salvetti.sameHyperplane_iff, Salvetti.direction_endOf, Salvetti.direction_endOf],
      by rw [Salvetti.crossing_iff, Salvetti.direction_endOf, Salvetti.direction_endOf]⟩⟩

/-- A covering space of a special cube complex, with the lifted cubes, is special. -/
theorem isSpecial_of_covering {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : CubeComplex X} {L : CubeComplex Y} {f : X → Y} (hL : L.IsSpecial)
    (h : K.IsCombinatorialMap L f) (hf : IsCoveringMap f) : K.IsSpecial :=
  hL.of_isCoveringMap h hf

/-- **The criterion of Haglund and Wise**: a nonpositively curved complex is special exactly when
its oriented edges can be typed by the oriented loops of the Salvetti complex of some graph so
that opposite sides of squares have one type, reversal reverses the type, and the link of each
vertex goes injectively onto a full subcomplex of the link of the Salvetti complex. -/
theorem isSpecial_iff_exists_typing {X : Type u} [TopologicalSpace X] (K : CubeComplex X) :
    K.IsSpecial ↔ K.IsNonpositivelyCurved ∧
      ∃ (V : Type u) (G : SimpleGraph V) (τ : K.End → V × Bool),
        (∀ a b, K.IsOpposite a b → τ a = τ b) ∧
        (∀ a : K.End, τ a.reverse = ((τ a).1, !(τ a).2)) ∧
        (∀ a b : K.End, a.origin = b.origin → τ a = τ b → a = b) ∧
        ∀ a b : K.End, a.origin = b.origin → a ≠ b →
          (K.Adjacent a b ↔ G.Adj (τ a).1 (τ b).1) := by
  constructor
  · intro h
    refine ⟨h.1, K.Hyperplane, K.crossingGraph, endLetter,
      fun a b hab => (endLetter_eq_iff h).2 (Relation.EqvGen.rel _ _ hab),
      fun a => by rw [endLetter_reverse h]; rfl,
      fun a b ho he => eq_of_endLetter_eq h ho he,
      fun a b ho _ => ⟨crossingGraph_adj_of_adjacent h, adjacent_of_crossingGraph_adj h ho⟩⟩
  · rintro ⟨hN, V, G, τ, hopp, hrev, hinj, hadj⟩
    have hpar : ∀ {a b : K.End}, K.Parallel a b → τ a = τ b := fun hp => by
      induction hp with
      | rel a b hab => exact hopp a b hab
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih ih' => exact ih.trans ih'
    have hhyp : ∀ {a b : K.End}, K.SameHyperplane a b → (τ a).1 = (τ b).1 := fun hs => by
      rcases hs with hs | hs
      · rw [hpar hs]
      · rw [hpar hs, hrev]
    have hcross : ∀ {a b : K.End}, K.Adjacent a b → G.Adj (τ a).1 (τ b).1 := fun hab =>
      (hadj _ _ hab.origin_eq hab.1).1 hab
    refine ⟨hN, fun a ha => ?_, ?_, ?_, ?_⟩
    · exact Bool.not_ne_self _ (congrArg Prod.snd ((hpar ha).trans (hrev a))).symm
    · rintro ⟨a, b, hab, hs⟩
      exact G.irrefl (hhyp hs ▸ hcross hab)
    · rintro ⟨a, b, hne, ho, hp, -⟩
      exact hne (hinj a b ho (hpar hp))
    · rintro ⟨a, b, a', b', hns, ⟨hab, ha, hb⟩, ho, hn⟩
      have hne : a ≠ b := fun e => hns (e ▸ Or.inl (Relation.EqvGen.refl a))
      exact hn ((hadj a b ho hne).2 (by rw [hhyp ha, hhyp hb]; exact hcross hab))

/-! ### The cube of every dimension -/

section Cube

open CubeComplex.StandardCube

variable {N : ℕ}

/-- The ends at a corner of a face are the ends at that vertex in its free directions. -/
theorem endsAt_face {n : ℕ} (e : Face N n) (c : Fin n → Bool) :
    (StandardCube.complex N).endsAt e c =
      endOf (cornerVertex e c) '' Set.range e.free := by
  ext a
  refine Iff.intro (fun ⟨i, hi⟩ => ⟨e.free i, ⟨i, rfl⟩, ((isEdgeAt_iff e c i a).1 hi).symm⟩) ?_
  rintro ⟨_, ⟨i, rfl⟩, rfl⟩
  exact ⟨i, (isEdgeAt_iff e c i _).2 rfl⟩

/-- Adjacent ends of the cube have one vertex and different directions, and conversely. -/
theorem adjacent_cube_iff (a b : (StandardCube.complex N).End) :
    (StandardCube.complex N).Adjacent a b ↔ vertex a = vertex b ∧ direction a ≠ direction b := by
  constructor
  · rintro ⟨hne, e, c, h⟩
    replace h := (endsAt_face e c).symm.trans h
    obtain ⟨i, -, ha⟩ : a ∈ endOf (cornerVertex e c) '' Set.range e.free := h ▸ Or.inl rfl
    obtain ⟨j, -, hb⟩ : b ∈ endOf (cornerVertex e c) '' Set.range e.free := h ▸ Or.inr rfl
    subst ha hb
    simp only [vertex_endOf, direction_endOf, true_and]
    exact fun hij => hne (hij ▸ rfl)
  · rintro ⟨hv, hd⟩
    refine ⟨fun h => hd (h ▸ rfl), ?_⟩
    have hcard : ({direction a, direction b} : Finset (Fin N)).card = 2 := Finset.card_pair hd
    set f := ({direction a, direction b} : Finset (Fin N)).orderEmbOfFin hcard with hf
    have hrange : Set.range f = {direction a, direction b} := by
      rw [hf, Finset.range_orderEmbOfFin, Finset.coe_pair]
    let e : Face N 2 := ⟨f, fun j => if ∃ i, f i = j then false else vertex a j,
      fun i => if_pos ⟨i, rfl⟩⟩
    refine ⟨e, fun i => vertex a (f i), ?_⟩
    have hw : cornerVertex e (fun i => vertex a (f i)) = vertex a := funext fun j => by
      by_cases hj : ∃ i, f i = j
      · obtain ⟨i, rfl⟩ := hj
        exact cornerVertex_free e _ i
      · rw [cornerVertex_fixed e _ fun i hi => hj ⟨i, hi⟩]
        exact if_neg hj
    refine (endsAt_face e _).trans ?_
    rw [hw, hrange, Set.image_pair, endOf_vertex, hv, endOf_vertex]

/-- Parallel oriented edges of the cube have one direction and one value there. -/
theorem eq_of_parallel_cube {a b : (StandardCube.complex N).End}
    (h : (StandardCube.complex N).Parallel a b) :
    direction a = direction b ∧ vertex a (direction a) = vertex b (direction b) := by
  induction h with
  | rel a b h =>
    obtain ⟨e, c, i, j, hij, ha, hb⟩ := h
    replace ha := (isEdgeAt_iff e c i a).1 ha
    replace hb := (isEdgeAt_iff e _ i b).1 hb
    subst ha hb
    simp only [vertex_endOf, direction_endOf, true_and]
    exact (cornerVertex_free e c i).trans
      ((cornerVertex_free e _ i).trans (Function.update_of_ne hij _ _)).symm
  | refl a => exact ⟨rfl, rfl⟩
  | symm a b _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans a b c _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩

/-- The cube has one hyperplane for each direction: its edges of one direction, far more than
one square joins, are dual to one hyperplane, and edges of two directions never are. -/
theorem sameHyperplane_cube_iff (a b : (StandardCube.complex N).End) :
    (StandardCube.complex N).SameHyperplane a b ↔ direction a = direction b := by
  refine ⟨?_, sameHyperplane_of_direction_eq⟩
  rintro (h | h)
  · exact (eq_of_parallel_cube h).1
  · exact (eq_of_parallel_cube h).1

/-- The cube of every dimension is special. -/
theorem isSpecial_cube (N : ℕ) : (StandardCube.complex N).IsSpecial := by
  have hrev : ∀ a : (StandardCube.complex N).End,
      direction a.reverse = direction a ∧
        vertex a.reverse (direction a) = !vertex a (direction a) := fun a => by
    simp [End.reverse, direction, vertex]
  have hsame : ∀ a b, (StandardCube.complex N).SameHyperplane a b →
      direction a = direction b := by
    rintro a b (h | h)
    · exact (eq_of_parallel_cube h).1
    · exact (eq_of_parallel_cube h).1.trans (hrev b).1
  refine ⟨⟨fun n e c i j a hi hj => ?_, fun n e e' c c' h => ?_, fun s hs hp => ?_⟩,
    fun a ha => ?_, ?_, ?_, ?_⟩
  · have := congrArg direction
      (((isEdgeAt_iff e c i a).1 hi).symm.trans ((isEdgeAt_iff e c j a).1 hj))
    rw [direction_endOf, direction_endOf] at this
    exact e.free.injective this
  · replace h := ((endsAt_face e c).symm.trans h).trans (endsAt_face e' c')
    have hw : cornerVertex e c = cornerVertex e' c' := by
      obtain ⟨j, -, hj⟩ : endOf (cornerVertex e c) (e.free 0) ∈
          endOf (cornerVertex e' c') '' Set.range e'.free := h ▸ ⟨_, ⟨0, rfl⟩, rfl⟩
      have := congrArg vertex hj
      rw [vertex_endOf, vertex_endOf] at this
      exact this.symm
    rw [← hw] at h
    have hr : Set.range e.free = Set.range e'.free :=
      Set.image_injective.2 (fun x y hxy => by simpa [direction_endOf] using congrArg direction hxy) h
    have hfree : e.free = e'.free := OrderEmbedding.range_inj.1 hr
    have hee : e = e' := by
      refine Face.ext hfree (funext fun j => ?_)
      by_cases hj : ∃ i, e.free i = j
      · obtain ⟨i, rfl⟩ := hj
        rw [e.value_free, hfree, e'.value_free]
      · push Not at hj
        rw [← cornerVertex_fixed e c hj, hw, cornerVertex_fixed e' c' (hfree ▸ hj)]
    subst hee
    exact ⟨rfl, funext fun i => (cornerVertex_free e c i).symm.trans
      ((congrFun hw _).trans (cornerVertex_free e c' i))⟩
  · obtain ⟨a₀, ha₀⟩ := hs
    set w := vertex a₀ with hw
    have hsw : ∀ b ∈ s, vertex b = w := fun b hb => by
      by_cases hb0 : b = a₀
      · rw [hb0]
      · exact ((adjacent_cube_iff b a₀).1 (hp hb ha₀ hb0)).1
    let J : Finset (Fin N) := s.image direction
    let f : Fin J.card ↪o Fin N := J.orderEmbOfFin rfl
    let e : Face N J.card := ⟨f, fun j => if ∃ i, f i = j then false else w j,
      fun i => if_pos ⟨i, rfl⟩⟩
    refine ⟨J.card, e, fun i => w (f i), ?_⟩
    have hc : cornerVertex e (fun i => w (f i)) = w := funext fun j => by
      by_cases hj : ∃ i, f i = j
      · obtain ⟨i, rfl⟩ := hj
        exact cornerVertex_free e _ i
      · rw [cornerVertex_fixed e _ fun i hi => hj ⟨i, hi⟩]
        exact if_neg hj
    refine (endsAt_face e _).trans ?_
    rw [hc, Finset.range_orderEmbOfFin]
    ext b
    simp only [Set.mem_image, Finset.mem_coe, J, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      rwa [← hsw d hd, endOf_vertex]
    · exact fun hb => ⟨_, ⟨b, hb, rfl⟩, by rw [← hsw b hb, endOf_vertex]⟩
  · have := (eq_of_parallel_cube ha).2
    rw [(hrev a).1, (hrev a).2] at this
    simp at this
  · rintro ⟨a, b, hab, hs⟩
    exact ((adjacent_cube_iff a b).1 hab).2 (hsame a b hs)
  · rintro ⟨a, b, hne, ho, hp, -⟩
    refine hne ?_
    rw [← endOf_vertex a, ← endOf_vertex b, (eq_of_parallel_cube hp).1, (StandardCube.origin_eq_iff a b).1 ho]
  · rintro ⟨a, b, a', b', hns, ⟨hadj, ha, hb⟩, ho, hn⟩
    by_cases hd : direction a = direction b
    · refine hns (Or.inl ?_)
      have hab : a = b := by
        rw [← endOf_vertex a, ← endOf_vertex b, hd, (StandardCube.origin_eq_iff a b).1 ho]
      exact hab ▸ Relation.EqvGen.refl a
    · exact hn ((adjacent_cube_iff a b).2 ⟨(StandardCube.origin_eq_iff a b).1 ho, hd⟩)

/-- At a vertex of the boundary of the 4-cube four ends are pairwise adjacent. -/
theorem exists_clique_hypercubeBoundary :
    ∃ s : Finset hypercubeBoundaryComplex.End, s.card = 4 ∧
      (s : Set hypercubeBoundaryComplex.End).Pairwise hypercubeBoundaryComplex.Adjacent := by
  classical
  let a : Fin 4 → hypercubeBoundaryComplex.End := fun j =>
    endInBoundary (endOf (fun _ => false) j)
  have ha : ∀ j, boundaryEnd (a j) = endOf (fun _ => false) j := fun j => rfl
  have hinj : Function.Injective a := fun i j h => by
    simpa [ha, direction_endOf] using congrArg (direction ∘ boundaryEnd) h
  refine ⟨Finset.univ.image a, by simp [Finset.card_image_of_injective _ hinj], ?_⟩
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  obtain ⟨-, e, c, he⟩ := (adjacent_cube_iff (boundaryEnd (a i)) (boundaryEnd (a j))).2
    ⟨by simp [ha, vertex_endOf], by
      rw [ha, ha, direction_endOf, direction_endOf]; exact fun h => hne (h ▸ rfl)⟩
  refine ⟨hne, boundaryCell e (by omega), c, boundaryEnd_injective.image_injective ?_⟩
  rw [Set.image_pair]
  exact (image_boundaryEnd_endsAt _ c).trans he

/-- The boundary of the 4-cube is not nonpositively curved: in its vertex links every triangle
is filled and the tetrahedron is not, so flagness needs cliques of every size. -/
theorem not_isNonpositivelyCurved_hypercubeBoundary :
    ¬hypercubeBoundaryComplex.IsNonpositivelyCurved := by
  intro h
  obtain ⟨s, hcard, hs⟩ := exists_clique_hypercubeBoundary
  obtain ⟨n, e, c, he⟩ := h.2.2 s (Finset.card_pos.1 (by omega)) hs
  have hn : n < 4 := Nat.lt_of_not_le fun h4 => (isEmpty_cell_hypercubeBoundary n h4).false e
  choose f hf using fun x : s => (Set.ext_iff.1 he x.1).2 x.2
  have := Fintype.card_le_of_injective f fun x y hxy =>
    Subtype.ext (IsEdgeAt.unique _ (hxy ▸ hf x) (hf y))
  simp [hcard] at this
  omega

end Cube

end CubeComplex.SpecialSanity
