/-
Tests for Wirtinger colourings.
-/
import Canon.Published3.Knot.Wirtinger.Sanity
import Canon.Published3.VirtualTangle.WirtingerColouring
import Canon.Published3.VirtualTangle.Diagram.Sanity
import Canon.Published3.VirtualTangle.Oriented
import Canon.Diagram.QuandleCocycle
import Canon.Diagram.Witnesses.Standard
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Group

/-!
# Tests for Wirtinger colourings

* The relation at a crossing does not depend on the end from which the under strand is followed, and
  says that the over strand keeps its element and that the four elements multiply to one.
* On an oriented diagram the relations are those of the source, with the sign of the crossing.
* The homomorphisms from the group of a diagram are its colourings, and for a classical link diagram
  the group is the link group.
* The colourings do not depend on the record of the diagram, and homomorphisms of groups take
  colourings to colourings.
* Examples: the colourings of one crossing; the virtual Hopf link, whose group is free abelian of
  rank two; the trefoil, which is coloured by three transpositions; the unknot with one crossing,
  whose arcs all have the same element.
* On a classical link diagram, the colourings by a group are the colourings by its conjugation
  quandle.
-/

namespace Published3.WirtingerColouring.Sanity

open BarNatan VirtualTangleDiagram VirtualTangleDiagram.Sanity

variable {k : ℕ} {G H : Type*} [Group G] [Group H]

/-! ### The relation at a crossing -/

/-- The relation does not depend on the end from which the under strand is followed. -/
theorem wirtingerRelation_add_two (p : Fin 4) (v : Fin 4 → G) :
    WirtingerRelation (p + 2) v ↔ WirtingerRelation p v := by
  have h1 : p + 2 + 3 = p + 1 := by revert p; decide
  have h2 : p + 2 + 1 = p + 3 := by revert p; decide
  have h3 : p + 2 + 2 = p := by revert p; decide
  simp only [WirtingerRelation, h1, h2, h3]
  constructor
  · rintro ⟨h, h'⟩
    rw [← h] at h' ⊢
    refine ⟨inv_inv _, ?_⟩
    rw [inv_inv] at h'
    rw [← inv_inv (v p), h']
    group
  · rintro ⟨h, h'⟩
    rw [← h] at h' ⊢
    refine ⟨inv_inv _, ?_⟩
    rw [inv_inv] at h'
    rw [← inv_inv (v (p + 2)), h']
    group

/-- The over strand keeps its element and the four elements multiply to one in counterclockwise
order. -/
theorem wirtingerRelation_iff_prod (v : Fin 4 → G) :
    WirtingerRelation 0 v ↔ v 3 = (v 1)⁻¹ ∧ v 0 * v 1 * v 2 * v 3 = 1 := by
  have e1 : (0 : Fin 4) + 1 = 1 := rfl
  have e2 : (0 : Fin 4) + 2 = 2 := rfl
  have e3 : (0 : Fin 4) + 3 = 3 := rfl
  simp only [WirtingerRelation, e1, e2, e3]
  rw [inv_eq_iff_eq_inv]
  refine and_congr_right fun h => ?_
  rw [h, inv_eq_iff_eq_inv, mul_inv_eq_one]
  constructor
  · intro h'
    rw [h']
    group
  · intro h'
    rw [← mul_right_inj (v 0 * v 1), h']
    group

/-- A transposition that passes under a cyclic permutation of three letters is conjugated by it. -/
theorem wirtingerRelation_perm :
    WirtingerRelation 0 ![Equiv.swap 0 1, finRotate 3, Equiv.swap 0 2, (finRotate 3)⁻¹] := by
  unfold WirtingerRelation
  decide

/-- The over strand cannot change its element. -/
theorem not_wirtingerRelation_perm :
    ¬ WirtingerRelation 0 ![1, (Equiv.swap 0 1 : Equiv.Perm (Fin 3)), 1, 1] := by
  unfold WirtingerRelation
  decide

/-! ### Oriented diagrams -/

/-- The sign of a crossing, seen from the end `p` at which the under strand comes in. -/
private theorem sign_eq : ∀ (s : Fin 4 → Bool) (o : Bool) (p : Fin 4), s 2 = !s 0 → s 3 = !s 1 →
    decide (p = 1 ∨ p = 3) ≠ o → s p = false →
    (if (s 0 == s 1) != o then (1 : ℤ) else -1) = if s (p + 1) then 1 else -1 := by
  decide

/-- The source's relations: on an oriented diagram, elements `g` of the directed arcs give a
colouring when at every crossing, of sign `ε`, an under strand that comes in with `a` goes out with
`b ^ ε * a * b ^ (-ε)`, where `b` is the element of the over strand. -/
theorem isWirtingerColouring_oriented_iff (D : OrientedVirtualTangleDiagram k)
    (g : ArcEnd (Fin D.numCrossings) (fun _ => 4) k → G) (hg : ∀ x, g (D.arcs.pair x) = g x)
    (l : Fin D.arcs.loops → G) :
    IsWirtingerColouring D.toVirtualTangleDiagram
        (Sum.elim (fun x => if D.start x then (g x)⁻¹ else g x) l) ↔
      ∀ c p, decide (p = 1 ∨ p = 3) ≠ D.oddOver c → D.start (Sum.inr ⟨c, p⟩) = false →
        g (Sum.inr ⟨c, p + 3⟩) = g (Sum.inr ⟨c, p + 1⟩) ∧
          g (Sum.inr ⟨c, p + 2⟩) = g (Sum.inr ⟨c, p + 1⟩) ^ D.sign c * g (Sum.inr ⟨c, p⟩) *
            g (Sum.inr ⟨c, p + 1⟩) ^ (-D.sign c) := by
  have key : ∀ c (p : Fin 4), decide (p = 1 ∨ p = 3) ≠ D.oddOver c →
      D.start (Sum.inr ⟨c, p⟩) = false →
      ((WirtingerRelation p fun i => if D.start (Sum.inr ⟨c, i⟩) then (g (Sum.inr ⟨c, i⟩))⁻¹
          else g (Sum.inr ⟨c, i⟩)) ↔
        g (Sum.inr ⟨c, p + 3⟩) = g (Sum.inr ⟨c, p + 1⟩) ∧
          g (Sum.inr ⟨c, p + 2⟩) = g (Sum.inr ⟨c, p + 1⟩) ^ D.sign c * g (Sum.inr ⟨c, p⟩) *
            g (Sum.inr ⟨c, p + 1⟩) ^ (-D.sign c)) := by
    intro c p hp hs
    have h2 : D.start (Sum.inr ⟨c, p + 2⟩) = true := by rw [D.start_opp, hs]; rfl
    have h3 : D.start (Sum.inr ⟨c, p + 3⟩) = !D.start (Sum.inr ⟨c, p + 1⟩) := by
      rw [← D.start_opp, show p + 1 + 2 = p + 3 from by clear hp hs h2; revert p; decide]
    have hsign : D.sign c = if D.start (Sum.inr ⟨c, p + 1⟩) then 1 else -1 :=
      sign_eq (fun i => D.start (Sum.inr ⟨c, i⟩)) _ _ (D.start_opp c 0) (D.start_opp c 1) hp hs
    rw [WirtingerRelation, h2, h3, hs, hsign]
    cases D.start (Sum.inr ⟨c, p + 1⟩) <;> simp [inv_eq_iff_eq_inv]
  have hpair : ∀ x, (if D.start (D.arcs.pair x) then (g (D.arcs.pair x))⁻¹
      else g (D.arcs.pair x)) = (if D.start x then (g x)⁻¹ else g x)⁻¹ := fun x => by
    rw [D.start_pair, hg]
    cases D.start x <;> simp
  have hunder : ∀ (o : Bool) (p : Fin 4), decide (p = 1 ∨ p = 3) ≠ o ↔
      p = (if o then 0 else 1) ∨ p = (if o then 0 else 1) + 2 := by decide
  constructor
  · intro h c p hp hs
    refine (key c p hp hs).1 ?_
    rcases (hunder _ _).1 hp with hp | hp
    · exact hp ▸ h.crossing c
    · rw [hp, wirtingerRelation_add_two]
      exact h.crossing c
  · intro h
    refine ⟨hpair, fun c => ?_⟩
    by_cases hs : D.start (Sum.inr ⟨c, if D.oddOver c then 0 else 1⟩) = false
    · have hp := (hunder (D.oddOver c) _).2 (Or.inl rfl)
      exact (key c _ hp hs).2 (h c _ hp hs)
    · have hp := (hunder (D.oddOver c) _).2 (Or.inr rfl)
      have hs' : D.start (Sum.inr ⟨c, (if D.oddOver c then 0 else 1) + 2⟩) = false := by
        rw [D.start_opp]
        simpa using hs
      exact (wirtingerRelation_add_two _ _).1 ((key c _ hp hs').2 (h c _ hp hs'))

/-! ### The group -/

/-- The homomorphisms from the group of a diagram to a group `G` are the Wirtinger colourings by
`G`. -/
theorem existsUnique_hom_iff (D : VirtualTangleDiagram k) (f : D.WirtingerLetter → G) :
    (∃! φ : D.WirtingerGroup →* G, ∀ x, φ (meridian D x) = f x) ↔ IsWirtingerColouring D f := by
  have hrel : (∀ r ∈ D.wirtingerRelators, FreeGroup.lift f r = 1) ↔ IsWirtingerColouring D f := by
    constructor
    · intro h
      refine ⟨fun x => ?_, fun c => ⟨?_, ?_⟩⟩
      · have h1 := h _ (.inl ⟨x, rfl⟩)
        simp only [map_mul, FreeGroup.lift_apply_of] at h1
        exact eq_inv_of_mul_eq_one_left h1
      · have h1 := h _ (.inr ⟨c, .inl rfl⟩)
        simp only [map_mul, FreeGroup.lift_apply_of] at h1
        exact (eq_inv_of_mul_eq_one_left h1).symm
      · have h1 := h _ (.inr ⟨c, .inr rfl⟩)
        simp only [map_mul, map_inv, FreeGroup.lift_apply_of] at h1
        exact (eq_inv_of_mul_eq_one_left h1).symm
    · rintro h r (⟨x, rfl⟩ | ⟨c, rfl | rfl⟩)
      · simp [h.pair]
      · simp only [map_mul, FreeGroup.lift_apply_of]
        exact mul_eq_one_iff_eq_inv.2 (h.crossing c).1.symm
      · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
        exact mul_eq_one_iff_eq_inv.2 (h.crossing c).2.symm
  rw [← hrel]
  constructor
  · rintro ⟨φ, h1, -⟩ r hr
    have h : FreeGroup.lift f = φ.comp (PresentedGroup.mk _) :=
      FreeGroup.ext_hom _ _ fun x => FreeGroup.lift_apply_of.trans (h1 x).symm
    rw [h]
    exact (congrArg φ (PresentedGroup.one_of_mem hr)).trans (map_one φ)
  · exact fun h => ⟨PresentedGroup.toGroup h, fun x => PresentedGroup.toGroup.of h, fun ψ hψ =>
      PresentedGroup.ext fun x => (hψ x).trans (PresentedGroup.toGroup.of h).symm⟩

/-- Homomorphisms from the group of a diagram agree when they agree on the generators. -/
theorem hom_ext {D : VirtualTangleDiagram k} {φ ψ : D.WirtingerGroup →* G}
    (h : ∀ x, φ (meridian D x) = ψ (meridian D x)) : φ = ψ :=
  PresentedGroup.ext h

/-- The meridians are a colouring by the group of the diagram. -/
theorem isWirtingerColouring_meridian (D : VirtualTangleDiagram k) :
    IsWirtingerColouring D (meridian D) :=
  (existsUnique_hom_iff D _).1 ⟨MonoidHom.id _, fun _ => rfl, fun _ h => hom_ext h⟩

/-! ### Change of the record and of the group -/

/-- Two records of one diagram have the same colourings, with the same elements at the ends. -/
theorem exists_isWirtingerColouring_of_isIso {D D' : VirtualTangleDiagram k} (h : IsIso D D')
    {f : D.WirtingerLetter → G} (hf : IsWirtingerColouring D f) :
    ∃ f', IsWirtingerColouring D' f' ∧ (∀ q, f' (.inl (.inl q)) = f (.inl (.inl q))) ∧
      ∀ i, f' (.inr (Fin.cast h.1 i)) = f (.inr i) := by
  obtain ⟨hl, e, r, hp, ho⟩ := h
  have hturn : ∀ (p s : Fin 4) (v : Fin 4 → G), WirtingerRelation p v →
      WirtingerRelation (p + s) fun i => v (i - s) := by
    intro p s v hv
    simpa only [WirtingerRelation, add_right_comm p s, add_sub_cancel_right] using hv
  have hodd : ∀ (b : Bool) (s : Fin 4),
      (if b != decide (s = 1 ∨ s = 3) then (0 : Fin 4) else 1) = (if b then 0 else 1) + s ∨
        (if b != decide (s = 1 ∨ s = 3) then (0 : Fin 4) else 1) + 2 =
          (if b then 0 else 1) + s := by
    decide
  refine ⟨Sum.elim (fun y => f (.inl (TangleDiagram.relabel e.symm (fun c => -r (e.symm c)) y)))
    fun i => f (.inr (Fin.cast hl.symm i)), ⟨fun y => ?_, fun c' => ?_⟩, fun q => rfl, fun i => rfl⟩
  · obtain ⟨x, rfl⟩ : ∃ x, TangleDiagram.relabel e r x = y :=
      ⟨_, TangleDiagram.relabel_relabel_symm e r y⟩
    rw [hp, Sum.elim_inl, Sum.elim_inl, TangleDiagram.relabel_symm_relabel,
      TangleDiagram.relabel_symm_relabel, hf.pair]
  · obtain ⟨c, rfl⟩ := e.surjective c'
    have h1 := hturn _ (r c) _ (hf.crossing c)
    have h2 : (fun i => f (.inl (TangleDiagram.relabel e.symm (fun c => -r (e.symm c))
        (Sum.inr ⟨e c, i⟩)))) = fun i => f (.inl (.inr ⟨c, i - r c⟩)) := by
      funext i
      simp [TangleDiagram.relabel, sub_eq_add_neg]
    change WirtingerRelation _ fun i => f (.inl (TangleDiagram.relabel e.symm _ (.inr ⟨e c, i⟩)))
    rw [h2, ho]
    rcases hodd (D.oddOver c) (r c) with h3 | h3
    · rwa [h3]
    · rwa [← wirtingerRelation_add_two, h3]

/-- A homomorphism of groups takes colourings to colourings. -/
theorem isWirtingerColouring_comp (φ : G →* H) {D : VirtualTangleDiagram k}
    {f : D.WirtingerLetter → G} (hf : IsWirtingerColouring D f) : IsWirtingerColouring D (φ ∘ f) :=
  ⟨fun x => by simp [hf.pair], fun c => by
    obtain ⟨h1, h2⟩ := hf.crossing c
    exact ⟨by simpa using congrArg φ h1, by simpa using congrArg φ h2⟩⟩

/-! ### Examples -/

/-- The colourings of a link diagram without crossings are all labellings of its closed curves. -/
theorem isWirtingerColouring_circles {D : VirtualTangleDiagram 0} (hD : D.numCrossings = 0)
    (f : D.WirtingerLetter → G) : IsWirtingerColouring D f := by
  have h (c : Fin D.numCrossings) : False := (Fin.cast hD c).elim0
  refine ⟨?_, fun c => (h c).elim⟩
  rintro (q | ⟨c, -⟩)
  exacts [q.elim0, (h c).elim]

/-- The relations of a diagram with one crossing. -/
private theorem isWirtingerColouring_one_iff (A : ArcDiagram (Fin 1) (fun _ => 4) k)
    (f : ArcEnd (Fin 1) (fun _ => 4) k → G) (l : Fin A.loops → G) :
    IsWirtingerColouring ⟨1, A, fun _ => true⟩ (Sum.elim f l) ↔ (∀ x, f (A.pair x) = (f x)⁻¹) ∧
      (f (Sum.inr ⟨0, 3⟩))⁻¹ = f (Sum.inr ⟨0, 1⟩) ∧ (f (Sum.inr ⟨0, 2⟩))⁻¹ =
        (f (Sum.inr ⟨0, 1⟩))⁻¹ * f (Sum.inr ⟨0, 0⟩) * f (Sum.inr ⟨0, 1⟩) :=
  ⟨fun h => ⟨h.pair, h.crossing (0 : Fin 1)⟩, fun h => ⟨h.1, fun c => by
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact h.2⟩⟩

/-- Permutations of three letters at the four ends of one crossing and at the ends of the arcs that
lead to them. -/
def permColouring : ArcEnd (Fin 1) (fun _ => 4) 4 ⊕ Fin 0 → Equiv.Perm (Fin 3) :=
  Sum.elim (Sum.elim ![Equiv.swap 0 1, (finRotate 3)⁻¹, Equiv.swap 0 2, finRotate 3] fun x =>
    ![Equiv.swap 0 1, finRotate 3, Equiv.swap 0 2, (finRotate 3)⁻¹] x.2) Fin.elim0

/-- They form a colouring of the crossing. -/
theorem isWirtingerColouring_perm : IsWirtingerColouring
    (⟨1, ArcDiagram.radial 4, fun _ => true⟩ : VirtualTangleDiagram 4) permColouring := by
  refine ⟨?_, ?_⟩
  · decide
  · unfold WirtingerRelation
    decide

/-- The two ends of an arc must have inverse elements. -/
theorem not_isWirtingerColouring_arcs : ¬ IsWirtingerColouring
    (⟨1, ArcDiagram.radial 4, fun _ => true⟩ : VirtualTangleDiagram 4)
    (Sum.elim (Sum.elim ![Equiv.swap 0 1, 1, 1, 1] fun _ => (1 : Equiv.Perm (Fin 3))) Fin.elim0) :=
  fun h => absurd h.pair (by decide)

/-- An under strand that passes under the neutral element must keep its own element. -/
theorem not_isWirtingerColouring_crossing : ¬ IsWirtingerColouring
    (⟨1, ArcDiagram.radial 4, fun _ => true⟩ : VirtualTangleDiagram 4)
    (Sum.elim (Sum.elim ![Equiv.swap 0 1, 1, 1, 1]
      fun x => ![(Equiv.swap 0 1 : Equiv.Perm (Fin 3)), 1, 1, 1] x.2) Fin.elim0) := by
  intro h
  have h1 := h.crossing
  unfold WirtingerRelation at h1
  revert h1
  decide

/-- The colourings of a crossing: the elements at the ends `0` and `1` are arbitrary, and they
determine those at the two other ends. -/
theorem isWirtingerColouring_crossing_iff (f : ArcEnd (Fin 1) (fun _ => 4) 4 → G) :
    IsWirtingerColouring (crossing true) (Sum.elim f Fin.elim0) ↔
      (∀ q : Fin 4, f (Sum.inr ⟨0, q⟩) = (f (Sum.inl q))⁻¹) ∧
        f (Sum.inl 3) = (f (Sum.inl 1))⁻¹ ∧
          f (Sum.inl 2) = f (Sum.inl 1) * (f (Sum.inl 0))⁻¹ * (f (Sum.inl 1))⁻¹ := by
  refine (isWirtingerColouring_one_iff _ f _).trans ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have h3 : ∀ q : Fin 4, f (Sum.inr ⟨0, q⟩) = (f (Sum.inl q))⁻¹ := fun q => h1 (Sum.inl q)
    simp only [h3, inv_inv] at h2
    exact ⟨h3, h2⟩
  · refine ⟨?_, by simpa only [h1, inv_inv] using h2⟩
    rintro (q | ⟨c, q⟩)
    · exact h1 q
    · obtain rfl : c = 0 := Subsingleton.elim _ _
      rw [h1 q, inv_inv]
      rfl

/-- The group of the virtual Hopf link is free abelian on its two meridians: two elements of `G` are
the values of a colouring exactly when they commute. -/
theorem exists_isWirtingerColouring_virtualHopfLink (a b : G) :
    (∃ f : virtualHopfLink.WirtingerLetter → G, IsWirtingerColouring virtualHopfLink f ∧
      f (.inl (.inr ⟨(0 : Fin 1), (0 : Fin 4)⟩)) = a ∧
        f (.inl (.inr ⟨(0 : Fin 1), (1 : Fin 4)⟩)) = b) ↔ a * b = b * a := by
  constructor
  · rintro ⟨f, h, rfl, rfl⟩
    let v (i : Fin 4) := f (.inl (.inr ⟨(0 : Fin 1), i⟩))
    have h2 : (v 2)⁻¹ = (v 1)⁻¹ * v 0 * v 1 := (h.crossing (0 : Fin 1)).2
    have h3 : v 2 = (v 0)⁻¹ := h.pair (.inr ⟨(0 : Fin 1), (0 : Fin 4)⟩)
    rw [h3, inv_inv, mul_assoc, eq_inv_mul_iff_mul_eq] at h2
    exact h2.symm
  · intro h
    refine ⟨Sum.elim (Sum.elim Fin.elim0 fun x => ![a, b, a⁻¹, b⁻¹] x.2) 1,
      (isWirtingerColouring_one_iff _ _ _).2 ⟨?_, inv_inv b, ?_⟩, rfl, rfl⟩
    · rintro (q | ⟨c, q⟩)
      · exact q.elim0
      · obtain rfl : c = 0 := Subsingleton.elim _ _
        fin_cases q
        exacts [rfl, rfl, (inv_inv a).symm, (inv_inv b).symm]
    · change (a⁻¹)⁻¹ = b⁻¹ * a * b
      rw [inv_inv, mul_assoc, h, inv_mul_cancel_left]

/-- In the group of the virtual Hopf link the two meridians commute. -/
theorem commute_meridian_virtualHopfLink :
    Commute (meridian virtualHopfLink (.inl (.inr ⟨(0 : Fin 1), (0 : Fin 4)⟩)))
      (meridian virtualHopfLink (.inl (.inr ⟨(0 : Fin 1), (1 : Fin 4)⟩))) :=
  (exists_isWirtingerColouring_virtualHopfLink _ _).1
    ⟨_, isWirtingerColouring_meridian virtualHopfLink, rfl, rfl⟩

/-! ### Classical link diagrams -/

/-- The virtual diagram of a classical link diagram. -/
def ofPD (D : Diagram.PD) : VirtualTangleDiagram 0 :=
  closedEquiv.symm ⟨D.numCrossings, D.edge, D.edge_edge, D.edge_ne, D.isOver, D.isOver_rot, D.loops⟩

/-- The colouring of the trefoil by the three transpositions of three letters. -/
def trefoilColouring : ArcEnd (Fin 3) (fun _ => 4) 0 ⊕ Fin 0 → Equiv.Perm (Fin 3) :=
  Sum.elim (fun x => ![Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2]
    (Sum.elim Fin.elim0 (fun y => ![![0, 1, 2, 1], ![2, 0, 1, 0], ![1, 2, 0, 2]] y.1 y.2) x))
      Fin.elim0

/-- The three arcs of the trefoil can be coloured by the three transpositions of three letters. -/
theorem isWirtingerColouring_trefoil :
    IsWirtingerColouring (ofPD Diagram.Example.trefoilLeft) trefoilColouring := by
  refine ⟨?_, ?_⟩
  · decide
  · unfold WirtingerRelation
    decide

/-- On an oriented link diagram, elements `g` of the arcs, inverted where an arc starts, give a
colouring when at every crossing, of sign `ε`, the over strand keeps its element `b` and an under
strand that comes in with `a` goes out with `b ^ ε * a * b ^ (-ε)`. -/
private theorem isWirtingerColouring_arcs_iff (D : Diagram.PD) (o : D.Orientation) (g : D.Dart → G)
    (hg : ∀ d, g (D.edge d) = g d) (l : Fin D.loops → G) :
    IsWirtingerColouring (ofPD D) (Sum.elim (fun x => if o.out (darts D.numCrossings x)
        then (g (darts D.numCrossings x))⁻¹ else g (darts D.numCrossings x)) l) ↔
      ∀ d, D.isOver d = false → o.out d = false → g (D.opp (D.rot d)) = g (D.rot d) ∧
        g (D.opp d) = g (D.rot d) ^ D.sign o d.1 * g d * g (D.rot d) ^ (-D.sign o d.1) := by
  let T : OrientedVirtualTangleDiagram 0 :=
    { ofPD D with
      start := fun x => o.out (darts D.numCrossings x)
      start_pair := fun x => by
        change o.out (darts _ ((darts _).symm (D.edge (darts _ x)))) = _
        rw [Equiv.apply_symm_apply, o.out_edge]
      start_opp := fun c p => o.out_opp (c, p) }
  refine (isWirtingerColouring_oriented_iff T (g ∘ darts D.numCrossings) (fun x => ?_) l).trans ?_
  · change g (darts _ ((darts _).symm (D.edge (darts _ x)))) = _
    rw [Equiv.apply_symm_apply, hg]
    rfl
  have hover (c : D.Crossing) (p : ZMod 4) :
      D.isOver (c, p) = false ↔ decide (p = 1 ∨ p = 3) ≠ D.isOver (c, 1) := by
    rw [D.isOver_eq, beq_eq_false_iff_ne]
    rfl
  have h3 (p : ZMod 4) : p + 1 + 2 = p + 3 := by revert p; decide
  constructor
  · rintro h ⟨c, p⟩ hd ho
    have h1 := h c p ((hover c p).1 hd) ho
    refine ⟨?_, h1.2⟩
    have h2 : g (c, p + 3) = g (c, p + 1) := h1.1
    exact (congrArg (fun q => g (c, q)) (h3 p)).trans h2
  · intro h c (p : ZMod 4) hp ho
    have h1 := h (c, p) ((hover c p).2 hp) ho
    refine ⟨?_, h1.2⟩
    have h2 : g (c, p + 1 + 2) = g (c, p + 1) := h1.1
    exact (congrArg (fun q => g (c, q)) (h3 p)).symm.trans h2

/-- The two forms of the relation at a crossing, for meridians and for their inverses. -/
private theorem mul_zpow_eq_iff (a b c : G) (n : ℤ) :
    a * b ^ n = b ^ n * c ↔ c⁻¹ = b⁻¹ ^ n * a⁻¹ * b⁻¹ ^ (-n) := by
  rw [inv_zpow', inv_zpow', neg_neg, zpow_neg, inv_eq_iff_eq_inv, mul_inv_rev, mul_inv_rev, inv_inv,
    inv_inv, eq_comm (a := c), inv_mul_eq_iff_eq_mul]

/-- **The group of a classical link diagram.**  For an oriented link diagram it is the group of the
link by its usual Wirtinger presentation.  The meridian of an arc there corresponds to the meridian
directed towards the dart at which the arc starts, since the conventions for meridians differ by the
inverse. -/
theorem exists_linkGroup_equiv (D : Diagram.PD) (o : D.Orientation) :
    ∃ e : Wirtinger.LinkGroup D o ≃* (ofPD D).WirtingerGroup, ∀ d : D.Dart, o.out d = true →
      e (Wirtinger.meridian o (Wirtinger.arcOf d)) =
        meridian (ofPD D) (.inl ((darts D.numCrossings).symm d)) := by
  have hrot (d : D.Dart) (hd : D.isOver d = false) : D.isOver (D.rot d) = true := by
    have h := D.isOver_rot d.1 d.2
    exact h.trans (by rw [hd]; rfl)
  -- from the group of the virtual diagram
  let g' (d : D.Dart) : Wirtinger.LinkGroup D o := (Wirtinger.meridian o (Wirtinger.arcOf d))⁻¹
  obtain ⟨Ψ, hΨ, -⟩ := (existsUnique_hom_iff (ofPD D) _).2
    ((isWirtingerColouring_arcs_iff D o g' (fun d => by simp only [g', Wirtinger.arcOf_edge])
      fun i => Wirtinger.meridian o (Wirtinger.loopArc i)).2 fun d hd ho =>
        ⟨by simp only [g', Wirtinger.arcOf_opp (hrot d hd)],
          (mul_zpow_eq_iff _ _ _ _).1 (Wirtinger.isLabelling_meridian o d hd ho)⟩)
  -- from the group of the link
  let m (d : D.Dart) : (ofPD D).WirtingerGroup :=
    meridian (ofPD D) (.inl ((darts D.numCrossings).symm d))
  let g (d : D.Dart) : (ofPD D).WirtingerGroup := if o.out d then (m d)⁻¹ else m d
  have hgm (d : D.Dart) : (if o.out d then (g d)⁻¹ else g d) = m d := by
    simp only [g]
    split_ifs <;> simp
  have hm : IsWirtingerColouring (ofPD D) (Sum.elim (fun x => if o.out (darts D.numCrossings x)
        then (g (darts D.numCrossings x))⁻¹ else g (darts D.numCrossings x))
          fun i => meridian (ofPD D) (.inr i)) := by
    have h : meridian (ofPD D) = Sum.elim (fun x => if o.out (darts D.numCrossings x)
        then (g (darts D.numCrossings x))⁻¹ else g (darts D.numCrossings x))
          fun i => meridian (ofPD D) (.inr i) := funext fun x => by
      rcases x with x | i
      · exact (congrArg (fun y => meridian (ofPD D) (.inl y))
          ((darts D.numCrossings).symm_apply_apply x)).symm.trans (hgm _).symm
      · rfl
    exact h ▸ isWirtingerColouring_meridian (ofPD D)
  have hedge (d : D.Dart) : g (D.edge d) = g d := by
    have h : m (D.edge d) = (m d)⁻¹ := by
      have h := (isWirtingerColouring_meridian (ofPD D)).pair ((darts D.numCrossings).symm d)
      refine (congrArg (fun y => meridian (ofPD D) (.inl y)) ?_).trans h
      exact congrArg (fun y => (darts D.numCrossings).symm (D.edge y))
        ((darts D.numCrossings).apply_symm_apply d).symm
    simp only [g, o.out_edge, h]
    cases o.out d <;> simp
  have hg := (isWirtingerColouring_arcs_iff D o g hedge _).1 hm
  have hopp (d : D.Dart) (hd : D.isOver d = true) : g (D.opp d) = g d := by
    obtain ⟨d', ⟨hc, hd', ho⟩, -⟩ := Wirtinger.existsUnique_arrives_under o d.1
    have h := (hg d' hd' ho).1
    have key : d = D.rot d' ∨ d = D.opp (D.rot d') := by
      obtain ⟨c, i⟩ := d
      obtain ⟨c', j⟩ := d'
      obtain rfl : c' = c := hc
      rw [D.isOver_eq] at hd hd'
      have h4 : ∀ (b : Bool) (i j : ZMod 4), (decide (i = 1 ∨ i = 3) == b) = true →
          (decide (j = 1 ∨ j = 3) == b) = false → i = j + 1 ∨ i = j + 1 + 2 := by decide
      exact (h4 _ _ _ hd hd').imp (Prod.ext rfl) (Prod.ext rfl)
    rcases key with rfl | rfl
    · exact h
    · rw [D.opp_opp, h]
  have hx : Wirtinger.IsLabelling o (Wirtinger.liftArc (fun d => (g d)⁻¹)
      (fun d => by rw [hedge]) (fun d hd => by rw [hopp d hd])
      fun i => meridian (ofPD D) (.inr i)) :=
    fun d hd ho => (mul_zpow_eq_iff _ _ _ _).2 (by
      change (g (D.opp d))⁻¹⁻¹ = (g (D.rot d))⁻¹⁻¹ ^ _ * (g d)⁻¹⁻¹ * (g (D.rot d))⁻¹⁻¹ ^ _
      simpa only [inv_inv] using (hg d hd ho).2)
  have hΨm (d : D.Dart) : Ψ (m d) = if o.out d then (g' d)⁻¹ else g' d :=
    (hΨ (.inl _)).trans (by
      change (if o.out (darts _ _) then (g' (darts _ _))⁻¹ else g' (darts _ _)) = _
      rw [Equiv.apply_symm_apply])
  have hΦm (d : D.Dart) : Wirtinger.homOf hx (g' d) = g d := by
    rw [map_inv, Wirtinger.homOf_meridian]
    exact inv_inv (g d)
  refine ⟨MonoidHom.toMulEquiv (Wirtinger.homOf hx) Ψ (Wirtinger.hom_ext fun a => ?_)
    (hom_ext fun x => ?_), fun d hd => ?_⟩
  · rw [MonoidHom.comp_apply, Wirtinger.homOf_meridian]
    induction a using Wirtinger.arc_cases with
    | h d =>
      change Ψ (g d)⁻¹ = Wirtinger.meridian o (Wirtinger.arcOf d)
      simp only [g]
      cases h : o.out d <;> simp [hΨm, h, g']
    | h' i => exact hΨ (.inr i)
  · rcases x with x | i
    · obtain ⟨d, rfl⟩ := (darts D.numCrossings).symm.surjective x
      change Wirtinger.homOf hx (Ψ (m d)) = m d
      rw [hΨm, ← hgm]
      split_ifs <;> simp [hΦm]
    · change Wirtinger.homOf hx (Ψ (meridian (ofPD D) (.inr i))) = _
      rw [hΨ (.inr i)]
      exact Wirtinger.homOf_meridian hx _
  · refine (Wirtinger.homOf_meridian hx _).trans ?_
    change (g d)⁻¹ = m d
    simp [g, hd]

/-- In the diagram of the unknot with one crossing there is only one element, up to inversion, since
the group of the unknot is cyclic. -/
theorem eq_or_eq_inv_of_kink {f : ArcEnd (Fin 1) (fun _ => 4) 0 → G}
    (h : IsWirtingerColouring (ofPD Diagram.Example.kink) (Sum.elim f Fin.elim0))
    (x : ArcEnd (Fin 1) (fun _ => 4) 0) :
    f x = f (Sum.inr ⟨0, 0⟩) ∨ f x = (f (Sum.inr ⟨0, 0⟩))⁻¹ := by
  obtain ⟨h1, h2, -⟩ := (isWirtingerColouring_one_iff _ f _).1 h
  have h3 : f (Sum.inr ⟨0, 1⟩) = (f (Sum.inr ⟨0, 0⟩))⁻¹ := h1 (Sum.inr ⟨0, 0⟩)
  have h4 : f (Sum.inr ⟨0, 3⟩) = (f (Sum.inr ⟨0, 2⟩))⁻¹ := h1 (Sum.inr ⟨0, 2⟩)
  rcases x with q | ⟨c, q⟩
  · exact q.elim0
  · obtain rfl : c = 0 := Subsingleton.elim _ _
    rw [h4, inv_inv, h3] at h2
    fin_cases q
    exacts [Or.inl rfl, Or.inr h3, Or.inr h2, Or.inl (h4.trans (by rw [h2, inv_inv]))]

/-- The under end to the right of the over strand, at a crossing of an oriented diagram. -/
private theorem exists_right (D : Diagram.PD) (o : D.Orientation) (c : D.Crossing) :
    ∃ j : ZMod 4, D.rightUnderDart o c = (c, j) ∧ o.out (c, j + 1) = true ∧
      ((j : Fin 4) = (if D.isOver (c, 1) then 0 else 1) ∨
        (j : Fin 4) = (if D.isOver (c, 1) then 0 else 1) + 2) := by
  have h0 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
  have h1 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
  rw [Diagram.PD.rightUnderDart, Diagram.PD.oddOver]
  cases D.isOver (c, 1)
  · cases h : o.out (c, 0)
    · exact ⟨1, by simp, by rw [show (1 : ZMod 4) + 1 = 2 from rfl, h0, h]; rfl, Or.inl rfl⟩
    · exact ⟨3, by simp, h, Or.inr rfl⟩
  · cases h : o.out (c, 1)
    · exact ⟨2, by simp, by rw [show (2 : ZMod 4) + 1 = 3 from rfl, h1, h]; rfl, Or.inr rfl⟩
    · exact ⟨0, by simp, h, Or.inl rfl⟩

/-- On a classical link diagram, once it is oriented, the Wirtinger colourings by a group are the
colourings by its conjugation quandle. -/
theorem isWirtingerColouring_ofPD_iff (D : Diagram.PD) (o : D.Orientation) (l : D.Dart → G)
    (m : Fin D.loops → G) :
    IsWirtingerColouring (ofPD D) (Sum.elim (fun x => l (darts D.numCrossings x)) m) ↔
      ∃ C : D.QuandleColouring o (Quandle.Conj G),
        (∀ d, l d = if o.out d then (C.dart d : G)⁻¹ else C.dart d) ∧ C.loop = m := by
  have core : ∀ c (j : ZMod 4) (E : D.Dart → G),
      (∀ d, l d = if o.out d then (E d)⁻¹ else E d) → o.out (c, j + 1) = true →
      (WirtingerRelation (j : Fin 4) (fun i => l (c, i)) ↔ E (c, j + 3) = E (c, j + 1) ∧
        E (c, j + 2) = E (c, j + 1) * E (c, j) * (E (c, j + 1))⁻¹) := by
    intro c j E hE hj
    have h2 : o.out (c, j + 2) = !o.out (c, j) := o.out_opp (c, j)
    have h3 : o.out (c, j + 3) = false := by
      have h := o.out_opp (c, j + 1)
      rw [hj, Diagram.PD.opp] at h
      rwa [add_assoc] at h
    change (l (c, j + 3))⁻¹ = l (c, j + 1) ∧
      (l (c, j + 2))⁻¹ = (l (c, j + 1))⁻¹ * l (c, j) * l (c, j + 1) ↔ _
    rw [hE (c, j + 1), hE (c, j + 2), hE (c, j + 3), hE (c, j), h2, h3, hj]
    cases o.out (c, j)
    · simp
    · simp [inv_eq_iff_eq_inv, mul_assoc]
  have hover : ∀ (b : Bool) (i j : Fin 4), (decide (i = 1 ∨ i = 3) == b) = true →
      (j = (if b then 0 else 1) ∨ j = (if b then 0 else 1) + 2) → i = j + 1 ∨ i = j + 3 := by
    decide
  have hover' : ∀ (b : Bool) (j : Fin 4), (j = (if b then 0 else 1) ∨
      j = (if b then 0 else 1) + 2) → (decide (j + 1 = 1 ∨ j + 1 = 3) == b) = true := by
    decide
  constructor
  · intro h
    let E : D.Dart → G := fun d => if o.out d then (l d)⁻¹ else l d
    have hE : ∀ d, l d = if o.out d then (E d)⁻¹ else E d := fun d => by
      simp only [E]
      cases o.out d <;> simp
    have hcross : ∀ c (j : ZMod 4), ((j : Fin 4) = (if D.isOver (c, 1) then 0 else 1) ∨
        (j : Fin 4) = (if D.isOver (c, 1) then 0 else 1) + 2) →
        WirtingerRelation (j : Fin 4) fun i => l (c, i) := by
      rintro c j (rfl | rfl)
      · exact h.crossing c
      · exact (wirtingerRelation_add_two _ _).2 (h.crossing c)
    refine ⟨⟨E, m, fun d => ?_, ?_, fun c => ?_⟩, hE, rfl⟩
    · have h1 : l (D.edge d) = (l d)⁻¹ := by
        obtain ⟨x, rfl⟩ := (darts D.numCrossings).surjective d
        simpa [ofPD, closedEquiv] using h.pair x
      simp only [E, o.out_edge, h1]
      cases o.out d <;> simp
    · rintro ⟨c, i⟩ hi
      obtain ⟨j, -, hj, hj'⟩ := exists_right D o c
      have h1 := ((core c j E hE hj).1 (hcross c j hj')).1
      rw [D.isOver_eq] at hi
      rcases hover _ _ _ hi hj' with rfl | rfl
      · exact (congrArg (fun i => E (c, i)) (add_assoc j 1 2)).trans h1
      · refine (congrArg (fun i => E (c, i)) ?_).trans h1.symm
        exact (add_assoc j 3 2).trans rfl
    · obtain ⟨j, hr, hj, hj'⟩ := exists_right D o c
      have h1 := ((core c j E hE hj).1 (hcross c j hj')).2
      rw [hr]
      exact h1
  · rintro ⟨C, hC, rfl⟩
    refine ⟨fun x => ?_, fun c => ?_⟩
    · have h1 : l (D.edge (darts _ x)) = (l (darts _ x))⁻¹ := by
        rw [hC, hC, o.out_edge, C.dart_edge]
        cases o.out (darts _ x) <;> simp
      exact (congrArg l (Equiv.apply_symm_apply _ _)).trans h1
    · obtain ⟨j, hr, hj, hj'⟩ := exists_right D o c
      have h1 := C.dart_act c
      rw [hr] at h1
      have h2 : C.dart (c, j + 3) = C.dart (c, j + 1) := by
        have h4 := C.dart_opp (c, j + 1) ((D.isOver_eq c (j + 1)).trans (hover' _ _ hj'))
        exact (congrArg (fun i => C.dart (c, i)) (add_assoc j 1 2)).symm.trans h4
      have h3 := (core c j C.dart hC hj).2 ⟨h2, h1⟩
      rcases hj' with rfl | rfl
      · exact h3
      · exact (wirtingerRelation_add_two _ _).1 h3

end Published3.WirtingerColouring.Sanity
