/-
Tests for colourings of the regions of a link diagram.
-/
import Canon.Diagram.CheckerboardColouring
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.Pieces
import Canon.Lemmas.Diagram.Reduced
import Canon.Published2.InvolutionColouring.Class
import Canon.Published2.SymmetricQuandle.DoubleColouring
import Canon.Published2.SymmetricQuandle.Region
import Canon.Skein.Quandle.Basic

/-!
# Tests for colourings of the regions of a link diagram

* A symmetric quandle acts on itself, and a class of involutions of a group acts on the group by
  multiplication.
* Turning about a crossing one meets the four corners, and passing an arc changes the colour by the
  colour of the arc.
* If every colour exchanges two elements, the colourings of the regions are the checkerboard
  colourings.
* For an oriented diagram with a colouring by a quandle the colourings of the regions by the same
  quandle are the shadow colourings.
* The colour of one region determines those of all others.  The diagrams of the unknot without and
  with one crossing have one colouring of their regions for each colour of one region.
-/

namespace Published2.SymmetricQuandle.RegionSanity

open Quandles Diagram Diagram.Example

variable {X : Type*} [Quandle X] {ρ : GoodInvolution X} {D : PD} {hD : D.IsConnected}
  {C : Colouring D ρ} {Y : Type*} {A : SetAction ρ Y}

/-! ### Actions -/

/-- A symmetric quandle acts on itself, by `r · x = r * x`.  This is the source's case. -/
theorem exists_selfAction (ρ : GoodInvolution X) :
    ∃ A : SetAction ρ X, ∀ x r, A.toPerm x r = x ◃ r := by
  refine ⟨⟨Rack.act', fun x => Equiv.ext fun r => ?_, fun x y => ?_⟩, fun _ _ => rfl⟩
  · exact ρ.act_map r x
  · exact Rack.ad_conj y x

open InvolutionColouring in
/-- A class of involutions of a group acts on the group: the colour of a region is multiplied by the
involution. -/
theorem exists_mulAction {G : Type*} [Group G] (S : ClassUnion G)
    (hS : ∀ s ∈ S.carrier, orderOf s = 2) :
    ∃ A : SetAction (keiInvolution S.carrier (S.isInvolutory hS)) G,
      ∀ s r, A.toPerm s r = r * s := by
  have h : ∀ s : S.carrier, (s : G)⁻¹ = s := fun s => by
    rw [inv_eq_iff_mul_eq_one, ← sq, ← hS s s.2, pow_orderOf_eq_one]
  refine ⟨⟨fun s => Equiv.mulRight (s : G), fun s => Equiv.ext fun r => ?_, fun s t =>
    Equiv.ext fun r => ?_⟩, fun _ _ => rfl⟩
  · exact congrArg (r * ·) (h s).symm
  · change r * (t.1⁻¹ * s.1 * t.1) = r * t.1⁻¹ * s.1 * t.1
    simp only [mul_assoc]

/-- The two directions of an arc act inversely: whoever crosses an arc and comes back is in a region
of the same colour. -/
theorem toPerm_good : ∀ (ρ : GoodInvolution (Quandle.Trivial ℤ)) (A : SetAction ρ ℤ) (x r : ℤ),
    A.toPerm (ρ x) (A.toPerm x r) = r := by
  intro ρ A x r
  exact (congrArg (fun p : Equiv.Perm ℤ => p (A.toPerm x r)) (A.map_good x)).trans
    ((A.toPerm x).symm_apply_apply r)

/-! ### The rule -/

/-- Turning about a crossing counterclockwise one passes the arc at a dart `d` from its right to its
left, and the colour of the region changes by that of the arc. -/
theorem corner_rot (R : RegionColouring hD C A) (d : D.Dart) :
    R.corner (D.rot d) = A.toPerm (C.dart d) (R.corner d) := by
  rw [← R.corner_edge, ← R.corner_next (D.edge d)]
  exact congrArg (fun e => R.corner (D.rot e)) (D.edge_edge d).symm

/-- If every colour exchanges the two elements of `Y`, the colourings of the regions are the
checkerboard colourings. -/
theorem exists_corner_eq_iff (hD : D.IsConnected) (C : Colouring D ρ) (A : SetAction ρ Bool)
    (hA : ∀ x r, A.toPerm x r = !r) (χ : D.Dart → Bool) :
    (∃ R : RegionColouring hD C A, R.corner = χ) ↔ D.IsCheckerboardColouring χ := by
  constructor
  · rintro ⟨R, rfl⟩
    exact ⟨R.corner_next, fun d => (R.corner_edge d).trans (hA _ _)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨χ, fun _ => false, h1, fun d => (h2 d).trans (hA _ _).symm⟩, rfl⟩

/-- The symmetric double of a quandle acts on the quandle.  For an oriented diagram that is coloured
by the quandle, the colourings of the regions for this action are the shadow colourings: if the arc
at `d` has the colour `x`, the region on its left has the colour `r * x`, where `r` is that of the
region on its right. -/
theorem exists_corner_eq_iff_shadow (X : Type*) [Quandle X] : ∃ A : SetAction (flip X) X,
    (∀ x r, A.toPerm ⟨x, 1⟩ r = x ◃ r) ∧ ∀ (D : PD) (hD : D.IsConnected) (o : D.Orientation)
      (Q : D.QuandleColouring o X) (c : D.Dart → X),
        (∃ R : RegionColouring hD (colouringEquivDouble D X ⟨o, Q⟩) A, R.corner = c) ↔
          (∀ d, c (D.nextCorner d) = c d) ∧
            ∀ d, o.out d = true → c (D.edge d) = Q.dart d ◃ c d := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have hinv (x y : X) : Rack.act' (x ◃⁻¹ y) = (Rack.act' x)⁻¹ * Rack.act' y * Rack.act' x := by
    have := Rack.ad_conj x (x ◃⁻¹ y)
    rw [Rack.act_invAct_eq] at this
    rw [this]
    group
  let A : SetAction (flip X) X :=
    { toPerm := fun p => if p.sign = 1 then Rack.act' p.elt else (Rack.act' p.elt)⁻¹
      map_good := fun p => by
        change ite (-p.sign = 1) _ _ = _
        rcases Int.units_eq_one_or p.sign with h | h <;> simp [h, hne, flip]
      map_act := fun p q => by
        change ite (p.sign = 1) (Rack.act' (ite (q.sign = 1) (q.elt ◃ p.elt) (q.elt ◃⁻¹ p.elt)))
          (Rack.act' (ite (q.sign = 1) (q.elt ◃ p.elt) (q.elt ◃⁻¹ p.elt)))⁻¹ = _
        rcases Int.units_eq_one_or p.sign with h | h <;>
          rcases Int.units_eq_one_or q.sign with h' | h' <;>
          simp [h, h', hne, hinv, Rack.ad_conj, mul_assoc] }
  refine ⟨A, fun x r => rfl, fun D hD o Q c => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨R, rfl⟩
    refine ⟨R.corner_next, fun d hd => (R.corner_edge d).trans ?_⟩
    rw [show (colouringEquivDouble D X ⟨o, Q⟩).dart d = ⟨Q.dart d, 1⟩ from
      Double.ext rfl (if_pos hd)]
    rfl
  · refine ⟨⟨c, Q.loop, h.1, fun d => ?_⟩, rfl⟩
    cases hd : o.out d
    · rw [show (colouringEquivDouble D X ⟨o, Q⟩).dart d = ⟨Q.dart d, -1⟩ from
        Double.ext rfl (if_neg (by simp [hd]))]
      have h' := h.2 (D.edge d) (by rw [o.out_edge, hd]; rfl)
      rw [D.edge_edge, Q.dart_edge] at h'
      rw [h']
      exact (Rack.invAct_act_eq _ _).symm
    · rw [show (colouringEquivDouble D X ⟨o, Q⟩).dart d = ⟨Q.dart d, 1⟩ from
        Double.ext rfl (if_pos hd)]
      exact h.2 d hd

/-- The colour of one region determines those of all others. -/
theorem eq_of_corner_eq (R R' : RegionColouring hD C A) (d : D.Dart)
    (h : R.corner d = R'.corner d) : R = R' := by
  have hconn := D.isConnected_iff_numPieces_add_loops.1 hD
  have hpos := D.numPieces_pos_iff.2 d.1.pos
  have hall : ∀ c : D.Crossing, (∃ i, R.corner (c, i) = R'.corner (c, i)) →
      ∀ i, R.corner (c, i) = R'.corner (c, i) := by
    rintro c ⟨i, hi⟩ j
    have : ∀ n : ℕ, R.corner (c, i + n) = R'.corner (c, i + n) := fun n => by
      induction n with
      | zero => simpa using hi
      | succ n ih =>
        have e : D.rot (c, i + n) = (c, i + ((n + 1 : ℕ) : ZMod 4)) := by simp [PD.rot, add_assoc]
        rw [← e, corner_rot, corner_rot, ih]
    have e : i + (((j - i).val : ℕ) : ZMod 4) = j := by rw [ZMod.natCast_zmod_val]; ring
    rw [← e]
    exact this _
  have key : ∀ c, Relation.ReflTransGen D.Adj d.1 c → ∀ i, R.corner (c, i) = R'.corner (c, i) := by
    intro c hc
    induction hc with
    | refl => exact hall _ ⟨d.2, h⟩
    | @tail b c _ hbc ih =>
      obtain ⟨i, rfl⟩ := hbc
      refine hall _ ⟨(D.edge (b, i)).2, ?_⟩
      change R.corner (D.edge (b, i)) = R'.corner (D.edge (b, i))
      rw [R.corner_edge, R'.corner_edge, ih i]
  refine RegionColouring.ext (funext fun e => key e.1
    (D.reachable_of_numPieces_eq_one (by omega) d.1 e.1) e.2) (funext fun i => absurd i.pos ?_)
  omega

/-- A circle without crossings has one colouring of its two regions for each colour of the region on
its right. -/
theorem exists_equiv_circle (hD : D.IsConnected) (h0 : D.numCrossings = 0) (C : Colouring D ρ)
    (A : SetAction ρ Y) :
    ∃ (i : Fin D.loops) (e : RegionColouring hD C A ≃ Y), ∀ R, e R = R.loop i := by
  have h1 : D.loops = 1 := by
    have := D.isConnected_iff_numPieces_add_loops.1 hD
    rwa [D.numPieces_eq_zero_iff.2 h0, zero_add] at this
  have hd : ∀ d : D.Dart, False := fun d => by
    have := d.1.pos
    omega
  have hi : ∀ i j : Fin D.loops, i = j := fun i j => Fin.ext (by omega)
  refine ⟨⟨0, by omega⟩, { toFun := fun R => R.loop ⟨0, by omega⟩
                           invFun := fun r => ⟨fun d => (hd d).elim, fun _ => r,
                             fun d => (hd d).elim, fun d => (hd d).elim⟩
                           left_inv := fun R => RegionColouring.ext (funext fun d => (hd d).elim)
                             (funext fun i => congrArg R.loop (hi _ i))
                           right_inv := fun _ => rfl }, fun _ => rfl⟩

/-- In the diagram of the unknot with one crossing the colour of one region determines a colouring
of all three regions, and it may be any element. -/
theorem exists_equiv_kink (hD : kink.IsConnected) (C : Colouring kink ρ) (A : SetAction ρ Y) :
    ∃ e : RegionColouring hD C A ≃ Y, ∀ R, e R = R.corner ((0 : Fin 1), 0) := by
  have hinv : ∀ (e f : kink.Dart) (r : Y), kink.edge e = f →
      A.toPerm (C.dart f) (A.toPerm (C.dart e) r) = r := by
    rintro e _ r rfl
    rw [C.dart_edge, A.map_good]
    exact (A.toPerm (C.dart e)).symm_apply_apply r
  let f : Y → ZMod 4 → Y := fun r i => if i = 1 then A.toPerm (C.dart ((0 : Fin 1), 0)) r else
    if i = 3 then A.toPerm (C.dart ((0 : Fin 1), 2)) r else r
  refine ⟨{ toFun := fun R => R.corner ((0 : Fin 1), 0)
            invFun := fun r => ⟨fun d => f r d.2, fun i => i.elim0, ?_, ?_⟩
            left_inv := fun R => ?_
            right_inv := fun _ => rfl }, fun _ => rfl⟩
  · rintro ⟨c, i⟩
    fin_cases c; fin_cases i
    all_goals rfl
  · rintro ⟨c, i⟩
    fin_cases c; fin_cases i
    exacts [rfl, (hinv ((0 : Fin 1), 0) ((0 : Fin 1), 1) r rfl).symm, rfl,
      (hinv ((0 : Fin 1), 2) ((0 : Fin 1), 3) r rfl).symm]
  · exact eq_of_corner_eq _ _ ((0 : Fin 1), 0) rfl

/-- Let the arcs be coloured by the integers, opposite numbers for the two directions of an arc, and
let an arc of colour `x` add `x` to the colour of a region.  If an arc of colour `1` leaves a
crossing and comes back to it from the left, so that it bounds a curl on its left, the colour of the
region inside the curl is one more than that of the region outside, which has the next corner as
well: the colours are winding numbers. -/
theorem corner_curl : ∀ (D : PD) (hD : D.IsConnected) (c : D.Crossing)
    (ρ : GoodInvolution (Quandle.Trivial ℤ)) (A : SetAction ρ ℤ) (C : Colouring D ρ)
    (R : RegionColouring hD C A), (∀ x r : ℤ, A.toPerm x r = r + x) → D.edge (c, 0) = (c, 1) →
      C.dart (c, 0) = (1 : ℤ) →
        R.corner (c, 1) = R.corner (c, 0) + 1 ∧ R.corner (c, 2) = R.corner (c, 0) := by
  intro D _ c ρ A C R hA hD hC
  have h := R.corner_edge (c, 0)
  have h' : R.corner (D.rot (D.edge (c, 0))) = R.corner (c, 0) := R.corner_next (c, 0)
  rw [hC, hD] at h
  rw [hD] at h'
  exact ⟨h.trans (hA _ _), h'⟩

end Published2.SymmetricQuandle.RegionSanity
