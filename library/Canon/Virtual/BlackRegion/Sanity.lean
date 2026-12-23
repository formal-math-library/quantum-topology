/-
Tests of the black regions and corners of virtual link diagrams.
-/
import Canon.Virtual.BlackRegion
import Canon.Virtual.LinkDiagram.Sanity
import Mathlib.Tactic

/-!
# Tests of black regions and black corners

* Circles and virtual curls give discs without corners.
* The example on the torus has one black region and four black corners.
* The trefoil has two or three black regions in one piece, by the colouring; black and white
  regions together are all regions, and the two sides of an arc lie in different regions.
* On an alternating diagram the black corners of one region are all swept, or all not swept, by
  the over strand turned counterclockwise; on the trefoil the colouring decides which.
* A classical crossing has two black corners, opposite to each other; none is at a virtual one.
-/

namespace Virtual.LinkDiagram

namespace BlackRegionSanity

open Diagram Diagram.BasicTest Sanity

/-- Circles without crossings: one disc for each circle and no edge. -/
theorem blackRegion_circles (k : ℕ) (χ : (classical (circles k)).code.Dart → Bool)
    (hχ : (classical (circles k)).IsCheckerboardColouring χ) :
    Nat.card (BlackRegion hχ) = k ∧ IsEmpty ((classical (circles k)).BlackCorner χ) := by
  have : IsEmpty (classical (circles k)).code.Dart := ⟨fun d => (d.1 : Fin 0).elim0⟩
  refine ⟨?_, ⟨fun h => (h.1.1 : Fin 0).elim0⟩⟩
  show Nat.card (_ ⊕ Fin k) = k
  rw [Nat.card_congr (Equiv.emptySum _ (Fin k)), Nat.card_fin]

/-- The two ways of colouring a virtual curl both give one disc and no edge. -/
theorem blackRegion_virtualCurl (χ : virtualCurl.code.Dart → Bool)
    (hχ : virtualCurl.IsCheckerboardColouring χ) :
    Nat.card (BlackRegion hχ) = 1 ∧ IsEmpty (virtualCurl.BlackCorner χ) := by
  refine ⟨?_, ⟨fun h => by simpa [virtualCurl] using h.2.1⟩⟩
  have hsame : ∀ a b : virtualCurl.code.Dart, ∀ c : virtualCurl.code.Dart → Bool,
      virtualCurl.IsCheckerboardColouring c → c a = true → c b = true →
        virtualCurl.nextCorner.SameCycle a b := by
    decide +kernel
  have hex : ∀ c : virtualCurl.code.Dart → Bool, virtualCurl.IsCheckerboardColouring c →
      ∃ a, c a = true := by
    decide +kernel
  have : Subsingleton (Quotient (Equiv.Perm.SameCycle.setoid (blackWalk hχ))) :=
    ⟨fun p q => Quotient.inductionOn₂ p q fun a b =>
      Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.2 (hsame a.1 b.1 χ hχ a.2 b.2))⟩
  obtain ⟨a, ha⟩ := hex χ hχ
  have : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid (blackWalk hχ))) :=
    ⟨Quotient.mk _ ⟨a, ha⟩⟩
  show Nat.card (_ ⊕ Fin 0) = 1
  rw [Nat.card_congr (Equiv.sumEmpty _ (Fin 0)), Nat.card_unique]

/-- The half-edges of the example on the torus are two opposite corners at each of the classical
crossings and none at the virtual ones. -/
theorem blackCorners_torus : ∀ d : torusDiagram.code.Dart,
    (∃ h : torusDiagram.BlackCorner torusColouring, h.1 = d) ↔
      d.1.val < 2 ∧ (d.2 = 0 ∨ d.2 = 2) := by
  decide +kernel

/-- The example on the torus has one black region, walked through its virtual crossings. -/
theorem blackRegion_torus (hχ : torusDiagram.IsCheckerboardColouring torusColouring) :
    Nat.card (BlackRegion hχ) = 1 := by
  have key : ∀ a b : torusDiagram.code.Dart, torusColouring a = true → torusColouring b = true →
      torusDiagram.nextCorner.SameCycle a b := by
    decide +kernel
  have : Subsingleton (Quotient (Equiv.Perm.SameCycle.setoid (blackWalk hχ))) :=
    ⟨fun p q => Quotient.inductionOn₂ p q fun a b =>
      Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.2 (key a.1 b.1 a.2 b.2))⟩
  have : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid (blackWalk hχ))) :=
    ⟨Quotient.mk _ ⟨torusDart 0 0, by decide +kernel⟩⟩
  show Nat.card (_ ⊕ Fin 0) = 1
  rw [Nat.card_congr (Equiv.sumEmpty _ (Fin 0)), Nat.card_unique]

/-- The standard diagram of the trefoil in one of its two colourings: the outside and the middle
region for `b = true`, the three bigons for `b = false`. -/
def trefoilColouring (b : Bool) (d : (classical (trefoil true)).code.Dart) : Bool :=
  decide (d.2 = 0 ∨ d.2 = 2) == b

/-- The connected diagram of the trefoil has two black regions in one colouring and three in the
other, so a black region is not a piece of the diagram. -/
theorem blackRegion_trefoil : ∀ (b : Bool)
    (hχ : (classical (trefoil true)).IsCheckerboardColouring (trefoilColouring b)),
    Nat.card (BlackRegion hχ) = if b then 2 else 3 := by
  have key : ∀ (b : Bool)
      (hχ : (classical (trefoil true)).IsCheckerboardColouring (trefoilColouring b)),
      numCycles (blackWalk hχ) = if b then 2 else 3 := by
    decide +kernel
  intro b hχ
  show Nat.card (_ ⊕ Fin 0) = _
  rw [Nat.card_congr (Equiv.sumEmpty _ (Fin 0)), ← numCycles_eq_card]
  exact key b hχ

/-- Both colourings of the trefoil are checkerboard colourings. -/
theorem isCheckerboardColouring_trefoil :
    ∀ b, (classical (trefoil true)).IsCheckerboardColouring (trefoilColouring b) := by
  decide +kernel

/-- At a classical crossing the black corners are two opposite ones. -/
theorem exists_blackCorner_iff {D : LinkDiagram} {χ : D.code.Dart → Bool}
    (hχ : D.IsCheckerboardColouring χ) {c : D.code.Crossing} (hc : D.isVirtual c = false)
    (i : ZMod 4) : (∃ h : D.BlackCorner χ, h.1 = (c, i)) ↔
      ¬ ∃ h : D.BlackCorner χ, h.1 = (c, i + 1) := by
  have e := hχ.apply_add_one hc i
  constructor
  · rintro ⟨⟨_, _, h1⟩, rfl⟩ ⟨⟨_, _, h2⟩, rfl⟩
    rw [h1] at e
    rw [h2] at e
    simp at e
  · intro h
    refine ⟨⟨(c, i), hc, ?_⟩, rfl⟩
    by_contra hne
    exact h ⟨⟨(c, i + 1), hc, by rw [e]; simpa using hne⟩, rfl⟩

/-- The colours exchanged form a colouring. -/
theorem isCheckerboardColouring_compl {D : LinkDiagram} {χ : D.code.Dart → Bool}
    (hχ : D.IsCheckerboardColouring χ) : D.IsCheckerboardColouring fun d => !χ d :=
  ⟨fun d => congrArg (!·) (hχ.1 d), fun d => congrArg (!·) (hχ.2 d)⟩

/-- The walk keeps the colour. -/
theorem colour_eq_of_sameCycle {D : LinkDiagram} {χ : D.code.Dart → Bool}
    (hχ : D.IsCheckerboardColouring χ) {a b : D.code.Dart} (h : D.nextCorner.SameCycle a b) :
    χ a = χ b := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hχ.1]
    exact ih (Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _))

/-- Property. The two sides of an arc lie in different regions, one black and one white. -/
theorem not_sameCycle_edge {D : LinkDiagram} {χ : D.code.Dart → Bool}
    (hχ : D.IsCheckerboardColouring χ) (d : D.code.Dart) :
    ¬ D.nextCorner.SameCycle d (D.code.edge d) := by
  intro h
  have e := colour_eq_of_sameCycle hχ h
  rw [hχ.2] at e
  revert e
  cases χ d <;> simp

/-- Property. The black regions and the white ones, those that are black after exchanging the
colours, are together all regions: the boundary circles through a crossing, and two discs for
each component without crossings. -/
theorem card_blackRegion_add_white {D : LinkDiagram} {χ : D.code.Dart → Bool}
    (hχ : D.IsCheckerboardColouring χ) :
    Nat.card (BlackRegion hχ) + Nat.card (BlackRegion (isCheckerboardColouring_compl hχ)) =
      numCycles D.nextCorner + 2 * D.code.loops := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid D.nextCorner)
  let P := Quotient (Equiv.Perm.SameCycle.setoid (blackWalk hχ))
  let W := Quotient (Equiv.Perm.SameCycle.setoid
    (blackWalk (isCheckerboardColouring_compl hχ)))
  let f : P → Q := Quotient.map Subtype.val fun a b h => Equiv.Perm.sameCycle_subtypePerm.1 h
  let g : W → Q := Quotient.map Subtype.val fun a b h => Equiv.Perm.sameCycle_subtypePerm.1 h
  have hfg : Function.Bijective (Sum.elim f g) := by
    refine ⟨?_, fun q => Quotient.inductionOn q fun d => ?_⟩
    · rintro (p | p) (q | q) <;> induction p using Quotient.inductionOn with
      | h a => induction q using Quotient.inductionOn with
        | h b =>
          intro h
          have h' : D.nextCorner.SameCycle a.1 b.1 := Quotient.exact h
          first
            | exact congrArg Sum.inl (Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.2 h'))
            | exact congrArg Sum.inr (Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.2 h'))
            | exfalso
              have e := colour_eq_of_sameCycle hχ h'
              have ea := a.2
              have eb := b.2
              simp only [Bool.not_eq_true'] at ea eb
              rw [ea, eb] at e
              simp at e
    · cases h : χ d
      · exact ⟨Sum.inr (Quotient.mk _ ⟨d, by simp [h]⟩), rfl⟩
      · exact ⟨Sum.inl (Quotient.mk _ ⟨d, h⟩), rfl⟩
  show Nat.card (P ⊕ Fin D.code.loops) + Nat.card (W ⊕ Fin D.code.loops) = _
  rw [numCycles_eq_card, ← Nat.card_eq_of_bijective _ hfg, Nat.card_sum, Nat.card_sum,
    Nat.card_sum, Nat.card_fin]
  ring

/-- Value. The trefoil diagram has two black regions and three white ones, or the other way
round: five in all, two more than crossings, as on the sphere. -/
theorem blackRegion_trefoil_values :
    Nat.card (BlackRegion (isCheckerboardColouring_trefoil true)) = 2 ∧
      Nat.card (BlackRegion (isCheckerboardColouring_trefoil false)) = 3 ∧
      numCycles (classical (trefoil true)).nextCorner = 5 :=
  ⟨blackRegion_trefoil true _, blackRegion_trefoil false _, by decide +kernel⟩

/-- Value. The example on the torus has a colouring with one black region. -/
theorem blackRegion_torus_value :
    Nat.card (BlackRegion isCheckerboardColouring_torus) = 1 :=
  blackRegion_torus _

/-- Value. In both colourings the standard diagram of the Hopf link has two black regions. -/
theorem blackRegion_hopf : ∀ (χ : (classical (hopf 0)).code.Dart → Bool)
    (hχ : (classical (hopf 0)).IsCheckerboardColouring χ), Nat.card (BlackRegion hχ) = 2 := by
  have key : ∀ (χ : (classical (hopf 0)).code.Dart → Bool)
      (hχ : (classical (hopf 0)).IsCheckerboardColouring χ), numCycles (blackWalk hχ) = 2 := by
    decide +kernel
  intro χ hχ
  show Nat.card (_ ⊕ Fin 0) = _
  rw [Nat.card_congr (Equiv.sumEmpty _ (Fin 0)), ← numCycles_eq_card]
  exact key χ hχ

/-- Property. Without virtual crossings every black region that passes a crossing has a black
corner. -/
theorem exists_blackCorner_of_region {D : LinkDiagram} {χ : D.code.Dart → Bool}
    (hD : ∀ c, D.isVirtual c = false) (hχ : D.IsCheckerboardColouring χ)
    (q : Quotient (Equiv.Perm.SameCycle.setoid (blackWalk hχ))) :
    ∃ h : D.BlackCorner χ, q = Quotient.mk _ ⟨h.1, h.2.2⟩ :=
  Quotient.inductionOn q fun d => ⟨⟨d.1, hD _, d.2⟩, rfl⟩

/-- The place of a corner. Arriving at a crossing along an arc at the end `(c, i)` and turning to
the next end counterclockwise, the walk passes the corner named `(c, i + 1)`, which lies between
the two ends; it has the colour of the side of that arc on the walk's right. -/
theorem blackCorner_between {D : LinkDiagram} {χ : D.code.Dart → Bool}
    (hχ : D.IsCheckerboardColouring χ) {c : D.code.Crossing} (hc : D.isVirtual c = false)
    (i : ZMod 4) :
    D.nextCorner (D.code.edge (c, i)) = (c, i + 1) ∧
      ((∃ h : D.BlackCorner χ, h.1 = (c, i + 1)) ↔ χ (D.code.edge (c, i)) = true) := by
  have e : D.nextCorner (D.code.edge (c, i)) = (c, i + 1) := by
    show D.turn (D.code.edge (D.code.edge (c, i))) = _
    rw [D.code.edge_edge]
    show (if D.isVirtual c then D.code.opp (c, i) else D.code.rot (c, i)) = _
    rw [hc]
    rfl
  refine ⟨e, ?_⟩
  rw [← hχ.1 (D.code.edge (c, i)), e]
  exact ⟨fun ⟨⟨_, h⟩, rfl⟩ => h.2, fun h => ⟨⟨(c, i + 1), hc, h⟩, rfl⟩⟩

/-- Count. The black and the white corners are all corners at classical crossings, equally many:
four at every classical crossing, two of each colour. -/
theorem card_blackCorner {D : LinkDiagram} {χ : D.code.Dart → Bool}
    (hχ : D.IsCheckerboardColouring χ) :
    Nat.card (D.BlackCorner χ) = 2 * Nat.card D.ClassicalCrossing := by
  have key : ∀ f : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) →
      (Finset.univ.filter fun j => f j = true).card = 2 := by decide
  let E : D.BlackCorner χ ≃ Σ c : D.ClassicalCrossing, {i : ZMod 4 // χ (c.1, i) = true} :=
    ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩, fun x => ⟨(x.1.1, x.2.1), x.1.2, x.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr E, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sigma,
    Finset.sum_congr rfl fun c _ => show Fintype.card {i : ZMod 4 // χ (c.1, i) = true} = 2 by
      rw [Fintype.card_subtype]; exact key _ (hχ.apply_add_one c.2), Finset.sum_const,
    smul_eq_mul, Finset.card_univ, Nat.mul_comm]

/-- The pattern against the over strand. On an alternating diagram without virtual crossings the
black corners of one region are alike: all follow, counterclockwise, an over end, so that the
over strand turned counterclockwise sweeps them, or none does. -/
theorem blackCorner_pattern_alternating {D : LinkDiagram} {χ : D.code.Dart → Bool}
    (hD : ∀ c, D.isVirtual c = false) (ha : ∀ d, D.code.isOver (D.code.edge d) = !D.code.isOver d)
    (h h' : D.BlackCorner χ) (hh : D.nextCorner.SameCycle h.1 h'.1) :
    D.code.isOver (h.1.1, h.1.2 - 1) = D.code.isOver (h'.1.1, h'.1.2 - 1) := by
  have hr : ∀ d : D.code.Dart, D.code.isOver (D.nextCorner d) = D.code.isOver d := fun d => by
    show D.code.isOver (D.turn (D.code.edge d)) = _
    show D.code.isOver (if D.isVirtual (D.code.edge d).1 then D.code.opp (D.code.edge d)
      else D.code.rot (D.code.edge d)) = _
    rw [hD]
    show D.code.isOver ((D.code.edge d).1, (D.code.edge d).2 + 1) = _
    rw [D.code.isOver_rot, ha, Bool.not_not]
  have hs : ∀ d : D.code.Dart, D.code.isOver (d.1, d.2 - 1) = !D.code.isOver d := fun d => by
    have e := D.code.isOver_rot d.1 (d.2 - 1)
    rw [sub_add_cancel] at e
    rw [e, Bool.not_not]
  obtain ⟨n, hn⟩ := hh.exists_nat_pow_eq
  rw [hs, hs, ← hn]
  clear hn
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hr]; exact ih

/-- On the trefoil the over strand turned counterclockwise sweeps all black corners in one
colouring and none in the other: `A`-regions and `B`-regions. -/
theorem blackCorner_pattern_trefoil : ∀ (b : Bool) (d : (classical (trefoil true)).code.Dart),
    trefoilColouring b d = true →
      (classical (trefoil true)).code.isOver (d.1, d.2 - 1) = b := by
  decide +kernel

end BlackRegionSanity

end Virtual.LinkDiagram
