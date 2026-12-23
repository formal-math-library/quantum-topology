/-
Tests for the identification of chains in the third Reidemeister move.
-/
import Canon.StatementNotions.TriangleIdentification
import Canon.Diagram.Resolve
import Canon.Khovanov.TransverseInvariance
import Canon.Lemmas.Khovanov.Transverse.MoveSigns
import Canon.Lemmas.Khovanov.Transverse.SignTransport
import Canon.Lemmas.StatementNotions.SlidStrand
import Canon.Lemmas.StatementNotions.TriangleIdentification.AwayFromTriangle
import Canon.Lemmas.StatementNotions.TriangleIdentification.Differential

/-!
# Tests for `StatementNotions.triangleIdentification`

The identification carries the enhanced states of the two kinds of smoothings of `D` bijectively to
those of `D'`, keeps heights and degrees, and is an isomorphism of complexes over the 1-smoothing of
the last crossing.  It sends Plamenevskaya's element to Plamenevskaya's element.  The relation
`KhovanovB.IsTriangleIdentification`, which the maps of Khovanov homology along transverse moves
use, describes the same map.

The example is the move from `StatementNotions.SlidStrand.source` to
`StatementNotions.SlidStrand.target`: the top strand of a diagram with four crossings, which meets two
other strands at the crossings `1` and `2`, slides across the crossing `3` of these two, and in the
new diagram it meets them in the other order.
-/

namespace StatementNotions

namespace TriangleIdentificationSanity

open Diagram KhovanovB SlidStrand

universe u

section General

variable {D D' : PD} {a b c : D.Crossing} {x y z : D.Dart} {e : D.Crossing ≃ D'.Crossing}
  {a' b' c' : D'.Crossing} {r : D.Crossing → ZMod 4} {Ψ : D.Dart → D'.Dart} (hx : x.1 = b)
  (hyz : y.1 = a ∧ z.1 = c ∨ y.1 = c ∧ z.1 = a) (hxo : D.isOver x = true)
  (hyo : D.isOver y = false) (hzo : D.isOver z = false) (ha' : a' = e b) (hb' : b' = e a)
  (hc' : c' = e c) (hmove : D.IsOmega3At D' x y z e r Ψ)

include hx hyz hxo hyo hzo ha' hb' hc' hmove

/-- **The enhanced states correspond.**  The identification carries the enhanced states of `D` with
the 1-smoothing at `c`, or with the smoothings `1`, `0` at `a`, `b`, bijectively to the enhanced
states of `D'` with the 1-smoothing at `c'`, or with the smoothings `0`, `1` at `a'`, `b'`. -/
theorem exists_equiv (R : Type u) [CommRing R] :
    ∃ β : {S : EnhancedState D // S.state c = true ∨ S.state a = true ∧ S.state b = false} ≃
        {S' : EnhancedState D' // S'.state c' = true ∨ S'.state a' = false ∧ S'.state b' = true},
      ∀ S, triangleIdentification R hx hyz hxo hyo hzo ha' hb' hc' hmove (Pi.single S.1 1) =
        Pi.single (β S).1 1 := by
  obtain ⟨β, hβ, -⟩ := exists_equiv_isCarriedTo hx hyz hxo hyo hzo ha' hb' hc' hmove
  exact ⟨β, fun S => triangleIdentification_single_eq hx hyz hxo hyo hzo ha' hb' hc' hmove R
    ((hβ _ _).2 ⟨S.2, rfl⟩)⟩

/-- The enhanced states over the other smoothings are sent to zero. -/
theorem single_eq_zero (R : Type u) [CommRing R] {S : EnhancedState D} (hS : S.state c = false)
    (hS' : ¬ (S.state a = true ∧ S.state b = false)) :
    triangleIdentification R hx hyz hxo hyo hzo ha' hb' hc' hmove (Pi.single S 1) = 0 := by
  funext S'
  rw [triangleIdentification_single]
  refine if_neg ?_
  rintro ⟨⟨h, -⟩ | ⟨h, h', -⟩, -⟩
  · exact Bool.noConfusion (hS.symm.trans h)
  · exact hS' ⟨h, h'⟩

/-- The crossings off the triangle keep their smoothings. -/
theorem state_eq {S : EnhancedState D} {S' : EnhancedState D'}
    (h : triangleIdentification ℤ hx hyz hxo hyo hzo ha' hb' hc' hmove (Pi.single S 1) S' ≠ 0)
    {k : D.Crossing} (hk : k ∉ ({a, b, c} : Finset D.Crossing)) : S'.state (e k) = S.state k := by
  rw [triangleIdentification_single] at h
  exact (of_not_not fun hn => h (if_neg hn)).2.1 k hk

/-- The identification keeps the height and the degree. -/
theorem mem_bracketPiece (R : Type u) [CommRing R] {i j : ℤ} {v : EnhancedState D → R}
    (hv : v ∈ bracketPiece R D i j) :
    triangleIdentification R hx hyz hxo hyo hzo ha' hb' hc' hmove v ∈ bracketPiece R D' i j := by
  obtain ⟨β, hβ, hd⟩ := exists_equiv_isCarriedTo hx hyz hxo hyo hzo ha' hb' hc' hmove
  intro S' hS'
  obtain ⟨S, hS, h⟩ := exists_isCarriedTo_of_ne_zero hx hyz hxo hyo hzo ha' hb' hc' hmove hS'
  obtain ⟨hR, rfl⟩ := (hβ _ _).1 h
  exact ⟨(hd _).1.trans (hv S hS).1, (hd _).2.trans (hv S hS).2⟩

/-- **An isomorphism of complexes.**  Let `a`, `b`, `c` be the last three crossings of `D`, and let
`D'` have its crossings in the same order except that `a` and `b` are exchanged.  On the chains of
`D` with the 1-smoothing at `c` the identification commutes with the differentials. -/
theorem map_differential (R : Type u) [CommRing R] (ha : (a : ℕ) + 3 = D.numCrossings)
    (hb : (b : ℕ) + 2 = D.numCrossings) (hc : (c : ℕ) + 1 = D.numCrossings)
    (he : ∀ k, (e k : ℕ) = if k = a then (b : ℕ) else if k = b then (a : ℕ) else (k : ℕ))
    {v : EnhancedState D → R} (hv : v ∈ LinearMap.range (resolveIncl R D c true)) :
    triangleIdentification R hx hyz hxo hyo hzo ha' hb' hc' hmove (differential R D v) =
      differential R D' (triangleIdentification R hx hyz hxo hyo hzo ha' hb' hc' hmove v) :=
  triangleIdentification_differential R ha hb hc he hx hyz hxo hyo hzo ha' hb' hc' hmove hv

/-- **The value on Plamenevskaya's element.**  Let `D` be oriented with a negative crossing `c`, and
let `D'` be oriented in the same way.  The oriented smoothing of `D` with the label `v₋` on every
circle goes to the oriented smoothing of `D'` with the label `v₋` on every circle. -/
theorem single_seifertResolution (R : Type u) [CommRing R] {o : D.Orientation}
    {o' : D'.Orientation} (hc : D.sign o c = -1)
    (hout : ∀ k i, o'.out (e k, i + r k) = o.out (k, i)) :
    triangleIdentification R hx hyz hxo hyo hzo ha' hb' hc' hmove
        (Pi.single ⟨D.seifertResolution o, fun _ => true⟩ 1) =
      Pi.single ⟨D'.seifertResolution o', fun _ => true⟩ 1 := by
  obtain ⟨-, -, -, h₁, h₂, h₃, -, hover, -⟩ := id hmove
  have hs : ∀ k, D'.sign o' (e k) = D.sign o k := fun k =>
    PD.sign_eq_of_rotate o o' k (e k) (r k) (fun t => hover (k, t)) (hout k)
  have hab := PD.sign_eq_sign_of_triangle o h₁ h₂ h₃ hx hyz hxo hyo hzo hc
  refine triangleIdentification_single_eq hx hyz hxo hyo hzo ha' hb' hc' hmove R
    ⟨.inl ⟨?_, ?_, ?_, ?_⟩, fun k _ => ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ <;>
    simp only [PD.seifertResolution, ha', hb', hc', hs, hab, hc, decide_true]

/-- **The identification in the maps of transverse moves.**  A linear map of integral chains is an
identification away from the triangle in the sense of `KhovanovB.IsTriangleIdentification` exactly
when it agrees with this identification on the enhanced states with the 1-smoothing at `c`, or with
the smoothings `1`, `0` at `a`, `b`. -/
theorem isTriangleIdentification_iff (J : (EnhancedState D → ℤ) →ₗ[ℤ] (EnhancedState D' → ℤ)) :
    IsTriangleIdentification D D' a b c x y z e Ψ J ↔
      ∀ S : EnhancedState D, S.state c = true ∨ S.state a = true ∧ S.state b = false →
        J (Pi.single S 1) =
          triangleIdentification ℤ hx hyz hxo hyo hzo ha' hb' hc' hmove (Pi.single S 1) := by
  refine ⟨fun hJ S hS => (triangleIdentification_eq_of_isTriangleIdentification hx hyz hxo hyo hzo
    ha' hb' hc' hmove hJ fun T hT => ?_).symm, fun hJ S hS => ?_⟩
  · obtain rfl : T = S := by_contra fun h => hT (Pi.single_eq_of_ne h 1)
    exact hS
  · rw [hJ S hS]
    exact isTriangleIdentification_triangleIdentification hx hyz hxo hyo hzo ha' hb' hc' hmove S hS

end General

/-! ### The example -/

/-- The identification of chains in the example. -/
def slide : (EnhancedState source → ℤ) →ₗ[ℤ] (EnhancedState target → ℤ) :=
  triangleIdentification ℤ (a := a) (b := b) (c := c) rfl (.inr ⟨rfl, rfl⟩) rfl rfl rfl rfl rfl rfl
    isOmega3At

set_option maxRecDepth 100000 in
/-- Value.  With the 1-smoothing at the crossing `3` of the two lower strands, the top strand slides
along the arcs that replace it.  Its first crossing stays its first crossing, although it now is the
one with the other strand: the image of an enhanced state has the same smoothings at the crossings
`0`, `1`, `2`, `3`.  The circles through the four darts of the crossing `0`, away from the triangle,
have the same labels, and the curl of the new diagram, through the dart `(2, 0)`, has the label of
the circle through the dart `(3, 1)`. -/
theorem slide_slid :
    ∀ (S : EnhancedState source) (S' : EnhancedState target), S.state c = true →
      slide (Pi.single S 1) S' =
        if S'.state (0 : Fin 4) = S.state (0 : Fin 4) ∧ S'.state (1 : Fin 4) = S.state (1 : Fin 4) ∧
            S'.state (2 : Fin 4) = S.state (2 : Fin 4) ∧ S'.state (3 : Fin 4) = true ∧
            (∀ i : ZMod 4, S'.label (target.dartCircle S'.state ((0 : Fin 4), i)) =
              S.label (source.dartCircle S.state ((0 : Fin 4), i))) ∧
            S'.label (target.dartCircle S'.state ((2 : Fin 4), 0)) =
              S.label (source.dartCircle S.state ((3 : Fin 4), 1))
        then 1 else 0 := by
  intro S S' hc
  refine (triangleIdentification_single _ _ _ _ _ _ _ _ _ ℤ S S').trans ?_
  revert S S'
  decide +kernel

set_option maxRecDepth 100000 in
/-- Value.  With the smoothings `1`, `0`, `0` at the crossings `1`, `2`, `3` the diagram has the
same circles as the new one with the smoothings `0`, `1`, `0`: the image of an enhanced state has
these smoothings, and its circles through the darts `(0, 0)` and `(0, 1)`, at the crossing away from
the triangle, have the labels of the circles through the same darts. -/
theorem slide_smoothed :
    ∀ (S : EnhancedState source) (S' : EnhancedState target), S.state a = true →
      S.state b = false → S.state c = false →
      slide (Pi.single S 1) S' =
        if S'.state (0 : Fin 4) = S.state (0 : Fin 4) ∧ S'.state (1 : Fin 4) = false ∧
            S'.state (2 : Fin 4) = true ∧ S'.state (3 : Fin 4) = false ∧
            S'.label (target.dartCircle S'.state ((0 : Fin 4), 0)) =
              S.label (source.dartCircle S.state ((0 : Fin 4), 0)) ∧
            S'.label (target.dartCircle S'.state ((0 : Fin 4), 1)) =
              S.label (source.dartCircle S.state ((0 : Fin 4), 1))
        then 1 else 0 := by
  intro S S' ha hb hc
  refine (triangleIdentification_single _ _ _ _ _ _ _ _ _ ℤ S S').trans ?_
  revert S S'
  decide +kernel

/-- The move of the example beside a circle without crossings. -/
theorem isOmega3At_addLoop :
    source.addLoop.IsOmega3At target.addLoop x y z names (fun _ => 0) ends :=
  let ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, _⟩ := isOmega3At
  ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, rfl⟩

/-- The identification of chains in the example beside a circle without crossings. -/
def slideBesideCircle :
    (EnhancedState source.addLoop → ℤ) →ₗ[ℤ] (EnhancedState target.addLoop → ℤ) :=
  triangleIdentification ℤ (D := source.addLoop) (D' := target.addLoop) (a := a) (b := b) (c := c)
    rfl (.inr ⟨rfl, rfl⟩) rfl rfl rfl rfl rfl rfl isOmega3At_addLoop

set_option maxRecDepth 100000 in
/-- Value.  The same move beside a circle without crossings.  With the smoothings `1`, `0`, `1`, `1`
there is one circle through all crossings; its label and the label of the further circle are
kept. -/
theorem slideBesideCircle_single :
    ∀ (S : EnhancedState source.addLoop) (S' : EnhancedState target.addLoop),
      S.state (0 : Fin 4) = true → S.state (1 : Fin 4) = false → S.state (2 : Fin 4) = true →
      S.state (3 : Fin 4) = true →
      slideBesideCircle (Pi.single S 1) S' =
        if S'.state (0 : Fin 4) = true ∧ S'.state (1 : Fin 4) = false ∧
            S'.state (2 : Fin 4) = true ∧ S'.state (3 : Fin 4) = true ∧
            S'.label (target.addLoop.dartCircle S'.state ((0 : Fin 4), 0)) =
              S.label (source.addLoop.dartCircle S.state ((0 : Fin 4), 0)) ∧
            S'.label (target.addLoop.loopCircle S'.state (0 : Fin 1)) =
              S.label (source.addLoop.loopCircle S.state (0 : Fin 1))
        then 1 else 0 := by
  intro S S' h0 h1 h2 h3
  refine (triangleIdentification_single _ _ _ _ _ _ _ _ _ ℤ S S').trans ?_
  revert S S'
  decide +kernel

end TriangleIdentificationSanity

end StatementNotions
