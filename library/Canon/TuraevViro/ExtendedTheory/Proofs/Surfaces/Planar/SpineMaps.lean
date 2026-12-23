/-
Spines with one cyclic order of the edges at their vertices.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineTransport
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.TurnOrder

/-!
# Maps of spines read from angles

Two straight surfaces in the plane have spines.  A map of the spine darts which keeps the sides of
the discs, and at each vertex the order of the angles from some direction, carries the first spine
dart after a spine dart to the first one after its image, so it is a map of spines.

## Main results

* `TuraevViro.Surfaces.IsStraight.eq_of_turn_eq`: darts at a vertex have distinct angles.
* `TuraevViro.Surfaces.IsStraight.isSpineMap_of_turns`: the map of spines.
-/

open Function Set AbstractSimplicialComplex PreAbstractSimplicialComplex
open ShortProofs.TuraevViroExtended

noncomputable section

namespace TuraevViro.Surfaces

/-- The angle from `z` to `x`, read from their angles. -/
def turnBetween (x z : ℝ) : ℝ := if z ≤ x then x - z else x - z + 2 * Real.pi

/-- Angles from one point to two others compare as the three angles are ordered. -/
theorem turnBetween_le_of_iff {x y z x' y' z' : ℝ} (hy : y ∈ Ico (0 : ℝ) (2 * Real.pi))
    (hx' : x' ∈ Ico (0 : ℝ) (2 * Real.pi)) (hy' : y' ∈ Ico (0 : ℝ) (2 * Real.pi))
    (hx : x ∈ Ico (0 : ℝ) (2 * Real.pi)) (hxy : x ≤ y ↔ x' ≤ y') (hzx : z ≤ x ↔ z' ≤ x')
    (hzy : z ≤ y ↔ z' ≤ y') (h : turnBetween x z ≤ turnBetween y z) :
    turnBetween x' z' ≤ turnBetween y' z' := by
  obtain ⟨ly0, ly1⟩ := hy
  obtain ⟨lx0, lx1⟩ := hx
  obtain ⟨hx0, hx1⟩ := hx'
  obtain ⟨hy0, hy1⟩ := hy'
  simp only [turnBetween, hzx, hzy] at h ⊢
  split_ifs at h ⊢ with h1 h2 h2
  · linarith [hxy.1 (by linarith)]
  · linarith
  · exfalso
    linarith
  · linarith [hxy.1 (by linarith)]

namespace IsStraight

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] {T : TriangulationB X}
  {T' : TriangulationB X'} {p : Fin T.numVertices → ℂ} {p' : Fin T'.numVertices → ℂ}
  {ι ι' : Type} {P : Set (Fin 3 → Fin T.numVertices)} {P' : Set (Fin 3 → Fin T'.numVertices)}
  {m : ι → Fin T.numVertices} {m' : ι' → Fin T'.numVertices}
  (h : IsStraight T p) (D : DiscClosure T.complex.toPreAbstractSimplicialComplex P m)
  (hP : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ T.faces →
    (![a, b, c] ∈ P ↔ 0 < area p a b c))
include h hP

omit hP in
/-- The angle between two darts, read from their angles from a direction. -/
theorem turn_chord_div (d e : T.complex.toPreAbstractSimplicialComplex.Dart) {r : ℂ} (hr : r ≠ 0) :
    turn (chord p e / chord p d) = turnBetween (turn (chord p e / r)) (turn (chord p d / r)) := by
  rw [← div_div_div_cancel_right₀ hr (chord p e) (chord p d),
    turn_div (div_ne_zero (h.chord_ne_zero e) hr) (div_ne_zero (h.chord_ne_zero d) hr), turnBetween]

include D in
/-- The darts at a vertex have distinct angles. -/
theorem eq_of_turn_eq {d e : T.complex.toPreAbstractSimplicialComplex.Dart}
    (hw : e.1.1 = d.1.1) {r : ℂ} (hr : r ≠ 0)
    (he : turn (chord p e / r) = turn (chord p d / r)) : e = d := by
  obtain ⟨k, hk⟩ := ((D.vert_eq_iff _ _).1 hw.symm).exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow, ← iterate_mod_minimalPeriod_eq] at hk
  have hpos : 0 < minimalPeriod D.rot d :=
    minimalPeriod_pos_of_mem_periodicPts (D.rot.injective.mem_periodicPts d)
  rcases Nat.eq_zero_or_pos (k % minimalPeriod D.rot d) with h0 | h0
  · rw [← hk, h0, iterate_zero_apply]
  · have := h.turn_iterate_lt_of_dart D hP d h0 (Nat.mod_lt _ hpos)
    rw [iterate_zero_apply, hk, turn_div_self (h.chord_ne_zero d), h.turn_chord_div d e hr,
      he, turnBetween, if_pos le_rfl, sub_self] at this
    exact absurd this (lt_irrefl 0)

variable {h} {D} (h' : IsStraight T' p')
  (D' : DiscClosure T'.complex.toPreAbstractSimplicialComplex P' m')
  (hP' : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ T'.faces →
    (![a, b, c] ∈ P' ↔ 0 < area p' a b c))
include h' hP'

variable (h) in
include h D' in
omit hP in
/-- At a vertex with at most one spine dart beside `d` the order from `d` is kept. -/
theorem exists_order_of_two {Γ : Set T.complex.toPreAbstractSimplicialComplex.OrdEdge}
    {g : T.complex.toPreAbstractSimplicialComplex.Dart →
      T'.complex.toPreAbstractSimplicialComplex.Dart}
    (d : T.complex.toPreAbstractSimplicialComplex.Dart) (hd : d.edge ∈ Γ)
    (hinj : ∀ e e', e.edge ∈ Γ → e'.edge ∈ Γ → g e = g e' → e = e')
    (hvert : ∀ e, e.edge ∈ Γ → e.1.1 = d.1.1 → (g e).1.1 = (g d).1.1)
    (htwo : ∀ e e', e.edge ∈ Γ → e'.edge ∈ Γ → e.1.1 = d.1.1 → e'.1.1 = d.1.1 → e ≠ d → e' ≠ d →
      e = e') :
    ∃ r r' : ℂ, r ≠ 0 ∧ r' ≠ 0 ∧ ∀ e e' : T.complex.toPreAbstractSimplicialComplex.Dart,
      e.edge ∈ Γ → e'.edge ∈ Γ →
      e.1.1 = d.1.1 → e'.1.1 = d.1.1 → turn (chord p e / r) < turn (chord p e' / r) →
      turn (chord p' (g e) / r') < turn (chord p' (g e') / r') := by
  refine ⟨chord p d, chord p' (g d), h.chord_ne_zero d, h'.chord_ne_zero (g d),
    fun e e' he he' hev hev' hlt => ?_⟩
  have he'd : e' ≠ d := fun e0 => by
    subst e0
    rw [turn_div_self (h.chord_ne_zero e')] at hlt
    exact hlt.not_ge (turn_mem _).1
  rcases eq_or_ne e d with rfl | hed
  · rw [turn_div_self (h'.chord_ne_zero (g e))]
    refine lt_of_le_of_ne (turn_mem _).1 fun h0 => he'd (hinj e' e he' he ?_)
    exact h'.eq_of_turn_eq D' hP' (hvert e' he' hev') (h'.chord_ne_zero (g e))
      (by rw [turn_div_self (h'.chord_ne_zero (g e)), ← h0])
  · rw [htwo e e' he he' hev hev' hed he'd] at hlt
    exact absurd hlt (lt_irrefl _)

variable (h) (D) in
/-- **The map of spines.**  A map of spine darts onto spine darts with their reverses, which
keeps the vertices, the sides of discs and, at each vertex, the order of the angles from some
direction, is a map of spines. -/
theorem isSpineMap_of_turns [Finite T.complex.toPreAbstractSimplicialComplex.Dart]
    {Γ : Set T.complex.toPreAbstractSimplicialComplex.OrdEdge}
    {Γ' : Set T'.complex.toPreAbstractSimplicialComplex.OrdEdge}
    {g : T.complex.toPreAbstractSimplicialComplex.Dart →
      T'.complex.toPreAbstractSimplicialComplex.Dart}
    (hedge : ∀ d, d.edge ∈ Γ → (g d).edge ∈ Γ')
    (hinj : ∀ d e, d.edge ∈ Γ → e.edge ∈ Γ → g d = g e → d = e)
    (hsurj : ∀ d', d'.edge ∈ Γ' → ∃ d, d.edge ∈ Γ ∧ g d = d')
    (hflip : ∀ d, d.edge ∈ Γ → g d.swap = (g d).swap)
    (hvert : ∀ d e, d.edge ∈ Γ → e.edge ∈ Γ → ((g e).1.1 = (g d).1.1 ↔ e.1.1 = d.1.1))
    (hdisc : ∀ d, d.edge ∈ Γ → ((∃ j, D'.face (g d) = Sum.inr j) ↔ ∃ j, D.face d = Sum.inr j))
    (hord : ∀ d : T.complex.toPreAbstractSimplicialComplex.Dart, d.edge ∈ Γ → ∃ r r' : ℂ, r ≠ 0 ∧
        r' ≠ 0 ∧ ∀ e e' : T.complex.toPreAbstractSimplicialComplex.Dart, e.edge ∈ Γ → e'.edge ∈ Γ →
      e.1.1 = d.1.1 → e'.1.1 = d.1.1 → turn (chord p e / r) < turn (chord p e' / r) →
      turn (chord p' (g e) / r') < turn (chord p' (g e') / r')) :
    IsSpineMap D.toMap (range Sum.inl) Γ D'.toMap (range Sum.inl) Γ' g where
  edge_mem := hedge
  injOn := hinj
  surj := hsurj
  flip_eq := hflip
  face_mem_iff d hd := by
    show D'.face (g d) ∈ _ ↔ D.face d ∈ _
    have key : ∀ {α β : Type} (x : α ⊕ β), x ∈ range Sum.inl ↔ ¬ ∃ j, x = Sum.inr j := by
      intro α β x
      cases x <;> simp
    rw [key, key]
    exact not_congr (hdisc d hd)
  turn := by
    intro d n hd hd' hmin
    change ((⇑D.rot)^[n + 1] d).edge ∈ Γ at hd'
    change ∀ i < n, ((⇑D.rot)^[i + 1] d).edge ∉ Γ at hmin
    show ∃ n', (⇑D'.rot)^[n' + 1] (g d) = g ((⇑D.rot)^[n + 1] d) ∧
      ∀ i < n', ((⇑D'.rot)^[i + 1] (g d)).edge ∉ Γ'
    set d₁ := (⇑D.rot)^[n + 1] d with hd₁
    have hw : d₁.1.1 = d.1.1 := fst_iterate_rot D d _
    -- a spine dart at the vertex other than `d` is met at or after `d₁`
    have hlate : ∀ e, e.edge ∈ Γ → e.1.1 = d.1.1 → e ≠ d →
        ∃ i, n ≤ i ∧ i + 1 < minimalPeriod D.rot d ∧ (⇑D.rot)^[i + 1] d = e := fun e he hev hne
            => by
      obtain ⟨k, hk⟩ := ((D.vert_eq_iff _ _).1 hev.symm).exists_nat_pow_eq
      rw [Equiv.Perm.coe_pow, ← iterate_mod_minimalPeriod_eq] at hk
      obtain ⟨i, hi⟩ : ∃ i, k % minimalPeriod D.rot d = i + 1 :=
        Nat.exists_eq_succ_of_ne_zero fun e0 => hne (by rw [← hk, e0, iterate_zero_apply])
      refine ⟨i, le_of_not_gt fun hlt => hmin i hlt ?_, hi ▸ Nat.mod_lt _
        (minimalPeriod_pos_of_mem_periodicPts (D.rot.injective.mem_periodicPts d)), hi ▸ hk⟩
      rwa [← hi, hk]
    by_cases hne : d₁ = d
    · -- no other spine dart is at the vertex
      rw [hne]
      obtain ⟨n', hn'⟩ : ∃ n', minimalPeriod D'.rot (g d) = n' + 1 :=
        Nat.exists_eq_succ_of_ne_zero (minimalPeriod_pos_of_mem_periodicPts
          (D'.rot.injective.mem_periodicPts (g d))).ne'
      refine ⟨n', hn' ▸ iterate_minimalPeriod, fun i hi hmem => ?_⟩
      obtain ⟨e, he, hge⟩ := hsurj _ hmem
      have hev : e.1.1 = d.1.1 := (hvert d e hd he).1 (by rw [hge]; exact fst_iterate_rot D' _ _)
      have hed : e ≠ d := fun e' => by
        have := Nat.le_of_dvd i.succ_pos
          (IsPeriodicPt.minimalPeriod_dvd (f := ⇑D'.rot) (x := g d) (hge.symm.trans (by rw [e'])))
        omega
      obtain ⟨i', hi', hlt', -⟩ := hlate e he hev hed
      have := Nat.le_of_dvd n.succ_pos
        (IsPeriodicPt.minimalPeriod_dvd (f := ⇑D.rot) (x := d) hne)
      omega
    refine h'.exists_next_of_turn_le D' hP' (Z := {e | e.edge ∈ Γ'})
      ((hvert d d₁ hd hd').2 hw) (fun e => hne (hinj _ _ hd' hd e)) fun e' he' hev' hne' => ?_
    obtain ⟨e, he, rfl⟩ := hsurj _ he'
    have hev : e.1.1 = d.1.1 := (hvert d e hd he).1 hev'
    obtain ⟨i, hni, hi, hie⟩ := hlate e he hev fun e' => hne' (by rw [e'])
    have hle : turn (chord p d₁ / chord p d) ≤ turn (chord p e / chord p d) := by
      rcases hni.lt_or_eq with hlt | rfl
      · rw [hd₁, ← hie]
        exact (h.turn_iterate_lt_of_dart D hP d (Nat.succ_lt_succ hlt) hi).le
      · rw [hd₁, hie]
    obtain ⟨r, r', hr, hr', hmono⟩ := hord d hd
    have hiff : ∀ x y, x.edge ∈ Γ → y.edge ∈ Γ → x.1.1 = d.1.1 → y.1.1 = d.1.1 →
        (turn (chord p x / r) ≤ turn (chord p y / r) ↔
          turn (chord p' (g x) / r') ≤ turn (chord p' (g y) / r')) := fun x y hx hy hxv hyv => by
      constructor
      · intro hxy
        rcases hxy.lt_or_eq with hlt | heq
        · exact (hmono x y hx hy hxv hyv hlt).le
        · rw [h.eq_of_turn_eq D hP (hxv.trans hyv.symm) hr heq]
      · exact fun hxy => le_of_not_gt fun hlt => (hmono y x hy hx hyv hxv hlt).not_ge hxy
    rw [h.turn_chord_div d d₁ hr, h.turn_chord_div d e hr] at hle
    rw [h'.turn_chord_div (g d) (g d₁) hr', h'.turn_chord_div (g d) (g e) hr']
    exact turnBetween_le_of_iff (turn_mem _) (turn_mem _) (turn_mem _) (turn_mem _)
      (hiff d₁ e hd' he hw hev) (hiff d d₁ hd hd' rfl hw) (hiff d e hd he rfl hev) hle

end IsStraight

end TuraevViro.Surfaces
