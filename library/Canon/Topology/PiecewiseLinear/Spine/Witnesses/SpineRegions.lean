/-
The regions of the dual spine of a gluing.
-/
import Canon.Topology.PiecewiseLinear.Spine.Witnesses.SpineKinds
import Canon.Lemmas.Topology.TetrahedralGluing.EndPair
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The regions of the dual spine

The tetrahedra at an edge form a cycle, walked across the faces at the edge.  The sheets of the
spine at the edge close up to an open disc around its midpoint, each being one sector.  If the edge
is glued to itself backwards, the walk first comes back at the other end of the edge and passes
every sheet twice; the region is then the disc of all these sectors folded by half a turn, again a
disc.

This file holds proof lemmas only.
-/

noncomputable section

open Equiv Set Topology SpineModel Function

namespace TetrahedralGluing

/-- The coordinates of a sheet point with given ratios of the small coordinates to the large. -/
def sheetWeights (π : Perm (Fin 4)) (u v : ℝ) (c : Fin 4) : ℝ :=
  ![1, 1, u, v] (π.symm c) / (2 + u + v)

/-- The coordinates at the four labels. -/
theorem sheetWeights_apply (π : Perm (Fin 4)) (u v : ℝ) (i : Fin 4) :
    sheetWeights π u v (π i) = ![1, 1, u, v] i / (2 + u + v) := by
  simp [sheetWeights]

/-- Exchanging the small labels exchanges the ratios. -/
theorem sheetWeights_swap (π : Perm (Fin 4)) (u v : ℝ) :
    sheetWeights (π * swap 2 3) v u = sheetWeights π u v := by
  funext c
  obtain ⟨i, rfl⟩ := π.surjective c
  rw [sheetWeights_apply, show π i = (π * swap 2 3 : Perm (Fin 4)) (swap 2 3 i) by simp,
    sheetWeights_apply]
  fin_cases i <;> simp [add_right_comm, Equiv.swap_apply_def]

/-- The coordinates are those of a point of the simplex. -/
theorem sheetWeights_mem (π : Perm (Fin 4)) (u v : unitInterval) :
    sheetWeights π u v ∈ stdSimplex ℝ (Fin 4) := by
  have hu := u.2.1
  have hv := v.2.1
  refine ⟨fun c => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := π.surjective c
    rw [sheetWeights_apply]
    fin_cases i <;> simp <;> positivity
  · rw [← Equiv.sum_comp π, Fin.sum_univ_four]
    simp only [sheetWeights_apply]
    simp
    field_simp
    ring

/-- The first two coordinates are the largest. -/
theorem sheetWeights_le_top (π : Perm (Fin 4)) (u v : unitInterval) {i : Fin 4}
    (hi : i = 0 ∨ i = 1) (c : Fin 4) : sheetWeights π u v c ≤ sheetWeights π u v (π i) := by
  obtain ⟨j, rfl⟩ := π.surjective c
  rw [sheetWeights_apply, sheetWeights_apply]
  refine div_le_div_of_nonneg_right ?_ (by linarith [u.2.1, v.2.1])
  rcases hi with rfl | rfl <;> fin_cases j <;> simp [u.2.2, v.2.2]

/-- The coordinates are those of a point of a butterfly. -/
theorem isSpinePoint_sheetWeights (π : Perm (Fin 4)) (u v : unitInterval) :
    IsSpinePoint (sheetWeights π u v) :=
  ⟨π 0, π 1, π.injective.ne (by decide), by simp [sheetWeights_apply],
    sheetWeights_le_top π u v (.inl rfl)⟩

/-- Below one the point is a sheet point. -/
theorem isSheetPoint_sheetWeights (π : Perm (Fin 4)) {u v : unitInterval} (hu : (u : ℝ) < 1)
    (hv : (v : ℝ) < 1) : IsSheetPoint π (sheetWeights π u v) := by
  have h : (0 : ℝ) < 2 + u + v := by linarith [u.2.1, v.2.1]
  simp only [IsSheetPoint, sheetWeights_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact div_lt_div_of_pos_right (by simpa) h

/-- At one the point is a triple point. -/
theorem isTriplePoint_sheetWeights (π : Perm (Fin 4)) {u v : unitInterval}
    (h : (u : ℝ) = 1 ∨ (v : ℝ) = 1) : IsTriplePoint (sheetWeights π u v) := by
  have top : ∀ i, ![1, 1, (u : ℝ), v] i = 1 →
      ∀ c, sheetWeights π u v c ≤ sheetWeights π u v (π i) := fun i hi c => by
    refine (sheetWeights_le_top π u v (.inl rfl) c).trans (le_of_eq ?_)
    simp [sheetWeights_apply, hi]
  rcases h with h | h
  · refine ⟨π 3, fun k hk c => ?_⟩
    obtain ⟨i, rfl⟩ := π.surjective k
    refine top i ?_ c
    fin_cases i <;> simp [h] at hk ⊢
  · refine ⟨π 2, fun k hk c => ?_⟩
    obtain ⟨i, rfl⟩ := π.surjective k
    refine top i ?_ c
    fin_cases i <;> simp [h] at hk ⊢

/-- On a sheet the two large coordinates are equal. -/
theorem IsSheetPoint.eq_top {π : Perm (Fin 4)} {y : Fin 4 → ℝ} (h : IsSheetPoint π y)
    (hp : IsSpinePoint y) :
    y (π 0) = y (π 1) ∧ ∀ c, (∀ e, y e ≤ y c) ↔ c = π 0 ∨ c = π 1 := by
  obtain ⟨a, b, hab, he, hle⟩ := hp
  have key : ∀ c, (∀ e, y e ≤ y c) → c = π 0 ∨ c = π 1 := by
    intro c hc
    obtain ⟨i, rfl⟩ := π.surjective c
    fin_cases i
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd (hc (π 0)) h.1.not_ge
    · exact absurd (hc (π 0)) h.2.1.not_ge
  have hb : ∀ e, y e ≤ y b := fun e => he ▸ hle e
  have he01 : y (π 0) = y (π 1) := by
    rcases key a hle with rfl | rfl <;> rcases key b hb with rfl | rfl
    exacts [absurd rfl hab, he, he.symm, absurd rfl hab]
  refine ⟨he01, fun c => ⟨key c, fun hc e => ?_⟩⟩
  rcases key a hle with rfl | rfl <;> rcases hc with rfl | rfl
  exacts [hle e, he01 ▸ hle e, he01.symm ▸ hle e, hle e]

/-- A point on two sheets of one tetrahedron has the same two large labels on both. -/
theorem IsSheetPoint.labels_eq {π π' : Perm (Fin 4)} {y : Fin 4 → ℝ} (h : IsSheetPoint π y)
    (h' : IsSheetPoint π' y) (hp : IsSpinePoint y) :
    π' 0 = π 0 ∧ π' 1 = π 1 ∨ π' 0 = π 1 ∧ π' 1 = π 0 := by
  have h0 := ((h.eq_top hp).2 _).1 (((h'.eq_top hp).2 _).2 (.inl rfl))
  have h1 := ((h.eq_top hp).2 _).1 (((h'.eq_top hp).2 _).2 (.inr rfl))
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  exacts [absurd (π'.injective (h0.trans h1.symm)) (by decide), .inl ⟨h0, h1⟩, .inr ⟨h0, h1⟩,
    absurd (π'.injective (h0.trans h1.symm)) (by decide)]

/-- Sheets with the same two large labels have the same points. -/
theorem IsSheetPoint.congr {π π' : Perm (Fin 4)} {y : Fin 4 → ℝ} (h : IsSheetPoint π y)
    (hp : IsSpinePoint y) (hl : π' 0 = π 0 ∧ π' 1 = π 1 ∨ π' 0 = π 1 ∧ π' 1 = π 0) :
    IsSheetPoint π' y := by
  obtain ⟨he, hiff⟩ := h.eq_top hp
  have hlow : ∀ c, c ≠ π' 0 → c ≠ π' 1 → y c < y (π 0) := fun c h0 h1 => by
    refine ((hiff (π 0)).2 (.inl rfl) c).lt_of_ne fun e => ?_
    have hc := (hiff c).1 fun d => e.symm ▸ (hiff (π 0)).2 (.inl rfl) d
    rcases hl with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hc with rfl | rfl <;> simp_all
  have h2 := hlow (π' 2) (π'.injective.ne (by decide)) (π'.injective.ne (by decide))
  have h3 := hlow (π' 3) (π'.injective.ne (by decide)) (π'.injective.ne (by decide))
  have e0 : y (π' 0) = y (π 0) ∧ y (π' 1) = y (π 0) := by
    rcases hl with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b, ← he]
  simp only [IsSheetPoint, e0.1, e0.2]
  exact ⟨h2, h3, h2, h3⟩

/-- A sheet point is known by its two ratios. -/
theorem IsSheetPoint.exists_sheetWeights_eq {π : Perm (Fin 4)} {y : Fin 4 → ℝ}
    (h : IsSheetPoint π y) (hp : IsSpinePoint y) (hy : y ∈ stdSimplex ℝ (Fin 4)) :
    ∃ u v : unitInterval, (u : ℝ) < 1 ∧ (v : ℝ) < 1 ∧ sheetWeights π u v = y := by
  have he := (h.eq_top hp).1
  have hpos : 0 < y (π 0) := (hy.1 _).trans_lt h.1
  have hs := hy.2
  rw [← Equiv.sum_comp π, Fin.sum_univ_four, ← he] at hs
  refine ⟨⟨y (π 2) / y (π 0), div_nonneg (hy.1 _) hpos.le, (div_le_one hpos).2 h.1.le⟩,
    ⟨y (π 3) / y (π 0), div_nonneg (hy.1 _) hpos.le, (div_le_one hpos).2 h.2.1.le⟩,
    (div_lt_one hpos).2 h.1, (div_lt_one hpos).2 h.2.1, funext fun c => ?_⟩
  obtain ⟨i, rfl⟩ := π.surjective c
  rw [sheetWeights_apply]
  have : 2 + y (π 2) / y (π 0) + y (π 3) / y (π 0) = 1 / y (π 0) := by
    field_simp
    linarith
  rw [this, div_div_eq_mul_div, div_one]
  fin_cases i <;> simp [he, div_mul_cancel₀ _ (he ▸ hpos).ne']

/-- The ratios are read off from the coordinates. -/
theorem sheetWeights_inj {π : Perm (Fin 4)} {u v u' v' : unitInterval}
    (h : sheetWeights π u v = sheetWeights π u' v') : u = u' ∧ v = v' := by
  have h0 := congrFun h (π 0)
  have h2 := congrFun h (π 2)
  have h3 := congrFun h (π 3)
  simp only [sheetWeights_apply, Matrix.cons_val_zero, Matrix.cons_val] at h0 h2 h3
  have hd : (0 : ℝ) < 2 + u + v := by linarith [u.2.1, v.2.1]
  have hd' : (0 : ℝ) < 2 + u' + v' := by linarith [u'.2.1, v'.2.1]
  rw [div_eq_div_iff hd.ne' hd'.ne', one_mul, one_mul] at h0
  rw [← h0, div_left_inj' hd'.ne'] at h2 h3
  exact ⟨Subtype.ext h2, Subtype.ext h3⟩

variable {τ : Type} (G : TetrahedralGluing τ)

/-- The same edge of a tetrahedron seen with the two faces at it exchanged. -/
def edgeFlip (s : τ × Perm (Fin 4)) : τ × Perm (Fin 4) :=
  (s.1, s.2 * swap 2 3)

/-- Crossing the first of the two faces at an edge. -/
def edgeCross (s : τ × Perm (Fin 4)) : τ × Perm (Fin 4) :=
  ((G.partner (s.1, s.2 2)).1, G.vertexMap (s.1, s.2 2) * s.2)

/-- One step around an edge. -/
def edgeStep (s : τ × Perm (Fin 4)) : τ × Perm (Fin 4) :=
  G.edgeCross (edgeFlip s)

/-- Flipping twice does nothing. -/
theorem edgeFlip_edgeFlip (s : τ × Perm (Fin 4)) : edgeFlip (edgeFlip s) = s := by
  simp [edgeFlip, mul_assoc]

/-- Crossing twice does nothing. -/
theorem edgeCross_edgeCross (s : τ × Perm (Fin 4)) : G.edgeCross (G.edgeCross s) = s := by
  simp [edgeCross, G.vertexMap_self (s.1, s.2 2), G.partner_partner, G.vertexMap_partner]

/-- No crossing stays in its place. -/
theorem edgeCross_ne (s : τ × Perm (Fin 4)) : G.edgeCross s ≠ s := fun h => by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun w : τ × Perm (Fin 4) => w.2 2) h
  simp only [edgeCross, Perm.mul_apply, G.vertexMap_self (s.1, s.2 2)] at h1 h2
  exact G.partner_ne _ (Prod.ext h1 h2)

/-- The steps are injective. -/
theorem injective_edgeStep : Injective G.edgeStep :=
  (LeftInverse.injective G.edgeCross_edgeCross).comp (LeftInverse.injective edgeFlip_edgeFlip)

/-- The same edge of a tetrahedron seen from its other end. -/
def edgeTurn (s : τ × Perm (Fin 4)) : τ × Perm (Fin 4) :=
  (s.1, s.2 * swap 0 1)

/-- Turning twice does nothing. -/
theorem edgeTurn_edgeTurn (s : τ × Perm (Fin 4)) : edgeTurn (edgeTurn s) = s := by
  simp [edgeTurn, mul_assoc]

/-- The two ends of an edge are different. -/
theorem edgeTurn_ne (s : τ × Perm (Fin 4)) : edgeTurn s ≠ s := fun h => by
  have := DFunLike.congr_fun (congrArg Prod.snd h) 0
  simp [edgeTurn] at this

/-- The steps do not depend on the end from which the edge is seen. -/
theorem commute_edgeStep_edgeTurn : Function.Commute G.edgeStep edgeTurn := fun s => by
  have h : swap (0 : Fin 4) 1 * swap 2 3 = swap 2 3 * swap 0 1 := by decide
  have h' : swap (2 : Fin 4) 3 (swap 0 1 2) = 3 := by decide
  simp [edgeStep, edgeCross, edgeFlip, edgeTurn, mul_assoc, h, h']

/-- No number of steps exchanges the two faces at the edge, from whichever end it is seen. -/
theorem iterate_edgeStep_ne_edgeFlip :
    ∀ (n : ℕ) {s s' : τ × Perm (Fin 4)}, s' = s ∨ s' = edgeTurn s → G.edgeStep^[n] s ≠ edgeFlip s'
  | 0, s, s', hs => fun h => by
    have := DFunLike.congr_fun (congrArg Prod.snd h) 2
    rcases hs with rfl | rfl <;> simp [edgeFlip, edgeTurn, swap_apply_of_ne_of_ne] at this
  | 1, s, s', hs => fun h => by
    have e1 := congrArg Prod.fst h
    have e2 := congrArg (fun w : τ × Perm (Fin 4) => w.2 2) h
    refine G.partner_ne (s.1, s.2 3) (Prod.ext ?_ ?_)
    · rcases hs with rfl | rfl <;> simpa [edgeStep, edgeCross, edgeFlip, edgeTurn] using e1
    · rw [← G.vertexMap_self (s.1, s.2 3)]
      rcases hs with rfl | rfl <;>
        simpa [edgeStep, edgeCross, edgeFlip, edgeTurn, swap_apply_of_ne_of_ne] using e2
  | n + 2, s, s', hs => fun h => by
    have e : G.edgeStep (edgeFlip (G.edgeStep s')) = edgeFlip s' := by
      simp [edgeStep, edgeFlip_edgeFlip, G.edgeCross_edgeCross]
    rw [← e, iterate_succ_apply', G.injective_edgeStep.eq_iff, iterate_succ_apply] at h
    refine iterate_edgeStep_ne_edgeFlip n ?_ h
    exact hs.imp (congrArg _) fun hs => (congrArg _ hs).trans (G.commute_edgeStep_edgeTurn s)

/-- The oriented edge is the same all along. -/
theorem endPair_iterate_edgeStep (n : ℕ) (s : τ × Perm (Fin 4)) :
    G.endPair ((G.edgeStep^[n] s).1, (G.edgeStep^[n] s).2 0, (G.edgeStep^[n] s).2 1) =
      G.endPair (s.1, s.2 0, s.2 1) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply, ih]
    simpa [edgeStep, edgeCross, edgeFlip, Equiv.swap_apply_def] using
      G.endPair_map (t := s.1) (a := s.2 3) (i := s.2 0) (j := s.2 1)
        (s.2.injective.ne (by decide)) (s.2.injective.ne (by decide))

variable [Finite τ] (s : τ × Perm (Fin 4))

/-- The number of sectors around the edge of a state. -/
def cycleLength : ℕ :=
  minimalPeriod G.edgeStep s

/-- There is a sector. -/
theorem cycleLength_pos : 0 < G.cycleLength s :=
  minimalPeriod_pos_of_mem_periodicPts (G.injective_edgeStep.mem_periodicPts s)

/-- The state of a sector. -/
def sectorState (i : Fin (G.cycleLength s)) : τ × Perm (Fin 4) :=
  G.edgeStep^[i] s

/-- The next sector. -/
def nextSector (i : Fin (G.cycleLength s)) : Fin (G.cycleLength s) :=
  ⟨(i + 1) % G.cycleLength s, Nat.mod_lt _ (G.cycleLength_pos s)⟩

/-- The state of the next sector is one step ahead. -/
theorem sectorState_nextSector (i : Fin (G.cycleLength s)) :
    G.sectorState s (G.nextSector s i) = G.edgeStep (G.sectorState s i) :=
  iterate_mod_minimalPeriod_eq.trans (iterate_succ_apply' _ _ _)

/-- Every sector comes next to one. -/
theorem exists_nextSector_eq (i : Fin (G.cycleLength s)) : ∃ j, G.nextSector s j = i := by
  refine Finite.surjective_of_injective (fun a b h => Fin.ext ?_) i
  have e := congrArg Fin.val h
  simp only [nextSector] at e
  exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' 1 e) a.2 b.2

omit [Finite τ] in
/-- Two sectors at one edge of a tetrahedron see it from different ends, if they are different. -/
theorem sectorState_eq_or {i j : Fin (G.cycleLength s)} {y : Fin 4 → ℝ} (hp : IsSpinePoint y)
    (ht : (G.sectorState s i).1 = (G.sectorState s j).1)
    (hi : IsSheetPoint (G.sectorState s i).2 y) (hj : IsSheetPoint (G.sectorState s j).2 y) :
    i = j ∨ G.sectorState s j = edgeTurn (G.sectorState s i) := by
  wlog hij : (i : ℕ) ≤ j generalizing i j
  · exact (this ht.symm hj hi (le_of_not_ge hij)).imp Eq.symm fun h => by
      rw [h, edgeTurn_edgeTurn]
  have hflip {w : τ × Perm (Fin 4)}
      (hw : w = G.sectorState s i ∨ w = edgeTurn (G.sectorState s i)) :
      G.sectorState s j ≠ edgeFlip w := by
    have h := G.iterate_edgeStep_ne_edgeFlip (j - i) hw
    rwa [sectorState, ← iterate_add_apply, Nat.sub_add_cancel hij] at h
  obtain ⟨c, hc⟩ : ∃ c, (G.sectorState s j).2 = (G.sectorState s i).2 * c :=
    ⟨(G.sectorState s i).2⁻¹ * (G.sectorState s j).2, by simp⟩
  have key : ∀ c : Perm (Fin 4), c 0 = 0 ∧ c 1 = 1 ∨ c 0 = 1 ∧ c 1 = 0 →
      c = 1 ∨ c = swap 0 1 ∨ c = swap 2 3 ∨ c = swap 0 1 * swap 2 3 := by
    decide
  rcases key c (by simpa [hc] using hi.labels_eq hj hp) with rfl | rfl | rfl | rfl
  · exact .inl (Fin.ext (iterate_injOn_Iio_minimalPeriod i.2 j.2
      (Prod.ext ht (hc.trans (mul_one _)).symm)))
  · exact .inr (Prod.ext ht.symm hc)
  · exact (hflip (.inl rfl) (Prod.ext ht.symm hc)).elim
  · exact (hflip (.inr rfl) (Prod.ext ht.symm (hc.trans (mul_assoc _ _ _).symm))).elim

/-- A butterfly point on the sheet of a state. -/
def sheetPre (w : τ × Perm (Fin 4)) (u v : unitInterval) : SpinePre (τ := τ) :=
  ⟨⟨w.1, sheetWeights w.2 u v, sheetWeights_mem _ u v⟩, isSpinePoint_sheetWeights w.2 u v⟩

omit [Finite τ] in
/-- A point of the first face is glued into the sheet across it. -/
theorem mate_sheetPre (w : τ × Perm (Fin 4)) (u v : unitInterval) :
    G.mate w.1 (w.2 2) (sheetPre w u v).1.2 = (sheetPre (G.edgeCross w) u v).1 := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  ext c
  change sheetWeights w.2 u v ((G.vertexMap (w.1, w.2 2))⁻¹ c) =
    sheetWeights (G.vertexMap (w.1, w.2 2) * w.2) u v c
  simp [sheetWeights, Equiv.Perm.mul_def, Equiv.Perm.inv_def]

omit [Finite τ] in
/-- Flipping the state exchanges the ratios. -/
theorem sheetPre_edgeFlip (w : τ × Perm (Fin 4)) (u v : unitInterval) :
    sheetPre (edgeFlip w) v u = sheetPre w u v :=
  Subtype.ext (Sigma.ext rfl (heq_of_eq (Subtype.ext (sheetWeights_swap w.2 u v))))

omit [Finite τ] in
/-- A point of the second face is glued into the sheet one step ahead. -/
theorem mate_sheetPre_step (w : τ × Perm (Fin 4)) (u v : unitInterval) :
    G.mate w.1 (w.2 3) (sheetPre w u v).1.2 = (sheetPre (G.edgeStep w) v u).1 := by
  rw [← sheetPre_edgeFlip w u v]
  simpa [edgeStep, edgeFlip] using G.mate_sheetPre (edgeFlip w) v u

/-- The ratio at the first small label at an angle inside a sector and a radius. -/
def sectorRatio (θ r : unitInterval) : unitInterval :=
  ⟨(r : ℝ) * min 1 (2 * (θ : ℝ)),
    mul_nonneg r.2.1 (le_min zero_le_one (mul_nonneg zero_le_two θ.2.1)),
    mul_le_one₀ r.2.2 (le_min zero_le_one (mul_nonneg zero_le_two θ.2.1)) (min_le_left _ _)⟩

omit [Finite τ] in
/-- The value of the ratio. -/
@[simp]
theorem coe_sectorRatio (θ r : unitInterval) :
    (sectorRatio θ r : ℝ) = (r : ℝ) * min 1 (2 * (θ : ℝ)) :=
  rfl

omit [Finite τ] in
/-- The ratio is at most the radius. -/
theorem sectorRatio_le (θ r : unitInterval) : (sectorRatio θ r : ℝ) ≤ r :=
  mul_le_of_le_one_right r.2.1 (min_le_left _ _)

/-- A point of the sector `i` at polar coordinates: an angle inside the sector and a radius. -/
def sectorPre (x : Fin (G.cycleLength s) × unitInterval × unitInterval) : SpinePre (τ := τ) :=
  sheetPre (G.sectorState s x.1) (sectorRatio x.2.1 x.2.2)
    (sectorRatio (unitInterval.symm x.2.1) x.2.2)

omit [Finite τ] in
/-- The coordinates of a sector point. -/
theorem coe_sectorPre (i : Fin (G.cycleLength s)) (θ r : unitInterval) :
    ((G.sectorPre s (i, θ, r)).1.2 : Fin 4 → ℝ) =
      sheetWeights (G.sectorState s i).2 (sectorRatio θ r)
        (sectorRatio (unitInterval.symm θ) r) :=
  rfl

/-- The point of the closed disc of a sector point. -/
def sectorDisc (x : Fin (G.cycleLength s) × unitInterval × unitInterval) :
    Metric.closedBall (0 : ℂ) 1 :=
  ⟨(x.2.2 : ℝ) * Complex.exp ((((x.1 : ℕ) + x.2.1 : ℝ) / G.cycleLength s * (2 * Real.pi) : ℝ) *
      Complex.I), by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg x.2.2.2.1]
    exact x.2.2.2.2⟩

omit [Finite τ] in
/-- The radius is the distance from the centre. -/
theorem norm_sectorDisc (x : Fin (G.cycleLength s) × unitInterval × unitInterval) :
    ‖(G.sectorDisc s x).1‖ = x.2.2 := by
  rw [sectorDisc, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg x.2.2.2.1]

/-- The disc point at the end of a sector is the one at the start of the next. -/
theorem sectorDisc_nextSector (i : Fin (G.cycleLength s)) (r : unitInterval) :
    G.sectorDisc s (G.nextSector s i, 0, r) = G.sectorDisc s (i, 1, r) := by
  refine Subtype.ext ?_
  simp only [sectorDisc]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(((i + 1) / G.cycleLength s : ℕ) : ℤ), ?_⟩
  have hk : (G.cycleLength s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.cycleLength_pos s).ne'
  have h : ((((i : ℕ) + 1) % G.cycleLength s : ℕ) : ℝ) / G.cycleLength s =
      (((i : ℕ) + 1 : ℕ) : ℝ) / G.cycleLength s - ((((i : ℕ) + 1) / G.cycleLength s : ℕ) : ℝ) := by
    rw [eq_sub_iff_add_eq, eq_div_iff hk, add_mul, div_mul_cancel₀ _ hk]
    exact_mod_cast Nat.mod_add_div' _ _
  simp only [nextSector, Icc.coe_zero, Icc.coe_one, add_zero]
  rw [h]
  generalize ((i : ℕ) + 1) / G.cycleLength s = d
  push_cast
  ring

/-- A sector point from its polar coordinates. -/
theorem exists_sectorDisc_eq (z : Metric.closedBall (0 : ℂ) 1) :
    ∃ x, G.sectorDisc s x = z := by
  have hk : (0 : ℝ) < G.cycleLength s := Nat.cast_pos.2 (G.cycleLength_pos s)
  set a := Int.fract (Complex.arg z.1 / (2 * Real.pi)) * G.cycleLength s with ha
  have ha0 : 0 ≤ a := mul_nonneg (Int.fract_nonneg _) hk.le
  have ha1 : a < G.cycleLength s := mul_lt_of_lt_one_left hk (Int.fract_lt_one _)
  refine ⟨(⟨⌊a⌋₊, (Nat.floor_lt ha0).2 ha1⟩, ⟨a - ⌊a⌋₊, sub_nonneg.2 (Nat.floor_le ha0),
    by linarith [Nat.lt_floor_add_one a]⟩, ⟨‖z.1‖, norm_nonneg _,
    mem_closedBall_zero_iff.1 z.2⟩), Subtype.ext ?_⟩
  refine Eq.trans ?_ (Complex.norm_mul_exp_arg_mul_I z.1)
  simp only [sectorDisc]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-⌊Complex.arg z.1 / (2 * Real.pi)⌋, ?_⟩
  have h : ((⌊a⌋₊ : ℕ) + (a - ⌊a⌋₊) : ℝ) / G.cycleLength s * (2 * Real.pi) =
      Complex.arg z.1 - ⌊Complex.arg z.1 / (2 * Real.pi)⌋ * (2 * Real.pi) := by
    rw [add_sub_cancel, ha, mul_div_cancel_right₀ _ hk.ne', Int.fract, sub_mul,
      div_mul_cancel₀ _ (by positivity)]
  rw [h]
  push_cast
  ring

/-- The map of the sectors into the spine. -/
def sectorMap (x : Fin (G.cycleLength s) × unitInterval × unitInterval) : G.spineSet :=
  G.spineMk (G.sectorPre s x)

omit [Finite τ] in
/-- The sector points at radius zero. -/
theorem sectorPre_zero_radius (i : Fin (G.cycleLength s)) (θ : unitInterval) :
    G.sectorPre s (i, θ, 0) = sheetPre (G.sectorState s i) 0 0 := by
  simp only [sectorPre]
  congr 1 <;> ext <;> simp

/-- The end of a sector is glued to the start of the next. -/
theorem sectorMap_nextSector (i : Fin (G.cycleLength s)) (r : unitInterval) :
    G.sectorMap s (G.nextSector s i, 0, r) = G.sectorMap s (i, 1, r) := by
  have hv : ((sheetPre (G.sectorState s i) r 0).1.2 : Fin 4 → ℝ)
      ((G.sectorState s i).2 3) = 0 := by
    change sheetWeights _ r (0 : unitInterval) _ = 0
    simp [sheetWeights_apply]
  have e := G.glued_mate (t := (G.sectorState s i).1) hv
  rw [G.mate_sheetPre_step, ← G.sectorState_nextSector s i] at e
  have h1 : G.sectorPre s (i, 1, r) = sheetPre (G.sectorState s i) r 0 := by
    simp only [sectorPre]
    congr 1 <;> ext <;> simp
  have h0 : G.sectorPre s (G.nextSector s i, 0, r) =
      sheetPre (G.sectorState s (G.nextSector s i)) 0 r := by
    simp only [sectorPre]
    congr 1 <;> ext <;> simp
  rw [sectorMap, sectorMap, h0, h1]
  exact (Subtype.ext (Quot.sound e)).symm

/-- Sector points with one disc point have one spine point. -/
theorem sectorMap_eq_of_sectorDisc_eq {x x' : Fin (G.cycleLength s) × unitInterval × unitInterval}
    (h : G.sectorDisc s x = G.sectorDisc s x') : G.sectorMap s x = G.sectorMap s x' := by
  obtain ⟨i, θ, r⟩ := x
  obtain ⟨i', θ', r'⟩ := x'
  obtain rfl : r = r' := Subtype.ext (by
    rw [← G.norm_sectorDisc s (i, θ, r), h, G.norm_sectorDisc])
  by_cases hr : r = 0
  · subst hr
    have centre : ∀ n (hn : n < G.cycleLength s) (θ : unitInterval),
        G.sectorMap s (⟨n, hn⟩, θ, 0) = G.sectorMap s (⟨0, G.cycleLength_pos s⟩, 0, 0) := by
      intro n
      induction n with
      | zero => intro hn θ; simp [sectorMap, sectorPre_zero_radius]
      | succ n ih =>
        intro hn θ
        have hnext : G.nextSector s ⟨n, by omega⟩ = ⟨n + 1, hn⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hn)
        calc G.sectorMap s (⟨n + 1, hn⟩, θ, 0) = G.sectorMap s (⟨n + 1, hn⟩, 0, 0) := by
              simp [sectorMap, sectorPre_zero_radius]
          _ = _ := by rw [← hnext, G.sectorMap_nextSector, ih]
    exact (centre i i.2 θ).trans (centre i' i'.2 θ').symm
  have hr0 : (r : ℝ) ≠ 0 := fun e => hr (Subtype.ext e)
  have hk : (0 : ℝ) < G.cycleLength s := Nat.cast_pos.2 (G.cycleLength_pos s)
  have he := congrArg Subtype.val h
  simp only [sectorDisc] at he
  rw [mul_right_inj' (Complex.ofReal_ne_zero.2 hr0), Complex.exp_eq_exp_iff_exists_int] at he
  obtain ⟨n, hn⟩ := he
  have hn' := congrArg Complex.im hn
  simp at hn'
  have hlin : ((i : ℕ) + θ : ℝ) = (i' : ℕ) + θ' + n * G.cycleLength s := by
    field_simp at hn'
    nlinarith [Real.pi_pos]
  suffices key : ∀ (a b : Fin (G.cycleLength s)) (α β : unitInterval) (m : ℕ),
      ((a : ℕ) + α : ℝ) = (b : ℕ) + β + m * G.cycleLength s →
        G.sectorMap s (a, α, r) = G.sectorMap s (b, β, r) by
    rcases n.eq_nat_or_neg with ⟨m, rfl | rfl⟩
    · exact key i i' θ θ' m (by exact_mod_cast hlin)
    · refine (key i' i θ' θ m ?_).symm
      push_cast at hlin
      linarith
  intro a b α β m he'
  have ha1 : ((a : ℕ) : ℝ) + 1 ≤ G.cycleLength s := by exact_mod_cast a.2
  have hb1 : ((b : ℕ) : ℝ) + 1 ≤ G.cycleLength s := by exact_mod_cast b.2
  have hα := α.2.1
  have hα' := α.2.2
  have hβ := β.2.1
  have hβ' := β.2.2
  have hb0 : (0 : ℝ) ≤ (b : ℕ) := Nat.cast_nonneg _
  rcases m with _ | m
  · rw [Nat.cast_zero, zero_mul, add_zero] at he'
    have hadj : ∀ (a b : Fin (G.cycleLength s)) (α β : unitInterval),
        ((a : ℕ) + α : ℝ) = (b : ℕ) + β → (a : ℕ) < b → G.sectorMap s (a, α, r) =
          G.sectorMap s (b, β, r) := by
      intro a b α β he' hab
      have hab' : ((a : ℕ) : ℝ) + 1 ≤ (b : ℕ) := by exact_mod_cast hab
      obtain rfl : α = 1 := Subtype.ext (le_antisymm α.2.2 (by
        rw [Icc.coe_one]; linarith [β.2.1]))
      obtain rfl : β = 0 := Subtype.ext (le_antisymm (by
        rw [Icc.coe_one] at he'; rw [Icc.coe_zero]; linarith) β.2.1)
      have hb : (b : ℕ) = a + 1 := by
        simp at he'
        exact_mod_cast he'.symm
      rw [← G.sectorMap_nextSector s a r,
        show G.nextSector s a = b from Fin.ext (by
          rw [nextSector, hb]; exact Nat.mod_eq_of_lt (hb ▸ b.2))]
    rcases lt_trichotomy (a : ℕ) b with hab | hab | hab
    · exact hadj a b α β he' hab
    · obtain rfl := Fin.ext hab
      obtain rfl : α = β := Subtype.ext (add_left_cancel he')
      rfl
    · exact (hadj b a β α he'.symm hab).symm
  · have hm : (G.cycleLength s : ℝ) ≤ (m + 1 : ℕ) * G.cycleLength s :=
      le_mul_of_one_le_left hk.le (by exact_mod_cast Nat.succ_pos m)
    obtain rfl : α = 1 := Subtype.ext (le_antisymm hα' (by rw [Icc.coe_one]; linarith))
    obtain rfl : β = 0 := Subtype.ext (le_antisymm (by
      rw [Icc.coe_one] at he'; rw [Icc.coe_zero]; linarith) hβ)
    have hA : ((a : ℕ) : ℝ) + 1 = G.cycleLength s := by simp at he'; push_cast at hm; linarith
    have hB : ((b : ℕ) : ℝ) = 0 := by simp at he'; push_cast at hm; linarith
    rw [← G.sectorMap_nextSector s a r, show G.nextSector s a = b from Fin.ext ?_]
    change ((a : ℕ) + 1) % G.cycleLength s = b
    rw [show (a : ℕ) + 1 = G.cycleLength s by exact_mod_cast hA, Nat.mod_self]
    exact_mod_cast hB.symm

omit [Finite τ] in
/-- Every point of a sheet in the cycle is a sector point of radius below one. -/
theorem exists_sectorPre_eq {i : Fin (G.cycleLength s)} {p : SpinePre (τ := τ)}
    (ht : p.1.1 = (G.sectorState s i).1) (hi : IsSheetPoint (G.sectorState s i).2 p.1.2) :
    ∃ θ r : unitInterval, (r : ℝ) < 1 ∧ G.sectorPre s (i, θ, r) = p := by
  obtain ⟨u, v, hu, hv, he⟩ := hi.exists_sheetWeights_eq p.2 p.1.2.2
  suffices h : ∃ θ r : unitInterval, (r : ℝ) < 1 ∧ (r : ℝ) * min 1 (2 * (θ : ℝ)) = u ∧
      (r : ℝ) * min 1 (2 * (1 - (θ : ℝ))) = v by
    obtain ⟨θ, r, hr, h1, h2⟩ := h
    refine ⟨θ, r, hr, Subtype.ext ?_⟩
    obtain ⟨⟨t, y⟩, hy⟩ := p
    obtain rfl : t = (G.sectorState s i).1 := ht
    exact congrArg (Sigma.mk _) (Subtype.ext (by
      simp only [coe_sectorRatio, unitInterval.coe_symm_eq, h1, h2]; exact he))
  rcases le_or_gt (u : ℝ) v with h | h
  · rcases eq_or_lt_of_le v.2.1 with h0 | h0
    · exact ⟨0, 0, by simp, by simp; linarith [u.2.1], by simp; linarith⟩
    · refine ⟨⟨u / (2 * v), div_nonneg u.2.1 (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩, v, hv, ?_, ?_⟩
      · rw [min_eq_right (by rw [← mul_div_assoc, div_le_one (by linarith)]; linarith)]
        field_simp
      · rw [min_eq_left, mul_one]
        change 1 ≤ 2 * (1 - (u : ℝ) / (2 * v))
        rw [mul_sub, ← mul_div_assoc, le_sub_comm]
        norm_num
        rw [div_le_one (by linarith)]
        linarith
  · have hu0 : (0 : ℝ) < u := v.2.1.trans_lt h
    have hd : (v : ℝ) / (2 * u) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    refine ⟨⟨1 - v / (2 * u), by linarith,
      by linarith [div_nonneg v.2.1 (mul_nonneg two_pos.le hu0.le)]⟩, u, hu, ?_, ?_⟩
    · rw [min_eq_left (by simp only; linarith), mul_one]
    · rw [sub_sub_cancel, min_eq_right (by linarith)]
      field_simp

/-- The two ratios determine the radius and, away from the centre, the angle. -/
theorem eq_of_sectorRatio_eq {θ θ' r r' : unitInterval} (h1 : sectorRatio θ r = sectorRatio θ' r')
    (h2 : sectorRatio (unitInterval.symm θ) r = sectorRatio (unitInterval.symm θ') r') :
    r = r' ∧ (r = 0 ∨ θ = θ') := by
  have hθ := θ.2
  have hθ' := θ'.2
  replace h1 := congrArg Subtype.val h1
  replace h2 := congrArg Subtype.val h2
  simp only [coe_sectorRatio, unitInterval.coe_symm_eq] at h1 h2
  have hmax : ∀ (θ r : unitInterval),
      max ((r : ℝ) * min 1 (2 * (θ : ℝ))) ((r : ℝ) * min 1 (2 * (1 - (θ : ℝ)))) = r := fun θ r => by
    rw [← mul_max_of_nonneg _ _ r.2.1, show max (min 1 (2 * (θ : ℝ))) (min 1 (2 * (1 - θ))) = 1
      from ?_, mul_one]
    rcases le_total (θ : ℝ) (1 / 2) with h | h
    · rw [min_eq_left (by linarith : (1 : ℝ) ≤ 2 * (1 - (θ : ℝ))),
        max_eq_right (min_le_left _ _)]
    · rw [min_eq_left (by linarith : (1 : ℝ) ≤ 2 * (θ : ℝ)), max_eq_left (min_le_left _ _)]
  obtain rfl : r = r' := Subtype.ext (by rw [← hmax θ r, h1, h2, hmax])
  refine ⟨rfl, or_iff_not_imp_left.2 fun hr => Subtype.ext ?_⟩
  have hr0 : (r : ℝ) ≠ 0 := fun h => hr (Subtype.ext h)
  have a1 := mul_left_cancel₀ hr0 h1
  have a2 := mul_left_cancel₀ hr0 h2
  rcases le_total (θ : ℝ) (1 / 2) with h | h
  · rw [min_eq_right (by linarith : 2 * (θ : ℝ) ≤ 1)] at a1
    rcases le_total (θ' : ℝ) (1 / 2) with h' | h'
    · rw [min_eq_right (by linarith : 2 * (θ' : ℝ) ≤ 1)] at a1
      linarith
    · rw [min_eq_left (by linarith : 1 ≤ 2 * (θ' : ℝ))] at a1
      rw [min_eq_left (by linarith : 1 ≤ 2 * (1 - (θ : ℝ))),
        min_eq_right (by linarith : 2 * (1 - (θ' : ℝ)) ≤ 1)] at a2
      linarith
  · rw [min_eq_right (by linarith : 2 * (1 - (θ : ℝ)) ≤ 1)] at a2
    rcases le_total (θ' : ℝ) (1 / 2) with h' | h'
    · rw [min_eq_left (by linarith : 1 ≤ 2 * (1 - (θ' : ℝ)))] at a2
      rw [min_eq_left (by linarith : 1 ≤ 2 * (θ : ℝ)),
        min_eq_right (by linarith : 2 * (θ' : ℝ) ≤ 1)] at a1
      linarith
    · rw [min_eq_right (by linarith : 2 * (1 - (θ' : ℝ)) ≤ 1)] at a2
      linarith

omit [Finite τ] in
/-- The sheet of an edge does not depend on the end from which it is seen. -/
theorem sheetPre_edgeTurn (w : τ × Perm (Fin 4)) (u v : unitInterval) :
    sheetPre (edgeTurn w) u v = sheetPre w u v := by
  refine Subtype.ext (Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun c => ?_))))
  obtain ⟨i, rfl⟩ := w.2.surjective c
  change ![1, 1, (u : ℝ), v] ((w.2 * swap 0 1).symm (w.2 i)) / _ =
    ![1, 1, (u : ℝ), v] (w.2.symm (w.2 i)) / _
  fin_cases i <;> simp [Equiv.Perm.mul_def, swap_apply_of_ne_of_ne]

/-- Sectors that see one edge of a tetrahedron from different ends are half a turn apart. -/
theorem sectorDisc_eq_neg {i j : Fin (G.cycleLength s)}
    (h : G.sectorState s j = edgeTurn (G.sectorState s i)) (p : unitInterval × unitInterval) :
    (G.sectorDisc s (j, p) : ℂ) = -G.sectorDisc s (i, p) := by
  wlog hij : (i : ℕ) ≤ j generalizing i j
  · rw [this (by rw [h, edgeTurn_edgeTurn]) (le_of_not_ge hij), neg_neg]
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hij
  have hs : G.edgeStep^[n] (G.sectorState s i) = edgeTurn (G.sectorState s i) := by
    rw [← h, sectorState, ← iterate_add_apply, sectorState, hn, add_comm]
  have h2 : G.edgeStep^[n + n] (G.sectorState s i) = G.sectorState s i := by
    rw [iterate_add_apply, hs, (G.commute_edgeStep_edgeTurn.iterate_left n).eq, hs,
      edgeTurn_edgeTurn]
  have hdvd : G.cycleLength s ∣ n + n := by
    have := IsPeriodicPt.minimalPeriod_dvd h2
    rwa [sectorState, minimalPeriod_apply_iterate (G.injective_edgeStep.mem_periodicPts s)] at this
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact edgeTurn_ne _ hs.symm
  have hN : G.cycleLength s = n + n := by
    obtain ⟨m, hm⟩ := hdvd
    have := j.2
    rcases m with _ | _ | m
    · omega
    · omega
    · nlinarith
  have he : (((j : ℕ) + p.1 : ℝ) / G.cycleLength s * (2 * Real.pi) : ℝ) =
      ((i : ℕ) + p.1 : ℝ) / G.cycleLength s * (2 * Real.pi) + Real.pi := by
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0
    rw [hn, show (G.cycleLength s : ℝ) = n + n by exact_mod_cast hN]
    push_cast
    field_simp
    ring
  simp only [sectorDisc]
  rw [he, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, mul_neg]

/-- Equal sector points inside the disc have one disc point, or opposite ones if the edge is seen
from its other end after half a turn. -/
theorem sectorDisc_eq_of_sectorPre_eq {x x' : Fin (G.cycleLength s) × unitInterval × unitInterval}
    (hr : (x.2.2 : ℝ) < 1) (h : G.sectorPre s x = G.sectorPre s x') :
    G.sectorDisc s x = G.sectorDisc s x' ∨
      G.sectorState s x'.1 = edgeTurn (G.sectorState s x.1) ∧
        (G.sectorDisc s x' : ℂ) = -G.sectorDisc s x := by
  obtain ⟨i, θ, r⟩ := x
  obtain ⟨i', θ', r'⟩ := x'
  have hsheet : ∀ (θ r : unitInterval), (r : ℝ) < 1 → (sectorRatio θ r : ℝ) < 1 ∧
      (sectorRatio (unitInterval.symm θ) r : ℝ) < 1 := fun θ r hr =>
    ⟨(sectorRatio_le _ _).trans_lt hr, (sectorRatio_le _ _).trans_lt hr⟩
  have hy : ((G.sectorPre s (i, θ, r)).1.2 : Fin 4 → ℝ) = (G.sectorPre s (i', θ', r')).1.2 := by
    rw [h]
  have hi : IsSheetPoint (G.sectorState s i).2 (G.sectorPre s (i, θ, r)).1.2 :=
    isSheetPoint_sheetWeights _ (hsheet θ r hr).1 (hsheet θ r hr).2
  have hr' : (r' : ℝ) < 1 := r'.2.2.lt_of_ne fun e => hi.not_isTriplePoint (by
    rw [hy]
    refine isTriplePoint_sheetWeights _ ?_
    simp only [coe_sectorRatio, unitInterval.coe_symm_eq]
    rw [e, one_mul, one_mul]
    rcases le_total (θ' : ℝ) (1 / 2) with h | h
    · exact .inr (min_eq_left (by linarith))
    · exact .inl (min_eq_left (by linarith)))
  have hi' := G.sectorState_eq_or s (G.sectorPre s (i, θ, r)).2
    (congrArg (fun p : SpinePre (τ := τ) => p.1.1) h) hi
    (hy ▸ isSheetPoint_sheetWeights _ (hsheet θ' r' hr').1 (hsheet θ' r' hr').2)
  have hpre : G.sectorPre s (i', θ', r') = G.sectorPre s (i, θ', r') := by
    rcases hi' with rfl | e
    · rfl
    · simp only [sectorPre, e, sheetPre_edgeTurn]
  have hy' : ((G.sectorPre s (i, θ, r)).1.2 : Fin 4 → ℝ) = (G.sectorPre s (i, θ', r')).1.2 := by
    rw [h, hpre]
  obtain ⟨h1, h2⟩ := sheetWeights_inj hy'
  obtain ⟨rfl, hθ⟩ := eq_of_sectorRatio_eq h1 h2
  have hd : G.sectorDisc s (i, θ, r) = G.sectorDisc s (i, θ', r) := by
    rcases hθ with rfl | rfl
    · exact Subtype.ext (by simp [sectorDisc])
    · rfl
  rcases hi' with rfl | e
  · exact .inl hd
  · exact .inr ⟨e, by rw [hd]; exact G.sectorDisc_eq_neg s e _⟩

/-- The sector points of radius below one over one disc point are closed under gluing. -/
theorem exists_sectorPre_of_glued {x : Fin (G.cycleLength s) × unitInterval × unitInterval}
    {q : Σ _ : τ, stdSimplex ℝ (Fin 4)} (h : G.Glued (G.sectorPre s x).1 q) :
    ∃ x', G.sectorDisc s x' = G.sectorDisc s x ∧ (G.sectorPre s x').1 = q := by
  obtain ⟨i, θ, r⟩ := x
  obtain ⟨e, he, rfl⟩ := h.exists_eq_mate
  obtain ⟨c, rfl⟩ := (G.sectorState s i).2.surjective e
  rw [G.coe_sectorPre, sheetWeights_apply, div_eq_zero_iff, or_iff_left (ne_of_gt (by
    linarith [(sectorRatio θ r).2.1, (sectorRatio (unitInterval.symm θ) r).2.1]))] at he
  have hθ : ∀ θ : unitInterval, min 1 (2 * (θ : ℝ)) = 0 → θ = 0 := fun θ h => by
    rcases min_choice (1 : ℝ) (2 * (θ : ℝ)) with e | e <;> rw [e] at h
    · exact absurd h one_ne_zero
    · exact Subtype.ext (by rw [Icc.coe_zero]; linarith)
  rcases (show ∀ c : Fin 4, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by decide) c with
    rfl | rfl | rfl | rfl <;> simp at he
  · obtain ⟨j, rfl⟩ := G.exists_nextSector_eq s i
    refine ⟨(j, 1, r), ?_, ?_⟩
    · rw [← G.sectorDisc_nextSector]
      rcases he with he | he
      · exact Subtype.ext (by simp [sectorDisc, he])
      · rw [hθ θ he]
    · refine Eq.trans ?_ (G.mate_sheetPre (G.sectorState s (G.nextSector s j)) _ _).symm
      rw [G.sectorState_nextSector, edgeStep, G.edgeCross_edgeCross]
      simp only [sectorPre]
      rw [sheetPre_edgeFlip]
      congr 2 <;> ext <;> rcases he with he | he <;> first
        | simp [he]; done
        | simp [hθ θ he]
  · refine ⟨(G.nextSector s i, 0, r), ?_, ?_⟩
    · rw [G.sectorDisc_nextSector]
      rcases he with he | he
      · exact Subtype.ext (by simp [sectorDisc, he])
      · rw [show θ = 1 from unitInterval.symm_involutive.injective (by
          rw [hθ (unitInterval.symm θ) (by rwa [unitInterval.coe_symm_eq])]; simp)]
    · refine Eq.trans ?_ (G.mate_sheetPre_step (G.sectorState s i) _ _).symm
      rw [← G.sectorState_nextSector]
      simp only [sectorPre]
      rcases he with he | he
      · congr 2 <;> ext <;> simp [he]
      · have h1 : θ = 1 := unitInterval.symm_involutive.injective (by
          rw [hθ (unitInterval.symm θ) (by rwa [unitInterval.coe_symm_eq])]; simp)
        congr 2 <;> ext <;> simp [h1]

omit [Finite τ] in
/-- The sheet of a state depends continuously on the ratios. -/
theorem continuous_sheetPre (w : τ × Perm (Fin 4)) :
    Continuous fun x : unitInterval × unitInterval => sheetPre w x.1 x.2 := by
  refine Continuous.subtype_mk ((continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4))).comp
    (Continuous.subtype_mk ?_ _)) _
  have hu : Continuous fun x : unitInterval × unitInterval => (x.1 : ℝ) := by fun_prop
  have hv : Continuous fun x : unitInterval × unitInterval => (x.2 : ℝ) := by fun_prop
  refine continuous_pi fun c => Continuous.div ?_ ((continuous_const.add hu).add hv) fun x => ?_
  · generalize w.2.symm c = k
    fin_cases k
    exacts [continuous_const, continuous_const, hu, hv]
  · linarith [x.1.2.1, x.2.2.1]

omit [Finite τ] in
/-- The sector map is continuous. -/
theorem continuous_sectorMap : Continuous (G.sectorMap s) := by
  refine G.continuous_spineMk.comp (continuous_prod_of_discrete_left.2 fun i => ?_)
  have hu : Continuous fun w : unitInterval × unitInterval => sectorRatio w.1 w.2 :=
    Continuous.subtype_mk (by fun_prop) _
  exact (continuous_sheetPre (G.sectorState s i)).comp (hu.prodMk
    (hu.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)))

omit [Finite τ] in
/-- The disc map is continuous. -/
theorem continuous_sectorDisc : Continuous (G.sectorDisc s) := by
  refine continuous_prod_of_discrete_left.2 fun i => Continuous.subtype_mk ?_ _
  fun_prop

/-- The sectors cover the closed disc as a quotient. -/
theorem isQuotientMap_sectorDisc :
    IsQuotientMap ⇑(⟨G.sectorDisc s, G.continuous_sectorDisc s⟩ :
      C(Fin (G.cycleLength s) × unitInterval × unitInterval, Metric.closedBall (0 : ℂ) 1)) :=
  IsQuotientMap.of_compact_t2 (G.continuous_sectorDisc s) (G.exists_sectorDisc_eq s)

/-- The closed disc around the midpoint of the edge of a state, mapped into the spine. -/
def regionMap : C(Metric.closedBall (0 : ℂ) 1, G.spineSet) :=
  (G.isQuotientMap_sectorDisc s).lift ⟨G.sectorMap s, G.continuous_sectorMap s⟩
    fun _ _ h => G.sectorMap_eq_of_sectorDisc_eq s h

/-- The map of the disc on sector points. -/
theorem regionMap_sectorDisc (x : Fin (G.cycleLength s) × unitInterval × unitInterval) :
    G.regionMap s (G.sectorDisc s x) = G.sectorMap s x :=
  DFunLike.congr_fun ((G.isQuotientMap_sectorDisc s).lift_comp
    ⟨G.sectorMap s, G.continuous_sectorMap s⟩ fun _ _ h => G.sectorMap_eq_of_sectorDisc_eq s h) x

/-- The inside of the disc. -/
def regionBall : Set (Metric.closedBall (0 : ℂ) 1) :=
  {z | ‖z.1‖ < 1}

/-- The region at the edge of a state: the sheet points of the sectors. -/
def regionSet : Set G.spineSet :=
  G.spineMk '' {q | ∃ i, q.1.1 = (G.sectorState s i).1 ∧ IsSheetPoint (G.sectorState s i).2 q.1.2}

/-- A sheet point is in the region of its state. -/
theorem spineMk_mem_regionSet {p : SpinePre (τ := τ)} {π : Perm (Fin 4)}
    (h : IsSheetPoint π p.1.2) : G.spineMk p ∈ G.regionSet (p.1.1, π) :=
  ⟨p, ⟨⟨0, G.cycleLength_pos _⟩, rfl, h⟩, rfl⟩

/-- The points of a region are closed under gluing. -/
theorem isSheetPoint_of_glued {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)} (hpq : G.Glued p q)
    (h : IsSpinePoint p.2 ∧ ∃ i, p.1 = (G.sectorState s i).1 ∧
      IsSheetPoint (G.sectorState s i).2 p.2) :
    IsSpinePoint q.2 ∧ ∃ i, q.1 = (G.sectorState s i).1 ∧
      IsSheetPoint (G.sectorState s i).2 q.2 := by
  obtain ⟨hp, i, ht, hi⟩ := h
  obtain ⟨θ, r, hr, he⟩ := G.exists_sectorPre_eq s (p := ⟨p, hp⟩) ht hi
  have he1 : (G.sectorPre s (i, θ, r)).1 = p := congrArg Subtype.val he
  rw [← he1] at hpq
  obtain ⟨⟨j, θ', r'⟩, hd, hq⟩ := G.exists_sectorPre_of_glued s hpq
  have hr' : (r' : ℝ) = r := by
    rw [← G.norm_sectorDisc s (j, θ', r'), hd, G.norm_sectorDisc]
  rw [← hq]
  refine ⟨(G.sectorPre s (j, θ', r')).2, j, rfl, ?_⟩
  rw [G.coe_sectorPre]
  exact isSheetPoint_sheetWeights _ ((sectorRatio_le _ _).trans_lt (hr'.trans_lt hr))
    ((sectorRatio_le _ _).trans_lt (hr'.trans_lt hr))

/-- Membership in a region is read in any representative. -/
theorem spineMk_mem_regionSet_iff (p : SpinePre (τ := τ)) :
    G.spineMk p ∈ G.regionSet s ↔
      ∃ i, p.1.1 = (G.sectorState s i).1 ∧ IsSheetPoint (G.sectorState s i).2 p.1.2 := by
  refine ⟨fun ⟨q, hq, h⟩ => ?_, fun h => ⟨p, h, rfl⟩⟩
  exact (mem_of_mk_eq (S := {r | IsSpinePoint r.2 ∧ ∃ i, r.1 = (G.sectorState s i).1 ∧
    IsSheetPoint (G.sectorState s i).2 r.2}) (fun _ hr _ hrs => G.isSheetPoint_of_glued s hrs hr)
    ⟨q.2, hq⟩ (G.mk_eq_of_spineMk_eq h)).2

/-- A region is open. -/
theorem isOpen_regionSet : IsOpen (G.regionSet s) := by
  rw [← G.isQuotientMap_spineMk.isOpen_preimage]
  have : G.spineMk ⁻¹' G.regionSet s = ⋃ i, {q : SpinePre (τ := τ) |
      q.1.1 = (G.sectorState s i).1 ∧
        (q.1.2 : Fin 4 → ℝ) ∈ {y | IsSheetPoint (G.sectorState s i).2 y}} := by
    ext p
    simp [G.spineMk_mem_regionSet_iff]
  rw [this]
  refine isOpen_iUnion fun i => isOpen_setOf_at _ ?_
  simp only [IsSheetPoint, ofPred_and]
  have hlt : ∀ a b : Fin 4, IsOpen {y : Fin 4 → ℝ | y a < y b} := fun a b =>
    isOpen_lt (continuous_apply a) (continuous_apply b)
  exact (hlt _ _).inter ((hlt _ _).inter ((hlt _ _).inter (hlt _ _)))

/-- The disc meets its region exactly in the inside. -/
theorem regionMap_mem_regionSet_iff (z : Metric.closedBall (0 : ℂ) 1) :
    G.regionMap s z ∈ G.regionSet s ↔ z ∈ regionBall := by
  obtain ⟨⟨i, θ, r⟩, rfl⟩ := G.exists_sectorDisc_eq s z
  rw [G.regionMap_sectorDisc, sectorMap, G.spineMk_mem_regionSet_iff, regionBall, mem_ofPred_eq,
    G.norm_sectorDisc]
  constructor
  · rintro ⟨j, -, hj⟩
    refine r.2.2.lt_of_ne fun e => hj.not_isTriplePoint ?_
    rw [G.coe_sectorPre]
    refine isTriplePoint_sheetWeights _ ?_
    simp only [coe_sectorRatio, unitInterval.coe_symm_eq]
    rw [e, one_mul, one_mul]
    rcases le_total (θ : ℝ) (1 / 2) with h | h
    · exact .inr (min_eq_left (by linarith))
    · exact .inl (min_eq_left (by linarith))
  · intro hr
    refine ⟨i, rfl, ?_⟩
    rw [G.coe_sectorPre]
    exact isSheetPoint_sheetWeights _ ((sectorRatio_le _ _).trans_lt hr)
      ((sectorRatio_le _ _).trans_lt hr)

/-- The inside of the disc covers the region. -/
theorem image_regionMap : G.regionMap s '' regionBall = G.regionSet s := by
  refine Subset.antisymm
    (image_subset_iff.2 fun z hz => (G.regionMap_mem_regionSet_iff s z).2 hz) ?_
  rintro _ ⟨p, ⟨i, ht, hi⟩, rfl⟩
  obtain ⟨θ, r, hr, he⟩ := G.exists_sectorPre_eq s ht hi
  refine ⟨G.sectorDisc s (i, θ, r), ?_, ?_⟩
  · change ‖(G.sectorDisc s (i, θ, r)).1‖ < 1
    rwa [G.norm_sectorDisc]
  · rw [G.regionMap_sectorDisc, sectorMap, he]

/-- The inside of the disc is folded at most once, by half a turn. -/
theorem eq_or_eq_neg_of_regionMap_eq {z z' : Metric.closedBall (0 : ℂ) 1} (hz' : z' ∈ regionBall)
    (h : G.regionMap s z = G.regionMap s z') :
    z = z' ∨ (∃ i j, G.sectorState s j = edgeTurn (G.sectorState s i)) ∧ (z : ℂ) = -z' := by
  obtain ⟨x, rfl⟩ := G.exists_sectorDisc_eq s z
  obtain ⟨x', rfl⟩ := G.exists_sectorDisc_eq s z'
  rw [G.regionMap_sectorDisc, G.regionMap_sectorDisc] at h
  change ‖(G.sectorDisc s x').1‖ < 1 at hz'
  rw [G.norm_sectorDisc] at hz'
  obtain ⟨x'', hd, he⟩ := mem_of_mk_eq
    (S := {q | ∃ w, G.sectorDisc s w = G.sectorDisc s x ∧ (G.sectorPre s w).1 = q})
    (fun p ⟨w, hw, hp⟩ q hpq => by
      obtain ⟨w', hw', hq⟩ := G.exists_sectorPre_of_glued s (hp ▸ hpq)
      exact ⟨w', hw'.trans hw, hq⟩) ⟨x, rfl, rfl⟩ (G.mk_eq_of_spineMk_eq h)
  rw [← hd]
  exact (G.sectorDisc_eq_of_sectorPre_eq s hz' (Subtype.ext he.symm)).imp Eq.symm
    fun h => ⟨⟨_, _, h.1⟩, h.2⟩

/-- If the edge is seen from its other end after half a turn, opposite points of the disc have one
point of the spine. -/
theorem regionMap_eq_of_eq_neg {i j : Fin (G.cycleLength s)}
    (h : G.sectorState s j = edgeTurn (G.sectorState s i)) {z z' : Metric.closedBall (0 : ℂ) 1}
    (hz : (z : ℂ) = -z') : G.regionMap s z = G.regionMap s z' := by
  obtain ⟨⟨k, p⟩, rfl⟩ := G.exists_sectorDisc_eq s z'
  -- the sector half a turn ahead
  obtain ⟨l, hl⟩ : ∃ l, G.sectorState s l = edgeTurn (G.sectorState s k) := by
    have hi : G.edgeStep^[k + (G.cycleLength s - i)] (G.sectorState s i) = G.sectorState s k := by
      rw [sectorState, ← iterate_add_apply, add_assoc, Nat.sub_add_cancel i.2.le, iterate_add_apply,
        show G.edgeStep^[G.cycleLength s] s = s from iterate_minimalPeriod, sectorState]
    refine ⟨⟨(k + (G.cycleLength s - i) + j) % G.cycleLength s, Nat.mod_lt _ (G.cycleLength_pos s)⟩,
      iterate_mod_minimalPeriod_eq.trans ?_⟩
    rw [iterate_add_apply, ← hi, ← (G.commute_edgeStep_edgeTurn.iterate_left _).eq, ← h,
      sectorState]
  rw [show z = G.sectorDisc s (l, p) from Subtype.ext (hz.trans (G.sectorDisc_eq_neg s hl p).symm),
    G.regionMap_sectorDisc, G.regionMap_sectorDisc, sectorMap, sectorMap, sectorPre, sectorPre, hl,
    sheetPre_edgeTurn]

/-- A region is the inside of a closed disc in the spine. -/
theorem exists_regionDisc : ∃ D : C(Metric.closedBall (0 : ℂ) 1, G.spineSet),
    IsOpenEmbedding (regionBall.domRestrict D) ∧ D '' regionBall = G.regionSet s := by
  have := G.t2Space_space
  suffices h : ∃ D : C(Metric.closedBall (0 : ℂ) 1, G.spineSet), InjOn D regionBall ∧
      range D = range (G.regionMap s) ∧ ∀ z, D z ∈ G.regionSet s ↔ z ∈ regionBall by
    obtain ⟨D, hD, hr, hm⟩ := h
    have him : D '' regionBall = G.regionSet s := by
      refine Subset.antisymm (image_subset_iff.2 fun z hz => (hm z).2 hz) fun x hx => ?_
      obtain ⟨z, rfl⟩ := hr.ge (image_subset_range _ _ (G.image_regionMap s ▸ hx))
      exact ⟨z, (hm z).1 hx, rfl⟩
    exact ⟨D, isOpenEmbedding_domRestrict_of_compact D.continuous hD
      (fun z hz => (hm z).1 (him ▸ hz)) (him ▸ G.isOpen_regionSet s), him⟩
  by_cases h : ∃ i j, G.sectorState s j = edgeTurn (G.sectorState s i)
  swap
  · exact ⟨G.regionMap s, fun z _ z' hz' e =>
      (G.eq_or_eq_neg_of_regionMap_eq s hz' e).resolve_right fun h' => h h'.1, rfl,
      G.regionMap_mem_regionSet_iff s⟩
  obtain ⟨i, j, h⟩ := h
  -- the square map undoes the fold
  let q : C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1) :=
    ⟨fun z => ⟨z ^ 2, by
      rw [mem_closedBall_zero_iff, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 z.2)⟩, by fun_prop⟩
  have hq : Surjective q := fun z => by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) two_pos
    refine ⟨⟨w, mem_closedBall_zero_iff.2 ?_⟩, Subtype.ext hw⟩
    rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← norm_pow, hw]
    exact mem_closedBall_zero_iff.1 z.2
  have hq' : ∀ z z', q z = q z' ↔ z = z' ∨ (z : ℂ) = -z' := fun z z' => by
    rw [Subtype.ext_iff, Subtype.ext_iff]
    exact sq_eq_sq_iff_eq_or_eq_neg
  have hb : ∀ z, q z ∈ regionBall ↔ z ∈ regionBall := fun z => by
    change ‖(z : ℂ) ^ 2‖ < 1 ↔ _
    rw [norm_pow]
    exact pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero
  have hqm : IsQuotientMap q := IsQuotientMap.of_compact_t2 q.continuous hq
  have hf : FactorsThrough (G.regionMap s) q := fun z z' e =>
    ((hq' z z').1 e).elim (congrArg _) (G.regionMap_eq_of_eq_neg s h)
  let D := hqm.lift (G.regionMap s) hf
  have hD : ∀ z, D (q z) = G.regionMap s z :=
    DFunLike.congr_fun (hqm.lift_comp (G.regionMap s) hf)
  refine ⟨D, fun z _ z' hz' e => ?_, ?_, fun z => ?_⟩
  · obtain ⟨w, rfl⟩ := hq z
    obtain ⟨w', rfl⟩ := hq z'
    rw [hD, hD] at e
    exact (hq' w w').2 ((G.eq_or_eq_neg_of_regionMap_eq s ((hb w').1 hz') e).imp_right And.right)
  · rw [← hq.range_comp D]
    exact congrArg range (funext hD)
  · obtain ⟨w, rfl⟩ := hq z
    rw [hD, hb, G.regionMap_mem_regionSet_iff]

/-- A region is an open disc. -/
theorem nonempty_regionSet_homeomorph :
    Nonempty (↥(G.regionSet s) ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨D, hD, him⟩ := G.exists_regionDisc s
  let e : Metric.ball (0 : ℂ) 1 ≃ₜ regionBall :=
    { toFun := fun w => ⟨⟨w, Metric.ball_subset_closedBall w.2⟩, mem_ball_zero_iff.1 w.2⟩
      invFun := fun z => ⟨z.1.1, mem_ball_zero_iff.2 z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hr : range (regionBall.domRestrict D) = G.regionSet s := by
    rw [range_domRestrict, him]
  exact ⟨(Homeomorph.setCongr hr.symm).trans
    (hD.isEmbedding.toHomeomorph.symm.trans (e.symm.trans
      (Homeomorph.unitBall.symm.trans Complex.orthonormalBasisOneI.repr.toHomeomorph)))⟩

/-- The points of a region have the disc kind. -/
theorem kind_of_mem_regionSet {x : G.spineSet} (hx : x ∈ G.regionSet s) :
    IsSpinePointOfKind G.spineSet SpineModel.disc x := by
  have := G.t2Space_space
  obtain ⟨D, hD, him⟩ := G.exists_regionDisc s
  rw [← him] at hx
  obtain ⟨z₀, hz₀, rfl⟩ := hx
  set ε := (1 - ‖z₀.1‖) / 3 with hε
  have hε0 : 0 < ε := by linarith [show ‖z₀.1‖ < 1 from hz₀]
  let L : SpineModel.disc → ℂ := fun y => z₀.1 + ε • ((y.1 0 : ℂ) + (y.1 1 : ℂ) * Complex.I)
  have hlt : ∀ y, ‖L y‖ < 1 := fun y => by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_of_nonneg hε0.le]
    have h2 : ‖(y.1 0 : ℂ) + (y.1 1 : ℂ) * Complex.I‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
      linarith [y.2.2.1, y.2.2.2]
    nlinarith
  refine SpinePointKinds.kind_of_map SpinePointKinds.isConeModel_disc
    (fun y => D ⟨L y, mem_closedBall_zero_iff.2 (hlt y).le⟩) ?_ ?_ ?_ ?_
  · refine D.continuous.comp (Continuous.subtype_mk ?_ _)
    have hc : ∀ l, Continuous fun y : SpineModel.disc => ((y.1 l : ℝ) : ℂ) := fun l =>
      Complex.continuous_ofReal.comp ((continuous_apply l).comp continuous_subtype_val)
    exact continuous_const.add (((hc 0).add ((hc 1).mul continuous_const)).const_smul ε)
  · intro y y' h
    have e := congrArg (fun z : regionBall => (z : ℂ))
      (hD.injective (a₁ := ⟨_, hlt y⟩) (a₂ := ⟨_, hlt y'⟩) h)
    have e' := smul_right_injective ℂ hε0.ne' (add_left_cancel e)
    refine Subtype.ext (funext fun l => ?_)
    fin_cases l
    · simpa using congrArg Complex.re e'
    · simpa using congrArg Complex.im e'
    · exact y.2.1.trans y'.2.1.symm
  · exact congrArg D (Subtype.ext (by simp [L]))
  · let U : Set regionBall := {z | ‖z.1.1 - z₀.1‖ < ε}
    have hU : IsOpen U := isOpen_lt
      ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const).norm
      continuous_const
    refine Filter.mem_of_superset ((hD.isOpenMap U hU).mem_nhds
      ⟨⟨z₀, hz₀⟩, by simpa [U] using hε0, rfl⟩) ?_
    rintro _ ⟨z, hz, rfl⟩
    have h0 := ((Complex.abs_re_le_norm (z.1.1 - z₀.1)).trans_lt hz)
    have h1 := ((Complex.abs_im_le_norm (z.1.1 - z₀.1)).trans_lt hz)
    refine ⟨⟨![(z.1.1 - z₀.1).re / ε, (z.1.1 - z₀.1).im / ε, 0], rfl, ?_, ?_⟩,
      congrArg D (Subtype.ext ?_)⟩
    · simpa [abs_div, abs_of_pos hε0, div_le_one hε0] using h0.le
    · simpa [abs_div, abs_of_pos hε0, div_le_one hε0] using h1.le
    · apply Complex.ext <;> simp [L, mul_div_cancel₀ _ hε0.ne']

end TetrahedralGluing

end
