/-
Tests for voltage assignments and derived maps.
-/
import Canon.Lemmas.Links3.Surface.FlagSurfacePart
import Canon.Lemmas.Links3.Surface.SmallFlagSurface
import Canon.Published2.Voltage.DerivedSurface
import Canon.Published3.Surface.FlagSurfaceVoltage
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.ZMod.Basic

/-!
# Tests for voltages and derived maps

* The vertices of the derived map are the pairs of a vertex and a sheet, and the same holds for the
  faces exactly for a cocycle.
* Coboundaries are cocycles, and their derived maps are copies of the map side by side.
* The sphere as a double covering of the projective plane, and a branched covering of the sphere.
-/

namespace Published3.FlagSurfaceVoltageSanity

open Published3.FlagSurface

variable {Φ G : Type*} [Group G] {S : FlagSurface Φ} (v : S.Voltage G)

/-- Property. Two flags of the derived map belong to one vertex exactly when they lie over one
vertex and in one sheet. -/
theorem cellOf_zero_eq_iff (x y : Φ) (g h : G) :
    v.derivedMap.cellOf 0 (x, g) = v.derivedMap.cellOf 0 (y, h) ↔
      S.cellOf 0 x = S.cellOf 0 y ∧ g = h := by
  constructor
  · intro hxy
    exact ⟨eq_of_cellOf_eq (S := v.derivedMap) (f := fun z => S.cellOf 0 z.1)
      (fun j hj z => cellOf_switch hj z.1) hxy,
      eq_of_cellOf_eq (S := v.derivedMap) (f := Prod.snd)
        (fun j hj z => by simp [Voltage.derivedMap, hj]) hxy⟩
  · rintro ⟨hxy, rfl⟩
    refine eq_of_cellOf_eq (f := fun z => v.derivedMap.cellOf 0 (z, g)) (fun j hj z => ?_) hxy
    have : (S.switch j z, g) = v.derivedMap.switch j (z, g) :=
      Prod.ext rfl (by simp [Voltage.derivedMap, hj])
    rw [this]
    exact cellOf_switch hj _

/-- Running `n` times along an edge and on to the next one, in the derived map. -/
theorem pow_apply (x : Φ) (g : G) (n : ℕ) :
    ((v.derivedMap.switch 1 * v.derivedMap.switch 0) ^ n) (x, g) =
      (((S.switch 1 * S.switch 0) ^ n) x,
        g * ((List.range n).map fun k => v.toFun (((S.switch 1 * S.switch 0) ^ k) x)).prod) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, List.range_succ, List.map_append, List.prod_append,
      pow_succ', Equiv.Perm.mul_apply]
    exact Prod.ext rfl (by simp [Voltage.derivedMap, mul_assoc])

/-- The flags of a face of a map are reached from one of them by turning around the face and by
passing to the other end of an edge. -/
theorem exists_zpow (S : FlagSurface Φ) {x y : Φ} (h : S.cellOf 2 x = S.cellOf 2 y) :
    ∃ n : ℤ, y = ((S.switch 1 * S.switch 0) ^ n) x ∨
      y = S.switch 0 (((S.switch 1 * S.switch 0) ^ n) x) := by
  have step : ∀ j ≠ 2, ∀ y, (∃ n : ℤ, y = ((S.switch 1 * S.switch 0) ^ n) x ∨
      y = S.switch 0 (((S.switch 1 * S.switch 0) ^ n) x)) →
      ∃ n : ℤ, S.switch j y = ((S.switch 1 * S.switch 0) ^ n) x ∨
        S.switch j y = S.switch 0 (((S.switch 1 * S.switch 0) ^ n) x) := by
    rintro j hj _ ⟨n, rfl | rfl⟩ <;>
      obtain rfl | rfl : j = 0 ∨ j = 1 := by revert hj; revert j; decide
    · exact ⟨n, .inr rfl⟩
    · refine ⟨n - 1, .inr ?_⟩
      have : (S.switch 1 * S.switch 0) ^ n =
          S.switch 1 * S.switch 0 * (S.switch 1 * S.switch 0) ^ (n - 1) := by
        rw [← zpow_one_add, add_sub_cancel]
      rw [this]
      exact S.switch_switch 1 _
    · exact ⟨n, .inl (S.switch_switch 0 _)⟩
    · refine ⟨n + 1, .inl ?_⟩
      rw [add_comm, zpow_one_add]
      rfl
  refine (eq_of_cellOf_eq (f := fun y => ∃ n : ℤ, y = ((S.switch 1 * S.switch 0) ^ n) x ∨
    y = S.switch 0 (((S.switch 1 * S.switch 0) ^ n) x)) (fun j hj y => propext ⟨fun h => ?_,
      step j hj y⟩) h).mp ⟨0, .inl rfl⟩
  have := step j hj _ h
  rwa [S.switch_switch] at this

/-- Turning around a face never leads from a flag to its neighbour at the other end of its edge. -/
theorem switch_zero_zpow_ne (S : FlagSurface Φ) (x : Φ) (n : ℤ) :
    S.switch 0 (((S.switch 1 * S.switch 0) ^ n) x) ≠ x := by
  intro h
  have h0 : S.switch 0 * S.switch 0 = 1 := Equiv.ext (S.switch_switch 0)
  have h1 : S.switch 1 * S.switch 1 = 1 := Equiv.ext (S.switch_switch 1)
  have hc : SemiconjBy (S.switch 0) (S.switch 1 * S.switch 0) (S.switch 1 * S.switch 0)⁻¹ := by
    rw [SemiconjBy, mul_inv_rev, inv_eq_of_mul_eq_one_left h0, inv_eq_of_mul_eq_one_left h1,
      mul_assoc]
  have key : ∀ k : ℤ, S.switch 0 (((S.switch 1 * S.switch 0) ^ (n - k)) x) =
      ((S.switch 1 * S.switch 0) ^ k) x := fun k => by
    have h2 := (hc.zpow_right (-k)).eq
    rw [inv_zpow', neg_neg] at h2
    rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply (S.switch 0), h2,
      Equiv.Perm.mul_apply, h]
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · have h2 := key m
    rw [two_mul, add_sub_cancel_right] at h2
    exact S.switch_zero_ne _ h2
  · have h2 := key m
    rw [two_mul, add_right_comm, add_sub_cancel_right] at h2
    refine S.switch_one_ne (((S.switch 1 * S.switch 0) ^ (m + 1)) x) ?_
    conv_lhs => rw [← S.switch_switch 0 (((S.switch 1 * S.switch 0) ^ (m + 1)) x), h2]
    rw [add_comm, zpow_one_add]
    rfl

/-- Turning around a face of the derived map turns around the face below it. -/
theorem fst_zpow (x : Φ × G) (n : ℤ) :
    (((v.derivedMap.switch 1 * v.derivedMap.switch 0) ^ n) x).1 =
      ((S.switch 1 * S.switch 0) ^ n) x.1 := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, zpow_natCast]
    exact congrArg Prod.fst (pow_apply v x.1 x.2 k)
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, Equiv.Perm.eq_inv_iff_eq]
    generalize hy : ((v.derivedMap.switch 1 * v.derivedMap.switch 0) ^ k)⁻¹ x = y
    rw [Equiv.Perm.inv_eq_iff_eq] at hy
    rw [hy]
    exact (congrArg Prod.fst (pow_apply v y.1 y.2 k)).symm

/-- Property. A voltage assignment is a cocycle exactly when the faces of the derived map are copies
of the faces of the map: two flags in one face over the same flag are equal. -/
theorem isCocycle_iff : v.IsCocycle ↔ ∀ x g h,
    v.derivedMap.cellOf 2 (x, g) = v.derivedMap.cellOf 2 (x, h) → g = h := by
  constructor
  · intro hv x g h hgh
    have key : ∀ (k : ℕ) (a b : G),
        (x, b) = ((v.derivedMap.switch 1 * v.derivedMap.switch 0) ^ k) (x, a) → a = b :=
      fun k a b hk => by
        rw [pow_apply, Prod.mk.injEq] at hk
        rw [hk.2, hv x k hk.1.symm, mul_one]
    obtain ⟨n, hn | hn⟩ := exists_zpow v.derivedMap hgh
    · obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
      · exact key k g h (by rwa [zpow_natCast] at hn)
      · rw [zpow_neg, zpow_natCast, Equiv.Perm.eq_inv_iff_eq] at hn
        exact (key k h g hn.symm).symm
    · exact absurd ((congrArg (S.switch 0) (fst_zpow v (x, g) n)).symm.trans
        (congrArg Prod.fst hn).symm) (switch_zero_zpow_ne S x n)
  · intro hv x n hn
    have h1 := pow_apply v x 1 n
    rw [hn, one_mul] at h1
    refine (hv x 1 _ ?_).symm
    rw [← h1]
    clear h1 hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ']
      exact ih.trans ((cellOf_switch (by decide) _).trans (cellOf_switch (by decide) _)).symm

/-- Property. A voltage assignment is a coboundary exactly when the derived map consists of copies
of the map side by side: two flags in one component over the same flag are equal. -/
theorem isCoboundary_iff : v.IsCoboundary ↔ ∀ x g h,
    (x, h) ∈ v.derivedMap.component (x, g) → g = h := by
  constructor
  · rintro ⟨f, hf⟩ x g h hgh
    refine mul_right_cancel (b := (f (S.cellOf 0 x))⁻¹) (component_subset
      (S := v.derivedMap) (A := {y : Φ × G | g * (f (S.cellOf 0 x))⁻¹ =
        y.2 * (f (S.cellOf 0 y.1))⁻¹}) rfl (fun k y hy => ?_) hgh)
    refine Eq.trans hy ?_
    by_cases hk : k = 0
    · subst hk
      simp [Voltage.derivedMap, hf, mul_assoc]
    · simp [Voltage.derivedMap, hk, cellOf_switch hk]
  · intro hv
    choose r hr using fun c : Set.range S.component => c.2
    have hr' (x : Φ) : x ∈ S.component (r ⟨_, x, rfl⟩) := by
      rw [hr]
      exact MulAction.mem_orbit_self x
    have lift (x : Φ) : ∃ g, (x, g) ∈ v.derivedMap.component (r ⟨_, x, rfl⟩, (1 : G)) := by
      refine component_subset (A := {x | ∃ g, (x, g) ∈ v.derivedMap.component (_, (1 : G))})
        ⟨1, MulAction.mem_orbit_self _⟩ (fun k y ⟨g, hg⟩ =>
          ⟨(v.derivedMap.switch k (y, g)).2, ?_⟩) (hr' x)
      exact (switch_mem_component_iff (k := k)).2 hg
    choose F hF using lift
    have same (k : Fin 3) (x : Φ) : F (S.switch k x) = (v.derivedMap.switch k (x, F x)).2 := by
      have hc : S.component (S.switch k x) = S.component x :=
        MulAction.orbit_eq_iff.2 (switch_mem_component_iff.2 (MulAction.mem_orbit_self x))
      have h1 := hF (S.switch k x)
      have h2 := (switch_mem_component_iff (S := v.derivedMap) (k := k)).2 (hF x)
      simp only [hc] at h1
      have h3 : v.derivedMap.component (S.switch k x, F (S.switch k x)) =
          v.derivedMap.component (r ⟨_, x, rfl⟩, 1) := MulAction.orbit_eq_iff.2 h1
      exact hv (S.switch k x) _ _ (h3.ge h2)
    refine ⟨Quotient.lift F fun x y h => eq_of_cellOf_eq (k := 0) (fun j hj x => ?_)
      (Quotient.sound h), fun x => ?_⟩
    · rw [same]
      simp [Voltage.derivedMap, hj]
    · exact eq_inv_mul_of_mul_eq (same 0 x).symm

/-- Property. A coboundary is a cocycle. -/
theorem isCocycle_of_isCoboundary (hv : v.IsCoboundary) : v.IsCocycle := by
  refine (isCocycle_iff v).2 fun x g h hgh => (isCoboundary_iff v).1 hv x g h ?_
  refine (eq_of_cellOf_eq (f := fun y => y ∈ v.derivedMap.component (x, g)) (fun j _ y => ?_)
    hgh).mp (MulAction.mem_orbit_self _)
  exact propext switch_mem_component_iff

section OneEdge

/-! ### Voltages on maps with one edge

The flags of one edge are pairs of Booleans: one of its two sides and one of its two ends. -/

variable {S : FlagSurface (Bool × Bool)}

/-- Example. On a single edge with two ends every voltage is a coboundary. -/
theorem segment_isCoboundary (h0 : ∀ x, S.switch 0 x = (x.1, !x.2))
    (h1 : ∀ x, S.switch 1 x = (!x.1, x.2)) (h2 : ∀ x, S.switch 2 x = (!x.1, x.2))
    (v : S.Voltage (Multiplicative (ZMod 3))) : v.IsCoboundary := by
  have hT : ∀ s, v.toFun (s, true) = v.toFun (true, true) := by
    have h3 := v.map_switch_two (true, true)
    rw [h2] at h3
    exact Bool.rec h3 rfl
  let f (x : Bool × Bool) := if x.2 then 1 else v.toFun (true, true)
  refine ⟨Quotient.lift f fun x y h =>
    eq_of_cellOf_eq (f := f) (k := 0) (fun j hj x => ?_) (Quotient.sound h), ?_⟩
  · obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
    · rw [h1]
    · rw [h2]
  · rintro ⟨s, _ | _⟩
    · have h3 := v.map_switch_zero (s, true)
      rw [h0, hT] at h3
      simpa [cellOf, h0, f] using h3
    · simpa [cellOf, h0, f] using hT s

/-- Example. On the projective plane, with one vertex, one edge and one face, the voltage `-1` is a
cocycle but no coboundary. -/
theorem projectivePlane_neg_one (h0 : ∀ x, S.switch 0 x = (x.1, !x.2))
    (h1 : ∀ x, S.switch 1 x = (!x.1, !x.2)) (h2 : ∀ x, S.switch 2 x = (!x.1, x.2))
    {v : S.Voltage ℤˣ} (hv : ∀ x, v.toFun x = -1) : v.IsCocycle ∧ ¬ v.IsCoboundary := by
  constructor
  · refine (isCocycle_iff v).2 fun x g h hgh => mul_right_cancel
      (eq_of_cellOf_eq (S := v.derivedMap)
        (f := fun x : (Bool × Bool) × ℤˣ => x.2 * if x.1.1 = x.1.2 then 1 else -1)
        (fun j hj x => ?_) hgh)
    obtain rfl | rfl : j = 0 ∨ j = 1 := by revert hj; revert j; decide
    · have : v.derivedMap.switch 0 x = ((x.1.1, !x.1.2), x.2 * -1) :=
        Prod.ext (h0 x.1) (by simp [Voltage.derivedMap, hv])
      rw [this]
      clear this
      revert x
      decide
    · have : v.derivedMap.switch 1 x = ((!x.1.1, !x.1.2), x.2) :=
        Prod.ext (h1 x.1) (by simp [Voltage.derivedMap])
      rw [this]
      clear this
      revert x
      decide
  · rintro ⟨f, hf⟩
    have h3 := hf (true, true)
    have h4 : S.cellOf 0 (S.switch 0 (true, true)) = S.cellOf 0 (true, true) := by
      have : S.switch 0 (true, true) = S.switch 1 (S.switch 2 (true, true)) := by
        rw [h0, h2, h1]
        rfl
      rw [this]
      exact (cellOf_switch (by decide) _).trans (cellOf_switch (by decide) _)
    rw [h4, inv_mul_cancel, hv] at h3
    exact absurd h3 (by decide)

/-- Example. The derived map of the voltage `-1` on the projective plane is the sphere, as a double
covering: it is connected and has Euler characteristic two. -/
theorem sphere (h0 : ∀ x, S.switch 0 x = (x.1, !x.2)) (h1 : ∀ x, S.switch 1 x = (!x.1, !x.2))
    (h2 : ∀ x, S.switch 2 x = (!x.1, x.2)) {v : S.Voltage ℤˣ} (hv : ∀ x, v.toFun x = -1) :
    v.derivedMap.IsConnected ∧ v.derivedMap.eulerChar = 2 := by
  let r : Fin 3 → (Bool × Bool) × ℤˣ → (Bool × Bool) × ℤˣ :=
    ![fun x => ((x.1.1, !x.1.2), -x.2), fun x => ((!x.1.1, !x.1.2), x.2),
      fun x => ((!x.1.1, x.1.2), x.2)]
  have hr (k : Fin 3) (x) : r k x = v.derivedMap.switch k x := by
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    exacts [Prod.ext (h0 x.1).symm (by simp [r, Voltage.derivedMap, hv]),
      Prod.ext (h1 x.1).symm rfl, Prod.ext (h2 x.1).symm rfl]
  have key {k i j : Fin 3} (hi : i ≠ k) (hj : j ≠ k) (x y)
      (h : y = x ∨ y = r i x ∨ y = r j x ∨ y = r i (r j x)) :
      v.derivedMap.cellOf k x = v.derivedMap.cellOf k y := by
    simp only [hr] at h
    rcases h with rfl | rfl | rfl | rfl
    exacts [rfl, (cellOf_switch hi _).symm, (cellOf_switch hj _).symm,
      ((cellOf_switch hi _).trans (cellOf_switch hj _)).symm]
  have hZ : Nat.card ℤˣ = 2 := Nat.card_eq_fintype_card
  have hV : Nat.card (v.derivedMap.Cell 0) = 2 := by
    refine (card_cell_of_name Prod.snd (fun g => ⟨((true, true), g), rfl⟩) (fun j hj x => ?_)
      fun x y h => key (i := 1) (j := 2) (by decide) (by decide) x y ?_).trans hZ
    · rw [← hr]
      revert j x
      decide
    · revert x y
      decide
  have hF : Nat.card (v.derivedMap.Cell 2) = 2 := by
    refine (card_cell_of_name (fun x => x.2 * if x.1.1 = x.1.2 then 1 else -1)
      (fun g => ⟨((true, true), g), mul_one g⟩) (fun j hj x => ?_)
      fun x y h => key (i := 0) (j := 1) (by decide) (by decide) x y ?_).trans hZ
    · rw [← hr]
      revert j x
      decide
    · revert x y
      decide
  have hE := v.derivedMap.four_mul_card_edges
  have : IsEmpty {x // v.derivedMap.switch 2 x = x} := by
    refine ⟨fun ⟨x, hx⟩ => ?_⟩
    rw [← hr] at hx
    revert x
    decide
  refine ⟨⟨((true, true), 1), Set.eq_univ_of_forall fun y => ?_⟩, ?_⟩
  · obtain ⟨i, j, rfl | ⟨k, rfl⟩⟩ : ∃ i j, r i (r j ((true, true), 1)) = y ∨
        ∃ k, r i (r j (r k ((true, true), 1))) = y := by
      revert y
      decide
    all_goals
      simp only [hr, switch_mem_component_iff]
      exact MulAction.mem_orbit_self _
  · have hΦ : Nat.card ((Bool × Bool) × ℤˣ) = 8 := Nat.card_eq_fintype_card
    rw [Nat.card_of_isEmpty (α := {x // v.derivedMap.switch 2 x = x}), hΦ] at hE
    rw [eulerChar, hV, hF]
    omega

/-- Non-example. On the sphere with one loop the voltage `-1` is no cocycle: each of the two faces
has one side. -/
theorem loop_neg_one (h0 : ∀ x, S.switch 0 x = (x.1, !x.2)) (h1 : ∀ x, S.switch 1 x = (x.1, !x.2))
    {v : S.Voltage ℤˣ} (hv : ∀ x, v.toFun x = -1) : ¬ v.IsCocycle := by
  intro h
  have h2 := h (true, true) 1 (by rw [pow_one, Equiv.Perm.mul_apply, h0, h1]; rfl)
  simp [hv] at h2

end OneEdge

section Triangles

/-! ### Surfaces glued from triangles -/

open Published2.Voltage (derivedSide ofGroup)

variable {F E : Type*} {side : F → Fin 3 → E} {N : FlagSurface ((F × Fin 3) × Bool)}

/-- Property. Let `N` be the dual map of a surface that is glued from triangles: its edges join the
triangles across their sides. If the voltage of an edge of `N` is the difference of the voltages of
the two sides that are glued there, then the derived map joins the copies of the triangles across
the same sides as the derived gluing pattern. -/
theorem derivedMap_switch_zero_iff
    (hN : ∀ x y b, N.switch 0 (x, b) = (y, !b) ↔ x ≠ y ∧ side x.1 x.2 = side y.1 y.2)
    (c : F → Fin 3 → G) {w : N.Voltage G}
    (hw : ∀ x y b, N.switch 0 (x, b) = (y, !b) → w.toFun (x, b) = c x.1 x.2 * (c y.1 y.2)⁻¹)
    (x y : F × Fin 3) (b : Bool) (g h : G) :
    w.derivedMap.switch 0 ((x, b), g) = ((y, !b), h) ↔ (x, g) ≠ (y, h) ∧
      derivedSide side (ofGroup c) (x.1, g) x.2 = derivedSide side (ofGroup c) (y.1, h) y.2 := by
  have h1 : w.derivedMap.switch 0 ((x, b), g) = (N.switch 0 (x, b), g * w.toFun (x, b)) := rfl
  have h2 : derivedSide side (ofGroup c) (x.1, g) x.2 = derivedSide side (ofGroup c) (y.1, h) y.2 ↔
      side x.1 x.2 = side y.1 y.2 ∧ g * c x.1 x.2 = h * c y.1 y.2 := Prod.mk_inj
  rw [h1, h2, Prod.mk_inj]
  constructor
  · rintro ⟨h3, rfl⟩
    have h4 := (hN x y b).1 h3
    refine ⟨fun h5 => h4.1 (congrArg Prod.fst h5), h4.2, ?_⟩
    rw [hw x y b h3, mul_assoc, inv_mul_cancel_right]
  · rintro ⟨h3, h4, h5⟩
    have h6 : N.switch 0 (x, b) = (y, !b) := (hN x y b).2 ⟨?_, h4⟩
    · exact ⟨h6, by rw [hw x y b h6, ← mul_assoc, h5, mul_inv_cancel_right]⟩
    · rintro rfl
      exact h3 (by rw [mul_right_cancel h5])

end Triangles

end Published3.FlagSurfaceVoltageSanity
