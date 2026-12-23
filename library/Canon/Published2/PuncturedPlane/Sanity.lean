import Canon.Lemmas.BraidGroup.LoopDegree
import Canon.Lemmas.Links2.PuncturedPlane.Free
import Canon.Published2.PuncturedPlane

/-!
# Tests for the loops around the punctures of a punctured plane
-/

namespace Published2.PuncturedPlane.Sanity

open Complex Metric

variable {V : Set ℂ}

/-- The fundamental group of the plane without finitely many points of the real axis is free on the
standard generators, and the radii of the circles do not matter. -/
theorem exists_basis (hfin : V.Finite) (hV : ∀ v ∈ V, v.im = 0) {b : ↥Vᶜ} (hb : (b : ℂ).im < 0) :
    ∃ ψ : FundamentalGroup ↥Vᶜ b ≃* FreeGroup ↥V, ∀ (c : V) (ρ : ℝ) (hρ : 0 < ρ)
      (h : closedBall (c : ℂ) ρ ∩ V = {(c : ℂ)}), ψ (standardGenerator hV hb hρ h) = .of c :=
  exists_mulEquiv_standardGenerator hfin hV hb

/-- Every meridian whose arc stays below the axis represents the standard generator of its
puncture. -/
theorem mk_meridian (hfin : V.Finite) (hV : ∀ v ∈ V, v.im = 0) {b e : ↥Vᶜ} (hb : (b : ℂ).im < 0)
    {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h : closedBall c ρ ∩ V = {c}) (a : Path b e)
    (h' : closedBall c (dist (e : ℂ) c) ∩ V = {c}) (ha : ∀ t, (a t : ℂ).im < 0) :
    .fromPath (.mk (meridian a h')) = standardGenerator hV hb hρ h :=
  mk_meridian_eq_standardGenerator hfin hV hb hρ h a h' ha

/-- A meridian is a loop conjugated by its arc, and the loop is the counterclockwise circle. -/
theorem exists_circle {b e : ↥Vᶜ} (a : Path b e) {c : ℂ}
    (h : closedBall c (dist (e : ℂ) c) ∩ V = {c}) :
    ∃ κ : Path e e, (∀ t, (κ t : ℂ) = c + exp (2 * Real.pi * t * I) * (e - c)) ∧
      meridian a h = (a.trans κ).trans a.symm :=
  ⟨_, fun _ => rfl, rfl⟩

/-- An arc that avoids a point has a continuous logarithm about it. -/
theorem exists_log_arc {b e : ↥Vᶜ} (a : Path b e) {c : ℂ} (hc : c ∈ V) :
    ∃ L : C(unitInterval, ℂ), ∀ t, exp (L t) = a t - c :=
  BraidGroup.exists_lift_of_continuous
    ⟨fun t => ⟨a t - c, sub_ne_zero.2 fun h => (a t).2 (h ▸ hc)⟩, by fun_prop⟩

/-- A meridian of `c` has winding number one about `c`. -/
theorem exists_log_meridian {b e : ↥Vᶜ} (a : Path b e) {c : ℂ}
    (h : closedBall c (dist (e : ℂ) c) ∩ V = {c}) :
    ∃ L : C(unitInterval, ℂ), (∀ t, exp (L t) = meridian a h t - c) ∧
      L 1 = L 0 + 2 * Real.pi * I := by
  have hc : c ∈ V := (h.symm ▸ Set.mem_singleton c : c ∈ closedBall c _ ∩ V).2
  obtain ⟨κ, hκ, hm⟩ := exists_circle a h
  obtain ⟨K, hK, hK1⟩ := BraidGroup.exists_lift_of_circle ((e : ℂ) - c)
    (sub_ne_zero.2 fun h => e.2 (h ▸ hc))
  obtain ⟨L, hL, hL1⟩ := BraidGroup.exists_lift_conj (fun z : ↥Vᶜ => (z : ℂ) - c) a κ 1
    (exists_log_arc a hc) ⟨K, fun t => by rw [hK, hκ]; ring_nf, hK1⟩
  exact ⟨L, fun t => hm ▸ hL t, by simpa using hL1⟩

/-- A meridian of `c` has winding number zero about every other puncture. -/
theorem exists_log_meridian_of_ne {b e : ↥Vᶜ} (a : Path b e) {c c' : ℂ}
    (h : closedBall c (dist (e : ℂ) c) ∩ V = {c}) (hc' : c' ∈ V) (hne : c' ≠ c) :
    ∃ L : C(unitInterval, ℂ), (∀ t, exp (L t) = meridian a h t - c') ∧ L 1 = L 0 := by
  obtain ⟨κ, hκ, hm⟩ := exists_circle a h
  have hlt : ‖(e : ℂ) - c‖ < ‖c - c'‖ := by
    rw [← dist_eq, ← dist_eq, dist_comm c c']
    exact lt_of_not_ge fun h' => notMem_of_dist_le h h' hne hc'
  obtain ⟨K, hK, hK1⟩ := BraidGroup.exists_lift_of_norm_lt (c - c') ((e : ℂ) - c) hlt
  obtain ⟨L, hL, hL1⟩ := BraidGroup.exists_lift_conj (fun z : ↥Vᶜ => (z : ℂ) - c') a κ 0
    (exists_log_arc a hc') ⟨K, fun t => by rw [hK, hκ]; ring_nf, by simpa using hK1⟩
  exact ⟨L, fun t => hm ▸ hL t, by simpa using hL1⟩

/-- The standard generators of two different punctures do not commute. -/
theorem not_commute (hfin : V.Finite) (hV : ∀ v ∈ V, v.im = 0) {b : ↥Vᶜ} (hb : (b : ℂ).im < 0)
    {c c' : ℂ} (hne : c ≠ c') {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (h : closedBall c ρ ∩ V = {c}) (h' : closedBall c' ρ' ∩ V = {c'}) :
    ¬Commute (standardGenerator hV hb hρ h) (standardGenerator hV hb hρ' h') := fun hcomm => by
  classical
  obtain ⟨ψ, hψ⟩ := exists_basis hfin hV hb
  have hc : c ∈ V := (h.symm ▸ Set.mem_singleton c : c ∈ closedBall c ρ ∩ V).2
  have hc' : c' ∈ V := (h'.symm ▸ Set.mem_singleton c' : c' ∈ closedBall c' ρ' ∩ V).2
  have := (hcomm.map ψ).map (FreeGroup.lift fun v : V =>
    if (v : ℂ) = c then Equiv.swap (0 : Fin 3) 1 else Equiv.swap 1 2)
  rw [hψ ⟨c, hc⟩, hψ ⟨c', hc'⟩, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, if_pos rfl,
    if_neg hne.symm] at this
  exact absurd this.eq (by decide)

/-- The plane without `-1` and `1` has a fundamental group that is not commutative. -/
theorem exists_not_commute : ∃ x y : FundamentalGroup ↥({-1, 1} : Set ℂ)ᶜ ⟨-I, by
    simp [Complex.ext_iff]⟩, ¬Commute x y := by
  have hd : dist (-1 : ℂ) 1 = 2 := by norm_num [dist_eq]
  have h1 : closedBall (1 : ℂ) 1 ∩ {-1, 1} = {1} := by
    ext z
    simp only [Set.mem_inter_iff, mem_closedBall, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz, rfl | rfl⟩
      · rw [hd] at hz
        norm_num at hz
      · rfl
    · rintro rfl
      simp
  have h2 : closedBall (-1 : ℂ) 1 ∩ {-1, 1} = {-1} := by
    ext z
    simp only [Set.mem_inter_iff, mem_closedBall, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz, rfl | rfl⟩
      · rfl
      · rw [dist_comm, hd] at hz
        norm_num at hz
    · rintro rfl
      simp
  exact ⟨_, _, not_commute (Set.toFinite _) (by simp) (by simp) (by norm_num) one_pos one_pos h2 h1⟩

end Published2.PuncturedPlane.Sanity
