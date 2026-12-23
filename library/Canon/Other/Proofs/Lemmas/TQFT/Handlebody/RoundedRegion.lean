import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Boundary
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Profile

/-!
# The rounded handlebody is the standard handlebody

At each height the slice of the rounded region is the disc with holes shrunk by an amount that
depends on the height alone. Stretching the annuli about the boundary circles undoes the
shrinking, so the region is homeomorphic to the standard handlebody, its boundary being the
surface of the rounded profile.

## Main definitions

* `Canon.HandlebodyProfile.roundedRegion`

## Main results

* `Canon.HandlebodyProfile.nonempty_homeomorph_standardHandlebody`
* `Canon.HandlebodyProfile.frontier_roundedRegion`
-/

noncomputable section

open Set Metric Topology
open scoped ContDiff

namespace Canon.HandlebodyProfile

variable {g : ℕ}

/-- The rounded handlebody: the points with squared height at most the profile. -/
def roundedRegion (g : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) := {q | 0 ≤ rounded g q}

theorem isClosed_roundedRegion (g : ℕ) : IsClosed (roundedRegion g) :=
  isClosed_le continuous_const (contDiff_rounded g).continuous

theorem isCompact_roundedRegion (g : ℕ) : IsCompact (roundedRegion g) :=
  isCompact_of_isClosed_isBounded (isClosed_roundedRegion g) (isBounded_rounded_nonneg g)

/-- The frontier of the rounded handlebody is the surface. -/
theorem frontier_roundedRegion (g : ℕ) :
    frontier (roundedRegion g) = {q | rounded g q = 0} := by
  rw [(isClosed_roundedRegion g).frontier_eq]
  ext q
  refine ⟨fun ⟨h, h'⟩ => le_antisymm (not_lt.1 fun hq => h' (mem_interior.2 ⟨{q | 0 < rounded g q},
      fun p (hp : 0 < rounded g p) => hp.le,
      isOpen_lt continuous_const (contDiff_rounded g).continuous, hq⟩)) h,
    fun h => ⟨h.ge, fun h' => ?_⟩⟩
  refine fderiv_rounded_ne_zero h (IsLocalMin.fderiv_eq_zero ?_)
  filter_upwards [mem_interior_iff_mem_nhds.1 h'] with p hp
  exact h.le.trans hp

/-- Two circles are apart: where one factor is less than one every other is at least one. -/
theorem one_le_factor {k l : Option (Fin g)} {q : EuclideanSpace ℝ (Fin 3)}
    (hk : factor g k q < 1) (hkl : k ≠ l) : 1 ≤ factor g l q := by
  have key : ∀ i : Fin g, factor g (some i) q < 1 → 1 ≤ factor g none q := fun i hi => by
    have h1 : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
    simp only [factor] at hi ⊢
    have hu : q 0 - 3 * ((i : ℕ) + 1) ≤ 3 / 2 := by nlinarith [sq_nonneg (q 1)]
    nlinarith [sq_nonneg (q 1), sq_nonneg (q 0 - 3 * ((i : ℕ) + 1) - 3 / 2),
      Nat.cast_nonneg (α := ℝ) (i : ℕ)]
  cases k with
  | none =>
    cases l with
    | none => exact absurd rfl hkl
    | some j => exact le_of_not_gt fun h => (key j h).not_gt hk
  | some i =>
    cases l with
    | none => exact key i hk
    | some j =>
      simp only [factor] at hk ⊢
      have hij : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by
        have : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - (j : ℕ)| :=
          Int.one_le_abs fun e => hkl (congrArg some (Fin.ext (by omega)))
        exact_mod_cast this
      nlinarith [sq_abs (((i : ℕ) : ℝ) - (j : ℕ)),
        sq_nonneg (2 * q 0 - 3 * ((i : ℕ) + 1) - 3 * ((j : ℕ) + 1)), sq_nonneg (q 1)]

/-- The squared distance from the centre of a boundary circle at a value of its factor, kept
positive. -/
def level (g : ℕ) : Option (Fin g) → ℝ → ℝ
  | none => fun f => max ((3 * (g : ℝ) + 2) ^ 2 - f) ((3 * (g : ℝ) + 2) ^ 2 - 1)
  | some _ => fun f => max (1 + f) 1

theorem level_pos (k : Option (Fin g)) (f : ℝ) : 0 < level g k f := by
  cases k
  · exact lt_max_of_lt_right (by nlinarith [Nat.cast_nonneg (α := ℝ) g])
  · exact lt_max_of_lt_right one_pos

/-- The displacement from the centre of a boundary circle in the horizontal plane. -/
def radial (g : ℕ) : Option (Fin g) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  | none => fun q => !₂[q 0, q 1, 0]
  | some i => fun q => !₂[q 0 - 3 * ((i : ℕ) + 1), q 1, 0]

/-- Each annulus about a boundary circle is stretched radially so that its factor changes by
`G`. -/
def stretch (g : ℕ) (G : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  q + ∑ k, (√(level g k (G (factor g k q)) / level g k (factor g k q)) - 1) • radial g k q

theorem stretch_apply_two (G : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    stretch g G q 2 = q 2 := by
  simp only [stretch, PiLp.add_apply]
  rw [add_eq_left, WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun k _ => by cases k <;> simp [radial]

/-- Away from the annuli nothing moves. -/
theorem stretch_eq_self {G : ℝ → ℝ} (hG : ∀ f, 1 ≤ f → G f = f) {q : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ k, 1 ≤ factor g k q) : stretch g G q = q := by
  refine add_eq_left.2 (Finset.sum_eq_zero fun k _ => ?_)
  rw [hG _ (h k), div_self (level_pos _ _).ne', Real.sqrt_one, sub_self, zero_smul]

/-- In an annulus the move is along the rays from its centre. -/
theorem stretch_eq {G : ℝ → ℝ} (hG : ∀ f, 1 ≤ f → G f = f) {q : EuclideanSpace ℝ (Fin 3)}
    {k : Option (Fin g)} (h : factor g k q < 1) :
    stretch g G q =
      q + (√(level g k (G (factor g k q)) / level g k (factor g k q)) - 1) • radial g k q := by
  rw [stretch, Finset.sum_eq_single k (fun l _ hl => ?_) (by simp)]
  rw [hG _ (one_le_factor h hl.symm), div_self (level_pos _ _).ne', Real.sqrt_one, sub_self,
    zero_smul]

/-- In an annulus the factor changes by the function. -/
theorem factor_stretch {G : ℝ → ℝ} (hG : ∀ f, 1 ≤ f → G f = f)
    {q : EuclideanSpace ℝ (Fin 3)} {k : Option (Fin g)} (h0 : 0 ≤ factor g k q)
    (h : factor g k q < 1) (hG0 : 0 ≤ G (factor g k q)) (hG1 : G (factor g k q) ≤ 1) :
    factor g k (stretch g G q) = G (factor g k q) := by
  rw [stretch_eq hG h]
  have hs := Real.sq_sqrt (div_nonneg (level_pos k (G (factor g k q))).le
    (level_pos k (factor g k q)).le)
  set lam := √(level g k (G (factor g k q)) / level g k (factor g k q))
  rw [eq_div_iff (level_pos _ _).ne'] at hs
  cases k with
  | none =>
    simp only [factor, radial, level] at *
    simp
    rw [max_eq_left (by linarith), max_eq_left (by linarith)] at hs
    linear_combination -hs
  | some i =>
    simp only [factor, radial, level] at *
    simp
    rw [max_eq_left (by linarith), max_eq_left (by linarith)] at hs
    linear_combination hs

/-- Two moves compose to nothing when the functions do. -/
theorem stretch_stretch {G G' : ℝ → ℝ} (hG : ∀ f, 1 ≤ f → G f = f)
    (hG' : ∀ f, 1 ≤ f → G' f = f) {a : ℝ} (ha : 0 ≤ a)
    (hmap : ∀ f, a ≤ f → f < 1 → 0 ≤ G f ∧ G f < 1 ∧ G' (G f) = f)
    {q : EuclideanSpace ℝ (Fin 3)} (h : ∀ k, a ≤ factor g k q) :
    stretch g G' (stretch g G q) = q := by
  by_cases hall : ∀ k, 1 ≤ factor g k q
  · rw [stretch_eq_self hG hall, stretch_eq_self hG' hall]
  push Not at hall
  obtain ⟨k, hk⟩ := hall
  obtain ⟨h0, h1, he⟩ := hmap _ (h k) hk
  have hf := factor_stretch hG (ha.trans (h k)) hk h0 h1.le
  rw [stretch_eq hG' (hf.trans_lt h1), hf, he, stretch_eq hG hk]
  set A := level g k (G (factor g k q))
  set B := level g k (factor g k q)
  have hA : 0 < A := level_pos _ _
  have hB : 0 < B := level_pos _ _
  have hprod : √(B / A) * √(A / B) = 1 := by
    rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hA.ne', div_self hB.ne',
      Real.sqrt_one]
  have hrad : radial g k (q + (√(A / B) - 1) • radial g k q) = √(A / B) • radial g k q := by
    cases k <;> (ext i; fin_cases i <;> simp [radial] <;> ring)
  rw [hrad, smul_smul, add_assoc, ← add_smul]
  convert add_zero q
  convert zero_smul ℝ (radial g k q) using 2
  linear_combination hprod

theorem le_factor_stretch {G : ℝ → ℝ} (hG : ∀ f, 1 ≤ f → G f = f) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ 1) (hmap : ∀ f, a ≤ f → f < 1 → b ≤ G f ∧ 0 ≤ G f ∧ G f < 1)
    {q : EuclideanSpace ℝ (Fin 3)} (h : ∀ k, a ≤ factor g k q) (k : Option (Fin g)) :
    b ≤ factor g k (stretch g G q) := by
  by_cases hall : ∀ k, 1 ≤ factor g k q
  · rw [stretch_eq_self hG hall]
    exact hb.trans (hall k)
  push Not at hall
  obtain ⟨l, hl⟩ := hall
  obtain ⟨h0, h0', h1⟩ := hmap _ (h l) hl
  have hf := factor_stretch hG (ha.trans (h l)) hl h0' h1.le
  rcases eq_or_ne k l with rfl | hkl
  · exact hf ▸ h0
  · exact hb.trans (one_le_factor (hf.trans_lt h1) hkl.symm)

theorem continuous_stretch {X : Type*} [TopologicalSpace X] {G : X → ℝ → ℝ}
    (hG : Continuous fun p : X × ℝ => G p.1 p.2) {f : X → EuclideanSpace ℝ (Fin 3)}
    (hf : Continuous f) : Continuous fun x => stretch g (G x) (f x) := by
  refine hf.add (continuous_finsetSum _ fun k _ => ?_)
  have hfac : Continuous fun x => factor g k (f x) := (contDiff_factor g k).continuous.comp hf
  have hl : Continuous (level g k) := by cases k <;> (simp only [level]; fun_prop)
  refine ((Real.continuous_sqrt.comp ((hl.comp (hG.comp (continuous_id.prodMk hfac))).div
    (hl.comp hfac) fun x => (level_pos _ _).ne')).sub continuous_const).smul ?_
  cases k <;> (simp only [radial]; fun_prop)

/-- The factor below which the profile is at most the square of the height. -/
theorem exists_shrink :
    ∃ c : ℝ → ℝ, Continuous c ∧ (∀ z, 0 ≤ c z ∧ c z ≤ 1 / 2) ∧
      ∀ (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)),
        0 ≤ rounded g q ↔ q 2 ^ 2 ≤ edge ∧ ∀ k, c (q 2) ≤ factor g k q := by
  have hbump0 : bump 0 = 0 := bump_of_nonpos le_rfl
  have hmaps : MapsTo bump (Icc 0 1) (Icc 0 edge) := fun t ht =>
    ⟨bump_nonneg t, monotone_bump ht.2⟩
  have hbij : BijOn bump (Icc 0 1) (Icc 0 edge) := ⟨hmaps,
    (strictMonoOn_bump.mono Icc_subset_Ici_self).injOn, by
      have := intermediate_value_Icc zero_le_one contDiff_bump.continuous.continuousOn
      rwa [hbump0] at this⟩
  let e : Icc (0 : ℝ) 1 ≃ₜ Icc 0 edge :=
    (contDiff_bump.continuous.continuousOn.mapsToRestrict hmaps).homeoOfEquivCompactToT2
      (f := hbij.equiv bump)
  let β : ℝ → ℝ := fun z => e.symm (projIcc 0 edge edge_pos.le (edge - z ^ 2))
  have hβ : ∀ z, β z ∈ Icc (0 : ℝ) 1 := fun z => (e.symm _).2
  refine ⟨fun z => (1 - β z) / 2, by fun_prop,
    fun z => ⟨by linarith [(hβ z).2], by linarith [(hβ z).1]⟩, fun g q => ?_⟩
  have hb : q 2 ^ 2 ≤ edge → bump (β (q 2)) = edge - q 2 ^ 2 := fun hz => by
    have h : bump (β (q 2)) = projIcc 0 edge edge_pos.le (edge - q 2 ^ 2) :=
      congrArg Subtype.val (e.apply_symm_apply _)
    rw [h, projIcc_of_mem _ ⟨by linarith, by nlinarith [sq_nonneg (q 2)]⟩]
  rw [rounded, sub_nonneg]
  constructor
  · intro h
    have hz := h.trans (profile_le_edge g q)
    refine ⟨hz, fun k => le_of_not_gt fun hk => ?_⟩
    rw [profile_eq_of_factor_lt (k := k) (by linarith [(hβ (q 2)).1])] at h
    have : bump (β (q 2)) < bump (1 - 2 * factor g k q) :=
      strictMonoOn_bump (mem_Ici.2 (hβ _).1) (mem_Ici.2 (by linarith [(hβ (q 2)).1])) (by linarith)
    linarith [hb hz]
  · rintro ⟨hz, h⟩
    by_cases hs : ∀ k, 1 / 2 ≤ factor g k q
    · rwa [profile_eq_edge hs]
    push Not at hs
    obtain ⟨k, hk⟩ := hs
    rw [profile_eq_of_factor_lt hk]
    have : bump (1 - 2 * factor g k q) ≤ bump (β (q 2)) := monotone_bump (by linarith [h k])
    linarith [hb hz]

/-- A point is over the disc with holes exactly when no factor is negative. -/
theorem planeCoord_mem_discWithHoles {q : EuclideanSpace ℝ (Fin 3)} :
    planeCoord q ∈ discWithHoles g ↔ ∀ k, 0 ≤ factor g k q := by
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp only [discWithHoles, mem_sdiff, mem_closedBall_zero_iff, mem_iUnion, mem_ball,
    not_exists, not_lt, dist_eq_norm, Option.forall]
  refine and_congr ?_ (forall_congr' fun i => ?_)
  · rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, hsq]
    simp [planeCoord_apply, factor]
  · rw [← pow_le_pow_iff_left₀ zero_le_one (norm_nonneg _) two_ne_zero, hsq]
    simp [planeCoord_apply, factor]

/-- The rounded handlebody is homeomorphic to the standard one. -/
theorem nonempty_homeomorph_standardHandlebody (g : ℕ) :
    Nonempty (roundedRegion g ≃ₜ standardHandlebody g) := by
  obtain ⟨c, hc, hc01, hiff⟩ := exists_shrink
  set ε := √edge
  have hε : 0 < ε := Real.sqrt_pos.2 edge_pos
  have hε2 : ε ^ 2 = edge := Real.sq_sqrt edge_pos.le
  let T : ℝ → ℝ → ℝ := fun z f => min f ((f - c z) / (1 - c z))
  let S : ℝ → ℝ → ℝ := fun z f => max f (c z + (1 - c z) * f)
  have h1c : ∀ z, 0 < 1 - c z := fun z => by linarith [(hc01 z).2]
  have hT : ∀ z f, 1 ≤ f → T z f = f := fun z f hf => min_eq_left (by
    rw [le_div_iff₀ (h1c z)]; nlinarith [(hc01 z).1])
  have hS : ∀ z f, 1 ≤ f → S z f = f := fun z f hf => max_eq_left (by nlinarith [(hc01 z).1])
  have hTs : ∀ z f, f < 1 → T z f = (f - c z) / (1 - c z) := fun z f hf => min_eq_right (by
    rw [div_le_iff₀ (h1c z)]; nlinarith [(hc01 z).1])
  have hSs : ∀ z f, f ≤ 1 → S z f = c z + (1 - c z) * f := fun z f hf => max_eq_right (by
    nlinarith [(hc01 z).1])
  have hTmap : ∀ z f, c z ≤ f → f < 1 → 0 ≤ T z f ∧ T z f < 1 ∧ S z (T z f) = f :=
      fun z f h0 h1 => by
    rw [hTs z f h1]
    have hlt : (f - c z) / (1 - c z) < 1 := by rw [div_lt_one (h1c z)]; linarith
    refine ⟨div_nonneg (by linarith) (h1c z).le, hlt, ?_⟩
    rw [hSs z _ hlt.le, mul_div_cancel₀ _ (h1c z).ne']; ring
  have hSmap : ∀ z f, 0 ≤ f → f < 1 → c z ≤ S z f ∧ S z f < 1 ∧ T z (S z f) = f :=
      fun z f h0 h1 => by
    rw [hSs z f h1.le]
    have hlt : c z + (1 - c z) * f < 1 := by nlinarith [h1c z]
    refine ⟨by nlinarith [h1c z], hlt, ?_⟩
    rw [hTs z _ hlt, add_sub_cancel_left, mul_div_cancel_left₀ _ (h1c z).ne']
  let out : roundedRegion g → ℂ × ℝ := fun q =>
    (planeCoord (stretch g (T (q.1 2)) q.1), 1 / 2 + q.1 2 / (2 * ε))
  have hout : ∀ q, out q ∈ standardHandlebody g := fun q => by
    obtain ⟨hz, hk⟩ := (hiff g q.1).1 q.2
    have hlt : |q.1 2| ≤ ε := abs_le_of_sq_le_sq (hε2 ▸ hz) hε.le
    refine ⟨planeCoord_mem_discWithHoles.2 (le_factor_stretch (hT _) (hc01 _).1 zero_le_one
      (fun f h0 h1 => ⟨(hTmap _ f h0 h1).1, (hTmap _ f h0 h1).1, (hTmap _ f h0 h1).2.1⟩) hk), ?_⟩
    obtain ⟨hl, hr⟩ := abs_le.1 hlt
    have h2 : -(1 / 2 : ℝ) ≤ q.1 2 / (2 * ε) ∧ q.1 2 / (2 * ε) ≤ 1 / 2 := by
      constructor
      · rw [le_div_iff₀ (by positivity)]; linarith
      · rw [div_le_iff₀ (by positivity)]; linarith
    simp only [out, mem_Icc]
    constructor <;> linarith [h2.1, h2.2]
  let height : standardHandlebody g → ℝ := fun p => (2 * p.1.2 - 1) * ε
  let raw : standardHandlebody g → EuclideanSpace ℝ (Fin 3) := fun p =>
    !₂[p.1.1.re, p.1.1.im, height p]
  have hraw : ∀ p, planeCoord (raw p) = p.1.1 := fun p => by
    rw [planeCoord_apply]; simp [raw]
  have hraw2 : ∀ p, raw p 2 = height p := fun p => by simp [raw]
  let back : standardHandlebody g → EuclideanSpace ℝ (Fin 3) := fun p =>
    stretch g (S (height p)) (raw p)
  have hback2 : ∀ p, back p 2 = height p := fun p => (stretch_apply_two _ _).trans (hraw2 p)
  have hfac : ∀ p k, 0 ≤ factor g k (raw p) := fun p =>
    planeCoord_mem_discWithHoles.1 (hraw p ▸ p.2.1)
  have hback : ∀ p, back p ∈ roundedRegion g := fun p => by
    refine (hiff g _).2 ⟨?_, fun k => ?_⟩
    · rw [hback2, ← hε2]
      refine sq_le_sq' ?_ ?_ <;> simp only [height] <;> nlinarith [p.2.2.1, p.2.2.2]
    · rw [hback2]
      exact le_factor_stretch (hS _) le_rfl (by linarith [(hc01 (height p)).2]) (fun f h0 h1 =>
        ⟨(hSmap _ f h0 h1).1, (hc01 _).1.trans (hSmap _ f h0 h1).1, (hSmap _ f h0 h1).2.1⟩)
        (hfac p) k
  refine ⟨⟨⟨fun q => ⟨out q, hout q⟩, fun p => ⟨back p, hback p⟩, fun q => Subtype.ext ?_,
    fun p => Subtype.ext ?_⟩, ?_, ?_⟩⟩
  · obtain ⟨-, hk⟩ := (hiff g q.1).1 q.2
    have hh : height ⟨out q, hout q⟩ = q.1 2 := by simp only [height, out]; field_simp; ring
    have hr : raw ⟨out q, hout q⟩ = stretch g (T (q.1 2)) q.1 := by
      ext i
      fin_cases i
      · simp [raw, out, planeCoord_apply]
      · simp [raw, out, planeCoord_apply]
      · simp [raw, hh, stretch_apply_two]
    simp only [back, hh, hr]
    exact stretch_stretch (hT _) (hS _) (hc01 _).1 (hTmap _) hk
  · have e : stretch g (T (height p)) (back p) = raw p :=
      stretch_stretch (hS _) (hT _) le_rfl (fun f h0 h1 =>
        ⟨(hc01 _).1.trans (hSmap _ f h0 h1).1, (hSmap _ f h0 h1).2⟩) (hfac p)
    refine Prod.ext ?_ ?_
    · simp only [out, hback2, e, hraw]
    · simp only [out, hback2, height]; field_simp; ring
  · refine Continuous.subtype_mk (Continuous.prodMk ?_ (by fun_prop)) _
    refine planeCoord.continuous.comp (continuous_stretch ?_ continuous_subtype_val)
    exact Continuous.min continuous_snd ((continuous_snd.sub (hc.comp (by fun_prop))).div
      (continuous_const.sub (hc.comp (by fun_prop))) fun p => (h1c _).ne')
  · refine Continuous.subtype_mk ?_ _
    refine continuous_stretch ?_ (by fun_prop)
    exact Continuous.max continuous_snd ((hc.comp (by fun_prop)).add
      ((continuous_const.sub (hc.comp (by fun_prop))).mul continuous_snd))

end Canon.HandlebodyProfile

end
