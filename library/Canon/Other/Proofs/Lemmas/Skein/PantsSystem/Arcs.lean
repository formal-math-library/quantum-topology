import Canon.Other.Proofs.Lemmas.Skein.PantsSystem.SectionArc

/-!
# Vertical sections between the items

The full vertical sections at the cuts and the vertical sections over the centres of the holes are
arcs of the planar region with their ends on the boundary circles. They are pairwise disjoint and
disjoint from any set that stays in a strip about one centre, below that centre where it is over
it; a cut has as many items to its left as its number says.

## Main results

* `Canon.StandardSurface.exists_fderiv_planeProfile`: the derivative of the profile on a circle.
* `Canon.StandardSurface.isSectionArc_cutSection`, `Canon.StandardSurface.isSectionArc_holeSection`.
* `Canon.StandardSurface.itemsBelow_cutAbscissa`.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g p : ℕ}

/-- On a boundary circle the derivative of the profile is a non-zero multiple of the radius
vector. -/
theorem exists_fderiv_planeProfile {q : ℝ × ℝ} {k : Option (Fin g)}
    (hk : factor g k !₂[q.1, q.2, 0] = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ v : ℝ × ℝ,
      fderiv ℝ (planeProfile g) q v = c * ((q.1 - centre g k) * v.1 + q.2 * v.2) := by
  let ι : ℝ × ℝ →L[ℝ] Space :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)
  have hι : ∀ v : ℝ × ℝ, ι v = !₂[v.1, v.2, 0] := fun v => by
    ext i; fin_cases i <;> simp [ι]
  have he : planeProfile g = rounded g ∘ ι := funext fun v => by
    simp [planeProfile, rounded, hι]
  obtain ⟨c, hc, h0, h1⟩ := exists_fderiv_rounded_horizontal hk (by simp)
  refine ⟨c, hc, fun v => ?_⟩
  rw [he, fderiv_comp q ((contDiff_rounded g).differentiable (by simp) _) ι.differentiableAt,
    ι.fderiv, ContinuousLinearMap.comp_apply, hι q]
  show fderiv ℝ (rounded g) _
    (v.1 • EuclideanSpace.single 0 1 + v.2 • EuclideanSpace.single 1 1) = _
  rw [map_add, map_smul, map_smul, h0, h1]
  simp
  ring

/-- A vertical segment of the region between two boundary circles is an arc. -/
theorem isSectionArc_vertical {c l u : ℝ} {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hlu : l < u)
    (hS : ∀ y, ((c, y) ∈ O ∧ InRegion g (c, y)) ↔ y ∈ Icc l u)
    (hz : ∀ y ∈ Icc l u, planeProfile g (c, y) = 0 ↔ y = l ∨ y = u)
    (ht : ∀ y, y = l ∨ y = u → y ≠ 0 ∧ ∃ k, factor g k !₂[c, y, 0] = 0) :
    IsSectionArc g (fun q => q.1 - c) O {q | q ∈ O ∧ InRegion g q ∧ q.1 = c} (c, l) (c, u) := by
  have hset : {q | q ∈ O ∧ InRegion g q ∧ q.1 = c} = (fun y => (c, y)) '' Icc l u := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨h₁, h₂, rfl⟩
      exact ⟨y, (hS y).1 ⟨h₁, h₂⟩, rfl⟩
    · rintro ⟨y, hy, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ he
      exact ⟨((hS _).2 hy).1, ((hS _).2 hy).2, rfl⟩
  have hd : ∀ q : ℝ × ℝ, fderiv ℝ (fun q : ℝ × ℝ => q.1 - c) q = .fst ℝ ℝ ℝ := fun q =>
    (hasFDerivAt_fst.sub_const c).fderiv
  exact
    { isOpen := hO
      contDiffOn := (contDiff_fst.sub contDiff_const).contDiffOn
      eq_level := by simp only [sub_eq_zero]
      isCompact := hset ▸ isCompact_Icc.image (Continuous.prodMk_right c)
      isPreconnected :=
        hset ▸ isPreconnected_Icc.image _ (Continuous.prodMk_right c).continuousOn
      ne_ends := fun h => hlu.ne (congrArg Prod.snd h)
      zero_iff := fun q => by
        constructor
        · rintro ⟨hq, h0⟩
          obtain ⟨y, hy, rfl⟩ := hset ▸ hq
          exact ((hz y hy).1 h0).imp (congrArg (c, ·)) (congrArg (c, ·))
        · intro h
          obtain ⟨y, hy, hyI, rfl⟩ : ∃ y, (y = l ∨ y = u) ∧ y ∈ Icc l u ∧ q = (c, y) := by
            rcases h with rfl | rfl
            exacts [⟨l, .inl rfl, left_mem_Icc.2 hlu.le, rfl⟩,
              ⟨u, .inr rfl, right_mem_Icc.2 hlu.le, rfl⟩]
          exact ⟨hset ▸ ⟨y, hyI, rfl⟩, (hz y hyI).2 hy⟩
      regular := fun q _ h => by
        have := congrArg (fun D : ℝ × ℝ →L[ℝ] ℝ => D (1, 0)) ((hd q).symm.trans h)
        simp at this
      transverse := fun q hq v hv hv' => by
        obtain ⟨y, hy, rfl⟩ : ∃ y, (y = l ∨ y = u) ∧ q = (c, y) := by
          rcases hq with rfl | rfl
          exacts [⟨l, .inl rfl, rfl⟩, ⟨u, .inr rfl, rfl⟩]
        obtain ⟨hy0, k, hk⟩ := ht y hy
        obtain ⟨m, hm, hm'⟩ := exists_fderiv_planeProfile (q := (c, y)) hk
        rw [hd] at hv
        rw [hm'] at hv'
        have h1 : v.1 = 0 := hv
        simp only [h1, mul_zero, zero_add, mul_eq_zero, hm, hy0, false_or] at hv'
        exact Prod.ext h1 hv' }

/-- The cuts increase. -/
theorem strictMono_cutAbscissa : StrictMono (cutAbscissa g p) := fun k l h => by
  have hkl : ((k : ℝ)) + 1 ≤ l := by exact_mod_cast h
  have hd : (0 : ℝ) < 4 * ((p : ℝ) + 1) := by positivity
  by_cases hk : k ≤ g <;> by_cases hl : l ≤ g <;> simp only [cutAbscissa, hk, hl, if_true, if_false]
  · linarith
  · have hk' : (k : ℝ) ≤ g := by exact_mod_cast hk
    have : (0 : ℝ) < (2 * ((l - g : ℕ) : ℝ) + 1) / (4 * ((p : ℝ) + 1)) := by positivity
    linarith
  · omega
  · have : ((k - g : ℕ) : ℝ) < ((l - g : ℕ) : ℝ) := by exact_mod_cast (by omega : k - g < l - g)
    gcongr

/-- The cuts are inside the rim. -/
theorem cutAbscissa_mem {k : ℕ} (h : k ≤ g + p) :
    cutAbscissa g p k ∈ Ioo 0 (3 * (g : ℝ) + 2) := by
  by_cases hk : k ≤ g <;> simp only [cutAbscissa, hk, if_true, if_false]
  · have hk' : (k : ℝ) ≤ g := by exact_mod_cast hk
    constructor <;> linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  · have hp : ((k - g : ℕ) : ℝ) ≤ p := by exact_mod_cast (by omega : k - g ≤ p)
    have h0 : (0 : ℝ) < (2 * ((k - g : ℕ) : ℝ) + 1) / (4 * ((p : ℝ) + 1)) := by positivity
    have h1 : (2 * ((k - g : ℕ) : ℝ) + 1) / (4 * ((p : ℝ) + 1)) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    constructor <;> linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)]

/-- A cut keeps its distance from every centre. -/
theorem le_abs_cutAbscissa_sub (k : ℕ) {i : ℕ} (hi : i < g) :
    3 / 2 ≤ |cutAbscissa g p k - 3 * ((i : ℝ) + 1)| := by
  have hi' : (i : ℝ) + 1 ≤ g := by exact_mod_cast hi
  by_cases hk : k ≤ g <;> simp only [cutAbscissa, hk, if_true, if_false]
  · rcases Nat.lt_or_ge i k with h | h
    · have : (i : ℝ) + 1 ≤ k := by exact_mod_cast h
      exact le_abs.2 (.inl (by linarith))
    · have : (k : ℝ) ≤ i := by exact_mod_cast h
      exact le_abs.2 (.inr (by linarith))
  · have : (0 : ℝ) ≤ (2 * ((k - g : ℕ) : ℝ) + 1) / (4 * ((p : ℝ) + 1)) := by positivity
    exact le_abs.2 (.inl (by linarith))

/-- A chosen abscissa is left of a cut exactly when its number is below that of the cut. -/
theorem markAbscissa_lt_cutAbscissa_iff {j : Fin p} {k : ℕ} :
    markAbscissa g p j < cutAbscissa g p k ↔ g + (j : ℕ) < k := by
  by_cases hk : k ≤ g
  · have hk' : (k : ℝ) ≤ g := by exact_mod_cast hk
    simp only [cutAbscissa, hk, if_true]
    exact iff_of_false (by linarith [(markAbscissa_mem (g := g) j).1]) (by omega)
  · simp only [cutAbscissa, hk, if_false, markAbscissa, add_lt_add_iff_left]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    constructor
    · intro h
      have h' : (2 * (((j : ℕ) : ℝ) + 1)) < 2 * ((k - g : ℕ) : ℝ) + 1 := by
        have : (0 : ℝ) < (p : ℝ) + 1 := by positivity
        nlinarith
      have : ((2 * ((j : ℕ) + 1) : ℕ) : ℝ) < ((2 * (k - g) + 1 : ℕ) : ℝ) := by push_cast; linarith
      have := Nat.cast_lt.1 this
      omega
    · intro h
      have h' : ((j : ℕ) : ℝ) + 1 ≤ ((k - g : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (j : ℕ) + 1 ≤ k - g)
      have : (0 : ℝ) < (p : ℝ) + 1 := by positivity
      nlinarith

/-- A cut is at no chosen abscissa. -/
theorem markAbscissa_ne_cutAbscissa (j : Fin p) (k : ℕ) :
    markAbscissa g p j ≠ cutAbscissa g p k := fun h => by
  by_cases hk : k ≤ g
  · have hk' : (k : ℝ) ≤ g := by exact_mod_cast hk
    simp only [cutAbscissa, hk, if_true] at h
    linarith [(markAbscissa_mem (g := g) j).1]
  · simp only [cutAbscissa, hk, if_false, markAbscissa, add_right_inj] at h
    field_simp at h
    have : ((2 * ((j : ℕ) + 1) : ℕ) : ℝ) = ((2 * (k - g) + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_inj.1 this
    omega

/-- Centres left of a cut are those numbered below it. -/
theorem leftCount_cutAbscissa (k : ℕ) : leftCount g (cutAbscissa g p k) = min k g := by
  have hiff : ∀ i : Fin g, 3 * (((i : ℕ) : ℝ) + 1) < cutAbscissa g p k ↔ (i : ℕ) < k := by
    intro i
    have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
    by_cases hk : k ≤ g <;> simp only [cutAbscissa, hk, if_true, if_false]
    · constructor
      · intro h
        by_contra hc
        have : (k : ℝ) ≤ (i : ℕ) := by exact_mod_cast not_lt.1 hc
        linarith
      · intro h
        have : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast h
        linarith
    · have : (0 : ℝ) ≤ (2 * ((k - g : ℕ) : ℝ) + 1) / (4 * ((p : ℝ) + 1)) := by positivity
      exact iff_of_true (by linarith) (by omega)
  rw [leftCount, Finset.filter_congr fun i _ => hiff i, Fin.card_filter_val_lt, min_comm]

/-- A cut has as many items to its left as its number says. -/
theorem itemsBelow_cutAbscissa {k : ℕ} (h : k ≤ g + p) :
    itemsBelow g p (cutAbscissa g p k) = k := by
  have hc : countBelow (markAbscissa g p) (cutAbscissa g p k) = min p (k - g) := by
    rw [countBelow, Finset.filter_congr fun j _ =>
      (markAbscissa_lt_cutAbscissa_iff (g := g) (p := p) (j := j) (k := k)).trans
        (show g + (j : ℕ) < k ↔ (j : ℕ) < k - g by omega), Fin.card_filter_val_lt]
  rw [itemsBelow, leftCount_cutAbscissa, hc]
  omega

/-- The full vertical section at a cut is an arc from one side of the rim to the other. -/
theorem isSectionArc_cutSection {k : ℕ} (h : k ≤ g + p) :
    IsSectionArc g (fun q => q.1 - cutAbscissa g p k) univ (cutSection g p k)
      (cutAbscissa g p k, -rim g (cutAbscissa g p k))
      (cutAbscissa g p k, rim g (cutAbscissa g p k)) := by
  set c := cutAbscissa g p k
  obtain ⟨hc0, hc1⟩ := cutAbscissa_mem (g := g) (p := p) h
  have hpos : 0 < (3 * (g : ℝ) + 2) ^ 2 - c ^ 2 := by nlinarith
  have hrim : 0 < rim g c := Real.sqrt_pos.2 hpos
  have hsq : rim g c ^ 2 = (3 * (g : ℝ) + 2) ^ 2 - c ^ 2 := Real.sq_sqrt hpos.le
  have hholes : ∀ (i : Fin g) (y : ℝ), 0 < factor g (some i) !₂[c, y, 0] := fun i y => by
    have h := le_abs_cutAbscissa_sub (g := g) (p := p) k i.2
    have : (3 / 2 : ℝ) ^ 2 ≤ (c - 3 * (((i : ℕ) : ℝ) + 1)) ^ 2 := by
      rw [← sq_abs (c - _)]; exact pow_le_pow_left₀ (by norm_num) h 2
    simp [factor]
    nlinarith [sq_nonneg y]
  have hfac : ∀ y, factor g none !₂[c, y, 0] = rim g c ^ 2 - y ^ 2 := fun y => by
    simp [factor, hsq]; ring
  have hout : ∀ y, 0 ≤ factor g none !₂[c, y, 0] ↔ y ∈ Icc (-rim g c) (rim g c) := fun y => by
    rw [hfac, sub_nonneg]
    exact (sq_le_sq.trans (by rw [abs_of_pos hrim])).trans abs_le
  have hzero : ∀ y, factor g none !₂[c, y, 0] = 0 ↔ y = -rim g c ∨ y = rim g c := fun y => by
    rw [or_comm, ← sq_eq_sq_iff_eq_or_eq_neg, hsq]
    simp [factor]
    constructor <;> intro <;> linarith
  have hcut : cutSection g p k = {q | q ∈ univ ∧ InRegion g q ∧ q.1 = c} := by
    ext q; simp [cutSection, c, and_comm]
  rw [hcut]
  refine isSectionArc_vertical isOpen_univ (by linarith) (fun y => ?_) (fun y hy => ?_)
    fun y hy => ⟨by rcases hy with rfl | rfl <;> linarith, none, (hzero y).2 hy⟩
  · refine ⟨fun h => (hout y).1 (h.2 none), fun hy => ⟨trivial, fun o => ?_⟩⟩
    cases o with
    | none => exact (hout y).2 hy
    | some i => exact (hholes i y).le
  · refine ⟨fun h0 => ?_, fun h0 => profile_eq_zero ((hzero y).2 h0)⟩
    refine (hzero y).1 ?_
    by_contra hne
    refine (profile_pos_iff.2 fun o => ?_).ne' h0
    cases o with
    | none => exact lt_of_le_of_ne ((hout y).2 hy) (Ne.symm hne)
    | some i => exact hholes i y

/-- The vertical section over a centre on a side is an arc from the hole to the rim. -/
theorem isSectionArc_holeSection {i : ℕ} (hi : i < g) (s : Bool) :
    IsSectionArc g (fun q => q.1 - 3 * ((i : ℝ) + 1)) {q | 0 < sign s * q.2} (holeSection g i s)
      (3 * ((i : ℝ) + 1), if s then 1 else -rim g (3 * ((i : ℝ) + 1)))
      (3 * ((i : ℝ) + 1), if s then rim g (3 * ((i : ℝ) + 1)) else -1) := by
  set a := 3 * ((i : ℝ) + 1)
  have hi' : (i : ℝ) + 1 ≤ g := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
  have hR : a ^ 2 + 4 ≤ (3 * (g : ℝ) + 2) ^ 2 := by simp only [a]; nlinarith
  have hsq : rim g a ^ 2 = (3 * (g : ℝ) + 2) ^ 2 - a ^ 2 := Real.sq_sqrt (by linarith)
  have hrim : 1 < rim g a := Real.lt_sqrt_of_sq_lt (by linarith)
  have hothers : ∀ (j : Fin g) (y : ℝ), (j : ℕ) ≠ i → 0 < factor g (some j) !₂[a, y, 0] := by
    intro j y hj
    have : (1 : ℝ) ≤ ((i : ℝ) - (j : ℕ)) ^ 2 := by
      have h : (1 : ℤ) ≤ ((i : ℤ) - (j : ℕ)) ^ 2 := by
        have : (i : ℤ) - (j : ℕ) ≠ 0 := by omega
        nlinarith [Int.one_le_abs this, abs_nonneg ((i : ℤ) - (j : ℕ)), sq_abs ((i : ℤ) - (j : ℕ))]
      exact_mod_cast h
    simp [factor, a]
    nlinarith [sq_nonneg y]
  have hhole : ∀ y, factor g (some ⟨i, hi⟩) !₂[a, y, 0] = y ^ 2 - 1 := fun y => by
    simp [factor, a]
  have hnone : ∀ y, factor g none !₂[a, y, 0] = rim g a ^ 2 - y ^ 2 := fun y => by
    simp [factor, hsq]; ring
  have hregion : ∀ y, InRegion g (a, y) ↔ 1 ≤ y ^ 2 ∧ y ^ 2 ≤ rim g a ^ 2 := fun y => by
    refine ⟨fun h => ⟨by linarith [h (some ⟨i, hi⟩), hhole y], by linarith [h none, hnone y]⟩,
      fun h o => ?_⟩
    cases o with
    | none => show 0 ≤ factor g none !₂[a, y, 0]; linarith [hnone y]
    | some j =>
      rcases eq_or_ne (j : ℕ) i with e | e
      · obtain rfl : j = ⟨i, hi⟩ := Fin.ext e
        show 0 ≤ factor g _ !₂[a, y, 0]; linarith [hhole y]
      · exact (hothers j y e).le
  have hzero : ∀ y, InRegion g (a, y) →
      (planeProfile g (a, y) = 0 ↔ y ^ 2 = 1 ∨ y ^ 2 = rim g a ^ 2) := fun y hy => by
    refine ⟨fun h0 => ?_, fun h => ?_⟩
    · by_contra hc
      rw [not_or] at hc
      obtain ⟨h1, h2⟩ := (hregion y).1 hy
      refine (profile_pos_iff.2 fun o => ?_).ne' h0
      cases o with
      | none => rw [hnone]; linarith [lt_of_le_of_ne h2 hc.2]
      | some j =>
        rcases eq_or_ne (j : ℕ) i with e | e
        · obtain rfl : j = ⟨i, hi⟩ := Fin.ext e
          rw [hhole]; linarith [lt_of_le_of_ne h1 (Ne.symm hc.1)]
        · exact hothers j y e
    · rcases h with h | h
      · exact profile_eq_zero ((hhole y).trans (by linarith))
      · exact profile_eq_zero ((hnone y).trans (by linarith))
  have hset :
      holeSection g i s = {q | q ∈ {q : ℝ × ℝ | 0 < sign s * q.2} ∧ InRegion g q ∧ q.1 = a} := by
    ext q; simp only [holeSection, mem_ofPred_eq, a]; tauto
  rw [hset]
  refine isSectionArc_vertical (isOpen_lt continuous_const (by fun_prop)) ?_ (fun y => ?_)
    (fun y hy => ?_) fun y hy => ?_
  · cases s <;> simp <;> linarith
  · simp only [mem_ofPred_eq, hregion]
    cases s <;> simp only [sign, Bool.false_eq_true, if_true, if_false, mem_Icc]
    · exact ⟨fun ⟨h₀, h₁, h₂⟩ => ⟨by nlinarith, by nlinarith⟩,
        fun ⟨h₁, h₂⟩ => ⟨by linarith, by nlinarith, by nlinarith⟩⟩
    · exact ⟨fun ⟨h₀, h₁, h₂⟩ => ⟨by nlinarith, by nlinarith⟩,
        fun ⟨h₁, h₂⟩ => ⟨by linarith, by nlinarith, by nlinarith⟩⟩
  · cases s <;> simp at hy ⊢ <;>
      rw [hzero y ((hregion y).2 (by constructor <;> nlinarith [hy.1, hy.2])),
        sq_eq_one_iff, sq_eq_sq_iff_eq_or_eq_neg] <;>
      constructor
    all_goals intro h
    all_goals rcases h with (h | h) | (h | h) <;>
      first | (exfalso; linarith [hy.1, hy.2]) | tauto
  · refine ⟨?_, ?_⟩
    · cases s <;> simp at hy <;> rcases hy with rfl | rfl <;> linarith
    · cases s <;> simp at hy <;> rcases hy with rfl | rfl
      exacts [⟨none, by rw [hnone]; ring⟩, ⟨some ⟨i, hi⟩, by rw [hhole]; ring⟩,
        ⟨some ⟨i, hi⟩, by rw [hhole]; ring⟩, ⟨none, by rw [hnone]; ring⟩]

/-- Different cuts have disjoint sections. -/
theorem disjoint_cutSection {k l : ℕ} (h : k ≠ l) :
    Disjoint (cutSection g p k) (cutSection g p l) :=
  disjoint_left.2 fun _ hk hl => h (strictMono_cutAbscissa.injective (hk.1.symm.trans hl.1))

/-- The section at a cut is disjoint from those over the centres. -/
theorem disjoint_cutSection_holeSection (k : ℕ) {i : ℕ} (hi : i < g) (s : Bool) :
    Disjoint (cutSection g p k) (holeSection g i s) :=
  disjoint_left.2 fun q hk hl => by
    have := le_abs_cutAbscissa_sub (g := g) (p := p) k hi
    rw [← hk.1, hl.1, sub_self, abs_zero] at this
    norm_num at this

/-- The sections over centres are disjoint from each other. -/
theorem disjoint_holeSection {i j : ℕ} {s t : Bool} (h : (i, s) ≠ (j, t)) :
    Disjoint (holeSection g i s) (holeSection g j t) :=
  disjoint_left.2 fun q hi hj => h <| Prod.ext
    (by have := hi.1.symm.trans hj.1; exact_mod_cast (by linarith : (i : ℝ) = j))
    (by
      have h₁ := hi.2.2
      have h₂ := hj.2.2
      cases s <;> cases t <;> simp [sign] at h₁ h₂ ⊢ <;> linarith)

section Strip

variable {B : Set (ℝ × ℝ)} {i : ℕ}

/-- A set in the strip about a centre misses the cuts. -/
theorem disjoint_cutSection_of_strip (hi : i < g)
    (hB : ∀ q ∈ B, |q.1 - 3 * ((i : ℝ) + 1)| < 13 / 10) (k : ℕ) :
    Disjoint (cutSection g p k) B :=
  disjoint_left.2 fun q hk hq => by
    have := le_abs_cutAbscissa_sub (g := g) (p := p) k hi
    rw [← hk.1] at this
    linarith [hB q hq]

/-- A set in the strip about a centre, below it, misses all sections over centres but the lower
one over that centre. -/
theorem disjoint_holeSection_of_strip
    (hB : ∀ q ∈ B, |q.1 - 3 * ((i : ℝ) + 1)| < 13 / 10)
    (hy : ∀ q ∈ B, ∀ l : ℕ, l < g → q.1 = 3 * ((l : ℝ) + 1) → q.2 < 0)
    {j : ℕ} (hj : j < g) {s : Bool} (h : (j, s) ≠ (i, false)) :
    Disjoint (holeSection g j s) B :=
  disjoint_left.2 fun q hs hq => by
    have hb := abs_lt.1 (hB q hq)
    have hij : j = i := by
      rw [hs.1] at hb
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hl | hl
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hl
        linarith [hb.1]
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hl
        linarith [hb.2]
    have hneg := hy q hq j hj hs.1
    have h₂ := hs.2.2
    cases s
    · exact h (by rw [hij])
    · simp [sign] at h₂; linarith

/-- Sets in the strips about two centres are disjoint. -/
theorem disjoint_of_strip {B' : Set (ℝ × ℝ)} {j : ℕ} (h : i ≠ j)
    (hB : ∀ q ∈ B, |q.1 - 3 * ((i : ℝ) + 1)| < 13 / 10)
    (hB' : ∀ q ∈ B', |q.1 - 3 * ((j : ℝ) + 1)| < 13 / 10) : Disjoint B B' :=
  disjoint_left.2 fun q hq hq' => by
    have h₁ := abs_lt.1 (hB q hq)
    have h₂ := abs_lt.1 (hB' q hq')
    rcases Nat.lt_or_gt_of_ne h with hl | hl
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hl
      linarith [h₁.2, h₂.1]
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hl
      linarith [h₁.1, h₂.2]

end Strip

end Canon.StandardSurface

end
