import Canon.Lemmas.Links2.CharacterValuation.Examples
import Canon.Lemmas.Links2.Novikov
import Canon.Published2.CharacterValuation.Basic.Sanity
import Canon.Published2.HughesFree.Sanity
import Canon.Published2.Novikov
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# Tests for the Novikov completion

The elements of the completion form a ring. For the group ring of a bi-ordered group in the division
ring of Malcev–Neumann series they are the formal sums that have finitely many terms below any bound
for the character.
-/

namespace Published2.NovikovTests

open Published2.CharacterValuation Published2.HughesFree

section General

variable {K G D : Type*} [DivisionRing K] [Group G] [DivisionRing D]
  {f : MonoidAlgebra K G →+* D} {φ : G →* Multiplicative ℝ}

/-- The elements of the group ring belong to its completion. -/
theorem isNovikov_map (hf : IsStronglyHughesFree f) (p : MonoidAlgebra K G) :
    IsNovikov f φ (f p) :=
  .map hf φ p

/-- The elements of the completion form a ring. -/
theorem isNovikov_ring (hf : IsStronglyHughesFree f) {x y : D} (hx : IsNovikov f φ x)
    (hy : IsNovikov f φ y) : IsNovikov f φ (x + y) ∧ IsNovikov f φ (x * y) :=
  ⟨hx.add hf hy, hx.mul hf hy⟩

/-- For the trivial character nothing is added to the group ring. -/
theorem isNovikov_one_iff (hf : IsStronglyHughesFree f) {x : D} :
    IsNovikov f 1 x ↔ x ∈ f.range := by
  refine ⟨fun ⟨hx, h⟩ => ?_, ?_⟩
  · obtain ⟨p, hp⟩ := h 0
    refine ⟨p, ?_⟩
    by_contra hne
    have hp' : f p ∈ divisionClosure f ⊤ := Subfield.subset_closure ⟨p, fun _ _ => trivial, rfl⟩
    exact hp.ne' (valuation_trivial hf (sub_mem hx hp') (sub_ne_zero.2 (Ne.symm hne)))
  · rintro ⟨p, rfl⟩
    exact isNovikov_map hf p

/-- The inverse of `1 - g`, for an element `g ≠ 1` of the group, belongs to the completion exactly
at the characters that do not vanish at `g`. -/
theorem isNovikov_inv_one_sub_iff (hf : IsStronglyHughesFree f) {g : G} (hg : g ≠ 1) :
    IsNovikov f φ (1 - f (.single g 1))⁻¹ ↔ φ g ≠ 1 := by
  constructor
  · rintro ⟨hx, h⟩ hφ
    obtain ⟨p, hp⟩ := h 0
    obtain ⟨v, hv⟩ := exists_addValuation hf φ
    have hne : 1 - f (.single g 1) ≠ 0 := by
      rw [← map_one f, ← map_sub, Ne, map_eq_zero_iff f (HughesFree.Sanity.injective hf),
        sub_eq_zero, MonoidAlgebra.one_def]
      intro h1
      have h2 := DFunLike.congr_fun (congrArg MonoidAlgebra.coeff h1) 1
      rw [MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hg.symm] at h2
      exact one_ne_zero h2
    let q : MonoidAlgebra K G := 1 - (1 - .single g 1) * p
    -- the image of `q` over the real numbers is `1`
    have hq : MonoidAlgebra.mapDomainRingHom K φ q = 1 := by
      simp only [q, map_sub, map_one, map_mul, MonoidAlgebra.mapDomainRingHom_apply,
        MonoidAlgebra.mapDomain_single, hφ, ← MonoidAlgebra.one_def, sub_self, zero_mul, sub_zero]
    obtain ⟨k, hk, hk1⟩ : ∃ k ∈ q.coeff.support, φ k = 1 := by
      classical
      have h1 := congrArg MonoidAlgebra.coeff hq
      rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.coeff_mapDomain,
        MonoidAlgebra.one_def, MonoidAlgebra.coeff_single] at h1
      exact Finset.mem_image.1 (Finsupp.mapDomain_support (h1 ▸ by simp))
    obtain ⟨m, hm, hmin⟩ := q.coeff.support.exists_min_image φ ⟨k, hk⟩
    have h1 := CharacterValuationTests.valuation_map hf (x := q) (Finsupp.mem_support_iff.1 hm)
      fun g' hg' => hmin g' (Finsupp.mem_support_iff.2 hg')
    have h2 : f q = (1 - f (.single g 1)) * ((1 - f (.single g 1))⁻¹ - f p) := by
      rw [mul_sub, mul_inv_cancel₀ hne]
      simp [q]
    have hmem (p : MonoidAlgebra K G) : f p ∈ divisionClosure f ⊤ :=
      Subfield.subset_closure ⟨p, fun _ _ => trivial, rfl⟩
    let a : divisionClosure f ⊤ := ⟨f (.single g 1), hmem _⟩
    let b : divisionClosure f ⊤ := ⟨_, sub_mem hx (hmem p)⟩
    have ha : 0 ≤ v (1 - a) := by
      refine le_trans (le_min ?_ ?_) (v.map_sub 1 a)
      · rw [v.map_one]
      · rw [hv, valuation_single hf, hφ]
        rfl
    have h3 : 0 < v ((1 - a) * b) := by
      rw [v.map_mul]
      exact (hv b ▸ hp : 0 < v b).trans_le (le_add_of_nonneg_left ha)
    rw [hv, show ((1 - a) * b : divisionClosure f ⊤) = f q from h2.symm, h1] at h3
    exact (WithTop.coe_lt_coe.1 h3).not_ge (hk1 ▸ hmin k hk)
  · exact .inv_one_sub_single hf

end General

section MalcevNeumann

open HughesFree.Sanity Group.BiOrder

variable {K G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G] [DivisionRing K]
  {φ : G →* Multiplicative ℝ}

omit [Group G] [MulLeftMono G] [MulRightMono G] in
private theorem exists_min {x : Series G K} (hx : x ≠ 0) :
    ∃ a, x.coeff a ≠ 0 ∧ ∀ g, x.coeff g ≠ 0 → a ≤ g := by
  have hne : (Function.support x.coeff).Nonempty :=
    Function.support_nonempty_iff.2 fun h => hx (Series.ext h)
  exact ⟨_, x.isPWO_support.isWF.min_mem hne, fun g hg => x.isPWO_support.isWF.min_le hne hg⟩

private theorem coeff_mul_min {x y : Series G K} {a b : G} (ha : ∀ g, x.coeff g ≠ 0 → a ≤ g)
    (hb : ∀ g, y.coeff g ≠ 0 → b ≤ g) : (x * y).coeff (a * b) = x.coeff a * y.coeff b := by
  rw [Series.coeff_mul, finsum_eq_single _ a, inv_mul_cancel_left]
  intro g hg
  by_contra h
  have h₁ := ha g (left_ne_zero_of_mul h)
  have h₂ := le_inv_mul_iff_mul_le.1 (hb _ (right_ne_zero_of_mul h))
  exact hg (le_antisymm ((mul_le_mul_iff_right b).1 h₂) h₁)

/-- The order of a series is the smallest value on its support. -/
private theorem hasOrder_le {y : Series G K} {s : ℝ} (h : HasOrder (malcevNeumann G K) φ y s) :
    (∀ g, y.coeff g ≠ 0 → .ofAdd s ≤ φ g) ∧ ∃ g, y.coeff g ≠ 0 ∧ φ g = .ofAdd s := by
  obtain ⟨d, hd, hd0, g, hg, h⟩ := h
  have term {d : Series G K} (hd : d ∈ divisionClosure (malcevNeumann G K) φ.ker) (g : G) {h : G}
      (hh : (d * malcevNeumann G K (.single g 1)).coeff h ≠ 0) : φ h = φ g := by
    rw [malcevNeumann_single, Series.coeff_mul_single, mul_one] at hh
    have : h * g⁻¹ ∈ φ.ker := divisionClosure_le _ hd hh
    rwa [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at this
  have rest : ∀ h', (y - d * malcevNeumann G K (.single g 1)).coeff h' ≠ 0 →
      .ofAdd s < φ h' := by
    generalize y - d * malcevNeumann G K (.single g 1) = w at h
    induction h using AddSubgroup.closure_induction with
    | mem w hw =>
      obtain ⟨d, hd, g, hg, rfl⟩ := hw
      exact fun h hh => (term hd g hh).symm ▸ hg
    | zero => exact fun h hh => absurd rfl hh
    | add v w _ _ hv hw =>
      intro h hh
      by_cases hv' : v.coeff h = 0
      · exact hw h fun hw' => hh (by simp [hv', hw'])
      · exact hv h hv'
    | neg w _ hw => exact fun h hh => hw h fun hw' => hh (by simp [hw'])
  refine ⟨fun h hh => ?_, ?_⟩
  · by_cases h' : (d * malcevNeumann G K (.single g 1)).coeff h = 0
    · exact (rest h (by simpa [h'] using hh)).le
    · exact (hg ▸ term hd g h').ge
  · obtain ⟨a, ha⟩ : ∃ a, d.coeff a ≠ 0 := by
      by_contra! h0
      exact hd0 (Series.ext (funext h0))
    have ha' : (d * malcevNeumann G K (.single g 1)).coeff (a * g) ≠ 0 := by
      rwa [malcevNeumann_single, Series.coeff_mul_single, mul_one, mul_inv_cancel_right]
    have hag := hg ▸ term hd g ha'
    refine ⟨a * g, fun h0 => ?_, hag⟩
    refine (rest (a * g) ?_).ne' hag
    simpa [h0] using ha'

/-- **Example.** Let the character be monotone for the order of `G`. Then the elements of the
completion are the series with finitely many terms below any bound. -/
theorem isNovikov_malcevNeumann_iff (hφ : Monotone φ) {x : Series G K} :
    IsNovikov (malcevNeumann G K) φ x ↔ x ∈ divisionClosure (malcevNeumann G K) ⊤ ∧
      ∀ r : ℝ, {g | x.coeff g ≠ 0 ∧ φ g ≤ .ofAdd r}.Finite := by
  have hf := isStronglyHughesFree_malcevNeumann G K
  have key {x : Series G K} (hx : x ∈ divisionClosure (malcevNeumann G K) ⊤) (r : ℝ) :
      r < valuation (malcevNeumann G K) φ x ↔ ∀ g, x.coeff g ≠ 0 → .ofAdd r < φ g := by
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [valuation_zero hf]
      exact ⟨fun _ g hg => absurd rfl hg, fun _ => WithTop.coe_lt_top r⟩
    obtain ⟨y, z, s, t, hy, hz, rfl⟩ := exists_hasOrder_mul φ hx hx0
    obtain ⟨a, ha, ha'⟩ := exists_min hx0
    obtain ⟨b, hb, hb'⟩ := exists_min (hz.ne_zero hf)
    have hb₀ : φ b = .ofAdd t := by
      obtain ⟨h, g, hg, hgt⟩ := hasOrder_le hz
      exact le_antisymm (hgt ▸ hφ (hb' g hg)) (h b hb)
    have hba : φ (b * a) = .ofAdd s := by
      obtain ⟨h, g, hg, hgs⟩ := hasOrder_le hy
      refine le_antisymm ?_ (h _ ?_)
      · obtain ⟨u, hu, v, hv, rfl⟩ := Series.support_mul_subset _ _ hg
        exact hgs ▸ hφ (mul_le_mul' (hb' u hu) (ha' v hv))
      · rw [coeff_mul_min hb' ha']
        exact mul_ne_zero hb ha
    have ha₀ : φ a = .ofAdd (s - t) := by
      rw [map_mul, hb₀] at hba
      rw [ofAdd_sub, ← hba, mul_div_cancel_left]
    rw [valuation_eq hf hy hz rfl, WithTop.coe_lt_coe, ← Multiplicative.ofAdd_lt, ← ha₀]
    exact ⟨fun h g hg => h.trans_le (hφ (ha' g hg)), fun h => h a ha⟩
  have hmem (p : MonoidAlgebra K G) : malcevNeumann G K p ∈ divisionClosure (malcevNeumann G K) ⊤ :=
    Subfield.subset_closure ⟨p, fun _ _ => trivial, rfl⟩
  have hcoeff (p : MonoidAlgebra K G) (g : G) : (malcevNeumann G K p).coeff g = p.coeff g := by
    induction p using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp [hp, hq]
    | single h k =>
      rw [malcevNeumann_single]
      rcases eq_or_ne g h with rfl | hne
      · simp
      · simp [hne]
  refine and_congr_right fun hx => forall_congr' fun r => ⟨fun ⟨p, hp⟩ => ?_, fun h => ?_⟩
  · refine p.coeff.support.finite_toSet.subset fun g ⟨hg, hgr⟩ => Finsupp.mem_support_iff.2 ?_
    intro h0
    refine ((key (sub_mem hx (hmem p)) r).1 hp g ?_).not_ge hgr
    simpa [hcoeff, h0] using hg
  · refine ⟨∑ g ∈ h.toFinset, .single g (x.coeff g), (key (sub_mem hx (hmem _)) r).2 fun g hg => ?_⟩
    by_contra hgr
    refine hg ?_
    rw [Series.coeff_sub, Pi.sub_apply, hcoeff, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single g]
    · simp
    · intro g' _ hne
      simp [hne.symm]
    · intro hgS
      have : x.coeff g = 0 := by
        by_contra h0
        exact hgS (h.mem_toFinset.2 ⟨h0, not_lt.1 hgr⟩)
      simp [this]

end MalcevNeumann

/-- **Example.** The inverse of `1 - t` is the geometric series, which belongs to the completion of
the ring of Laurent polynomials. -/
theorem isNovikov_inv_one_sub : IsNovikov laurent (Int.castAddHom ℝ).toMultiplicative
    (1 - laurent (.single (.ofAdd 1) 1))⁻¹ := by
  refine .inv_one_sub isStronglyHughesFree_laurent ?_
  rw [valuation_single isStronglyHughesFree_laurent]
  exact WithTop.coe_lt_coe.2 (Int.cast_pos.2 one_pos)

/-- The inverse of `1 - t` does not belong to the completion at the trivial character. -/
theorem not_isNovikov_inv_one_sub :
    ¬ IsNovikov laurent 1 (1 - laurent (.single (.ofAdd 1) 1))⁻¹ := fun h =>
  inv_one_sub_notMem_range ((isNovikov_one_iff isStronglyHughesFree_laurent).1 h)

/-- The square root of `2` does not belong to the completion of the rational numbers, the group ring
of the trivial group, in the real numbers. -/
theorem not_isNovikov_sqrt_two : ¬ IsNovikov rational 1 √2 :=
  fun h => sqrt_two_notMem h.1

end Published2.NovikovTests
