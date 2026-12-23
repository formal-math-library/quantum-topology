/-
Regular triangulations are joined by walls.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Regular.Generic
import Mathlib.Logic.Relation
import Mathlib.Tactic.LinearCombination

/-!
# Wall crossings

Along a segment between generic heights the simplices change only at walls, at each of which the
dependences that pair to zero with the heights are the multiples of a single one `γ`.  The
non-simplices among the facets there contain its support, and the two sides of the wall replace
each such facet `C` by the sets `C \ {z}` with `γ z > 0`, respectively `γ z < 0`.  So any two
regular triangulations are joined by such exchanges.
-/

noncomputable section

open Finset Filter
open scoped Classical Topology

namespace SpineCalculus.Regular

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Finset E} {h h' : E → ℝ} {γ : E → ℝ}

/-- The facets that are simplices. -/
def simplices (A : Finset E) (h : E → ℝ) : Finset (Finset E) :=
  A.powerset.filter fun G => IsFacet A h G ∧ AffineIndependent ℝ ((↑) : G → E)

/-- The simplices are the independent facets. -/
theorem mem_simplices {G : Finset E} :
    G ∈ simplices A h ↔ IsFacet A h G ∧ AffineIndependent ℝ ((↑) : G → E) := by
  simpa [simplices] using fun hG _ => hG.subset

/-- At simplicial heights all facets are simplices. -/
theorem IsSimplicial.mem_simplices (hh : IsSimplicial A h) {G : Finset E} :
    G ∈ simplices A h ↔ IsFacet A h G := by
  rw [Regular.mem_simplices]
  exact and_iff_left_of_imp (hh G)

/-- The simplices depend only on the signs of the pairings with dependences. -/
theorem simplices_congr
    (hs : ∀ w ∈ basisDependences A, 0 < pairing A h w ↔ 0 < pairing A h' w) :
    simplices A h = simplices A h' := by
  ext G
  rw [mem_simplices, mem_simplices]
  refine and_congr_left fun hi => ⟨fun hG => ?_, fun hG => ?_⟩
  all_goals
    have hb := hG.isBasisIn hi
    refine hb.isFacet_iff.2 fun p hp hpG => ?_
    have := hb.isFacet_iff.1 hG p hp hpG
    simpa [hs _ (mem_basisDependences hb hp hpG)] using this

/-- A small change of simplicial heights keeps the simplices. -/
theorem IsSimplicial.eventually_simplices_eq (hh : IsSimplicial A h) (v : E → ℝ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), simplices A (h + s • v) = simplices A h := by
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ w ∈ basisDependences A,
      (0 < pairing A h w → 0 < pairing A (h + s • v) w) ∧
      (pairing A h w < 0 → pairing A (h + s • v) w < 0) :=
    (eventually_all_finset _).2 fun w _ => by
      rcases lt_trichotomy (pairing A h w) 0 with h0 | h0 | h0
      · filter_upwards [eventually_add_mul_pos (a := -pairing A h w) (b := -pairing A v w)
          (neg_pos.2 h0)] with s hs
        exact ⟨fun h1 => absurd h1 h0.not_gt, fun _ => by rw [pairing_add_smul]; linarith⟩
      · simp [h0]
      · filter_upwards [eventually_add_mul_pos (a := pairing A h w) (b := pairing A v w) h0]
          with s hs
        exact ⟨fun _ => by rwa [pairing_add_smul], fun h1 => absurd h1 h0.not_gt⟩
  filter_upwards [hev] with s hs
  ext G
  rw [Regular.mem_simplices, Regular.mem_simplices]
  refine and_congr_left fun hi => ⟨fun hG => ?_, fun hG => ?_⟩
  · have hb := hG.isBasisIn hi
    have hge : ∀ p ∈ A, p ∉ G → 0 ≤ pairing A h (basisDependence G p) := fun p hp hpG => by
      by_contra hlt
      exact ((hs _ (mem_basisDependences hb hp hpG)).2 (not_le.1 hlt)).not_gt
        (hb.isFacet_iff.1 hG p hp hpG)
    obtain ⟨f, hf⟩ := exists_affine_eqOn hb.indep h
    have hle : ∀ p ∈ A, f p ≤ h p := fun p hp => by
      by_cases hpG : p ∈ G
      · exact (hf p hpG).le
      · have := hge p hp hpG
        rwa [pairing_eq_excess hb.subset hp (hb.basisDependence_spec hp hpG).1
          (hb.basisDependence_spec hp hpG).2 hf, sub_nonneg] at this
    have hsub : G ⊆ contact A h f := fun p hp => mem_contact.2 ⟨hb.subset hp, hf p hp⟩
    have hfac : IsFacet A h (contact A h f) := ⟨f, hle, rfl, le_antisymm
      (affineSpan_mono ℝ (coe_subset.2 contact_subset))
      (hb.span ▸ affineSpan_mono ℝ (coe_subset.2 hsub))⟩
    suffices contact A h f = G from this ▸ hfac
    refine subset_antisymm (fun p hp => ?_) hsub
    by_contra hpG
    obtain ⟨hw, hwp⟩ := hb.basisDependence_spec (contact_subset hp) hpG
    have := affineIndependent_iff_dependence.1 (hh _ hfac) _
      (hw.mono (insert_subset hp hsub))
    simp [this] at hwp
  · have hb := hG.isBasisIn hi
    exact hb.isFacet_iff.2 fun p hp hpG =>
      (hs _ (mem_basisDependences hb hp hpG)).1 (hb.isFacet_iff.1 hG p hp hpG)

/-- Heights on a wall: `γ` is a dependence pairing to zero with them, and each facet that is no
simplex contains its support and becomes a basis without any point of it. -/
structure IsWall (A : Finset E) (h γ : E → ℝ) : Prop where
  ne_zero : γ ≠ 0
  dependence : IsDependence A γ
  pairing_eq : pairing A h γ = 0
  cell : ∀ C, IsFacet A h C → ¬AffineIndependent ℝ ((↑) : C → E) →
    IsDependence C γ ∧ ∀ z, γ z ≠ 0 → IsBasisIn A (C.erase z)

/-- The triangulation on the side of the wall where the pairing with `γ` is positive. -/
def wallSide (A : Finset E) (h γ : E → ℝ) : Finset (Finset E) :=
  A.powerset.filter fun G => G ∈ simplices A h ∨
    ∃ C z, IsFacet A h C ∧ ¬AffineIndependent ℝ ((↑) : C → E) ∧ 0 < γ z ∧ G = C.erase z

/-- Membership in a side of a wall. -/
theorem mem_wallSide {G : Finset E} : G ∈ wallSide A h γ ↔ G ∈ simplices A h ∨
    ∃ C z, IsFacet A h C ∧ ¬AffineIndependent ℝ ((↑) : C → E) ∧ 0 < γ z ∧ G = C.erase z := by
  refine mem_filter.trans (and_iff_right_of_imp fun hG => mem_powerset.2 ?_)
  rcases hG with hG | ⟨C, z, hC, -, -, rfl⟩
  · exact (mem_simplices.1 hG).1.subset
  · exact (erase_subset _ _).trans hC.subset

/-- The two sides of a wall. -/
def IsWallFlip (A : Finset E) (R R' : Finset (Finset E)) : Prop :=
  ∃ h γ, IsWall A h γ ∧ R = wallSide A h γ ∧ R' = wallSide A h (-γ)

/-- Two regular triangulations on the two sides of a wall. -/
def IsRegularStep (A : Finset E) (R R' : Finset (Finset E)) : Prop :=
  IsWallFlip A R R' ∧ (∃ h, IsSimplicial A h ∧ R = simplices A h) ∧
    ∃ h, IsSimplicial A h ∧ R' = simplices A h

/-- Heights with pairwise proportional vanishing dependences are on a wall, and heights that are
positive where those are and otherwise have their signs give the positive side. -/
theorem isWall_and_simplices_eq (hne : γ ≠ 0) (hdep : IsDependence A γ)
    (hγ : pairing A h γ = 0)
    (hzero : ∀ w ∈ basisDependences A, pairing A h w = 0 →
      ∃ c : ℝ, w = c • γ ∧ (0 < pairing A h' w ↔ 0 < c))
    (hsign : ∀ w ∈ basisDependences A, pairing A h w ≠ 0 →
      (0 < pairing A h' w ↔ 0 < pairing A h w)) :
    IsWall A h γ ∧ simplices A h' = wallSide A h γ := by
  have hcell : ∀ C, IsFacet A h C → ¬AffineIndependent ℝ ((↑) : C → E) →
      IsDependence C γ ∧ ∀ z, γ z ≠ 0 → IsBasisIn A (C.erase z) := by
    intro C hC hd
    obtain ⟨G, p, hG, hGC, hpC, hpG, h0⟩ := hC.exists_basisDependence hd
    obtain ⟨hw, hwp⟩ := hG.basisDependence_spec (hC.subset hpC) hpG
    obtain ⟨c, hc, -⟩ := hzero _ (mem_basisDependences hG (hC.subset hpC) hpG) h0
    set w := basisDependence G p
    have hcp : c * γ p = 1 := by rw [← hwp, hc]; rfl
    have hc0 : c ≠ 0 := left_ne_zero_of_mul_eq_one hcp
    have hCeq : C = insert p G := by
      refine subset_antisymm (fun q hq => ?_) (insert_subset hpC hGC)
      by_contra hq'
      simp only [mem_insert, not_or] at hq'
      obtain ⟨hv, hvq⟩ := hG.basisDependence_spec (hC.subset hq) hq'.2
      obtain ⟨f, -, rfl, -⟩ := hC
      have hv0 : pairing A h (basisDependence G q) = 0 := pairing_eq_zero contact_subset
        (hv.mono (insert_subset hq hGC)) fun r hr => (mem_contact.1 hr).2
      obtain ⟨d, hd', -⟩ := hzero _ (mem_basisDependences hG (contact_subset hq) hq'.2) hv0
      have h1 : basisDependence G q p = 0 := hv.1 p (by simp [Ne.symm hq'.1, hpG])
      rw [hd', Pi.smul_apply, smul_eq_mul, mul_eq_zero] at h1
      rw [hd', h1.resolve_right (right_ne_zero_of_mul_eq_one hcp), zero_smul] at hvq
      simp at hvq
    subst hCeq
    refine ⟨?_, fun z hz => hG.exchange (hC.subset hpC) hpG hw hwp ?_⟩
    · have : γ = c⁻¹ • w - (0 : ℝ) • w := by rw [hc]; simp [smul_smul, hc0]
      exact this ▸ hw.smul_sub_smul hw _ _
    · rw [hc]
      exact mul_ne_zero hc0 hz
  refine ⟨⟨hne, hdep, hγ, hcell⟩, ?_⟩
  ext G
  rw [mem_wallSide, mem_simplices]
  constructor
  · rintro ⟨hG, hi⟩
    have hb := hG.isBasisIn hi
    have hpos := hb.isFacet_iff.1 hG
    have hge : ∀ q ∈ A, q ∉ G → 0 ≤ pairing A h (basisDependence G q) := fun q hq hqG => by
      by_cases h0 : pairing A h (basisDependence G q) = 0
      · exact h0.ge
      · exact ((hsign _ (mem_basisDependences hb hq hqG) h0).1 (hpos q hq hqG)).le
    by_cases hall : ∀ q ∈ A, q ∉ G → pairing A h (basisDependence G q) ≠ 0
    · exact Or.inl (mem_simplices.2 ⟨hb.isFacet_iff.2 fun q hq hqG =>
        lt_of_le_of_ne (hge q hq hqG) (hall q hq hqG).symm, hi⟩)
    push Not at hall
    obtain ⟨p, hp, hpG, h0⟩ := hall
    obtain ⟨c, hc, hcpos⟩ := hzero _ (mem_basisDependences hb hp hpG) h0
    have hcp : c * γ p = 1 := by
      rw [← (hb.basisDependence_spec hp hpG).2, hc]; rfl
    have hγp : 0 < γ p :=
      pos_of_mul_pos_right (hcp.symm ▸ one_pos) (hcpos.1 (hpos p hp hpG)).le
    obtain ⟨f, hf⟩ := exists_affine_eqOn hb.indep h
    have hex : ∀ q ∈ A, q ∉ G → pairing A h (basisDependence G q) = h q - f q :=
      fun q hq hqG => pairing_eq_excess hb.subset hq (hb.basisDependence_spec hq hqG).1
        (hb.basisDependence_spec hq hqG).2 hf
    have hle : ∀ q ∈ A, f q ≤ h q := fun q hq => by
      by_cases hqG : q ∈ G
      · exact (hf q hqG).le
      · linarith [hge q hq hqG, hex q hq hqG]
    have hsub : G ⊆ contact A h f := fun q hq => mem_contact.2 ⟨hb.subset hq, hf q hq⟩
    have hpC : p ∈ contact A h f := mem_contact.2 ⟨hp, by linarith [hex p hp hpG]⟩
    have hfac : IsFacet A h (contact A h f) := ⟨f, hle, rfl, le_antisymm
      (affineSpan_mono ℝ (coe_subset.2 contact_subset))
      (hb.span ▸ affineSpan_mono ℝ (coe_subset.2 hsub))⟩
    have hnd : ¬AffineIndependent ℝ ((↑) : contact A h f → E) := fun hi' => by
      have := affineIndependent_iff_dependence.1 hi' _
        ((hb.basisDependence_spec hp hpG).1.mono (insert_subset hpC hsub))
      simpa [this] using (hb.basisDependence_spec hp hpG).2
    refine Or.inr ⟨_, p, hfac, hnd, hγp, ?_⟩
    refine subset_antisymm (fun q hq => mem_erase.2 ⟨ne_of_mem_of_not_mem hq hpG, hsub hq⟩)
      fun q hq => ?_
    by_contra hqG
    have hbC := (hcell _ hfac hnd).2 p hγp.ne'
    obtain ⟨hv, hvq⟩ := hb.basisDependence_spec (contact_subset (mem_of_mem_erase hq)) hqG
    have := affineIndependent_iff_dependence.1 hbC.indep _ (hv.mono (insert_subset hq
      fun r hr => mem_erase.2 ⟨ne_of_mem_of_not_mem hr hpG, hsub hr⟩))
    simp [this] at hvq
  · rintro (hG | ⟨C, z, hC, hd, hz, rfl⟩)
    · obtain ⟨hG, hi⟩ := mem_simplices.1 hG
      have hb := hG.isBasisIn hi
      refine ⟨hb.isFacet_iff.2 fun q hq hqG => ?_, hi⟩
      have := hb.isFacet_iff.1 hG q hq hqG
      exact (hsign _ (mem_basisDependences hb hq hqG) this.ne').2 this
    · have hb := (hcell C hC hd).2 z hz.ne'
      obtain ⟨f, hle, rfl, -⟩ := hC
      have hf : ∀ q ∈ (contact A h f).erase z, f q = h q := fun q hq =>
        (mem_contact.1 (mem_of_mem_erase hq)).2
      refine ⟨hb.isFacet_iff.2 fun q hq hqG => ?_, hb.indep⟩
      obtain ⟨hw, hwq⟩ := hb.basisDependence_spec hq hqG
      have hex := pairing_eq_excess hb.subset hq hw hwq hf
      by_cases hqC : f q = h q
      · obtain rfl : q = z := by
          by_contra hqz
          exact hqG (mem_erase.2 ⟨hqz, mem_contact.2 ⟨hq, hqC⟩⟩)
        obtain ⟨c, hc, hcpos⟩ := hzero _ (mem_basisDependences hb hq hqG) (by simp [hex, hqC])
        have hcz : c * γ q = 1 := by rw [← hwq, hc]; rfl
        exact hcpos.2 (pos_of_mul_pos_left (hcz.symm ▸ one_pos) hz.le)
      · have : 0 < pairing A h (basisDependence ((contact A h f).erase z) q) :=
          hex ▸ sub_pos.2 (lt_of_le_of_ne (hle q hq) hqC)
        exact (hsign _ (mem_basisDependences hb hq hqG) this.ne').2 this

/-- The heights at the time `t` on the segment from `h₀` to `h₁`. -/
def segment (h₀ h₁ : E → ℝ) (t : ℝ) : E → ℝ :=
  h₀ + t • (h₁ - h₀)

omit [AddCommGroup E] [Module ℝ E] in
/-- The pairing along a segment of heights is affine in time. -/
theorem pairing_segment (h₀ h₁ w : E → ℝ) (t : ℝ) : pairing A (segment h₀ h₁ t) w =
    pairing A h₀ w + t * (pairing A h₁ w - pairing A h₀ w) := by
  rw [segment, pairing_add_smul]
  simp [pairing, mul_sub]

/-- The times between `a` and `b` at which some dependence pairs to zero. -/
def criticalTimes (A : Finset E) (h₀ h₁ : E → ℝ) (a b : ℝ) : Finset ℝ :=
  ((basisDependences A).image fun w =>
    pairing A h₀ w / (pairing A h₀ w - pairing A h₁ w)).filter fun t => a < t ∧ t < b ∧
      ∃ w ∈ basisDependences A, pairing A (segment h₀ h₁ t) w = 0

/-- The critical times are the times at which some pairing vanishes. -/
theorem mem_criticalTimes {h₀ h₁ : E → ℝ} (hne : ∀ w ∈ basisDependences A, pairing A h₀ w ≠ 0)
    {a b t : ℝ} : t ∈ criticalTimes A h₀ h₁ a b ↔
      a < t ∧ t < b ∧ ∃ w ∈ basisDependences A, pairing A (segment h₀ h₁ t) w = 0 := by
  refine mem_filter.trans (and_iff_right_of_imp ?_)
  rintro ⟨-, -, w, hw, h0⟩
  refine mem_image.2 ⟨w, hw, ?_⟩
  rw [pairing_segment] at h0
  have : pairing A h₀ w - pairing A h₁ w ≠ 0 := fun e => hne w hw (by linear_combination h0 + t * e)
  rw [div_eq_iff this]
  linear_combination h0

/-- Without a critical time between two times, the pairings keep their signs. -/
theorem pairing_pos_iff_of_empty {h₀ h₁ : E → ℝ}
    (hne : ∀ w ∈ basisDependences A, pairing A h₀ w ≠ 0) {a b : ℝ} (hab : a < b)
    {w : E → ℝ} (hw : w ∈ basisDependences A)
    (hT : ∀ t, a < t → t < b → pairing A (segment h₀ h₁ t) w ≠ 0)
    (ha : pairing A (segment h₀ h₁ a) w ≠ 0) (hb : pairing A (segment h₀ h₁ b) w ≠ 0) :
    0 < pairing A (segment h₀ h₁ a) w ↔ 0 < pairing A (segment h₀ h₁ b) w := by
  have := hne w hw
  by_contra hiff
  set u := pairing A (segment h₀ h₁ a) w with hu
  set v := pairing A (segment h₀ h₁ b) w with hv
  have hsg : (0 < u ∧ v < 0) ∨ (u < 0 ∧ 0 < v) := by
    rcases ha.lt_or_gt with h1 | h1 <;> rcases hb.lt_or_gt with h2 | h2
    · exact absurd ⟨fun h => absurd h h1.not_gt, fun h => absurd h h2.not_gt⟩ hiff
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact absurd ⟨fun _ => h2, fun _ => h1⟩ hiff
  set s := u / (u - v) with hs
  have hs01 : 0 < s ∧ s < 1 := by
    rcases hsg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨div_pos h1 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
    · exact ⟨div_pos_of_neg_of_neg h1 (by linarith),
        (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩
  refine hT (a + s * (b - a)) (by nlinarith [hs01.1]) (by nlinarith [hs01.2]) ?_
  have e : pairing A (segment h₀ h₁ (a + s * (b - a))) w = u + s * (v - u) := by
    simp only [hu, hv, pairing_segment]; ring
  rw [e, hs]
  have : u - v ≠ 0 := by rcases hsg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> intro e <;> linarith
  field_simp
  ring

/-- Two times on a segment of heights that meets one wall at a time are joined by wall
flips. -/
theorem reflTransGen_segment {h₀ h₁ : E → ℝ}
    (hne : ∀ w ∈ basisDependences A, pairing A h₀ w ≠ 0)
    (hprop : ∀ t, ∀ w ∈ basisDependences A, ∀ w' ∈ basisDependences A,
      pairing A (segment h₀ h₁ t) w = 0 → pairing A (segment h₀ h₁ t) w' = 0 →
        ∃ c : ℝ, w' = c • w) {a b : ℝ} (hab : a < b)
    (ha : ∀ w ∈ basisDependences A, pairing A (segment h₀ h₁ a) w ≠ 0)
    (hb : ∀ w ∈ basisDependences A, pairing A (segment h₀ h₁ b) w ≠ 0) :
    Relation.ReflTransGen (IsRegularStep A) (simplices A (segment h₀ h₁ a))
      (simplices A (segment h₀ h₁ b)) := by
  induction hn : #(criticalTimes A h₀ h₁ a b) using Nat.strong_induction_on generalizing a with
  | _ n ih =>
  have hmemT : ∀ {t}, t ∈ criticalTimes A h₀ h₁ a b ↔
      a < t ∧ t < b ∧ ∃ w ∈ basisDependences A, pairing A (segment h₀ h₁ t) w = 0 :=
    fun {_} => mem_criticalTimes hne
  rcases (criticalTimes A h₀ h₁ a b).eq_empty_or_nonempty with hT | hT
  · rw [simplices_congr fun w hw => pairing_pos_iff_of_empty hne hab hw
      (fun t h1 h2 h0 => notMem_empty t (hT ▸ hmemT.2 ⟨h1, h2, w, hw, h0⟩)) (ha w hw) (hb w hw)]
  obtain ⟨t₀, ht₀, hmin⟩ := exists_min_image _ id hT
  obtain ⟨hat, htb, w₀, hw₀, h0⟩ := hmemT.1 ht₀
  -- a time after `t₀` before all later critical times
  obtain ⟨m, hm1, hm2, hm3⟩ : ∃ m, t₀ < m ∧ m < b ∧
      ∀ t, t₀ < t → t ≤ m → t ∉ criticalTimes A h₀ h₁ a b := by
    obtain ⟨r, hr, hrmin⟩ := exists_min_image
      (insert b ((criticalTimes A h₀ h₁ a b).filter fun t => t₀ < t)) id (insert_nonempty _ _)
    have hr0 : t₀ < r := by
      rcases mem_insert.1 hr with rfl | hr
      · exact htb
      · exact (mem_filter.1 hr).2
    refine ⟨(t₀ + r) / 2, by linarith,
      by linarith [show r ≤ b from hrmin b (mem_insert_self _ _)], fun t h1 h2 hmem => ?_⟩
    linarith [show r ≤ t from hrmin t (mem_insert_of_mem (mem_filter.2 ⟨hmem, h1⟩))]
  have hbefore : ∀ w ∈ basisDependences A, ∀ t, a < t → t < t₀ →
      pairing A (segment h₀ h₁ t) w ≠ 0 := fun w hw t h1 h2 h =>
    (hmin t (hmemT.2 ⟨h1, h2.trans htb, w, hw, h⟩)).not_gt h2
  have hafter : ∀ w ∈ basisDependences A, ∀ t, t₀ < t → t ≤ m →
      pairing A (segment h₀ h₁ t) w ≠ 0 := fun w hw t h1 h2 h =>
    hm3 t h1 h2 (hmemT.2 ⟨hat.trans h1, h2.trans_lt hm2, w, hw, h⟩)
  set d := fun w => pairing A h₁ w - pairing A h₀ w with hd
  have hval : ∀ w t, pairing A (segment h₀ h₁ t) w =
      pairing A (segment h₀ h₁ t₀) w + (t - t₀) * d w := fun w t => by
    simp only [hd, pairing_segment]; ring
  have hd₀ : d w₀ ≠ 0 := fun e => ha w₀ hw₀ (by simp [hval w₀ a, h0, e])
  set γ := -(d w₀)⁻¹ • w₀ with hγ
  obtain ⟨hw₀dep, p₀, -, hp₀⟩ := isDependence_of_mem_basisDependences hw₀
  have hγne : γ ≠ 0 := fun e => by simpa [hγ, hd₀, hp₀] using congrFun e p₀
  have hγdep : IsDependence A γ := by
    have e : γ = -(d w₀)⁻¹ • w₀ - (0 : ℝ) • w₀ := by simp [hγ]
    exact e ▸ hw₀dep.smul_sub_smul hw₀dep _ _
  have hγ0 : pairing A (segment h₀ h₁ t₀) γ = 0 := by
    have : pairing A (segment h₀ h₁ t₀) γ =
        -(d w₀)⁻¹ * pairing A (segment h₀ h₁ t₀) w₀ := by
      simp [hγ, pairing, mul_sum, mul_assoc]
    rw [this, h0, mul_zero]
  have hcoef : ∀ w ∈ basisDependences A, pairing A (segment h₀ h₁ t₀) w = 0 →
      w = (-d w) • γ := fun w hw hw0 => by
    obtain ⟨c, rfl⟩ := hprop t₀ w₀ hw₀ w hw h0 hw0
    have : d (c • w₀) = c * d w₀ := by
      simp [hd, pairing, mul_sum, mul_assoc, ← mul_sub, ← sum_sub_distrib]
    rw [hγ, this, smul_smul]
    congr 1
    field_simp
  have hleft : IsWall A (segment h₀ h₁ t₀) γ ∧
      simplices A (segment h₀ h₁ a) = wallSide A (segment h₀ h₁ t₀) γ :=
    isWall_and_simplices_eq hγne hγdep hγ0
      (fun w hw hw0 => ⟨-d w, hcoef w hw hw0, by
        rw [hval w a, hw0, zero_add]
        constructor <;> intro h <;> nlinarith⟩)
      (fun w hw hw0 => pairing_pos_iff_of_empty hne hat hw (hbefore w hw) (ha w hw) hw0)
  have hright : simplices A (segment h₀ h₁ m) = wallSide A (segment h₀ h₁ t₀) (-γ) := by
    refine (isWall_and_simplices_eq (neg_ne_zero.2 hγne) ?_ ?_
      (fun w hw hw0 => ⟨d w, ?_, ?_⟩)
      (fun w hw hw0 => (pairing_pos_iff_of_empty hne hm1 hw
        (fun t h1 h2 => hafter w hw t h1 h2.le) hw0 (hafter w hw m hm1 le_rfl)).symm)).2
    · have e : -γ = (-1 : ℝ) • γ - (0 : ℝ) • γ := by simp
      exact e ▸ hγdep.smul_sub_smul hγdep _ _
    · simpa [pairing] using hγ0
    · nth_rw 1 [hcoef w hw hw0]
      simp
    · rw [hval w m, hw0, zero_add, mul_pos_iff_of_pos_left (sub_pos.2 hm1)]
  refine Relation.ReflTransGen.head ⟨⟨_, γ, hleft.1, hleft.2, hright⟩,
    ⟨_, isSimplicial_of_pairing_ne_zero ha, rfl⟩, ⟨_, isSimplicial_of_pairing_ne_zero
      fun w hw => hafter w hw m hm1 le_rfl, rfl⟩⟩
    (ih _ ?_ hm2 (fun w hw => hafter w hw m hm1 le_rfl) rfl)
  rw [← hn]
  refine card_lt_card ((ssubset_iff_of_subset fun t ht => ?_).2 ⟨t₀, ht₀, fun h => ?_⟩)
  · obtain ⟨h1, h2, h3⟩ := (mem_criticalTimes hne).1 ht
    exact hmemT.2 ⟨(hat.trans hm1).trans h1, h2, h3⟩
  · exact ((mem_criticalTimes hne).1 h).1.not_gt hm1

/-- **Any two regular triangulations are joined by wall flips.** -/
theorem reflTransGen_isRegularStep (hh : IsSimplicial A h) (hh' : IsSimplicial A h') :
    Relation.ReflTransGen (IsRegularStep A) (simplices A h) (simplices A h') := by
  have hD : ∀ w ∈ basisDependences A, ∃ p ∈ A, w p ≠ 0 := fun w hw =>
    (isDependence_of_mem_basisDependences hw).2
  obtain ⟨v', hv'⟩ := exists_small_change hD h'
  obtain ⟨s', hne₁, heq₁⟩ := (hv'.and (hh'.eventually_simplices_eq v')).exists
  set h₁ := h' + s' • v'
  let W : Finset (E → ℝ) := basisDependences A ∪
    ((basisDependences A ×ˢ basisDependences A).filter fun x => ∀ c : ℝ, x.2 ≠ c • x.1).image
      fun x => pairing A h₁ x.2 • x.1 - pairing A h₁ x.1 • x.2
  have hW : ∀ w ∈ W, ∃ p ∈ A, w p ≠ 0 := fun w hw => by
    rcases mem_union.1 hw with hw | hw
    · exact hD w hw
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.1 hw
    simp only [mem_filter, mem_product] at hxy
    by_contra hz
    push Not at hz
    refine hxy.2 (pairing A h₁ y / pairing A h₁ x) (funext fun p => ?_)
    have hx := hne₁ x hxy.1.1
    by_cases hp : p ∈ A
    · have := hz p hp
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [div_mul_eq_mul_div, eq_div_iff hx]
      linarith
    · simp [(isDependence_of_mem_basisDependences hxy.1.1).1.1 p hp,
        (isDependence_of_mem_basisDependences hxy.1.2).1.1 p hp]
  obtain ⟨v, hv⟩ := exists_small_change hW h
  obtain ⟨s, hne, heq⟩ := (hv.and (hh.eventually_simplices_eq v)).exists
  set h₀ := h + s • v
  have hne₀ : ∀ w ∈ basisDependences A, pairing A h₀ w ≠ 0 := fun w hw =>
    hne w (mem_union_left _ hw)
  have hseg : segment h₀ h₁ 0 = h₀ ∧ segment h₀ h₁ 1 = h₁ := by simp [segment]
  have := reflTransGen_segment (A := A) (h₁ := h₁) hne₀ ?_ one_pos
    (fun w hw => by rw [hseg.1]; exact hne₀ w hw) (fun w hw => by rw [hseg.2]; exact hne₁ w hw)
  · rwa [hseg.1, hseg.2, heq, heq₁] at this
  intro t w hw w' hw' ht ht'
  by_contra hc
  push Not at hc
  refine hne _ (mem_union_right _ (mem_image.2 ⟨(w, w'), by simp [hw, hw', hc], rfl⟩)) ?_
  have e : pairing A h₀ (pairing A h₁ w' • w - pairing A h₁ w • w') =
      pairing A h₁ w' * pairing A h₀ w - pairing A h₁ w * pairing A h₀ w' := by
    simp [pairing, sub_mul, sum_sub_distrib, mul_sum, mul_assoc]
  rw [pairing_segment] at ht ht'
  rw [e]
  linear_combination (pairing A h₁ w' - pairing A h₀ w') * ht -
    (pairing A h₁ w - pairing A h₀ w) * ht'

end SpineCalculus.Regular

end
