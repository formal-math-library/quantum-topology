import Canon.Published2.BandGraph
import Canon.Skein.StripGraph
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Tests for ribbon graphs in a surface

The annulus and the Möbius band are ribbon graphs with one vertex and one edge. A band meets the
discs in its two ends only, and the inside of a disc is free of bands. Smooth ribbon graphs of
valence at most three are the banded graphs in surfaces that carry coloured skeins. -/

namespace Published2.BandGraphSanity

open Set Metric
open scoped Manifold ContDiff

variable {V E S : Type*} [TopologicalSpace S] [T2Space S]

/-- A band and a disc have the ends of the band at that vertex in common. -/
theorem band_inter_disc (G : BandGraph V E S) (e : E) (v : V) :
    G.band e '' (Icc 0 1 ×ˢ Icc (-1) 1) ∩ G.disc v '' closedBall 0 1 =
      {x | ∃ b, G.ends e b = v ∧ ∃ s ∈ Icc (-1 : ℝ) 1, G.band e (if b then 1 else 0, s) = x} := by
  ext x
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, q, hq, h⟩
    obtain ⟨h01, -⟩ := G.attach e v p hp q hq h.symm
    obtain ⟨b, hb⟩ : ∃ b : Bool, p.1 = if b then 1 else 0 := by
      rcases h01 with h | h
      · exact ⟨false, by simpa using h⟩
      · exact ⟨true, by simpa using h⟩
    have hpb : (if b then 1 else 0, p.2) = p := by rw [← hb]
    refine ⟨b, ?_, p.2, hp.2, by rw [hpb]⟩
    obtain ⟨q', hq', h'⟩ := G.band_end_mem e b p.2 hp.2
    rw [hpb] at h'
    exact (G.disc_injective _ _ q' hq' q hq (h'.trans h.symm)).1
  · rintro ⟨b, rfl, s, hs, rfl⟩
    refine ⟨⟨_, ⟨?_, hs⟩, rfl⟩, G.band_end_mem e b s hs⟩
    cases b <;> simp

/-- The bands of different edges are disjoint. -/
theorem disjoint_band (G : BandGraph V E S) {e e' : E} (h : e ≠ e') :
    Disjoint (G.band e '' (Icc 0 1 ×ˢ Icc (-1) 1)) (G.band e' '' (Icc 0 1 ×ˢ Icc (-1) 1)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', h'⟩
  exact h (G.band_injective e e' p hp p' hp' h'.symm).1

/-- The inside of a disc meets no band. -/
theorem disjoint_ball_band (G : BandGraph V E S) (v : V) (e : E) :
    Disjoint (G.disc v '' ball 0 1) (G.band e '' (Icc 0 1 ×ˢ Icc (-1) 1)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ ⟨p, hp, h⟩
  have := (G.attach e v p hp q (ball_subset_closedBall hq) h).2
  rw [mem_ball_zero_iff] at hq
  exact hq.ne this

/-- The surface is compact. -/
theorem isCompact_surface (G : BandGraph V E S) : IsCompact G.surface := by
  have := G.finite_vertices
  have := G.finite_edges
  exact (isCompact_iUnion fun v =>
    (isCompact_closedBall _ _).image_of_continuousOn (G.continuousOn_disc v)).union
      (isCompact_iUnion fun e =>
        (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (G.continuousOn_band e))

/-- So the plane is no ribbon graph. -/
theorem surface_ne_univ (G : BandGraph V E ℂ) : G.surface ≠ univ := fun h =>
  noncompact_univ ℂ (h ▸ isCompact_surface G)

/-- Two discs and a band from one to the other form a connected surface. -/
theorem isConnected_surface (G : BandGraph Bool Unit S) (h : ∀ b, G.ends () b = b) :
    IsConnected G.surface := by
  have hd : ∀ v, IsConnected (G.disc v '' closedBall 0 1) := fun v =>
    IsConnected.image ⟨nonempty_closedBall.2 zero_le_one, (convex_closedBall 0 1).isPreconnected⟩ _
      (G.continuousOn_disc v)
  have hb : IsConnected (G.band () '' (Icc 0 1 ×ˢ Icc (-1) 1)) :=
    ((isConnected_Icc zero_le_one).prod (isConnected_Icc (by norm_num))).image _
      (G.continuousOn_band ())
  have hm : ∀ v, (G.disc v '' closedBall 0 1 ∩ G.band () '' (Icc 0 1 ×ˢ Icc (-1) 1)).Nonempty :=
    fun v => ⟨_, by simpa [h] using G.band_end_mem () v 0 (by norm_num),
      mem_image_of_mem _ ⟨by cases v <;> simp, by norm_num⟩⟩
  have : G.surface = G.disc false '' closedBall 0 1 ∪
      (G.disc true '' closedBall 0 1 ∪ G.band () '' (Icc 0 1 ×ˢ Icc (-1) 1)) := by
    ext x
    simp [BandGraph.surface, or_assoc, Unique.exists_iff]
  rw [this]
  exact (hd false).union ((hm false).mono (inter_subset_inter_right _ subset_union_right))
    ((hd true).union (hm true) hb)

/-- A ribbon graph with one vertex and one edge, laid along a strip `F` that closes up after a turn
of length `2`, straight or with a twist. -/
noncomputable def ofStrip (F : ℝ × ℝ → S) (hF : Continuous F)
    (inj : ∀ p p', p.2 ∈ Icc (-1 : ℝ) 1 → p'.2 ∈ Icc (-1 : ℝ) 1 → F p = F p' →
      ∃ n : ℤ, p.1 = p'.1 + 2 * n ∧ (n = 0 → p.2 = p'.2))
    (closed : ∀ θ, ∀ s ∈ Icc (-1 : ℝ) 1, ∃ s' ∈ Icc (-1 : ℝ) 1, F (θ + 2, s) = F (θ, s')) :
    BandGraph Unit Unit S where
  finite_vertices := inferInstance
  finite_edges := inferInstance
  ends _ _ := ()
  disc _ p := F (p.1 / 2, p.2)
  band _ p := F (p.1 + 1 / 2, p.2)
  continuousOn_disc _ := by fun_prop
  continuousOn_band _ := by fun_prop
  disc_injective _ _ p hp p' hp' h := by
    rw [mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_le, abs_le] at hp hp'
    obtain ⟨n, h1, h2⟩ := inj (p.1 / 2, p.2) (p'.1 / 2, p'.2) hp.2 hp'.2 h
    dsimp only at h1 h2
    have hn : n = 0 := by
      have h3 : (n : ℝ) < 1 := by linarith [hp.1.2, hp'.1.1]
      have h4 : (-1 : ℝ) < n := by linarith [hp.1.1, hp'.1.2]
      have h3' : n < 1 := by exact_mod_cast h3
      have h4' : -1 < n := by exact_mod_cast h4
      omega
    subst hn
    exact ⟨rfl, Prod.ext (by simp at h1; linarith) (h2 rfl)⟩
  band_injective _ _ p hp p' hp' h := by
    obtain ⟨n, h1, h2⟩ := inj (p.1 + 1 / 2, p.2) (p'.1 + 1 / 2, p'.2) hp.2 hp'.2 h
    dsimp only at h1 h2
    have hn : n = 0 := by
      have h3 : (n : ℝ) < 1 := by linarith [hp.1.2, hp'.1.1]
      have h4 : (-1 : ℝ) < n := by linarith [hp.1.1, hp'.1.2]
      have h3' : n < 1 := by exact_mod_cast h3
      have h4' : -1 < n := by exact_mod_cast h4
      omega
    subst hn
    exact ⟨rfl, Prod.ext (by simp at h1; linarith) (h2 rfl)⟩
  band_end_mem _ b s hs := by
    cases b
    · exact ⟨(1, s), by simp [Prod.norm_def, abs_le, hs.1, hs.2], by simp⟩
    · obtain ⟨s', hs', h⟩ := closed (-1 / 2) s hs
      refine ⟨(-1, s'), by simp [Prod.norm_def, abs_le, hs'.1, hs'.2], ?_⟩
      simp only [if_true]
      rw [← h]
      norm_num
  attach _ _ p hp q hq h := by
    rw [mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_le, abs_le] at hq
    obtain ⟨n, h1, -⟩ := inj (p.1 + 1 / 2, p.2) (q.1 / 2, q.2) hp.2 hq.2 h
    dsimp only at h1
    have h3 : (n : ℝ) < 2 := by linarith [hp.1.2, hq.1.1]
    have h4 : (-1 : ℝ) < n := by linarith [hp.1.1, hq.1.2]
    have h3' : n < 2 := by exact_mod_cast h3
    have h4' : -1 < n := by exact_mod_cast h4
    have hq2 : |q.2| ≤ 1 := abs_le.2 hq.2
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · have hq1 : q.1 = 1 := by simp at h1; linarith [hp.1.1, hq.1.2]
      have hp1 : p.1 = 0 := by simp at h1; linarith
      exact ⟨Or.inl hp1, by simp [Prod.norm_def, hq1, hq2]⟩
    · have hq1 : q.1 = -1 := by simp at h1; linarith [hp.1.2, hq.1.1]
      have hp1 : p.1 = 1 := by simp at h1; linarith
      exact ⟨Or.inr hp1, by simp [Prod.norm_def, hq1, hq2]⟩

/-- The surface is the strip. -/
theorem surface_ofStrip (F : ℝ × ℝ → S) (hF : Continuous F) (inj closed) :
    (ofStrip F hF inj closed).surface = F '' (Icc (-1 / 2) (3 / 2) ×ˢ Icc (-1) 1) := by
  ext x
  simp only [BandGraph.surface, ofStrip, iUnion_const, mem_union, mem_image, mem_prod,
    mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff, Real.norm_eq_abs, abs_le, mem_Icc]
  constructor
  · rintro (⟨p, ⟨h1, h2⟩, rfl⟩ | ⟨p, ⟨h1, h2⟩, rfl⟩)
    · exact ⟨(p.1 / 2, p.2), ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, h2⟩, rfl⟩
    · exact ⟨(p.1 + 1 / 2, p.2), ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, h2⟩, rfl⟩
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
    rcases le_total p.1 (1 / 2) with h | h
    · exact Or.inl ⟨(2 * p.1, p.2), ⟨⟨by linarith [h1.1], by linarith⟩, h2⟩, by simp⟩
    · exact Or.inr ⟨(p.1 - 1 / 2, p.2), ⟨⟨by linarith, by linarith [h1.2]⟩, h2⟩, by simp⟩

/-- The point of the unit circle at the angle `π θ`. -/
noncomputable def turn (θ : ℝ) : ℂ := Complex.exp (Real.pi * θ * Complex.I)

theorem norm_turn (θ : ℝ) : ‖turn θ‖ = 1 := by
  rw [turn, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

theorem turn_add_two (θ : ℝ) : turn (θ + 2) = turn θ := by
  rw [turn, turn, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨1, by push_cast; ring⟩

theorem turn_add_one (θ : ℝ) : turn (θ + 1) = -turn θ := by
  rw [turn, turn, ← Complex.exp_add_pi_mul_I]
  push_cast
  ring_nf

theorem exists_of_turn_eq {θ θ' : ℝ} (h : turn θ = turn θ') : ∃ n : ℤ, θ = θ' + 2 * n := by
  rw [turn, turn, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  have h1 : (Real.pi * Complex.I : ℂ) * θ = Real.pi * Complex.I * (θ' + 2 * n) := by
    linear_combination hn
  have h2 := mul_left_cancel₀ (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero) h1
  exact_mod_cast h2

/-- Every point of the unit circle is met on the way round. -/
theorem exists_turn_eq {z : ℂ} (hz : ‖z‖ = 1) : ∃ θ ∈ Icc (-1 / 2 : ℝ) (3 / 2), turn θ = z := by
  have h : turn (z.arg / Real.pi) = z := by
    rw [turn]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z, hz]
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  have h1 : -1 < z.arg / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]; linarith [Complex.neg_pi_lt_arg z]
  have h2 : z.arg / Real.pi ≤ 1 := by
    rw [div_le_iff₀ Real.pi_pos]; linarith [Complex.arg_le_pi z]
  rcases le_total (-1 / 2) (z.arg / Real.pi) with h3 | h3
  · exact ⟨_, ⟨h3, by linarith⟩, h⟩
  · exact ⟨z.arg / Real.pi + 2, ⟨by linarith, by linarith⟩, by rw [turn_add_two, h]⟩

/-- The annulus is a ribbon graph with one vertex and one edge, a loop. -/
theorem exists_annulus : ∃ G : BandGraph Unit Unit ℂ, G.surface = {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} := by
  have hn : ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 →
      ‖(((3 + p.2) / 2 : ℝ) : ℂ) * turn p.1‖ = (3 + p.2) / 2 := fun p hp => by
    rw [norm_mul, norm_turn, mul_one, Complex.norm_real, Real.norm_of_nonneg]
    linarith [hp.1]
  refine ⟨ofStrip (fun p => (((3 + p.2) / 2 : ℝ) : ℂ) * turn p.1) (by unfold turn; fun_prop) ?_ ?_,
    ?_⟩
  · intro p p' hp hp' h
    have h2 : p.2 = p'.2 := by
      have := congrArg norm h
      simp only [hn p hp, hn p' hp'] at this
      linarith
    have h0 : (((3 + p'.2) / 2 : ℝ) : ℂ) ≠ 0 := by
      have : (3 + p'.2) / 2 ≠ 0 := by linarith [hp'.1]
      exact_mod_cast this
    simp only [h2] at h
    obtain ⟨n, hn⟩ := exists_of_turn_eq (mul_left_cancel₀ h0 h)
    exact ⟨n, hn, fun _ => h2⟩
  · exact fun θ s hs => ⟨s, hs, by simp only [turn_add_two]⟩
  · rw [surface_ofStrip]
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [mem_ofPred_eq, hn p hp.2]
      exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    · rintro ⟨h1, h2⟩
      have h0 : (‖z‖ : ℂ) ≠ 0 := by
        have : ‖z‖ ≠ 0 := by linarith
        exact_mod_cast this
      obtain ⟨θ, hθ, h⟩ := exists_turn_eq (z := z / ‖z‖) (by
        rw [norm_div, Complex.norm_real, norm_norm, div_self]; linarith)
      refine ⟨(θ, 2 * ‖z‖ - 3), ⟨hθ, by constructor <;> linarith⟩, ?_⟩
      simp only [h]
      push_cast
      field_simp
      ring

/-- The Möbius band is a ribbon graph with one vertex and one edge: the half-turned strip along the
unit circle, here in `ℂ × ℂ`. -/
theorem exists_mobius : ∃ G : BandGraph Unit Unit (ℂ × ℂ),
    G.surface = {z | ‖z.1‖ = 1 ∧ ‖z.2‖ ≤ 1 ∧ z.2 ^ 2 = (‖z.2‖ : ℂ) ^ 2 * z.1} := by
  have hsq : ∀ θ : ℝ, turn (θ / 2) ^ 2 = turn θ := fun θ => by
    rw [turn, turn, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have ht : ∀ θ, turn θ ≠ 0 := fun θ => by
    rw [← norm_ne_zero_iff, norm_turn]; exact one_ne_zero
  refine ⟨ofStrip (fun p => (turn p.1, p.2 * turn (p.1 / 2))) (by unfold turn; fun_prop) ?_ ?_, ?_⟩
  · intro p p' _ _ h
    rw [Prod.mk.injEq] at h
    obtain ⟨n, hn⟩ := exists_of_turn_eq h.1
    refine ⟨n, hn, ?_⟩
    rintro rfl
    have h1 : p.1 = p'.1 := by simpa using hn
    rw [h1] at h
    exact_mod_cast mul_right_cancel₀ (ht _) h.2
  · refine fun θ s hs => ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
    have : (θ + 2) / 2 = θ / 2 + 1 := by ring
    simp only [turn_add_two, this, turn_add_one]
    push_cast
    ring_nf
  · rw [surface_ofStrip]
    ext ⟨z, w⟩
    constructor
    · rintro ⟨p, hp, h⟩
      rw [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hw : ‖(p.2 : ℂ) * turn (p.1 / 2)‖ = |p.2| := by
        rw [norm_mul, norm_turn, mul_one, Complex.norm_real, Real.norm_eq_abs]
      refine ⟨norm_turn _, by rw [hw]; exact abs_le.2 hp.2, ?_⟩
      dsimp only
      rw [hw, mul_pow, hsq, ← Complex.ofReal_pow, ← Complex.ofReal_pow, sq_abs]
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨θ, hθ, rfl⟩ := exists_turn_eq h1
      dsimp only at h2 h3
      have h4 : w = ‖w‖ * turn (θ / 2) ∨ w = -(‖w‖ * turn (θ / 2)) := by
        rw [← sq_eq_sq_iff_eq_or_eq_neg, h3, mul_pow, hsq]
      rcases h4 with h | h
      · exact ⟨(θ, ‖w‖), ⟨hθ, by linarith [norm_nonneg w], h2⟩, by
          rw [Prod.mk.injEq]; exact ⟨rfl, h.symm⟩⟩
      · refine ⟨(θ, -‖w‖), ⟨hθ, by linarith, by linarith [norm_nonneg w]⟩, ?_⟩
        rw [Prod.mk.injEq]
        exact ⟨rfl, by push_cast; rw [neg_mul]; exact h.symm⟩

/-- The square is a closed disc. -/
theorem nonempty_square_homeomorph_disc :
    Nonempty (closedBall (0 : ℝ × ℝ) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  let L : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨h, -, h2, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (s := L '' closedBall 0 1) ((convex_closedBall _ _).linear_image L.toLinearMap)
    (by
      rw [← L.coe_toHomeomorph, ← L.toHomeomorph.image_interior]
      exact (nonempty_ball.2 one_pos).mono ball_subset_interior_closedBall |>.image _)
    ((isCompact_closedBall _ _).image L.continuous).isBounded
  rw [((isCompact_closedBall _ _).image L.continuous).isClosed.closure_eq] at h2
  exact ⟨(L.toHomeomorph.image _).trans ((h.image _).trans (Homeomorph.setCongr h2))⟩

/-- A smooth ribbon graph in a surface is a banded graph in it, if no vertex has more than three
half-edges. -/
theorem exists_stripGraph {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {nV nE : ℕ} (G : BandGraph (Fin nV) (Fin nE) F)
    (valence_le : ∀ v,
      (Finset.univ.filter fun h : Fin nE × Bool => G.ends h.1 h.2 = v).card ≤ 3)
    (smooth : ∀ e,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (G.band e) (Icc 0 1 ×ˢ Icc (-1) 1))
    (immersed : ∀ e, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (G.band e) (Icc 0 1 ×ˢ Icc (-1) 1) q)) :
    ∃ H : Skein.StripGraph F nV nE, H.ends = G.ends ∧ H.support = G.surface :=
  ⟨{  ends := G.ends
      disc := fun v => G.disc v '' closedBall 0 1
      strip := G.band
      valence_le := valence_le
      disc_homeomorph := fun v => by
        have : CompactSpace (closedBall (0 : ℝ × ℝ) 1) :=
          isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
        have hi : InjOn (G.disc v) (closedBall 0 1) := fun p hp p' hp' h =>
          (G.disc_injective v v p hp p' hp' h).2
        have hc : Continuous (Equiv.Set.imageOfInjOn (G.disc v) (closedBall 0 1) hi) :=
          (continuousOn_iff_continuous_domRestrict.1 (G.continuousOn_disc v)).subtype_mk _
        exact nonempty_square_homeomorph_disc.map fun h => hc.homeoOfEquivCompactToT2.symm.trans h
      disjoint_disc := fun v w hvw => by
        rw [Set.disjoint_left]
        rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', h⟩
        exact hvw (G.disc_injective v w p hp p' hp' h.symm).1
      contMDiffOn_strip := smooth
      mfderivWithin_strip_injective := immersed
      strip_injective := G.band_injective
      strip_inter_disc := band_inter_disc G }, rfl, rfl⟩

end Published2.BandGraphSanity
