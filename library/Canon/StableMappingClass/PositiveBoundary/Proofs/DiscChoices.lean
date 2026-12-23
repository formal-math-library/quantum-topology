import Canon.StableMappingClass.PositiveBoundary.Proofs.Superlevel
import Mathlib.Topology.UrysohnsLemma

/-!
# Levels and anchors of discs in a family

Over a compact space of parameters finitely many levels, each regular and allowed around a compact
set of parameters, cover the parameters.  Between any two of them finitely many open sets of the
space cover the nearby slabs, in each of which the upper parts are connected and reach above the
lower level: a disc centred in each of them meets every component above the lower level which does
not reach the higher one.

## Main results

* `StableMappingClass.PositiveBoundary.exists_levels`
* `StableMappingClass.PositiveBoundary.IsProperFamily.exists_anchors`
-/

open Set Filter Canon.Bordism CobordismProgram
open scoped Topology

noncomputable section

namespace StableMappingClass.PositiveBoundary

variable {P : Type} [TopologicalSpace P] [CompactSpace P] [T2Space P]

/-- Finitely many levels cover compact parameters, when some level is allowed at each. -/
theorem exists_levels {G : Set (P × ℝ)} (hG : IsOpen G) (hne : ∀ z, ∃ w, (z, w) ∈ G) :
    ∃ (κ : Type) (_ : Fintype κ) (w : κ → ℝ) (K : κ → Set P) (ε : ℝ), 0 < ε ∧
      (∀ k, IsCompact (K k)) ∧ (∀ z, ∃ k, z ∈ interior (K k)) ∧
        ∀ k, ∀ s ∈ K k, ∀ b ∈ Icc (w k - ε) (w k + ε), (s, b) ∈ G := by
  choose w hw using hne
  have hbox : ∀ z, ∃ (C : Set P) (ε : ℝ), IsCompact C ∧ C ∈ 𝓝 z ∧ 0 < ε ∧
      ∀ s ∈ C, ∀ b ∈ Icc (w z - ε) (w z + ε), (s, b) ∈ G := fun z => by
    obtain ⟨N, hN, V, hV, hNV⟩ := mem_nhds_prod_iff.1 (hG.mem_nhds (hw z))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
    obtain ⟨C, hC, hCN, hCc⟩ := local_compact_nhds hN
    refine ⟨C, ε / 2, hCc, hC, half_pos hε, fun s hs b hb => hNV ⟨hCN hs, hball ?_⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hb.1, hb.2]
  choose C ε hCc hCz hε hCG using hbox
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun z => interior (C z))
    (fun _ => isOpen_interior) fun z _ =>
      mem_iUnion.2 ⟨z, mem_interior_iff_mem_nhds.2 (hCz z)⟩
  obtain ⟨η, hη, hηt⟩ : ∃ η > 0, ∀ z ∈ t, η ≤ ε z := by
    have h : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ z ∈ t, η ≤ ε z :=
      (eventually_all_finset t).2 fun z _ => nhdsWithin_le_nhds (Iic_mem_nhds (hε z))
    obtain ⟨η, h₁, h₂⟩ := (h.and eventually_mem_nhdsWithin).exists
    exact ⟨η, h₂, h₁⟩
  refine ⟨t, inferInstance, fun z => w z, fun z => C z, η, hη, fun k => hCc _, fun z => ?_,
    fun k s hs b hb => hCG k s hs b ⟨by linarith [hb.1, hηt k k.2], by linarith [hb.2, hηt k k.2]⟩⟩
  obtain ⟨k, hk, hz⟩ := mem_iUnion₂.1 (ht (mem_univ z))
  exact ⟨⟨k, hk⟩, hz⟩

namespace IsProperFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ}
  {S : Set (E × P)} {τ : E →L[ℝ] ℝ}

/-- Near a parameter, finitely many connected upper parts cover the slab between two levels. -/
theorem exists_anchors_at (h : IsProperFamily d S τ) {z : P} {a₀ b₀ : ℝ}
    (hreg : IsRegularHeight S τ z a₀) :
    ∃ (t : Finset E) (W : E → Set E) (C : Set P) (ε : ℝ), (∀ e, IsOpen (W e)) ∧ IsCompact C ∧
      C ∈ 𝓝 z ∧ 0 < ε ∧
      (∀ e ∈ t, ∀ s ∈ C, ∀ a ∈ Icc (a₀ - ε) (a₀ + ε), ∀ x ∈ W e, ∀ y ∈ W e,
        x ∈ upper S τ s a → y ∈ upper S τ s a →
          y ∈ connectedComponentIn (upper S τ s a) x) ∧
      (∀ e ∈ t, ∀ s ∈ C, ∃ x ∈ W e, (x, s) ∈ S ∧ a₀ < τ x) ∧
      ∀ s ∈ C, ∀ a ∈ Icc (a₀ - ε) (a₀ + ε), ∀ b ∈ Icc (b₀ - ε) (b₀ + ε),
        ∀ x ∈ slab (member S s) τ a b, ∃ e ∈ t, x ∈ W e := by
  have hloc : ∀ e ∈ slab (member S z) τ a₀ b₀, ∃ W : Set E, IsOpen W ∧ e ∈ W ∧
      ∀ᶠ q : P × ℝ in 𝓝 (z, a₀), (∃ x ∈ W, (x, q.1) ∈ S ∧ q.2 < τ x) ∧
        ∀ x ∈ W, ∀ y ∈ W, x ∈ upper S τ q.1 q.2 → y ∈ upper S τ q.1 q.2 →
          y ∈ connectedComponentIn (upper S τ q.1 q.2) x := fun e he => by
    have hr := he.2.1.lt_or_eq.imp id fun heq => hreg e he.1 heq.symm
    obtain ⟨W, hW, -, N, hN, hl⟩ :=
      exists_local_superlevel h.isSubmanifold he.1 he.2.1 hr univ_mem
    obtain ⟨W', -, hW'W, N', hN', hl'⟩ :=
      exists_local_superlevel h.isSubmanifold he.1 he.2.1 hr (interior_mem_nhds.2 hW)
    refine ⟨interior W, isOpen_interior, mem_interior_iff_mem_nhds.2 hW,
      mem_of_superset (Filter.inter_mem hN hN') fun q hq => ⟨?_, fun x hx y hy =>
        (hl q hq.1).2 x (interior_subset hx) y (interior_subset hy)⟩⟩
    obtain ⟨x, hx, hxS⟩ := (hl' q hq.2).1
    exact ⟨x, hW'W hx, hxS⟩
  classical
  have hloc' : ∀ e, ∃ W : Set E, IsOpen W ∧ (e ∈ slab (member S z) τ a₀ b₀ → e ∈ W ∧
      ∀ᶠ q : P × ℝ in 𝓝 (z, a₀), (∃ x ∈ W, (x, q.1) ∈ S ∧ q.2 < τ x) ∧
        ∀ x ∈ W, ∀ y ∈ W, x ∈ upper S τ q.1 q.2 → y ∈ upper S τ q.1 q.2 →
          y ∈ connectedComponentIn (upper S τ q.1 q.2) x) := fun e => by
    by_cases he : e ∈ slab (member S z) τ a₀ b₀
    · obtain ⟨W, hW⟩ := hloc e he
      exact ⟨W, hW.1, fun _ => hW.2⟩
    · exact ⟨univ, isOpen_univ, fun he' => absurd he' he⟩
  choose W hWo hW using hloc'
  obtain ⟨t, hts, ht⟩ := (h.isCompact_slab z a₀ b₀).elim_nhds_subcover W
    fun e he => (hWo e).mem_nhds (hW e he).1
  have hcov := h.eventually_forall_slab (s₀ := z) (a₀ := a₀) (b₀ := b₀)
    (G := fun x _ => ∃ e ∈ t, x ∈ W e) fun e he => by
      obtain ⟨e', he', hee'⟩ := mem_iUnion₂.1 (ht he)
      exact ((hWo e').preimage continuous_fst).eventually_mem hee' |>.mono
        fun x hx _ => ⟨e', he', hx⟩
  have hall : ∀ᶠ q : P × ℝ in 𝓝 (z, a₀), ∀ e ∈ t, (∃ x ∈ W e, (x, q.1) ∈ S ∧ q.2 < τ x) ∧
      ∀ x ∈ W e, ∀ y ∈ W e, x ∈ upper S τ q.1 q.2 → y ∈ upper S τ q.1 q.2 →
        y ∈ connectedComponentIn (upper S τ q.1 q.2) x :=
    (eventually_all_finset t).2 fun e he => (hW e (hts e he)).2
  obtain ⟨N, hN, I, hI, hNI⟩ := mem_nhds_prod_iff.1 hall
  obtain ⟨N', hN', J, hJ, hNJ⟩ := mem_nhds_prod_iff.1 hcov
  obtain ⟨I', hI', J', hJ', hIJ⟩ := mem_nhds_prod_iff.1 hJ
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hI hI')
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.mem_nhds_iff.1 hJ'
  obtain ⟨C, hC, hCN, hCc⟩ := local_compact_nhds (Filter.inter_mem hN hN')
  have hin : ∀ {c u ρ : ℝ}, u ∈ Icc (c - min ε₁ ε₂ / 2) (c + min ε₁ ε₂ / 2) → min ε₁ ε₂ ≤ ρ →
      u ∈ Metric.ball c ρ := fun hu hρ => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2, lt_min hε₁ hε₂]
  refine ⟨t, W, C, min ε₁ ε₂ / 2, hWo, hCc, hC, half_pos (lt_min hε₁ hε₂),
    fun e he s hs a ha => (hNI (show (s, a) ∈ N ×ˢ I from
      ⟨(hCN hs).1, (hb₁ (hin ha (min_le_left _ _))).1⟩) e he).2,
    fun e he s hs => ?_, fun s hs a ha b hb x hx => ?_⟩
  · exact (hNI (show (s, a₀) ∈ N ×ˢ I from ⟨(hCN hs).1, mem_of_mem_nhds hI⟩) e he).1
  · exact hNJ (show (s, a, b) ∈ N' ×ˢ J from ⟨(hCN hs).2, hIJ (show (a, b) ∈ I' ×ˢ J' from
      ⟨(hb₁ (hin ha (min_le_left _ _))).2, hb₂ (hin hb (min_le_right _ _))⟩)⟩) x hx

/-- **Anchors.**  Finitely many open sets with connected upper parts cover all the slabs between
levels near the chosen ones. -/
theorem exists_anchors (h : IsProperFamily d S τ) {κ : Type} [Fintype κ] (w : κ → ℝ)
    (K : κ → Set P) (hK : ∀ k, IsCompact (K k))
    (hreg : ∀ k, ∀ s ∈ K k, IsRegularHeight S τ s (w k)) :
    ∃ (α : Type) (_ : Fintype α) (lev : α → κ) (C : α → Set P) (W : α → Set E) (ε : ℝ), 0 < ε ∧
      (∀ a, IsCompact (C a)) ∧ (∀ a, IsOpen (W a)) ∧
      (∀ x, ∀ s ∈ C x, ∀ a ∈ Icc (w (lev x) - ε) (w (lev x) + ε), ∀ e ∈ W x, ∀ e' ∈ W x,
        e ∈ upper S τ s a → e' ∈ upper S τ s a →
          e' ∈ connectedComponentIn (upper S τ s a) e) ∧
      (∀ x, ∀ s ∈ C x, ∃ e ∈ W x, (e, s) ∈ S ∧ w (lev x) < τ e) ∧
      ∀ i j, ∀ s ∈ K i ∩ K j, ∀ a ∈ Icc (w i - ε) (w i + ε), ∀ b ∈ Icc (w j - ε) (w j + ε),
        ∀ e ∈ slab (member S s) τ a b, ∃ x, lev x = i ∧ s ∈ C x ∧ e ∈ W x := by
  classical
  have hat : ∀ (p : κ × κ) (z : P), ∃ (t : Finset E) (W : E → Set E) (C : Set P) (ε : ℝ),
      (∀ e, IsOpen (W e)) ∧ IsCompact C ∧ 0 < ε ∧ (z ∈ K p.1 ∩ K p.2 → C ∈ 𝓝 z) ∧
      (∀ e ∈ t, ∀ s ∈ C, ∀ a ∈ Icc (w p.1 - ε) (w p.1 + ε), ∀ x ∈ W e, ∀ y ∈ W e,
        x ∈ upper S τ s a → y ∈ upper S τ s a → y ∈ connectedComponentIn (upper S τ s a) x) ∧
      (∀ e ∈ t, ∀ s ∈ C, ∃ x ∈ W e, (x, s) ∈ S ∧ w p.1 < τ x) ∧
      ∀ s ∈ C, ∀ a ∈ Icc (w p.1 - ε) (w p.1 + ε), ∀ b ∈ Icc (w p.2 - ε) (w p.2 + ε),
        ∀ x ∈ slab (member S s) τ a b, ∃ e ∈ t, x ∈ W e := fun p z => by
    by_cases hz : z ∈ K p.1 ∩ K p.2
    · obtain ⟨t, W, C, ε, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
        h.exists_anchors_at (b₀ := w p.2) (hreg p.1 z hz.1)
      exact ⟨t, W, C, ε, h₁, h₂, h₄, fun _ => h₃, h₅, h₆, h₇⟩
    · exact ⟨∅, fun _ => univ, ∅, 1, fun _ => isOpen_univ, isCompact_empty, one_pos,
        fun hz' => absurd hz' hz, fun e he => absurd he (Finset.notMem_empty e),
        fun e he => absurd he (Finset.notMem_empty e), fun s hs => absurd hs (notMem_empty s)⟩
  choose t W C ε hWo hCc hε hCz hconn hpt hcov using hat
  have hsub : ∀ p : κ × κ, ∃ F : Finset P, K p.1 ∩ K p.2 ⊆ ⋃ z ∈ F, C p z := fun p => by
    obtain ⟨F, -, hF⟩ := ((hK p.1).inter_right (hK p.2).isClosed).elim_nhds_subcover (C p) (hCz p)
    exact ⟨F, hF⟩
  choose F hF using hsub
  let α := Σ p : κ × κ, Σ z : F p, t p z
  obtain ⟨η, hη, hηle⟩ : ∃ η > 0, ∀ p, ∀ z ∈ F p, η ≤ ε p z := by
    have h' : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ p, ∀ z ∈ F p, η ≤ ε p z := eventually_all.2 fun p =>
      (eventually_all_finset (F p)).2 fun z _ => nhdsWithin_le_nhds (Iic_mem_nhds (hε p z))
    obtain ⟨η, h₁, h₂⟩ := (h'.and eventually_mem_nhdsWithin).exists
    exact ⟨η, h₂, h₁⟩
  refine ⟨α, inferInstance, fun x => x.1.1, fun x => C x.1 x.2.1, fun x => W x.1 x.2.1 x.2.2, η, hη,
    fun x => hCc _ _, fun x => hWo _ _ _, fun x s hs a ha => hconn _ _ _ x.2.2.2 s hs a ?_,
    fun x s hs => hpt _ _ _ x.2.2.2 s hs, fun i j s hs a ha b hb e he => ?_⟩
  · have := hηle x.1 x.2.1 x.2.1.2
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  · obtain ⟨z, hz, hsz⟩ := mem_iUnion₂.1 (hF (i, j) hs)
    have := hηle (i, j) z hz
    obtain ⟨e', he', hee'⟩ := hcov (i, j) z s hsz a ⟨by linarith [ha.1], by linarith [ha.2]⟩ b
      ⟨by linarith [hb.1], by linarith [hb.2]⟩ e he
    exact ⟨⟨(i, j), ⟨z, hz⟩, ⟨e', he'⟩⟩, rfl, hsz, hee'⟩

end IsProperFamily

end StableMappingClass.PositiveBoundary
