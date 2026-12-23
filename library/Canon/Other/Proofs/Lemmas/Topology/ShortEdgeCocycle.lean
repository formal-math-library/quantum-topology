import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Subpath

/-!
# The cocycle of short edges

In a compact metric space with small simply connected neighbourhoods, nearby points span an edge
with a well defined class in the abelianised fundamental group. These classes add up on small
triangles, and along a finely divided loop they add up to the class of the loop.
-/

noncomputable section

open Metric Set Topology
open scoped unitInterval

namespace Canon

open Hurewicz

variable {X : Type} [MetricSpace X] [CompactSpace X] [PathConnectedSpace X]

/-- In a compact metric space with small simply connected open neighbourhoods there are a
distance and, for points closer than it, paths between them that are homotopic to every path
staying as close to its start and compose correctly on small triangles. -/
theorem exists_short_paths
    (h : ∀ x : X, ∀ O ∈ 𝓝 x, ∃ U ⊆ O, IsOpen U ∧ x ∈ U ∧ IsSimplyConnected U) :
    ∃ (η : ℝ) (q : ∀ a b : X, Path a b), 0 < η ∧
      (∀ a b c, dist a b < η → dist a c < η → dist b c < η →
        ((q a b).trans (q b c)).Homotopic (q a c)) ∧
      ∀ a b (r : Path a b), (∀ t, dist (r t) a < η) → r.Homotopic (q a b) := by
  classical
  choose U _ hU hxU hUsc using fun x => h x univ Filter.univ_mem
  obtain ⟨R, hR, hRU⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU
    fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
  choose V hVO hV hxV hVsc using fun x => h x (ball x (R / 8)) (ball_mem_nhds x (by linarith))
  obtain ⟨ζ, hζ, hζV⟩ := lebesgue_number_lemma_of_metric isCompact_univ hV
    fun x _ => mem_iUnion.2 ⟨x, hxV x⟩
  let η := min ζ (R / 2)
  have hshort : ∀ a b : X, dist a b < η → ∃ p : Path a b, ∀ t : I, dist (p t) a < R / 4 := by
    intro a b hab
    obtain ⟨x, hx⟩ := hζV a (mem_univ a)
    have hb : b ∈ V x := hx (by
      rw [mem_ball, dist_comm]
      exact hab.trans_le (min_le_left _ _))
    obtain ⟨p, hp⟩ := (hVsc x).isPathConnected.joinedIn a (hx (mem_ball_self hζ)) b hb
    refine ⟨p, fun t => ?_⟩
    have h1 : dist (p t) x < R / 8 := hVO x (hp t)
    have h2 : dist a x < R / 8 := hVO x (hx (mem_ball_self hζ))
    linarith [dist_triangle_right (p t) a x]
  let q : ∀ a b : X, Path a b := fun a b => if hab : dist a b < η then (hshort a b hab).choose
    else PathConnectedSpace.somePath a b
  have hq : ∀ a b, dist a b < η → ∀ t, dist (q a b t) a < R / 4 := fun a b hab => by
    simp only [q, dif_pos hab]
    exact (hshort a b hab).choose_spec
  have hball : ∀ {a b : X} (r r' : Path a b), (∀ t, dist (r t) a < R) → (∀ t, dist (r' t) a < R) →
      r.Homotopic r' := fun {a b} r r' hr hr' => by
    obtain ⟨x, hx⟩ := hRU a (mem_univ a)
    have := (hUsc x).simplyConnectedSpace
    let lift : ∀ (p : Path a b) (_ : ∀ t, dist (p t) a < R),
        Path (⟨a, hx (mem_ball_self hR)⟩ : U x) ⟨b, hx (p.target ▸ ‹∀ t, dist (p t) a < R› 1)⟩ :=
      fun p hp => ⟨⟨fun t => ⟨p t, hx (hp t)⟩, p.continuous.subtype_mk _⟩,
        Subtype.ext p.source, Subtype.ext p.target⟩
    exact (SimplyConnectedSpace.paths_homotopic (lift r hr) (lift r' hr')).map
      ⟨Subtype.val, continuous_subtype_val⟩
  have hηR : η ≤ R / 2 := min_le_right _ _
  refine ⟨η, q, lt_min hζ (by linarith), fun a b c hab hac hbc => ?_, fun a b r hr => ?_⟩
  · refine hball _ _ (fun t => ?_) fun t => (hq a c hac t).trans (by linarith)
    rw [Path.trans_apply]
    split_ifs
    · exact (hq a b hab _).trans (by linarith)
    · refine (dist_triangle _ b _).trans_lt ?_
      rw [dist_comm b a]
      exact (add_lt_add (hq b c hbc _) hab).trans_le (by linarith)
  · have hab : dist a b < η := by simpa [dist_comm] using hr 1
    exact hball _ _ (fun t => (hr t).trans_le (by linarith))
      fun t => (hq a b hab t).trans (by linarith)

/-- **The cocycle of short edges.** Classes of edges between nearby points that add up on small
triangles and, along every finely divided loop, to the class of the loop. -/
theorem exists_shortEdgeCocycle
    (h : ∀ x : X, ∀ O ∈ 𝓝 x, ∃ U ⊆ O, IsOpen U ∧ x ∈ U ∧ IsSimplyConnected U) (x₀ : X) :
    ∃ (η : ℝ) (s : X → X → AbelianizedFundamentalGroup X x₀), 0 < η ∧
      (∀ a b c, dist a b < η → dist a c < η → dist b c < η → s a b + s b c = s a c) ∧
      ∀ (P : Path x₀ x₀) (N : ℕ), 0 < N →
        (∀ j < N, ∀ t ∈ Icc ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N),
          dist (P.extend t) (P.extend ((j : ℝ) / N)) < η) →
        ∑ j ∈ Finset.range N, s (P.extend ((j : ℝ) / N)) (P.extend (((j + 1 : ℕ) : ℝ) / N)) =
          abelianizedClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk P)) := by
  obtain ⟨η, q, hη, htri, hnear⟩ := exists_short_paths h
  refine ⟨η, fun a b => closeUp x₀ (Path.Homotopic.Quotient.mk (q a b)), hη,
    fun a b c hab hac hbc => ?_, fun P N hN hP => ?_⟩
  · rw [← closeUp_trans, ← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq.2 (htri a b c hab hac hbc)]
  · let u : ℕ → I := fun j => projIcc 0 1 zero_le_one ((j : ℝ) / N)
    have key : ∀ k, k ≤ N → ∑ j ∈ Finset.range k,
        closeUp x₀ (Path.Homotopic.Quotient.mk (q (P (u j)) (P (u (j + 1))))) =
          closeUp x₀ (Path.Homotopic.Quotient.mk (P.subpath (u 0) (u k))) := fun k hk => by
      induction k with
      | zero =>
        have e := closeUp_trans x₀ (Path.Homotopic.Quotient.mk (Path.refl (P (u 0))))
          (Path.Homotopic.Quotient.mk (Path.refl (P (u 0))))
        rw [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans] at e
        rw [Path.subpath_self, Finset.sum_range_zero, Path.Homotopic.Quotient.mk_refl]
        exact (left_eq_add.1 e).symm
      | succ k ih =>
        rw [Finset.sum_range_succ, ih (by omega), ← Path.Homotopic.Quotient.eq.2
          ⟨Path.Homotopy.subpathTransSubpath P (u 0) (u k) (u (k + 1))⟩,
          Path.Homotopic.Quotient.mk_trans, closeUp_trans]
        congr 2
        refine (Path.Homotopic.Quotient.eq.2 (hnear _ _ _ fun t => ?_)).symm
        have hle : u k ≤ u (k + 1) := monotone_projIcc _ (by gcongr; omega)
        obtain ⟨v, hv, hvt⟩ := (Path.range_subpath_of_le P _ _ hle).subset ⟨t, rfl⟩
        rw [← hvt]
        have hk' : ((k + 1 : ℕ) : ℝ) / N ≤ 1 :=
          (div_le_one (by exact_mod_cast hN)).2 (by exact_mod_cast hk)
        have hk0 : ((k : ℝ) / N) ∈ Icc (0 : ℝ) 1 := ⟨by positivity,
          le_trans (by gcongr; omega) hk'⟩
        have hk1 : (((k + 1 : ℕ) : ℝ) / N) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, hk'⟩
        have e0 : (u k : ℝ) = (k : ℝ) / N := by simp [u, projIcc_of_mem _ hk0]
        have e1 : (u (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) / N := by
          simp only [u, projIcc_of_mem _ hk1]
        have := hP k hk v ⟨e0 ▸ hv.1, e1 ▸ hv.2⟩
        rwa [Path.extend_apply P v.2] at this
    have h0 : u 0 = 0 := by simp [u]
    have hN' : u N = 1 := by
      have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      simp [u, div_self hN0]
    refine (key N le_rfl).trans ?_
    rw [h0, hN', Path.subpath_zero_one, ← closeUp_loop x₀ (Path.Homotopic.Quotient.mk P)]
    congr 1
    · exact P.source
    · exact P.target
    · exact Path.Homotopic.hpath_hext fun t => by simp

end Canon
