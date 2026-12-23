import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PlanarRegion
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Mul

/-!
# The planar regions are connected

The disc with round holes is connected by paths.
-/

noncomputable section

open Set Metric
open scoped Manifold Topology

namespace Canon.BHMVPlanar

variable {g : ℕ}

/-- The region is connected by paths. -/
theorem isPathConnected_planarRegion (g : ℕ) :
    IsPathConnected (planarRegion g : Set (ℝ × ℝ)) := by
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  have hhole : ∀ i : Fin g, 3 ≤ 3 * ((i : ℝ) + 1) ∧ 3 * ((i : ℝ) + 1) ≤ 3 * g := fun i => by
    have : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
    constructor <;> nlinarith [(i : ℕ).cast_nonneg (α := ℝ)]
  have hdisc : Convex ℝ {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < (3 * g + 2 : ℝ) ^ 2} := by
    have h : ConvexOn ℝ univ fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2 :=
      ((even_two.convexOn_pow (𝕜 := ℝ)).comp_linearMap (LinearMap.fst ℝ ℝ ℝ)).add
        ((even_two.convexOn_pow (𝕜 := ℝ)).comp_linearMap (LinearMap.snd ℝ ℝ ℝ))
    simpa using h.convex_lt ((3 * g + 2 : ℝ) ^ 2)
  -- five convex parts of the region
  have hseg : ∀ S : Set (ℝ × ℝ), Convex ℝ S →
      (∀ q ∈ S, ∀ i : Fin g, 1 < (q.1 - 3 * ((i : ℝ) + 1)) ^ 2 + q.2 ^ 2) →
      ∀ a ∈ S, a.1 ^ 2 + a.2 ^ 2 < (3 * g + 2 : ℝ) ^ 2 →
      ∀ b ∈ S, b.1 ^ 2 + b.2 ^ 2 < (3 * g + 2 : ℝ) ^ 2 →
        JoinedIn (planarRegion g : Set (ℝ × ℝ)) a b := fun S hS hout a ha ha' b hb hb' =>
    JoinedIn.of_segment_subset fun q hq => mem_planarRegion.2
      ⟨hdisc.segment_subset ha' hb' hq, hout q (hS.segment_subset ha hb hq)⟩
  have hA := hseg {q | q.1 < 2} (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear 2)
    fun q (hq : q.1 < 2) i => by nlinarith [(hhole i).1, sq_nonneg q.2]
  have hB := hseg {q | 3 * (g : ℝ) + 1 < q.1}
    (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear _)
    fun q (hq : 3 * (g : ℝ) + 1 < q.1) i => by nlinarith [(hhole i).2, sq_nonneg q.2]
  have hU := hseg {q | 1 < q.2} (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear 1)
    fun q (hq : 1 < q.2) i => by nlinarith [sq_nonneg (q.1 - 3 * ((i : ℝ) + 1))]
  have hD := hseg {q | q.2 < -1} (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear (-1))
    fun q (hq : q.2 < -1) i => by nlinarith [sq_nonneg (q.1 - 3 * ((i : ℝ) + 1))]
  refine ⟨(0, 0), mem_planarRegion.2 ⟨by simp; positivity, fun i => by
    nlinarith [(hhole i).1]⟩, fun {q} hq => ?_⟩
  obtain ⟨hqR, hqh⟩ := mem_planarRegion.1 hq
  have htop : JoinedIn (planarRegion g : Set (ℝ × ℝ)) (0, 0) (0, 5 / 4) ∧
      JoinedIn (planarRegion g : Set (ℝ × ℝ)) (0, 0) (0, -(5 / 4)) :=
    ⟨hA _ (by norm_num) (by norm_num; positivity) _ (by norm_num) (by norm_num; nlinarith),
      hA _ (by norm_num) (by norm_num; positivity) _ (by norm_num) (by norm_num; nlinarith)⟩
  rcases lt_or_ge q.1 2 with h1 | h1
  · exact hA _ (by norm_num) (by norm_num; positivity) _ h1 hqR
  rcases lt_or_ge (3 * (g : ℝ) + 1) q.1 with h2 | h2
  · exact (htop.1.trans (hU (0, 5 / 4) (by norm_num) (by norm_num; nlinarith)
      (3 * (g : ℝ) + 5 / 4, 5 / 4) (by norm_num) (by norm_num; nlinarith))).trans
      (hB _ (by norm_num) (by norm_num; nlinarith) _ h2 hqR)
  have hx : q.1 ^ 2 + (5 / 4 : ℝ) ^ 2 < (3 * g + 2 : ℝ) ^ 2 := by nlinarith
  rcases le_or_gt 0 q.2 with hy | hy
  · refine htop.1.trans ?_
    rcases lt_or_ge 1 q.2 with h | h
    · exact hU _ (by norm_num) (by norm_num; nlinarith) _ h hqR
    refine (hU _ (by norm_num) (by norm_num; nlinarith) (q.1, 5 / 4) (by norm_num) hx).trans
      (JoinedIn.of_segment_subset fun p hp => mem_planarRegion.2
        ⟨hdisc.segment_subset hx hqR hp, fun i => ?_⟩)
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
    have hi := hqh i
    simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    rw [show a * q.1 + b * q.1 = q.1 by rw [← add_mul, hab, one_mul]]
    have : q.2 ≤ a * (5 / 4) + b * q.2 := by
      rw [show b = 1 - a by linarith]
      nlinarith
    nlinarith
  · refine htop.2.trans ?_
    rcases lt_or_ge q.2 (-1) with h | h
    · exact hD _ (by norm_num) (by norm_num; nlinarith) _ h hqR
    refine (hD _ (by norm_num) (by norm_num; nlinarith) (q.1, -(5 / 4)) (by norm_num)
      (by simpa using hx)).trans (JoinedIn.of_segment_subset fun p hp => mem_planarRegion.2
        ⟨hdisc.segment_subset (by simpa using hx) hqR hp, fun i => ?_⟩)
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
    have hi := hqh i
    simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    rw [show a * q.1 + b * q.1 = q.1 by rw [← add_mul, hab, one_mul]]
    have : a * -(5 / 4) + b * q.2 ≤ q.2 := by
      rw [show b = 1 - a by linarith]
      nlinarith
    nlinarith

instance pathConnectedSpace_planarRegion : PathConnectedSpace (planarRegion g) :=
  isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_planarRegion g)

end Canon.BHMVPlanar
