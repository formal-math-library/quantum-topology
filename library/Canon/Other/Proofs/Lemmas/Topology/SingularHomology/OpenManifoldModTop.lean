import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.LocalGenerator
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ModTwo
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.OpenManifoldTop

/-!
# Top homology of non-compact manifolds modulo an integer

On a connected non-compact `n`-manifold, `n ≥ 2`, a chain of degree at least `n` whose boundary is
divisible by `p` is a boundary up to a multiple of `p`. In degree `n` this is local: near each
point one chain generates the local classes, freely, and chains that vanish modulo `p` on two
compact sets do so on their union.

## Main results

* `Canon.exists_eq_boundary_add_zsmul_of_noncompact`
* `Canon.eq_zero_of_zsmul_eq_zero_of_noncompact`
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

variable {M : Type} [TopologicalSpace M] {n : ℕ} {p : ℤ}

/-- The chains spanned by some of the simplices form a pure subgroup. -/
theorem mem_chainsOf_of_zsmul_mem {P : SingularSimplex M n → Prop} {c : singularChains M n}
    (hp : p ≠ 0) (h : p • c ∈ chainsOf P) : c ∈ chainsOf P := by
  classical
  let π : singularChains M n →+ singularChains M n :=
    evalChain fun σ ↦ if P σ then σ.toChain else 0
  have hfix : ∀ {d}, d ∈ chainsOf P → π d = d := fun hd ↦
    chainsOf_le (H := π.eqLocus (AddMonoidHom.id _)) (fun σ hσ ↦ by
      show π σ.toChain = σ.toChain
      simp only [π, evalChain_toChain, if_pos hσ]) hd
  have hmem : π c ∈ chainsOf P := by
    refine map_mem_of_mem_chainsOf (P := fun _ ↦ True) π (fun σ _ ↦ ?_)
      (by rw [chainsOf_true]; exact AddSubgroup.mem_top c)
    simp only [π, evalChain_toChain]
    split_ifs with hσ
    · exact toChain_mem_chainsOf hσ
    · exact zero_mem _
  have : NeZero p.natAbs := ⟨Int.natAbs_ne_zero.2 hp⟩
  have h0 : π c - c = 0 := eq_zero_of_nsmul_eq_zero (natAbs_nsmul_eq_zero.2 (by
    rw [zsmul_sub, ← map_zsmul, hfix h, sub_self]))
  rwa [sub_eq_zero.1 h0] at hmem

/-- The boundary of a small chain is small. -/
theorem singularBoundary_mem_smallChains {ι : Type*} {U : ι → Set M}
    {c : singularChains M (n + 1)} (hc : c ∈ smallChains U (n + 1)) :
    singularBoundary M n c ∈ smallChains U n := by
  refine map_mem_of_mem_chainsOf _ (fun σ ⟨i, hσ⟩ ↦ ?_) hc
  exact chainsWithin_le_smallChains U i
    (singularBoundary_mem_chainsWithin (toChain_mem_chainsOf hσ))

/-- A chain of positive degree is a cycle away from a set when a non-zero multiple is null
there. -/
theorem IsNullAway.isCycleAway_of_zsmul {A : Set M} {z : singularChains M (n + 1)} (hp : p ≠ 0)
    (h : IsNullAway A (p • z)) : IsCycleAway A z := by
  obtain ⟨a, ha⟩ := h
  have := singularBoundary_mem_chainsWithin ha
  rw [map_sub, singularBoundary_boundary, sub_zero, map_zsmul] at this
  exact mem_chainsOf_of_zsmul_mem hp this

/-- A chain that is null, up to a multiple of `p`, modulo the chains missing `A`. -/
def IsNullAwayMod (p : ℤ) (A : Set M) (z : singularChains M n) : Prop :=
  ∃ w : singularChains M n, IsNullAway A (z + p • w)

/-- Vanishing modulo `p` away from a set is inherited by its subsets. -/
theorem IsNullAwayMod.mono {A B : Set M} (h : A ⊆ B) {z : singularChains M n}
    (hz : IsNullAwayMod p B z) : IsNullAwayMod p A z :=
  hz.imp fun _ hw ↦ hw.mono h

variable [T2Space M] {m : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1 + 1))) M]

/-- Chains of the dimension that vanish modulo `p` on two compact sets do so on their union. -/
theorem IsNullAwayMod.union (hp : p ≠ 0) {A B : Set M} (hA : IsCompact A) (hB : IsCompact B)
    {z : singularChains M (m + 1 + 1)} (hzA : IsNullAwayMod p A z) (hzB : IsNullAwayMod p B z) :
    IsNullAwayMod p (A ∪ B) z := by
  obtain ⟨w, a, ha⟩ := hzA
  obtain ⟨w', b, hb⟩ := hzB
  let U : Bool → Set M := fun j ↦ cond j Aᶜ Bᶜ
  set u := w - w' with hu
  have hAB : IsCompact (A ∩ B) := hA.inter_right hB.isClosed
  have hex := isTopExact_of_isCompact_manifold (Nat.succ_ne_zero (m + 1)) hAB
  have hsmall : p • u - singularBoundary M (m + 1 + 1) (a - b) ∈ smallChains U (m + 1 + 1) := by
    rw [hu, map_sub, zsmul_sub, show p • w - p • w' -
      (singularBoundary M (m + 1 + 1) a - singularBoundary M (m + 1 + 1) b) =
      (z + p • w - singularBoundary M (m + 1 + 1) a) -
        (z + p • w' - singularBoundary M (m + 1 + 1) b) by abel]
    exact sub_mem (chainsWithin_le_smallChains (U := U) true ha)
      (chainsWithin_le_smallChains (U := U) false hb)
  have hW : smallChains U (m + 1 + 1) ≤ chainsWithin (A ∩ B)ᶜ (m + 1 + 1) :=
    chainsOf_le fun σ ⟨j, hj⟩ ↦ toChain_mem_chainsOf (hj.trans (by
      cases j <;> simp [U, compl_inter]))
  have hnull : IsNullAway (A ∩ B) (p • u) := ⟨a - b, hW hsmall⟩
  have hdu : singularBoundary M (m + 1) u ∈ smallChains U (m + 1) := by
    refine mem_chainsOf_of_zsmul_mem hp ?_
    have := singularBoundary_mem_smallChains hsmall
    rwa [map_sub, singularBoundary_boundary, sub_zero, map_zsmul] at this
  have hcyc : IsCycleAway (A ∩ B) u := hnull.isCycleAway_of_zsmul hp
  obtain ⟨f, hf⟩ := hex (m + 1 + 1) u le_rfl hcyc fun _ x hx ↦
    isNullAway_of_zsmul (m := m + 1) (hcyc.mono (singleton_subset_iff.2 hx)) hp
      (hnull.mono (singleton_subset_iff.2 hx))
  obtain ⟨g, hg⟩ := exists_sub_boundary_mem_smallChains (U := U) (W := (A ∩ B)ᶜ)
    (bool_isOpen hA.isClosed.isOpen_compl hB.isClosed.isOpen_compl)
    (fun x hx ↦ by
      rcases not_and_or.1 hx with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩)
    hf (by
      show singularBoundary M (m + 1) _ ∈ _
      rwa [map_sub, singularBoundary_boundary, sub_zero])
  obtain ⟨rA, hrA, rB, hrB, hr⟩ := mem_smallChains_pair hg
  set t := z + p • (w - rA) with ht
  set b' := b + p • (f + g) with hb'
  have hta : singularBoundary M (m + 1 + 1) a - t ∈ chainsWithin Aᶜ (m + 1 + 1) := by
    rw [ht, show singularBoundary M (m + 1 + 1) a - (z + p • (w - rA)) =
      -(z + p • w - singularBoundary M (m + 1 + 1) a) + p • rA by rw [zsmul_sub]; abel]
    exact add_mem (neg_mem ha) (zsmul_mem hrA p)
  have htb : singularBoundary M (m + 1 + 1) b' - t ∈ chainsWithin Bᶜ (m + 1 + 1) := by
    have hw : w - rA = w' + rB + (singularBoundary M (m + 1 + 1) f +
        singularBoundary M (m + 1 + 1) g) := by
      have hr' : rA + rB = w - w' - singularBoundary M (m + 1 + 1) f -
          singularBoundary M (m + 1 + 1) g := hr
      linear_combination (norm := abel) -hr'
    rw [ht, hb', hw, map_add, map_zsmul, map_add,
      show singularBoundary M (m + 1 + 1) b + p • (singularBoundary M (m + 1 + 1) f +
        singularBoundary M (m + 1 + 1) g) - (z + p • (w' + rB +
          (singularBoundary M (m + 1 + 1) f + singularBoundary M (m + 1 + 1) g))) =
      -(z + p • w' - singularBoundary M (m + 1 + 1) b) - p • rB by
        rw [zsmul_add (a := w' + rB), zsmul_add (a := w')]; abel]
    exact sub_mem (neg_mem hb) (zsmul_mem hrB p)
  have hab : IsCycleAway (A ∩ B) (a - b') := by
    rw [isCycleAway_succ, map_sub, ← sub_sub_sub_cancel_right _ _ t, compl_inter]
    exact sub_mem (chainsWithin_mono subset_union_left hta)
      (chainsWithin_mono subset_union_right htb)
  obtain ⟨c, hc, -, -⟩ := (hex (m + 1 + 1 + 1) (a - b') (by omega) hab
    fun e ↦ absurd e (by omega)).exists_glue hA.isClosed hB.isClosed hta htb
  exact ⟨w - rA, c, by rwa [← neg_sub, neg_mem_iff]⟩

/-- Near every point, a chain of the dimension with boundary divisible by `p` that vanishes
modulo `p` away from one point vanishes so away from a compact neighbourhood. -/
theorem exists_nhds_isNullAwayMod (hp : p ≠ 0) {z : singularChains M (m + 1 + 1)}
    {w : singularChains M (m + 1)} (hzw : singularBoundary M (m + 1) z = p • w) (x : M) :
    ∃ K ∈ 𝓝 x, IsCompact K ∧ ∀ y ∈ K, IsNullAwayMod p {y} z → IsNullAwayMod p K z := by
  let φ := chartAt (EuclideanSpace ℝ (Fin (m + 1 + 1))) x
  obtain ⟨W, hW, g, hg, hgen⟩ := exists_nhds_generator (m := m + 1) x
  obtain ⟨r, hrt, hKW, hK⟩ := exists_closedBall_subset_target φ (mem_chart_source _ x) hW
  set K := φ.symm '' Metric.closedBall (φ x) r with hKdef
  have hball := isCompact_closedBall (φ x) r
  refine ⟨K, hK, hball.image_of_continuousOn (φ.continuousOn_symm.mono hrt), fun y hy hnull ↦ ?_⟩
  have hKy : ({y} : Set M) ⊆ K := singleton_subset_iff.2 hy
  have hK_null : ∀ {i : ℕ} {v : singularChains M (i + 1)}, IsCycleAway K v → IsNullAway {y} v →
      IsNullAway K v := fun hv hvy ↦
    isNullAway_symm_image_of_singleton φ (convex_closedBall _ _) hball hrt hv hy hvy
  have hw : IsCycleAway K w := by
    refine mem_chainsOf_of_zsmul_mem hp ?_
    show p • singularBoundary M m w ∈ _
    rw [← map_zsmul, ← hzw, singularBoundary_boundary]
    exact zero_mem _
  obtain ⟨c, hc⟩ := hK_null hw
    (isNullAway_singleton_of_manifold (m := m + 1) (by omega) (hw.mono hKy))
  set z' := z - p • c with hz'
  have hzc : IsCycleAway K z' := by
    rw [isCycleAway_succ, hz', map_sub, map_zsmul, hzw, ← zsmul_sub]
    exact zsmul_mem hc p
  obtain ⟨w₀, hw₀⟩ := hnull
  set v := c + w₀ with hvdef
  have hzv : IsNullAway {y} (z' + p • v) := by
    rwa [hz', hvdef, zsmul_add, show z - p • c + (p • c + p • w₀) = z + p • w₀ by abel]
  obtain ⟨k, hk⟩ := hgen y (hKW hy) z' (hzc.mono hKy)
  have hv : IsCycleAway {y} v := by
    refine mem_chainsOf_of_zsmul_mem hp ?_
    show p • singularBoundary M (m + 1) v ∈ _
    obtain ⟨a, ha⟩ := hzv
    have e : singularBoundary M (m + 1) (z' + p • v) =
        singularBoundary M (m + 1) z' + p • singularBoundary M (m + 1) v := by
      rw [map_add, map_zsmul]
    rw [show p • singularBoundary M (m + 1) v =
      singularBoundary M (m + 1) (z' + p • v - singularBoundary M (m + 1 + 1) a) -
        singularBoundary M (m + 1) z' by
      rw [map_sub, singularBoundary_boundary, sub_zero, e, add_sub_cancel_left]]
    exact sub_mem (singularBoundary_mem_chainsWithin ha) (hzc.mono hKy)
  obtain ⟨l, hl⟩ := hgen y (hKW hy) v hv
  have hgK : IsCycleAway K g := hg.mono hKW
  have hkl : IsNullAway {y} ((k + p * l) • g) := by
    rw [show (k + p * l) • g = (z' + p • v) - (z' - k • g) - p • (v - l • g) by
      rw [add_zsmul, mul_zsmul, zsmul_sub]; abel]
    exact (hzv.sub hk).sub (hl.zsmul p)
  by_cases hgy : IsNullAway {y} g
  · have := hK_null hzc (by simpa using hk.add (hgy.zsmul k))
    refine ⟨-c, ?_⟩
    rwa [zsmul_neg, ← sub_eq_add_neg]
  · have h0 : k + p * l = 0 := by
      by_contra hne
      exact hgy (isNullAway_of_zsmul (m := m + 1) (hgK.mono hKy) hne hkl)
    have := hK_null (v := z' - k • g) (hzc.sub (hgK.zsmul k)) hk
    refine ⟨-c + l • g, ?_⟩
    rwa [show z + p • (-c + l • g) = z' - k • g by
      rw [hz', show k = -(p * l) by omega, zsmul_add, zsmul_neg, neg_zsmul, mul_zsmul]; abel]

/-- On a connected non-compact manifold of dimension at least two, a chain of degree at least the
dimension with boundary divisible by `p ≠ 0` is a boundary up to a multiple of `p`. -/
theorem exists_eq_boundary_add_zsmul_of_noncompact [PreconnectedSpace M] [NoncompactSpace M]
    (hp : p ≠ 0) {i : ℕ} (hi : m + 1 ≤ i) {z : singularChains M (i + 1)}
    {w : singularChains M i} (hzw : singularBoundary M i z = p • w) :
    ∃ a b, z = singularBoundary M (i + 1) a + p • b := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  rcases (Nat.succ_le_succ_iff.1 hi).lt_or_eq with hlt | rfl
  · have hw : singularBoundary M i w = 0 := by
      have h := congrArg (singularBoundary M i) hzw
      rw [singularBoundary_boundary, map_zsmul] at h
      have : NeZero p.natAbs := ⟨Int.natAbs_ne_zero.2 hp⟩
      exact eq_zero_of_nsmul_eq_zero (natAbs_nsmul_eq_zero.2 h.symm)
    obtain ⟨c, hc⟩ := exists_boundary_eq_of_noncompact (m := m + 1) (by omega) hw
    obtain ⟨a, ha⟩ := exists_boundary_eq_of_noncompact (m := m + 1) (i := i + 1) (by omega)
      (z := z - p • c) (by rw [map_sub, map_zsmul, hc, hzw, sub_self])
    exact ⟨a, c, by rw [ha, sub_add_cancel]⟩
  have : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (m + 1 + 1))) M
  obtain ⟨B, hB, hzU, y, hy⟩ := exists_isCompact_mem_interior z
  choose K hK hKc hKnull using fun x ↦ exists_nhds_isNullAwayMod (M := M) hp hzw x
  have hall : ∀ x, IsNullAwayMod p {x} z := by
    let S : Set M := {x | IsNullAwayMod p {x} z}
    have hprop : ∀ x, ∀ x' ∈ K x, ∀ x'' ∈ K x, x' ∈ S → x'' ∈ S := fun x x' h x'' h' hS ↦
      (hKnull x x' h hS).mono (singleton_subset_iff.2 h')
    have hS : IsClopen S := by
      constructor
      · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx ↦ ?_)
        exact mem_of_superset (hK x) fun x' hx' h ↦
          hx (hprop x x' hx' x (mem_of_mem_nhds (hK x)) h)
      · exact isOpen_iff_mem_nhds.2 fun x hx ↦ mem_of_superset (hK x) fun x' hx' ↦
          hprop x x (mem_of_mem_nhds (hK x)) x' hx' hx
    exact eq_univ_iff_forall.1
      (hS.eq_univ ⟨y, 0, by rw [zsmul_zero, add_zero]; exact isNullAway_of_mem hy⟩)
  obtain ⟨s, -, hs⟩ := hB.elim_nhds_subcover K fun x _ ↦ hK x
  have hBz : IsNullAwayMod p B z := by
    refine IsNullAwayMod.mono hs ?_
    clear hs
    classical
    induction s using Finset.induction with
    | empty => exact ⟨0, by simpa using isNullAway_empty _⟩
    | insert x s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (hKnull x x (mem_of_mem_nhds (hK x)) (hall x)).union hp (hKc x)
        (s.isCompact_biUnion fun x' _ ↦ hKc x') ih
  obtain ⟨w₀, a, ha⟩ := hBz
  let F := B \ interior B
  have hFc : Fᶜ = interior B ∪ Bᶜ := by
    show (B \ interior B)ᶜ = _
    rw [Set.sdiff_eq, compl_inter, compl_compl, union_comm]
  have hnull : IsNullAway F (p • w₀) := by
    refine ⟨a, ?_⟩
    rw [hFc, show p • w₀ - singularBoundary M (m + 1 + 1) a =
      (z + p • w₀ - singularBoundary M (m + 1 + 1) a) - z by abel]
    exact sub_mem (chainsWithin_mono subset_union_right ha)
      (chainsWithin_mono subset_union_left hzU)
  have hFy : ∀ x ∈ F, ({x} : Set M) ⊆ F := fun x hx ↦ singleton_subset_iff.2 hx
  have hw₀ : IsCycleAway F w₀ := hnull.isCycleAway_of_zsmul hp
  obtain ⟨f, hf⟩ := isTopExact_of_isCompact_manifold (Nat.succ_ne_zero (m + 1))
    (hB.diff isOpen_interior) (m + 1 + 1) w₀ le_rfl hw₀ fun _ x hx ↦
      isNullAway_of_zsmul (m := m + 1) (hw₀.mono (hFy x hx)) hp (hnull.mono (hFy x hx))
  rw [hFc] at hf
  obtain ⟨u, hu, v, hv, huv⟩ := exists_add_eq_of_mem_chainsWithin_union isOpen_interior
    hB.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset) hf
  have hzu : IsNullAway B (z + p • u) := by
    refine ⟨a - p • f, ?_⟩
    rw [map_sub, map_zsmul, show u = w₀ - singularBoundary M (m + 1 + 1) f - v from
      eq_sub_of_add_eq huv, zsmul_sub, zsmul_sub]
    convert sub_mem ha (zsmul_mem hv p) using 1
    abel
  obtain ⟨a', ha'⟩ := exists_boundary_eq_of_mem_interior (m := m + 1) (i := m + 1 + 1) le_rfl hB
    (add_mem hzU (zsmul_mem hu p)) hzu
  exact ⟨a', -u, by rw [ha', zsmul_neg, add_neg_cancel_right]⟩

/-- The homology of a connected non-compact manifold of dimension `n ≥ 2` has no torsion from the
degree `n - 1` on. -/
theorem eq_zero_of_zsmul_eq_zero_of_noncompact [PreconnectedSpace M] [NoncompactSpace M] {i : ℕ}
    (hi : m ≤ i) (hp : p ≠ 0) {x : singularHomology (i + 1) M} (h : p • x = 0) : x = 0 := by
  obtain ⟨z, rfl⟩ := cycleClass_surjective (X := M) (n := i) x
  rw [← map_zsmul] at h
  obtain ⟨w, hw⟩ := (cycleClass_eq_zero_iff (p • z)).1 h
  obtain ⟨a, b, hab⟩ := exists_eq_boundary_add_zsmul_of_noncompact (m := m) hp (i := i + 1)
    (by omega) (z := w) (w := z.1) (by rw [hw]; rfl)
  refine (cycleClass_eq_zero_iff z).2 ⟨b, ?_⟩
  have hpz := congrArg (singularBoundary M (i + 1)) hab
  rw [hw, map_add, singularBoundary_boundary, zero_add, map_zsmul] at hpz
  have : NeZero p.natAbs := ⟨Int.natAbs_ne_zero.2 hp⟩
  have h0 : p • (z.1 - singularBoundary M (i + 1) b) = 0 := by
    rw [zsmul_sub, ← hpz, AddSubgroup.coe_zsmul, sub_self]
  exact (sub_eq_zero.1 (eq_zero_of_nsmul_eq_zero (natAbs_nsmul_eq_zero.2 h0))).symm

end Canon

end
