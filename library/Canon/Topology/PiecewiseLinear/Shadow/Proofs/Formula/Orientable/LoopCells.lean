/-
The region inside a loop cut into convex cells along the projection of a diagram.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.LoopSpace

/-!
# Cells of the region inside a loop

The lines of the segments of a diagram and of the sides of the region cut the region into convex
cells; no segment of the diagram meets the interior of one.

* `HandleCalculus.Shadow.planeCross_nonpos_of_disjoint_interior`: two convex sets with a common
  segment and disjoint interiors lie on its two sides.
* `HandleCalculus.Shadow.IsLoopDiagram.exists_plateCells`: the cells.
-/

noncomputable section

open Set Topology
open Canon.Link (planeCross)
open Geometry.SimplicialComplex (IsCompactPolyhedron)

namespace HandleCalculus.Shadow

/-- If two convex sets of the plane share a segment, the interior of one misses the other and the
first is on the left of the segment, the second is on the right. -/
theorem planeCross_nonpos_of_disjoint_interior {C D : Set (ℝ × ℝ)} (hC : Convex ℝ C)
    (hD : Convex ℝ D) (hint : (interior C).Nonempty) (hdis : Disjoint (interior C) D)
    {u v : ℝ × ℝ} (huv : u ≠ v) (hu : u ∈ C) (hv : v ∈ C) (hu' : u ∈ D) (hv' : v ∈ D)
    (hleft : ∀ z ∈ C, 0 ≤ planeCross (v - u) (z - u)) {z : ℝ × ℝ} (hz : z ∈ D) :
    planeCross (v - u) (z - u) ≤ 0 := by
  by_contra! hpos
  obtain ⟨o, ho, hol⟩ := exists_notMem_planeLine isOpen_interior hint huv
  set m := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
  set co := planeCross (v - u) (o - m)
  set cz := planeCross (v - u) (z - m)
  have e : ∀ w, planeCross (v - u) (w - m) = planeCross (v - u) (w - u) := fun w => by
    simp [m, planeCross]
    ring
  have hco : 0 < co := by
    rw [show co = _ from e o]
    exact (hleft o (interior_subset ho)).lt_of_ne' hol
  have hcz : 0 < cz := by rwa [show cz = _ from e z]
  set α := planeCross (z - m) (o - m) / co
  set β := cz / co
  have hβ : 0 < β := div_pos hcz hco
  have hzm : z - m = α • (v - u) + β • (o - m) := by
    have key : co • (z - m) = planeCross (z - m) (o - m) • (v - u) + cz • (o - m) := by
      refine Prod.ext ?_ ?_ <;> simp [co, cz, planeCross] <;> ring
    rw [← inv_smul_smul₀ hco.ne' (z - m), key, smul_add, smul_smul, smul_smul]
    simp only [α, β, div_eq_inv_mul]
  set ε : ℝ := 1 / (4 * (1 + |α| + β))
  have hε : 0 < ε := by positivity
  have hεe : ε * (4 * (1 + |α| + β)) = 1 := by
    simp only [ε]
    field_simp
  have h1 : ε ≤ 1 := by nlinarith [abs_nonneg α, mul_pos hε hβ]
  have h2 : ε * β ≤ 1 / 4 := by nlinarith [mul_nonneg hε.le (abs_nonneg α)]
  set s : ℝ := 1 / 2 + ε * α / (1 - ε * β)
  have hs : s ∈ Icc (0 : ℝ) 1 := by
    have h3 : |ε * α / (1 - ε * β)| ≤ 1 / 2 := by
      rw [abs_div, abs_mul, abs_of_pos hε, abs_of_pos (show 0 < 1 - ε * β by linarith),
        div_le_iff₀ (by linarith)]
      nlinarith [mul_pos hε hβ]
    obtain ⟨h4, h5⟩ := abs_le.1 h3
    exact ⟨by simp only [s]; linarith, by simp only [s]; linarith⟩
  have hmD : m ∈ D := hD hu' hv' (by norm_num) (by norm_num) (by norm_num)
  have hin : m + ε • (z - m) ∈ D := hD.add_smul_sub_mem hmD hz ⟨hε.le, h1⟩
  refine Set.disjoint_left.1 hdis ?_ hin
  have hseg : u + s • (v - u) ∈ C := hC.add_smul_sub_mem hu hv hs
  have hcombo := hC.combo_interior_self_mem_interior ho hseg (mul_pos hε hβ)
    (show (0 : ℝ) ≤ 1 - ε * β by linarith) (by ring)
  convert hcombo using 1
  have hs' : (1 - ε * β) * s = (1 - ε * β) / 2 + ε * α := by
    simp only [s]
    field_simp [show (1 - ε * β) ≠ 0 by linarith]
  rw [hzm, smul_add (1 - ε * β), smul_smul (1 - ε * β), hs']
  simp only [m]
  module

/-- A linear function that does not change sign on a set does not vanish in its interior. -/
theorem leftOf_ne_zero_of_mem_interior {P : Set (ℝ × ℝ)} {a b p : ℝ × ℝ} {k : ℝ} (hab : a ≠ b)
    (hk : k ≠ 0) (hP : ∀ z ∈ P, 0 ≤ k * leftOf a b z) (hp : p ∈ interior P) :
    leftOf a b p ≠ 0 := by
  intro h0
  obtain ⟨z, ⟨hz, hz'⟩, hzl⟩ := exists_notMem_planeLine
    (U := interior P ∩ (fun w => (2 : ℝ) • p - w) ⁻¹' interior P)
    (isOpen_interior.inter (isOpen_interior.preimage (by fun_prop)))
    ⟨p, hp, by simpa [two_smul] using hp⟩ hab
  rw [OnPlaneLine, ← leftOf_apply] at hzl
  have e : leftOf a b ((2 : ℝ) • p - z) = 2 * leftOf a b p - leftOf a b z := by
    simp [leftOf_apply, planeCross]
    ring
  have h1 := hP z (interior_subset hz)
  have h2 := hP _ (interior_subset hz')
  rw [e, h0] at h2
  exact mul_ne_zero hk hzl (le_antisymm (by linarith) h1)

variable {σ ρ : ℝ} {c : Fin 7 → ℝ × ℝ} {S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool)}

/-- The segments of the loop after the first do not degenerate. -/
theorem IsLoopShape.corner_ne (hc : IsLoopShape c) {k : Fin 6} (hk : k ≠ 0) :
    c k.castSucc ≠ c k.succ := by
  obtain ⟨h12, h22, h42, h23, h33, h04, h34, h44, h05, h15, h35⟩ := hc.corner
  obtain ⟨e0, e1, e2, e3, e4⟩ := loopSide_eq c
  have z : ∀ (a b : ℝ × ℝ), leftOf a b a = 0 ∧ leftOf a b b = 0 := fun a b =>
    ⟨by simpa using leftOf_self a b 0, by simpa using leftOf_self a b 1⟩
  have h6 := (hc.square_subset
    (p := c 6) ⟨(hc.foot 6 (by decide)).1.le, (hc.foot 6 (by decide)).2.le⟩).1 3 (by decide)
  have ne : ∀ {a b : ℝ × ℝ} (ℓ : ℝ × ℝ →ᴬ[ℝ] ℝ), ℓ a ≠ ℓ b → a ≠ b := fun ℓ h e => h (e ▸ rfl)
  fin_cases k
  · exact absurd rfl hk
  · exact ne (loopSide c 4) (h42.trans (hc.inner 4 (by decide))).ne'
  · exact ne (loopSide c 4) hc.slope.ne
  · exact ne (loopSide c 0) ((show loopSide c 0 (c 3) = 0 from e0 ▸ (z _ _).2).trans_lt h04).ne
  · exact ne (loopSide c 1) ((show loopSide c 1 (c 4) = 0 from e1 ▸ (z _ _).2).trans_lt h15).ne
  · exact ne (loopSide c 3) (h35.trans h6).ne

/-- The region is cut into convex cells whose interiors miss the other cells and the segments. -/
theorem IsLoopDiagram.exists_plateCells (h : IsLoopDiagram σ ρ c S) :
    ∃ 𝔓 : Set (Set (ℝ × ℝ)), 𝔓.Finite ∧
      (∀ P ∈ 𝔓, IsCompactPolyhedron P ∧ Convex ℝ P ∧ (interior P).Nonempty) ∧
      ⋃₀ 𝔓 = loopRegion c ∧ (∀ P ∈ 𝔓, ∀ Q ∈ 𝔓, P ≠ Q → Disjoint (interior P) Q) ∧
      ∀ P ∈ 𝔓, ∀ e ∈ S, Disjoint (interior P) (segment ℝ e.1.1.1 e.1.2.1) := by
  classical
  -- the lines
  let side : Fin 5 → (ℝ × ℝ) × (ℝ × ℝ) := fun j =>
    (c (borderStart j).castSucc, c (borderStart j).succ)
  set L : Finset ((ℝ × ℝ) × (ℝ × ℝ)) :=
    S.image (fun e => (e.1.1.1, e.1.2.1)) ∪ Finset.univ.image side with hL
  have hside : ∀ j, side j ∈ L := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hne : ∀ l ∈ L, l.1 ≠ l.2 := fun l hl => by
    rcases Finset.mem_union.1 hl with hl | hl <;> obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hl
    · exact h.diagram.fst_ne x hx
    · exact h.shape.corner_ne (by fin_cases x <;> decide)
  let sgn : Bool → ℝ := fun b => if b then 1 else -1
  have hsgn : ∀ b, sgn b ≠ 0 := fun b => by cases b <;> norm_num [sgn]
  let cell : (↥L → Bool) → Set (ℝ × ℝ) := fun f => Canon.halfSpaceInter
    (Finset.univ.image fun l : ↥L => sgn (f l) • leftOf l.1.1 l.1.2)
  have hcell : ∀ f p, p ∈ cell f ↔ ∀ l : ↥L, 0 ≤ sgn (f l) * leftOf l.1.1 l.1.2 p := fun f p => by
    simp only [cell, Canon.halfSpaceInter, mem_ofPred_eq, Finset.forall_mem_image, Finset.mem_univ,
      forall_const, ContinuousAffineMap.smul_apply, smul_eq_mul]
  let sig : ℝ × ℝ → ↥L → Bool := fun r l => decide (0 < leftOf l.1.1 l.1.2 r)
  let gen : Set (ℝ × ℝ) := {r | ∀ l ∈ L, leftOf l.1 l.2 r ≠ 0}
  have hself : ∀ r ∈ gen, ∀ l : ↥L, 0 < sgn (sig r l) * leftOf l.1.1 l.1.2 r := by
    intro r hr l
    rcases (hr l.1 l.2).lt_or_gt with hl | hl
    · simp [sgn, sig, hl.not_gt, hl]
    · simp [sgn, sig, hl]
  have hsub : ∀ r ∈ loopRegion c, r ∈ gen → cell (sig r) ⊆ loopRegion c := by
    intro r hr hg p hp
    have key : ∀ j, 0 ≤ loopSide c j r → 0 ≤ loopSide c j p := fun j hj => by
      have e : loopSide c j = leftOf (side j).1 (side j).2 := by simp only [loopSide, side]
      rw [e] at hj ⊢
      have hg' : leftOf (side j).1 (side j).2 r ≠ 0 := hg (side j) (hside j)
      have h1 : 0 < leftOf (side j).1 (side j).2 r := lt_of_le_of_ne hj hg'.symm
      have h2 := (hcell _ p).1 hp ⟨side j, hside j⟩
      simp only [sgn, sig, h1, decide_true, if_true, one_mul] at h2
      exact h2
    exact ⟨key 0 hr.1, key 1 hr.2.1, key 2 hr.2.2.1, hr.2.2.2.imp (key 3) (key 4)⟩
  refine ⟨cell '' (sig '' (loopRegion c ∩ gen)), (toFinite _).image _, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨r, ⟨hr, hg⟩, rfl⟩, rfl⟩
    refine ⟨Canon.GluingSpines.isCompactPolyhedron_halfSpaceInter _ ?_,
      Canon.convex_halfSpaceInter _, r, mem_interior_iff_mem_nhds.2 ?_⟩
    · exact (Canon.GluingSpines.isCompact_of_isCompactPolyhedron
        h.shape.isCompactPolyhedron).isBounded.subset (hsub r hr hg)
    · filter_upwards [Filter.eventually_all.2 fun l : ↥L =>
        ((continuous_const.mul (leftOf l.1.1 l.1.2).continuous).tendsto r).eventually
          (lt_mem_nhds (hself r hg l))] with p hp
      exact (hcell _ p).2 fun l => (hp l).le
  · refine Subset.antisymm (sUnion_subset ?_) fun p hp => ?_
    · rintro _ ⟨_, ⟨r, ⟨hr, hg⟩, rfl⟩, rfl⟩
      exact hsub r hr hg
    have hcl : IsClosed (⋃₀ (cell '' (sig '' (loopRegion c ∩ gen)))) := by
      rw [sUnion_eq_biUnion]
      refine ((toFinite _).image cell).isClosed_biUnion ?_
      rintro _ ⟨f, -, rfl⟩
      exact Canon.isClosed_halfSpaceInter _
    refine hcl.closure_subset (closure_mono (fun r (hr : r ∈ loopRegion c ∩ gen) => ?_)
      (mem_closure_iff.2 fun U hU hpU => ?_))
    · exact ⟨_, mem_image_of_mem _ (mem_image_of_mem _ hr), (hcell _ r).2 fun l =>
        (hself r hr.2 l).le⟩
    -- a convex part of the region with `p`
    obtain ⟨j, hj, hjp, o, ho⟩ : ∃ j : Fin 5, (j = 3 ∨ j = 4) ∧ 0 ≤ loopSide c j p ∧
        ∃ o : ℝ × ℝ, ∀ k ∈ ({0, 1, 2, j} : Finset (Fin 5)), 0 < loopSide c k o := by
      rcases hp.2.2.2 with hp3 | hp4
      · exact ⟨3, Or.inl rfl, hp3, 0, fun k hk => (h.shape.square_subset (p := 0) (by norm_num)).1
          k (by fin_cases hk <;> decide)⟩
      · exact ⟨4, Or.inr rfl, hp4, c 1, fun k hk => h.shape.inner k hk⟩
    set R : Set (ℝ × ℝ) := Canon.halfSpaceInter
      (({0, 1, 2, j} : Finset (Fin 5)).image (loopSide c))
    have hR : ∀ r, r ∈ R ↔ ∀ k ∈ ({0, 1, 2, j} : Finset (Fin 5)), 0 ≤ loopSide c k r := fun r =>
      Finset.forall_mem_image
    have hRsub : R ⊆ loopRegion c := fun r hr => by
      refine ⟨(hR r).1 hr 0 (by simp), (hR r).1 hr 1 (by simp), (hR r).1 hr 2 (by simp), ?_⟩
      rcases hj with rfl | rfl
      exacts [Or.inl ((hR r).1 hr 3 (by simp)), Or.inr ((hR r).1 hr 4 (by simp))]
    have hRint : (interior R).Nonempty := by
      refine ⟨o, mem_interior_iff_mem_nhds.2 ?_⟩
      filter_upwards [(Filter.eventually_all_finset _).2 fun k hk =>
        ((loopSide c k).continuous.tendsto o).eventually (lt_mem_nhds (ho k hk))] with r hr
      exact (hR r).2 fun k hk => (hr k hk).le
    have hpR : p ∈ closure (interior R) := by
      rw [(Canon.convex_halfSpaceInter _).closure_interior_eq_closure_of_nonempty_interior hRint]
      refine subset_closure ((hR p).2 fun k hk => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl
      exacts [hp.1, hp.2.1, hp.2.2.1, hjp]
    obtain ⟨r, ⟨hrU, hrR⟩, hr⟩ := exists_notMem_planeLines L.finite_toSet hne
      (hU.inter isOpen_interior) (mem_closure_iff.1 hpR U hU hpU)
    exact ⟨r, hrU, hRsub (interior_subset hrR), fun l hl => by
      simpa [OnPlaneLine, ← leftOf_apply] using hr l hl⟩
  · rintro _ ⟨f, -, rfl⟩ _ ⟨f', -, rfl⟩ hff
    refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨l, hl⟩ := Function.ne_iff.1 fun e : f = f' => hff (by rw [e])
    have h1 := (hcell f p).1 (interior_subset hp) l
    have h2 := (hcell f' p).1 hp' l
    have h0 : leftOf l.1.1 l.1.2 p = 0 := by
      rcases Bool.eq_false_or_eq_true (f l) with e | e <;>
        rcases Bool.eq_false_or_eq_true (f' l) with e' | e' <;>
        simp [sgn, e, e'] at h1 h2 hl <;> linarith
    exact leftOf_ne_zero_of_mem_interior (hne l.1 l.2) (hsgn (f l))
      (fun z hz => (hcell f z).1 hz l) hp h0
  · rintro _ ⟨f, -, rfl⟩ e he
    refine disjoint_left.2 fun p hp hp' => ?_
    have hl : (e.1.1.1, e.1.2.1) ∈ L := Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
    rw [segment_eq_image'] at hp'
    obtain ⟨t, -, rfl⟩ := hp'
    exact leftOf_ne_zero_of_mem_interior (hne _ hl) (hsgn (f ⟨_, hl⟩))
      (fun z hz => (hcell f z).1 hz ⟨_, hl⟩) hp (leftOf_self _ _ t)

end HandleCalculus.Shadow
