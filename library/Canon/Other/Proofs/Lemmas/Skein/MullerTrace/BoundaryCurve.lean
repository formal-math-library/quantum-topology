import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryArc
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryEdges
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.BoundaryPairing
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SpanningRelations

/-!
# Boundary curves are boundary edges

The boundary segment cut off by a boundary curve is an edge of any triangulation, so the class of a
boundary curve is a power of `v` times that of a link on a boundary edge, and loops are no boundary
curves. Hence an embedding in the torus of a triangulation extends to the localised skein algebra.

## Main results

* `Canon.IdealTriangulation.exists_edge_homotopy_of_isBoundaryCurve`;
* `Canon.IdealTriangulation.exists_isEdgeLink_of_isBoundaryCurve`;
* `Canon.IdealTriangulation.exists_injective_localized_of_boundaryMarked`;
* `Canon.IdealTriangulation.IsTriangulationSeed.exists_injective_localized_of_boundaryMarked`.
-/

noncomputable section

open Set Metric Filter Topology
open scoped Manifold

namespace Canon

/-- The point with abscissa `1 - 2 * u` on the half ellipse of signed height `r` in the unit
disc. -/
def halfEllipse (r u : ℝ) : ℂ := ⟨1 - 2 * u, r * (2 * √(u * (1 - u)))⟩

lemma continuous_halfEllipse : Continuous fun p : ℝ × ℝ => halfEllipse p.1 p.2 := by
  have : Continuous fun p : ℝ × ℝ =>
      ((1 - 2 * p.2 : ℝ) : ℂ) + (p.1 * (2 * √(p.2 * (1 - p.2))) : ℝ) * Complex.I := by fun_prop
  exact this.congr fun p => Complex.ext (by simp [halfEllipse]) (by simp [halfEllipse])

lemma halfEllipse_zero (r : ℝ) : halfEllipse r 0 = 1 :=
  Complex.ext (by simp [halfEllipse]) (by simp [halfEllipse])

lemma halfEllipse_one (r : ℝ) : halfEllipse r 1 = -1 :=
  Complex.ext (by norm_num [halfEllipse]) (by simp [halfEllipse])

lemma eq_of_halfEllipse_eq {r r' u u' : ℝ} (h : halfEllipse r u = halfEllipse r' u') : u = u' := by
  have : 1 - 2 * u = 1 - 2 * u' := congrArg Complex.re h
  linarith

lemma halfEllipse_ne_ends {r u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    halfEllipse r u ≠ 1 ∧ halfEllipse r u ≠ -1 :=
  ⟨fun h => hu.1.ne' (eq_of_halfEllipse_eq (h.trans (halfEllipse_zero r).symm)),
    fun h => hu.2.ne (eq_of_halfEllipse_eq (h.trans (halfEllipse_one r).symm))⟩

lemma norm_sq_halfEllipse {r u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ‖halfEllipse r u‖ ^ 2 = 1 - (1 - r ^ 2) * (4 * (u * (1 - u))) := by
  have h : 0 ≤ u * (1 - u) := mul_nonneg hu.1 (sub_nonneg.2 hu.2)
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [halfEllipse]
  linear_combination (4 * r ^ 2) * Real.sq_sqrt h

lemma halfEllipse_mem_closedBall {r u : ℝ} (hr : |r| ≤ 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    halfEllipse r u ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), norm_sq_halfEllipse hu]
  nlinarith [(sq_le_one_iff_abs_le_one r).2 hr, mul_nonneg hu.1 (sub_nonneg.2 hu.2)]

lemma norm_halfEllipse_of_sq_eq_one {r u : ℝ} (hr : r ^ 2 = 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    ‖halfEllipse r u‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_halfEllipse hu, hr]
  ring

lemma norm_halfEllipse_lt_one {r u : ℝ} (hr : r ^ 2 < 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    ‖halfEllipse r u‖ < 1 := by
  rw [← sq_lt_one_iff₀ (norm_nonneg _), norm_sq_halfEllipse (Ioo_subset_Icc_self hu)]
  nlinarith [mul_pos (sub_pos.2 hr) (mul_pos hu.1 (sub_pos.2 hu.2))]

lemma exists_halfEllipse_eq {z : ℂ} (hz : ‖z‖ = 1) (him : 0 ≤ z.im) :
    ∃ u ∈ Icc (0 : ℝ) 1, halfEllipse 1 u = z := by
  have hb := Complex.abs_re_le_norm z
  rw [hz, abs_le] at hb
  have hsq := Complex.sq_norm z
  rw [hz, Complex.normSq_apply] at hsq
  refine ⟨(1 - z.re) / 2, ⟨by linarith [hb.2], by linarith [hb.1]⟩, Complex.ext ?_ ?_⟩
  · simp only [halfEllipse]
    ring
  · simp only [halfEllipse, one_mul]
    rw [show (1 - z.re) / 2 * (1 - (1 - z.re) / 2) = (z.im / 2) ^ 2 by linarith,
      Real.sqrt_sq (by linarith)]
    ring

namespace MarkedSurface

variable {S : MarkedSurface}

/-- An arc without crossings with the same points and all its heights equal. -/
lemma Link.exists_sameCrossings_flat (hb : S.BoundaryMarked) (L : Link S)
    (harc : ∀ i, L.isArc i = true) (hc : L.IsCrossingless) :
    ∃ L' : Link S, L'.toCurveDiagram = L.toCurveDiagram ∧ L.SameCrossings L' ∧
      ∀ i s t, L'.height i s = L'.height i t := by
  refine ⟨⟨L.toCurveDiagram, fun _ _ => 0, fun _ => continuous_const,
    fun i h => by rw [harc i] at h; exact absurd h (by decide),
    fun i j s hs t ht e hne => absurd (hc i j s hs t ht e) hne⟩, rfl, ⟨rfl, fun x hx => ?_⟩,
    fun _ _ _ => rfl⟩
  have hxm : x ∉ S.marked := hx.elim id fun h h' => h (hb h')
  have hinner : ∀ k r, r ∈ paramDomain (L.isArc k) → L.curve k r = x →
      r ∈ Ioo (0 : ℝ) 1 := fun k r hr e => by
    simp only [harc k, paramDomain, cond_true] at hr
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hr with rfl | rfl | h'
    · exact absurd (e ▸ L.isTransverse.end_mem_marked (harc k) false) hxm
    · exact absurd (e ▸ L.isTransverse.end_mem_marked (harc k) true) hxm
    · exact h'
  have hsame : ∀ i j s t, s ∈ paramDomain (L.isArc i) → t ∈ paramDomain (L.isArc j) →
      L.curve i s = x → L.curve j t = x → i = j ∧ s = t := fun i j s t hs ht hsx htx => by
    have hs' := hinner i s hs hsx
    have ht' := hinner j t ht htx
    obtain ⟨rfl, k, hk⟩ := hc i j s (by simpa [innerDomain, harc i] using hs') t
      (by simpa [innerDomain, harc j] using ht') (hsx.trans htx.symm)
    have h1 : (-1 : ℝ) < k := by linarith [hs'.2, ht'.1]
    have h2 : (k : ℝ) < 1 := by linarith [hs'.1, ht'.2]
    have : (-1 : ℤ) < k := by exact_mod_cast h1
    have : k < 1 := by exact_mod_cast h2
    rw [show k = 0 by omega, Int.cast_zero, add_zero] at hk
    exact ⟨rfl, hk.symm⟩
  funext u w
  refine propext (iff_of_false ?_ ?_) <;> rintro ⟨i, s, hs, j, t, ht, hsx, htx, hlt, -, -⟩ <;>
    obtain ⟨rfl, rfl⟩ := hsame i j s t hs ht hsx htx <;> exact lt_irrefl _ hlt

variable {γ : ℝ → S.carrier} {f : ℂ → S.carrier}

/-- An arc with the half circle of a disc as its image, the rest of the disc being free of marked
points and the other half in the boundary, is a reparametrisation of that half circle, whose ends
go to the ends of the arc. -/
lemma exists_halfCircle_parameter (hγc : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Ioo 0 1))
    (hγm : γ 0 ∈ S.marked ∧ γ 1 ∈ S.marked)
    (hγin : ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (γ t) ∧ γ t ∉ S.marked)
    (hfc : ContinuousOn f (closedBall 0 1))
    (hfi : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1, f z = f w →
      z = w ∨ z = 1 ∧ w = -1 ∨ z = -1 ∧ w = 1)
    (hup : f '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im} = γ '' Icc 0 1)
    (hlow : f '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} ⊆ S.boundary) :
    f 1 ∈ S.marked ∧ f (-1) ∈ S.marked ∧ ∃ h : ℝ → ℝ, ContinuousOn h (Icc 0 1) ∧
      MapsTo h (Icc 0 1) (Icc 0 1) ∧ h '' Ioo 0 1 = Ioo 0 1 ∧
      (h 0 = 0 ∧ h 1 = 1 ∨ h 0 = 1 ∧ h 1 = 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, f (halfEllipse 1 (h t)) = γ t := by
  let q : ℝ → S.carrier := fun u => f (halfEllipse 1 u)
  have hq : ContinuousOn q (Icc 0 1) :=
    hfc.comp (continuous_halfEllipse.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun u hu => halfEllipse_mem_closedBall abs_one.le hu
  have hqi : InjOn q (Ioo 0 1) := fun u hu w hw e => by
    rcases hfi _ (halfEllipse_mem_closedBall abs_one.le (Ioo_subset_Icc_self hu)) _
      (halfEllipse_mem_closedBall abs_one.le (Ioo_subset_Icc_self hw)) e with h | ⟨h, -⟩ | ⟨h, -⟩
    exacts [eq_of_halfEllipse_eq h, absurd h (halfEllipse_ne_ends hu).1,
      absurd h (halfEllipse_ne_ends hu).2]
  have hqγ : q '' Icc 0 1 = γ '' Icc 0 1 := by
    refine hup ▸ subset_antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨_, ⟨norm_halfEllipse_of_sq_eq_one (one_pow 2) hu, by
        simp only [halfEllipse]; positivity⟩, rfl⟩
    · rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
      obtain ⟨u, hu, rfl⟩ := exists_halfEllipse_eq hz hz'
      exact mem_image_of_mem q hu
  have hcorner : ∀ z : ℂ, z = 1 ∨ z = -1 → f z ∈ S.marked := fun z hz => by
    obtain ⟨hz1, hz0⟩ : ‖z‖ = 1 ∧ z.im = 0 := by rcases hz with rfl | rfl <;> simp
    obtain ⟨t, ht, e⟩ := hup.subset (mem_image_of_mem f ⟨hz1, hz0.ge⟩)
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · exact e ▸ hγm.1
    · exact e ▸ hγm.2
    · exact absurd (e ▸ hlow (mem_image_of_mem f ⟨hz1, hz0.le⟩))
        ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (hγin t ht').1)
  have h1 := hcorner 1 (.inl rfl)
  have h2 := hcorner (-1) (.inr rfl)
  -- otherwise the inner points of the arc would be split by two closed pieces
  have hupin : ∀ u ∈ Ioo (0 : ℝ) 1, q u ∉ S.marked := by
    intro u₀ hu₀ hm
    have hclosed : ∀ a b, 0 ≤ a → b ≤ 1 → IsClosed (q '' Icc a b) := fun a b ha hb' =>
      (isCompact_Icc.image_of_continuousOn (hq.mono (Icc_subset_Icc ha hb'))).isClosed
    have hcov : γ '' Ioo 0 1 ⊆ q '' Icc 0 u₀ ∪ q '' Icc u₀ 1 := by
      rw [← image_union, Icc_union_Icc_eq_Icc hu₀.1.le hu₀.2.le, hqγ]
      exact image_mono Ioo_subset_Icc_self
    have hdense : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → ((γ '' Ioo 0 1) ∩ q '' Icc a b).Nonempty := by
      intro a b ha hab hb'
      have hinf : (q '' Ioo a b).Infinite :=
        (Ioo_infinite hab).image (hqi.mono (Ioo_subset_Ioo ha hb'))
      obtain ⟨_, ⟨u, hu, rfl⟩, hne⟩ := hinf.exists_notMem_finite (toFinite {γ 0, γ 1})
      obtain ⟨t, ht, e⟩ :=
        hqγ.subset (mem_image_of_mem q ⟨ha.trans hu.1.le, hu.2.le.trans hb'⟩)
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
      · exact absurd (Or.inl e.symm) hne
      · exact absurd (Or.inr e.symm) hne
      · exact ⟨_, ⟨t, ht', e⟩, ⟨u, Ioo_subset_Icc_self hu, rfl⟩⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, ⟨u, hu, hqu⟩, ⟨w, hw, hqw⟩⟩ := isPreconnected_closed_iff.1
      (isPreconnected_Ioo.image γ (hγc.mono Ioo_subset_Icc_self)) _ _
      (hclosed 0 u₀ le_rfl hu₀.2.le) (hclosed u₀ 1 hu₀.1.le le_rfl) hcov
      (hdense 0 u₀ le_rfl hu₀.1 hu₀.2.le) (hdense u₀ 1 hu₀.1.le hu₀.2 le_rfl)
    rcases hfi _ (halfEllipse_mem_closedBall abs_one.le ⟨hu.1, hu.2.trans hu₀.2.le⟩) _
      (halfEllipse_mem_closedBall abs_one.le ⟨hu₀.1.le.trans hw.1, hw.2⟩) (hqu.trans hqw.symm)
      with h | ⟨h, -⟩ | ⟨h, -⟩
    · obtain rfl := eq_of_halfEllipse_eq h
      obtain rfl : u = u₀ := le_antisymm hu.2 hw.1
      exact (hγin t ht).2 (hqu ▸ hm)
    · exact (hγin t ht).2 (hqu ▸ show q u ∈ S.marked by simp only [q, h]; exact h1)
    · exact (hγin t ht).2 (hqu ▸ show q u ∈ S.marked by simp only [q, h]; exact h2)
  have hq0 : q 0 = f 1 := congrArg f (halfEllipse_zero 1)
  have hq1 : q 1 = f (-1) := congrArg f (halfEllipse_one 1)
  obtain ⟨h, hc, hm, hI, -, he, hγ⟩ := IdealArc.exists_reparam (M := (S.marked : Set S.carrier))
    hq hqi (hq0 ▸ h1) (hq1 ▸ h2) hγc hγi hupin (by
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨u, hu, rfl⟩
        obtain ⟨t, ht, e⟩ := hqγ.subset (mem_image_of_mem q (Ioo_subset_Icc_self hu))
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
        · exact absurd (e ▸ hγm.1) (hupin u hu)
        · exact absurd (e ▸ hγm.2) (hupin u hu)
        · exact ⟨t, ht', e⟩
      · rintro _ ⟨t, ht, rfl⟩
        obtain ⟨u, hu, e⟩ := hqγ.superset (mem_image_of_mem γ (Ioo_subset_Icc_self ht))
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | hu'
        · exact absurd (e ▸ hq0 ▸ h1) (hγin t ht).2
        · exact absurd (e ▸ hq1 ▸ h2) (hγin t ht).2
        · exact ⟨u, hu', e⟩)
  exact ⟨h1, h2, h, hc, hm, hI, he, hγ⟩

end MarkedSurface

namespace IdealTriangulation

open MarkedSurface

variable {S : MarkedSurface} (T : IdealTriangulation S) {γ : ℝ → S.carrier} {f : ℂ → S.carrier}

/-- An arc cutting off, by a disc without marked points, a boundary segment free of marked points
is homotopic to a boundary edge. -/
lemma exists_boundaryEdge_homotopy (hγc : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Ioo 0 1))
    (hγm : γ 0 ∈ S.marked ∧ γ 1 ∈ S.marked)
    (hγin : ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (γ t) ∧ γ t ∉ S.marked)
    (hfc : ContinuousOn f (closedBall 0 1))
    (hfi : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1, f z = f w →
      z = w ∨ z = 1 ∧ w = -1 ∨ z = -1 ∧ w = 1)
    (hup : f '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im} = γ '' Icc 0 1)
    (hlow : f '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} ⊆ S.boundary)
    (hdisj : Disjoint (f '' {z | ‖z‖ = 1 ∧ z.im < 0 ∨ ‖z‖ < 1}) (S.marked : Set S.carrier)) :
    ∃ i, T.gluing.IsBoundaryEdge i ∧ ∃ (b : Bool) (H : ℝ × ℝ → S.carrier),
      ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, H (0, t) = γ t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, H (1, t) = (T.edge i).toFun (bif b then 1 - t else t)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = γ 0 ∧ H (s, 1) = γ 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, H (s, t) ∉ S.marked := by
  obtain ⟨hf1, hf2, h, hhc, hhm, hhI, hhe, hhγ⟩ :=
    exists_halfCircle_parameter hγc hγi hγm hγin hfc hfi hup hlow
  let σ : ℝ → S.carrier := fun u => f (halfEllipse (-1) u)
  have hσc : ContinuousOn σ (Icc 0 1) :=
    hfc.comp (continuous_halfEllipse.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun u hu => halfEllipse_mem_closedBall (by simp) hu
  have hσi : InjOn σ (Ioo 0 1) := fun u hu w hw e => by
    rcases hfi _ (halfEllipse_mem_closedBall (by simp) (Ioo_subset_Icc_self hu)) _
      (halfEllipse_mem_closedBall (by simp) (Ioo_subset_Icc_self hw)) e with h | ⟨h, -⟩ | ⟨h, -⟩
    exacts [eq_of_halfEllipse_eq h, absurd h (halfEllipse_ne_ends hu).1,
      absurd h (halfEllipse_ne_ends hu).2]
  have hσm : ∀ u ∈ Ioo (0 : ℝ) 1, σ u ∉ S.marked := fun u hu hm => by
    refine disjoint_left.1 hdisj (mem_image_of_mem f (Or.inl ⟨norm_halfEllipse_of_sq_eq_one
      (by norm_num) (Ioo_subset_Icc_self hu), ?_⟩)) hm
    have : 0 < √(u * (1 - u)) := Real.sqrt_pos.2 (mul_pos hu.1 (sub_pos.2 hu.2))
    simp only [halfEllipse]
    linarith
  have hσb : ∀ u ∈ Icc (0 : ℝ) 1, σ u ∈ S.boundary := fun u hu =>
    hlow (mem_image_of_mem f ⟨norm_halfEllipse_of_sq_eq_one (by norm_num) hu, by
      simp only [halfEllipse]; linarith [Real.sqrt_nonneg (u * (1 - u))]⟩)
  have hσ0 : σ 0 = f 1 := congrArg f (halfEllipse_zero _)
  have hσ1 : σ 1 = f (-1) := congrArg f (halfEllipse_one _)
  obtain ⟨i, hi, hib⟩ := T.exists_inner_subset_of_isPreconnected (C := σ '' Ioo 0 1)
    ((nonempty_Ioo.2 zero_lt_one).image _)
    (isPreconnected_Ioo.image _ (hσc.mono Ioo_subset_Icc_self))
    (image_subset_iff.2 fun u hu => hσb u (Ioo_subset_Icc_self hu)) (forall_mem_image.2 hσm)
  obtain ⟨g, hgc, hgm, hgI, -, hge, hgσ⟩ :=
    IdealArc.exists_reparam (M := (S.marked : Set S.carrier)) (T.edge i).continuousOn
      (T.edge i).injOn (T.edge i).zero_mem (T.edge i).one_mem hσc hσi
      (fun u hu => (T.edge i).notMem_marked u hu)
      ((T.edge i).image_Ioo_eq_inner hσc hσi (hσ0 ▸ hf1) (hσ1 ▸ hf2) hi).symm
  -- `b` says whether the composite parameter runs backwards
  let b : Bool := decide (g (h 0) = 1)
  let m : ℝ → ℝ := fun t => bif b then 1 - t else t
  have hgh : g (h 0) = m 0 ∧ g (h 1) = m 1 := by
    rcases hge with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases hhe with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
      simp [m, b, a, a', e, e']
  have hmc : Continuous m := by cases hbv : b <;> simp [m, hbv] <;> fun_prop
  have hmI : MapsTo m (Icc 0 1) (Icc 0 1) ∧ MapsTo m (Ioo 0 1) (Ioo 0 1) := by
    constructor <;> intro t ht <;> cases hbv : b <;> simp [m, hbv, ht.1, ht.2]
  let H : ℝ × ℝ → S.carrier := fun p => if p.1 ≤ 1 / 2 then f (halfEllipse (1 - 4 * p.1) (h p.2))
    else T.edge i ((2 - 2 * p.1) * g (h p.2) + (2 * p.1 - 1) * m p.2)
  have hconv : ∀ s ∈ Icc (1 / 2 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (2 - 2 * s) * g (h t) + (2 * s - 1) * m t ∈ Icc (0 : ℝ) 1 := fun s hs t ht =>
    ⟨add_nonneg (mul_nonneg (by linarith [hs.2]) (hgm (hhm ht)).1)
      (mul_nonneg (by linarith [hs.1]) (hmI.1 ht).1),
      by nlinarith [(hgm (hhm ht)).2, (hmI.1 ht).2, hs.1, hs.2]⟩
  refine ⟨i, (T.gluing_isBoundaryEdge_iff i).2 hib, b, H, ?_, fun t ht => ?_, fun t ht => ?_,
    fun s hs => ?_, fun s hs t ht => ?_⟩
  · refine ContinuousOn.if ?_ ?_ ?_
    · rintro ⟨s, t⟩ ⟨⟨-, ht⟩, hfr⟩
      obtain rfl : s = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hfr
      norm_num
      exact (hgσ _ (hhm ht)).symm
    · rw [IsClosed.closure_eq (isClosed_le continuous_fst continuous_const)]
      exact hfc.comp (continuous_halfEllipse.comp_continuousOn
        ((by fun_prop : Continuous fun p : ℝ × ℝ => 1 - 4 * p.1).continuousOn.prodMk
          (hhc.comp continuous_snd.continuousOn fun p hp => hp.1.2)))
        fun p hp => halfEllipse_mem_closedBall
          (abs_le.2 ⟨by linarith [show p.1 ≤ 1 / 2 from hp.2], by linarith [hp.1.1.1]⟩)
          (hhm hp.1.2)
    · have hsub : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∩ closure {p : ℝ × ℝ | ¬p.1 ≤ 1 / 2},
          p.1 ∈ Icc (1 / 2 : ℝ) 1 := fun p hp =>
        ⟨closure_lt_subset_le continuous_const continuous_fst
          (by simpa only [not_le] using hp.2), hp.1.1.2⟩
      refine (T.edge i).continuousOn.comp ?_ fun p hp => hconv _ (hsub p hp) _ hp.1.2
      refine (ContinuousOn.mul (by fun_prop)
        ((hgc.comp hhc hhm).comp continuous_snd.continuousOn fun p hp => hp.1.2)).add ?_
      fun_prop
  · simp only [H, show (0 : ℝ) ≤ 1 / 2 by norm_num, if_true, mul_zero, sub_zero]
    exact hhγ t ht
  · simp only [H, if_neg (show ¬(1 : ℝ) ≤ 1 / 2 by norm_num)]
    norm_num
    rfl
  · have hfix : ∀ t ∈ ({0, 1} : Set ℝ), H (s, t) = γ t := fun t ht => by
      have ht' : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
      have hPr : ∀ r, halfEllipse r (h t) = halfEllipse 1 (h t) := fun r => by
        rcases ht with rfl | rfl <;> rcases hhe with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
          simp only [e, e', halfEllipse_zero, halfEllipse_one]
      simp only [H]
      split_ifs
      · rw [hPr]; exact hhγ t ht'
      · rw [show (2 - 2 * s) * g (h t) + (2 * s - 1) * m t = g (h t) by
          rcases ht with rfl | rfl
          · rw [← hgh.1]; ring
          · rw [← hgh.2]; ring, hgσ _ (hhm ht')]
        exact (congrArg f (hPr _)).trans (hhγ t ht')
    exact ⟨hfix 0 (.inl rfl), hfix 1 (.inr rfl)⟩
  · have hht : h t ∈ Ioo (0 : ℝ) 1 := hhI ▸ mem_image_of_mem h ht
    have hgt : g (h t) ∈ Ioo (0 : ℝ) 1 := hgI ▸ mem_image_of_mem g hht
    simp only [H]
    split_ifs with hs'
    · rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · rw [mul_zero, sub_zero, hhγ t (Ioo_subset_Icc_self ht)]
        exact (hγin t ht).2
      · rcases eq_or_lt_of_le hs' with rfl | hs1
        · norm_num
          exact hσm _ hht
        · exact fun hm => disjoint_left.1 hdisj
            (mem_image_of_mem f (Or.inr (norm_halfEllipse_lt_one (by nlinarith) hht))) hm
    · refine (T.edge i).notMem_marked _ ?_
      have hmt := hmI.2 ht
      push Not at hs'
      constructor
      · nlinarith [hgt.1, hmt.1, hs.2]
      · nlinarith [hgt.2, hmt.2, hs.2]

/-- A boundary curve is an arc, homotopic to a boundary edge with interior off the marked
points. -/
theorem exists_edge_homotopy_of_isBoundaryCurve {D : CurveDiagram S} (hD : D.IsBoundaryCurve) :
    ∃ i, T.gluing.IsBoundaryEdge i ∧ (∀ k, D.isArc k = true) ∧
      ∀ j, ∃ (b : Bool) (H : ℝ × ℝ → S.carrier), ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, H (0, t) = D.curve j t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, H (1, t) = (T.edge i).toFun (bif b then 1 - t else t)) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = D.curve j 0 ∧ H (s, 1) = D.curve j 1) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, H (s, t) ∉ S.marked := by
  obtain ⟨hn, hirr, hD⟩ := hD
  let j : Fin D.numCurves := ⟨0, by omega⟩
  have huniq : ∀ k : Fin D.numCurves, k = j := fun k => Fin.ext (show k.val = 0 by omega)
  rcases hD j with ⟨harc, f, hfc, hfi, hup, hlow, hdisj⟩ | ⟨-, f, hf, -, hbd, hdisj⟩
  · have hdom : paramDomain (D.isArc j) = Icc 0 1 := by rw [harc]; rfl
    obtain ⟨i, hi, hH⟩ := T.exists_boundaryEdge_homotopy (γ := D.curve j) (f := f)
      (hdom ▸ (D.isTransverse.2.1 j).continuousOn)
      (fun s hs t ht e => by
        obtain ⟨-, k, hk⟩ := hirr.1 j j s (by simpa [innerDomain, harc] using hs) t
          (by simpa [innerDomain, harc] using ht) e
        have h1 : (-1 : ℝ) < k := by linarith [hs.2, ht.1]
        have h2 : (k : ℝ) < 1 := by linarith [hs.1, ht.2]
        have : (-1 : ℤ) < k := by exact_mod_cast h1
        have : k < 1 := by exact_mod_cast h2
        rw [show k = 0 by omega, Int.cast_zero, add_zero] at hk
        exact hk.symm)
      ⟨D.isTransverse.end_mem_marked harc false, D.isTransverse.end_mem_marked harc true⟩
      (fun t ht => D.isTransverse.2.2.2.2.1 j t (by simpa [innerDomain, harc] using ht))
      hfc hfi (hup.trans (by rw [CurveDiagram.component, hdom])) hlow hdisj
    exact ⟨i, hi, fun k => huniq k ▸ harc, fun k => huniq k ▸ hH⟩
  · -- a loop would put a circle inside one open edge
    let c : Circle → S.carrier := fun z => f (z, 1)
    have hc : Continuous c := hf.continuous.comp (continuous_id.prodMk continuous_const)
    obtain ⟨i, hi, -⟩ := T.exists_inner_subset_of_isPreconnected (C := range c) (range_nonempty c)
      (isPreconnected_range hc) (range_subset_iff.2 fun z => hbd ⟨(z, 1), rfl, rfl⟩)
      (forall_mem_range.2 fun z h => disjoint_left.1 hdisj (mem_range_self (z, 1)) h)
    exact absurd (fun a b h => congrArg Prod.fst (hf.injective h))
      ((T.edge i).not_injective_of_circle hc hi)

/-- The class of a boundary curve is a power of `v` times that of a link on a boundary edge. -/
theorem exists_isEdgeLink_of_isBoundaryCurve (hb : S.BoundaryMarked) {L : Link S}
    (hL : L.IsBoundaryCurve) (R : Type*) [CommRing R] (v : Rˣ) :
    ∃ (i : Fin T.numEdges) (L' : Link S) (n : ℤ), T.gluing.IsBoundaryEdge i ∧ T.IsEdgeLink i L' ∧
      MullerAlgebra.mk R v L = ((v ^ n : Rˣ) : R) • MullerAlgebra.mk R v L' := by
  obtain ⟨i, hi, hall, hH⟩ := T.exists_edge_homotopy_of_isBoundaryCurve hL
  obtain ⟨hn, hirr, -⟩ := hL
  obtain ⟨⟨D, height, h₁, h₂, h₃⟩, hD, hsame, hflat⟩ :=
    L.exists_sameCrossings_flat hb hall hirr.1
  obtain rfl : D = L.toCurveDiagram := hD
  exact ⟨i, ⟨L.toCurveDiagram, height, h₁, h₂, h₃⟩, _, hi,
    ⟨⟨hn, hirr, fun k => ⟨hall k, fun _ => hflat k 0 1⟩⟩, hH⟩,
    MullerAlgebra.mk_eq_smul_of_sameCrossings hsame⟩

variable {k : Type*} [CommRing k] {v : kˣ}
  {φ : MullerAlgebra S k v →ₐ[k] BasedQuantumTorus v T.gluing.orientationMatrix}

/-- An embedding in the torus of a triangulation which sends edges to generators extends to the
localised skein algebra. -/
theorem exists_injective_localized_of_boundaryMarked (hb : S.BoundaryMarked)
    (hφ : Function.Injective φ) (hlink : ∀ i, ∃ L, T.IsEdgeLink i L)
    (hval : ∀ i L, T.IsEdgeLink i L →
      φ (MullerAlgebra.mk k v L) = BasedQuantumTorus.gen v T.gluing.orientationMatrix i) :
    ∃ ψ : LocalizedSkeinAlgebra S k v →ₐ[k] BasedQuantumTorus v T.gluing.orientationMatrix,
      Function.Injective ψ ∧ ψ.comp (MullerAlgebra.toLocalized k v) = φ :=
  T.exists_injective_localized hφ hlink hval fun L hL => by
    obtain ⟨i, L', n, hi, hL', e⟩ := T.exists_isEdgeLink_of_isBoundaryCurve hb hL k v
    exact ⟨i, v ^ n, by rw [e, map_smul, hval i L' hL'],
      fun a ha => T.orientationMatrix_mulVec_eq_zero hb hi ha⟩

variable {T} {D : Type*} [DivisionRing D] [Algebra k D] {ι : MullerAlgebra S k v →ₐ[k] D}
  {Q : QuantumSeed v D T.gluing.interiorEdges}

/-- In a division ring with a seed of the triangulation the localised skein algebra embeds in the
torus of the seed, once the Muller algebra embeds in the torus with edges going to generators. -/
theorem IsTriangulationSeed.exists_injective_localized_of_boundaryMarked
    (hQ : T.IsTriangulationSeed ι Q) (hφ : Function.Injective φ)
    (hval : ∀ i L, T.IsEdgeLink i L →
      φ (MullerAlgebra.mk k v L) = BasedQuantumTorus.gen v T.gluing.orientationMatrix i) :
    ∃ e : LocalizedSkeinAlgebra S k v →ₐ[k] D, Function.Injective e ∧
      e.comp (MullerAlgebra.toLocalized k v) = ι ∧ e.range ≤ Q.laurentTorus :=
  hQ.exists_injective_localized hφ hval fun L hL => by
    obtain ⟨i, L', n, hi, hL', e⟩ := T.exists_isEdgeLink_of_isBoundaryCurve hQ.1 hL k v
    exact ⟨i, v ^ n, by rw [e, map_smul, hval i L' hL'],
      fun a ha => T.orientationMatrix_mulVec_eq_zero hQ.1 hi ha⟩

end IdealTriangulation

end Canon
