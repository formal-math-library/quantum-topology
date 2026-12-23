import Canon.Other.Proofs.Lemmas.Analysis.SmoothExtension
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.LineEnds
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Recollar
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Rescale
import Canon.Other.Proofs.TQFT.NonSemisimple.Pants

/-!
# Planar cobordisms whose arcs run along the lines of their collars

When the arcs of a planar cobordism run near their free ends along the lines of the two collars,
and the pushed vectors of the marked points stay parallel there to the framing of the plane, a
positive scaling of the framing makes short pieces of the two collars adapted and keeps the
cobordism planar.

## Main definitions

* `Canon.Bordism.RunsAlongLines`, `Canon.DecoratedCobordism.shrinkCollars`

## Main results

* `Canon.Bordism.HasGraphEnds.exists_line_of_radial`
* `Canon.DecoratedCobordism.IsPlanarIn.exists_adapted`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

open Canon.Manifold

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace EmbeddedRibbonGraph

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open Bordism (endTime contDiff_endTime endTime_endTime)

omit [FiniteDimensional ℝ E] in
/-- Positive factors given near the ends of the arcs extend to a scaling. -/
theorem exists_isScaling_of_ends (G : EmbeddedRibbonGraph κ Coupon I M)
    {g : Fin G.numEdges → Fin 2 → ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ i b, ContDiffOn ℝ ∞ (g i b) (Icc 0 δ))
    (hpos : ∀ i b, ∀ u ∈ Icc 0 δ, 0 < g i b u) :
    ∃ f, G.IsScaling f ∧ ∃ δ' > 0, ∀ i b, ∀ u ∈ Icc 0 δ',
      u ∈ Icc 0 δ ∧ f (.inr i) (endTime b u) = g i b u := by
  choose G' hG' hGg using fun i b => exists_contDiff_eqOn_Icc hδ (hg i b)
  set ρ := min δ (1 / 4) with hρdef
  have hρ : 0 < ρ := lt_min hδ (by norm_num)
  set l : ℝ → ℝ := fun u => 1 - Real.smoothTransition (2 * u / ρ - 1) with hldef
  have hl : ContDiff ℝ ∞ l :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).div_const ρ).sub contDiff_const))
  have hl0 : ∀ {u}, ρ ≤ u → l u = 0 := fun {u} hu => by
    rw [hldef, sub_eq_zero, eq_comm]
    refine Real.smoothTransition.one_of_one_le ?_
    have : 1 ≤ u / ρ := (one_le_div hρ).2 hu
    rw [mul_div_assoc]
    linarith
  have hl1 : ∀ {u}, u ≤ ρ / 2 → l u = 1 := fun {u} hu => by
    rw [hldef, sub_eq_self]
    refine Real.smoothTransition.zero_of_nonpos ?_
    have : u / ρ ≤ 1 / 2 := (div_le_iff₀ hρ).2 (by linarith)
    rw [mul_div_assoc]
    linarith
  have hlI : ∀ u, l u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  refine ⟨Sum.elim (fun _ _ => 1) fun i t => 1 + l t * (G' i 0 t - 1) +
    l (1 - t) * (G' i 1 (1 - t) - 1), ⟨?_, fun i t => rfl, ?_⟩, ρ / 2, by linarith,
    fun i b u hu => ?_⟩
  · rintro (i | i)
    · exact contDiffOn_const
    · exact ((contDiff_const.add (hl.mul ((hG' i 0).sub contDiff_const))).add
        ((hl.comp (contDiff_const.sub contDiff_id)).mul
          (((hG' i 1).comp (contDiff_const.sub contDiff_id)).sub contDiff_const))).contDiffOn
  · rintro (i | i) t ht
    · exact one_pos
    have hconv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ b, 0 < 1 + l u * (G' i b u - 1) := fun u hu b => by
      rcases le_total ρ u with h | h
      · rw [hl0 h]; simp
      have hm : u ∈ Icc 0 δ := ⟨hu.1, h.trans (min_le_left _ _)⟩
      have hp := hGg i b hm ▸ hpos i b u hm
      rcases (hlI u).2.lt_or_eq with h' | h'
      · nlinarith [mul_nonneg (hlI u).1 hp.le]
      · rw [h']; simpa using hp
    rcases le_total ρ t with h | h
    · have := hconv (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ 1
      simp only [Sum.elim_inr]
      rw [hl0 h, zero_mul, add_zero]
      exact this
    · have hz : l (1 - t) = 0 := hl0 (by linarith [min_le_right δ (1 / 4 : ℝ)])
      have := hconv t ht 0
      simp only [Sum.elim_inr]
      rw [hz, zero_mul, add_zero]
      exact this
  · have hρ4 : ρ ≤ 1 / 4 := min_le_right _ _
    have hm : u ∈ Icc 0 δ := ⟨hu.1, by linarith [hu.2, min_le_left δ (1 / 4 : ℝ)]⟩
    refine ⟨hm, ?_⟩
    have h1 : l u = 1 := hl1 hu.2
    have h0 : l (1 - u) = 0 := hl0 (by linarith [hu.2])
    simp only [Sum.elim_inr]
    rw [← hGg i b hm]
    fin_cases b <;> simp [endTime, h1, h0, sub_sub_cancel]

end EmbeddedRibbonGraph

namespace Bordism

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {X Y : ClosedOrientedManifold 2} (B : Bordism X Y)

/-- Near each free end at the outgoing boundary the arc runs along the line of the collar over
its point, where the pushed vector of the point is, in space, a positive multiple of the framing
of the plane. -/
def RunsAlongLines (G : EmbeddedRibbonGraph κ Coupon (collarModel 2) B.carrier)
    (P : EndPoints κ Y) (ι : B.carrier → E3) : Prop :=
  ∀ j i b e, G.endpoint (i, b) = Sum.inr e →
    G.curve (Sum.inr i) ((b : ℕ) : ℝ) = B.outFace (P.point j) →
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ h 0 = 0 ∧ 0 < deriv h 0 ∧ ∀ᶠ u in 𝓝[≥] 0,
      G.curve (Sum.inr i) (endTime b u) = B.outCollar (P.point j, halfLineMk (h u)) ∧
      ∃ a : ℝ, 0 < a ∧ differential (collarModel 2) (𝓡 3) ι
          (B.outCollar (P.point j, halfLineMk (h u)))
          (differential (collarModel 2) (collarModel 2) B.outCollar
            (P.point j, halfLineMk (h u)) (P.vector j, 0)) =
        a • planeFraming (differential (collarModel 2) (𝓡 3) ι
          (G.curve (Sum.inr i) (endTime b u)) (G.velocity (Sum.inr i) (endTime b u)))

variable {B} {G : EmbeddedRibbonGraph κ Coupon (collarModel 2) B.carrier} {P : EndPoints κ Y}

/-- The factor that turns a planar framing into the pushed vector near an end on a line. -/
theorem RunsAlongLines.exists_factor {ι : B.carrier → E3} (hL : B.RunsAlongLines G P ι)
    (hι : ContMDiff (collarModel 2) (𝓡 3) ∞ ι)
    (hd : ∀ x, Injective (differential (collarModel 2) (𝓡 3) ι x))
    (hband : ∀ e, ∀ t ∈ G.domain e, ∃ a : ℝ, 0 < a ∧
      differential (collarModel 2) (𝓡 3) ι (G.curve e t) (G.band e t).2 =
        a • planeFraming (differential (collarModel 2) (𝓡 3) ι (G.curve e t) (G.velocity e t)))
    {j i b e} (he : G.endpoint (i, b) = Sum.inr e)
    (hp : G.curve (Sum.inr i) ((b : ℕ) : ℝ) = B.outFace (P.point j)) :
    ∃ (h g : ℝ → ℝ) (δ : ℝ), ContDiff ℝ ∞ h ∧ h 0 = 0 ∧ 0 < deriv h 0 ∧ 0 < δ ∧
      ContDiffOn ℝ ∞ g (Icc 0 δ) ∧ ∀ u ∈ Icc 0 δ, 0 < g u ∧
        G.curve (Sum.inr i) (endTime b u) = B.outCollar (P.point j, halfLineMk (h u)) ∧
        g u • ((G.band (Sum.inr i) (endTime b u)).2 :
            EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          differential (collarModel 2) (collarModel 2) B.outCollar
            (P.point j, halfLineMk (h u)) (P.vector j, 0) := by
  obtain ⟨h, hh, h0, hh0, hev⟩ := hL j i b e he hp
  have hmono : ∀ᶠ u in 𝓝[≥] (0 : ℝ), 0 < deriv h u := nhdsWithin_le_nhds
    ((hh.continuous_deriv (by simp)).continuousAt.eventually (eventually_gt_nhds hh0))
  obtain ⟨δ₀, hδ₀, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (hev.and hmono)
  set δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hsub' : ∀ u ∈ Icc 0 δ, u ∈ Icc 0 δ₀ := fun u hu => ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
  have hI : ∀ u ∈ Icc 0 δ, endTime b u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    endTime_mem ⟨hu.1, hu.2.trans (min_le_right _ _)⟩
  have hnn : ∀ u ∈ Icc 0 δ, 0 ≤ h u := fun u hu =>
    h0 ▸ (strictMonoOn_of_deriv_pos (convex_Icc 0 δ) hh.continuous.continuousOn fun v hv =>
      (hsub (hsub' v (interior_subset hv))).2).monotoneOn (left_mem_Icc.2 hδ.le) hu hu.1
  let W : ℝ → E3 := fun u => differential (collarModel 2) (𝓡 3) ι
    (B.outCollar (P.point j, halfLineMk (h u)))
    (differential (collarModel 2) (collarModel 2) B.outCollar
      (P.point j, halfLineMk (h u)) (P.vector j, 0))
  let Z : ℝ → E3 := fun u => differential (collarModel 2) (𝓡 3) ι
    (G.curve (Sum.inr i) (endTime b u)) (G.band (Sum.inr i) (endTime b u)).2
  have hsnd := contMDiff_snd_tangentBundle_modelSpace E3 𝓘(ℝ, E3) (n := ∞)
  have hT := hι.contMDiff_tangentMap (m := ∞) le_rfl
  have hZ : ContDiffOn ℝ ∞ Z (Icc 0 δ) :=
    (hsnd.comp_contMDiffOn (hT.comp_contMDiffOn ((G.smooth_edge i).comp
      (contDiff_endTime b).contMDiff.contMDiffOn hI))).contDiffOn
  have hW : ContDiffOn ℝ ∞ W (Icc 0 δ) := by
    have hs : ContMDiffOn 𝓘(ℝ) (𝓡∂ 1) ∞ (fun u => halfLineMk (h u)) (Icc 0 δ) :=
      contMDiffOn_halfLineMk.comp hh.contMDiff.contMDiffOn fun u hu => hnn u hu
    exact (hsnd.comp_contMDiffOn (hT.comp_contMDiffOn
      (((B.isLocalDiffeomorph_outCollar.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp
        contMDiff_equivTangentBundleProd_symm).comp_contMDiffOn
          ((contMDiffOn_const (c := (⟨P.point j, P.vector j⟩ :
            TangentBundle (𝓡 2) Y.carrier))).prodMk
              ((Bundle.contMDiff_zeroSection ℝ
                (TangentSpace (𝓡∂ 1) : EuclideanHalfSpace 1 → Type _)).comp_contMDiffOn hs))))
      ).contDiffOn
  have hZ0 : ∀ u ∈ Icc 0 δ, Z u ≠ 0 := fun u hu e => by
    refine ((G.independent_edge i _ (hI u hu)).ne_zero 1)
      (hd (G.curve (Sum.inr i) (endTime b u)) ?_)
    exact e.trans (map_zero _).symm
  have key : ∀ u ∈ Icc 0 δ, ∃ c : ℝ, 0 < c ∧ W u = c • Z u := fun u hu => by
    obtain ⟨⟨-, a, ha, hWu⟩, -⟩ := hsub (hsub' u hu)
    obtain ⟨α, hα, hZu⟩ := hband (Sum.inr i) _ (hI u hu)
    refine ⟨a / α, div_pos ha hα, hWu.trans ?_⟩
    show _ = (a / α) • differential (collarModel 2) (𝓡 3) ι _ _
    rw [hZu, smul_smul, div_mul_cancel₀ _ hα.ne']
  refine ⟨h, fun u => inner ℝ (W u) (Z u) / inner ℝ (Z u) (Z u), δ, hh, h0, hh0, hδ,
    (hW.inner ℝ hZ).div (hZ.inner ℝ hZ) fun u hu => by simpa using hZ0 u hu, fun u hu => ?_⟩
  obtain ⟨c, hc, hWc⟩ := key u hu
  have hzz : inner ℝ (Z u) (Z u) ≠ 0 := by simpa using hZ0 u hu
  have hg : inner ℝ (W u) (Z u) / inner ℝ (Z u) (Z u) = c := by
    rw [hWc, real_inner_smul_left, mul_div_cancel_right₀ _ hzz]
  have hcur := (hsub (hsub' u hu)).1.1
  refine ⟨lt_of_lt_of_eq hc hg.symm, hcur, hd (G.curve (Sum.inr i) (endTime b u)) ?_⟩
  refine ((congrArg _ (congrArg (· • _) hg)).trans (map_smul _ c _)).trans (hWc.symm.trans ?_)
  show differential (collarModel 2) (𝓡 3) ι _ _ = _
  rw [hcur]

/-- In a collar that is radial in space up to a map that commutes with the framing of the plane, a
planar arc along the radius of a marked point runs along the line. -/
theorem HasGraphEnds.exists_line_of_radial (hG : B.HasGraphEnds G P) {ι : B.carrier → E3}
    (hι : ContMDiff (collarModel 2) (𝓡 3) ∞ ι) (hinj : Injective ι)
    (hband : ∀ e, ∀ t ∈ G.domain e, ∃ a : ℝ, 0 < a ∧
      differential (collarModel 2) (𝓡 3) ι (G.curve e t) (G.band e t).2 =
        a • planeFraming (differential (collarModel 2) (𝓡 3) ι (G.curve e t) (G.velocity e t)))
    {j : Fin P.num} {i : Fin G.numEdges} {b : Fin 2}
    (hp : G.curve (Sum.inr i) ((b : ℕ) : ℝ) = B.outFace (P.point j))
    {Φ : E3 → E3} {ρ h : ℝ → ℝ} {U : Y.carrier → E3} (hU : ContMDiff (𝓡 2) (𝓡 3) ∞ U)
    (hρ : ContDiff ℝ ∞ ρ) (hρ0 : 0 < ρ 0) (hρd : deriv ρ 0 ≠ 0)
    (hh : ContDiff ℝ ∞ h) (h0 : h 0 = 0) (hh0 : 0 < deriv h 0) (hy : U (P.point j) 1 = 0)
    (hΦ : ∀ᶠ x in 𝓝 (ρ 0 • U (P.point j)), DifferentiableAt ℝ Φ x ∧
      (x 1 = 0 → ∀ w : E3, w 1 = 0 →
        planeFraming (fderiv ℝ Φ x w) = fderiv ℝ Φ x (planeFraming w)))
    (hΦd : Injective (fderiv ℝ Φ (ρ 0 • U (P.point j))))
    (hc : ∀ᶠ q in 𝓝 (P.point j, (0 : EuclideanHalfSpace 1)),
      ι (B.outCollar q) = Φ (ρ (halfLineCoord q.2) • U q.1))
    (hcurve : ∀ᶠ u in 𝓝[≥] 0,
      ι (G.curve (Sum.inr i) (endTime b u)) = Φ (ρ (h u) • U (P.point j))) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ h 0 = 0 ∧ 0 < deriv h 0 ∧ ∀ᶠ u in 𝓝[≥] 0,
      G.curve (Sum.inr i) (endTime b u) = B.outCollar (P.point j, halfLineMk (h u)) ∧
      ∃ a : ℝ, 0 < a ∧ differential (collarModel 2) (𝓡 3) ι
          (B.outCollar (P.point j, halfLineMk (h u)))
          (differential (collarModel 2) (collarModel 2) B.outCollar
            (P.point j, halfLineMk (h u)) (P.vector j, 0)) =
        a • planeFraming (differential (collarModel 2) (𝓡 3) ι
          (G.curve (Sum.inr i) (endTime b u)) (G.velocity (Sum.inr i) (endTime b u))) := by
  refine ⟨h, hh, h0, hh0, ?_⟩
  obtain ⟨i', b', -, -, -, hp', -, ⟨a₀, ha₀, hv⟩, -⟩ := hG.marked j
  have hbI : ∀ c : Fin 2, ((c : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun c => by fin_cases c <;> simp
  obtain ⟨hii, hbb⟩ := Prod.ext_iff.1 (G.injOn_edge (x₁ := (i', ((b' : ℕ) : ℝ)))
    (x₂ := (i, ((b : ℕ) : ℝ))) (hbI b') (hbI b) (hp'.trans hp.symm))
  obtain rfl : i' = i := hii
  obtain rfl : b' = b :=
    Fin.ext (Nat.cast_injective (R := ℝ) (show ((b' : ℕ) : ℝ) = ((b : ℕ) : ℝ) from hbb))
  -- the radius, its speed and the height on a short interval
  set y := P.point j
  set s : ℝ := if b' = 0 then 1 else -1 with hs
  have hs2 : s * s = 1 := by rw [hs]; split_ifs <;> norm_num
  have hρh : Continuous fun u => ρ (h u) • U y :=
    (hρ.continuous.comp hh.continuous).smul continuous_const
  have hev₁ : ∀ᶠ u in 𝓝[≥] (0 : ℝ), 0 < deriv h u ∧ 0 < ρ (h u) ∧
      0 < deriv ρ 0 * deriv ρ (h u) := by
    refine nhdsWithin_le_nhds ((((hh.continuous_deriv (by simp)).continuousAt.eventually
      (eventually_gt_nhds hh0))).and (((hρ.continuous.comp hh.continuous).continuousAt.eventually
      (eventually_gt_nhds (show 0 < (ρ ∘ h) 0 by rw [comp_apply, h0]; exact hρ0))).and ?_))
    refine ((continuous_const.mul ((hρ.continuous_deriv (by simp)).comp
      hh.continuous)).continuousAt.eventually (eventually_gt_nhds ?_))
    show 0 < deriv ρ 0 * deriv ρ (h 0)
    rw [h0]
    exact mul_self_pos.2 hρd
  have hev₂ : ∀ᶠ u in 𝓝[≥] (0 : ℝ), DifferentiableAt ℝ Φ (ρ (h u) • U y) ∧
      ∀ w : E3, w 1 = 0 → planeFraming (fderiv ℝ Φ (ρ (h u) • U y) w) =
        fderiv ℝ Φ (ρ (h u) • U y) (planeFraming w) := by
    have hΦ' : ∀ᶠ u in 𝓝 (0 : ℝ), DifferentiableAt ℝ Φ (ρ (h u) • U y) ∧
        ((ρ (h u) • U y) 1 = 0 → ∀ w : E3, w 1 = 0 →
          planeFraming (fderiv ℝ Φ (ρ (h u) • U y) w) =
            fderiv ℝ Φ (ρ (h u) • U y) (planeFraming w)) :=
      hρh.tendsto' 0 (ρ 0 • U y) (by rw [h0]) |>.eventually hΦ
    refine nhdsWithin_le_nhds (hΦ'.mono fun u hu => ⟨hu.1, hu.2 ?_⟩)
    simp [hy]
  have hev₃ : ∀ᶠ u in 𝓝[≥] (0 : ℝ), ∀ᶠ q in 𝓝 (y, halfLineMk (h u)),
      ι (B.outCollar q) = Φ (ρ (halfLineCoord q.2) • U q.1) := by
    refine nhdsWithin_le_nhds ((continuous_const.prodMk
      (continuous_halfLineMk.comp hh.continuous)).continuousAt.eventually
      (p := fun q => ∀ᶠ q' in 𝓝 q, ι (B.outCollar q') = Φ (ρ (halfLineCoord q'.2) • U q'.1)) ?_)
    show ∀ᶠ q in 𝓝 (y, halfLineMk (h 0)), _
    rw [h0, halfLineMk_of_nonpos le_rfl]
    exact eventually_eventually_nhds.2 hc
  obtain ⟨a, ha, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
    ((hev₁.and hev₂).and (hev₃.and hcurve))
  set δ := min a 1
  have hδ : 0 < δ := lt_min ha one_pos
  have hsub' : Icc 0 δ ⊆ Icc 0 a := Icc_subset_Icc_right (min_le_left _ _)
  have hnn : ∀ u ∈ Icc 0 δ, 0 ≤ h u := fun u hu =>
    h0 ▸ (strictMonoOn_of_deriv_pos (convex_Icc 0 δ) hh.continuous.continuousOn fun v hv =>
      (hsub (hsub' (interior_subset hv))).1.1.1).monotoneOn (left_mem_Icc.2 hδ.le) hu hu.1
  have hI : ∀ u ∈ Icc 0 δ, endTime b' u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    endTime_mem ⟨hu.1, hu.2.trans (min_le_right _ _)⟩
  -- the pushed vector and the velocity in space
  let D : ℝ → E3 →L[ℝ] E3 := fun u => fderiv ℝ Φ (ρ (h u) • U y)
  let v : E3 := differential (𝓡 2) (𝓡 3) U y (P.vector j)
  have hW : ∀ u ∈ Icc 0 δ, differential (collarModel 2) (𝓡 3) ι
      (B.outCollar (y, halfLineMk (h u)))
      (differential (collarModel 2) (collarModel 2) B.outCollar (y, halfLineMk (h u))
        (P.vector j, 0)) = D u (ρ (h u) • v) := fun u hu => by
    obtain ⟨⟨-, hΦu, -⟩, hq, -⟩ := hsub (hsub' hu)
    have hz : halfLineCoord (halfLineMk (h u)) = h u := by
      rw [halfLineCoord_mk, max_eq_left (hnn u hu)]
    have hs₁ : HasMFDerivAt (𝓡 2) (collarModel 2) (fun y' : Y.carrier => (y', halfLineMk (h u))) y
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prod 0) :=
      (hasMFDerivAt_id _).prodMk (hasMFDerivAt_const _ _)
    have h₁ := ((hι _).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
      ((B.isLocalDiffeomorph_outCollar.mdifferentiable (by simp) _).hasMFDerivAt.comp y hs₁)
    have h₂ : HasMFDerivAt (𝓡 2) (𝓡 3) (fun y' => Φ (ρ (h u) • U y')) y
        ((fderiv ℝ Φ (ρ (h u) • U y)).comp ((ρ (h u) • ContinuousLinearMap.id ℝ E3).comp
          (mfderiv (𝓡 2) (𝓡 3) U y))) :=
      hΦu.hasFDerivAt.hasMFDerivAt.comp y
        ((ρ (h u) • ContinuousLinearMap.id ℝ E3).hasFDerivAt.hasMFDerivAt.comp y
          ((hU y).mdifferentiableAt (by simp)).hasMFDerivAt)
    have he : ι ∘ B.outCollar ∘ (fun y' : Y.carrier => (y', halfLineMk (h u))) =ᶠ[𝓝 y]
        fun y' => Φ (ρ (h u) • U y') :=
      ((continuous_id.prodMk continuous_const).continuousAt.eventually hq).mono fun y' hy' => by
        simpa [hz] using hy'
    exact DFunLike.congr_fun (hasMFDerivAt_unique (h₁.congr_of_eventuallyEq he.symm) h₂)
      (P.vector j)
  have hV : ∀ u ∈ Ico 0 δ, differential (collarModel 2) (𝓡 3) ι
      (G.curve (Sum.inr i') (endTime b' u)) (G.velocity (Sum.inr i') (endTime b' u)) =
        (deriv ρ (h u) * deriv h u * s) • D u (U y) := fun u hu => by
    set t := endTime b' u with ht
    have htI := hI u (Ico_subset_Icc_self hu)
    have hu' : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc one_pos t htI
    have he : ι ∘ G.curve (Sum.inr i') =ᶠ[𝓝[Icc 0 1] t]
        fun τ => Φ (ρ (h (endTime b' τ)) • U y) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((contDiff_endTime b').continuous.continuousAt.eventually
          (eventually_lt_nhds (show endTime b' t < δ by rw [ht, endTime_endTime]; exact hu.2)))]
        with τ hτ hτ'
      have := (hsub (hsub' ⟨(endTime_mem hτ).1, hτ'.le⟩)).2.2
      rwa [endTime_endTime] at this
    have hd : HasDerivAt (fun τ => Φ (ρ (h (endTime b' τ)) • U y))
        (fderiv ℝ Φ (ρ (h u) • U y) ((deriv ρ (h u) * (deriv h u * s)) • U y)) t := by
      have hτ : endTime b' t = u := endTime_endTime _ _
      have h₁ : HasDerivAt (fun τ => ρ (h (endTime b' τ)) • U y)
          ((deriv ρ (h u) * (deriv h u * s)) • U y) t := by
        have := (((hρ.differentiable (by simp) (h (endTime b' t))).hasDerivAt.comp t
          ((hh.differentiable (by simp) (endTime b' t)).hasDerivAt.comp t
            (hasDerivAt_endTime b' t)))).smul_const (U y)
        rwa [hτ] at this
      have hΦu := (hsub (hsub' (Ico_subset_Icc_self hu))).1.2.1.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt_of_eq t hΦu h₁ (by rw [hτ])
    have hcur : MDifferentiableWithinAt 𝓘(ℝ) (collarModel 2) (G.curve (Sum.inr i')) (Icc 0 1) t :=
      G.mdifferentiableWithinAt_curve (Sum.inr i') htI
    have hc' := mfderiv_comp_mfderivWithin t ((hι _).mdifferentiableAt (by simp)) hcur
      hu'.uniqueMDiffWithinAt
    rw [mfderivWithin_eq_fderivWithin] at hc'
    have h₃ := (hd.hasDerivWithinAt.congr_of_eventuallyEq he
      (he.self_of_nhdsWithin htI)).derivWithin hu'
    rw [← fderivWithin_derivWithin] at h₃
    refine ((DFunLike.congr_fun hc' (1 : ℝ)).symm.trans h₃).trans ?_
    rw [map_smul, mul_assoc]
  have hlin : ∀ (c : ℝ) (w : E3), planeFraming (c • w) = c • planeFraming w := fun c w => by
    ext k; fin_cases k <;> simp [planeFraming]
  have hPV : ∀ u ∈ Ico 0 δ, planeFraming (differential (collarModel 2) (𝓡 3) ι
      (G.curve (Sum.inr i') (endTime b' u)) (G.velocity (Sum.inr i') (endTime b' u))) =
        (deriv ρ (h u) * deriv h u * s) • D u (planeFraming (U y)) := fun u hu => by
    rw [hV u hu, hlin, (hsub (hsub' (Ico_subset_Icc_self hu))).1.2.2 _ hy]
  -- at the end the pushed vector is along the framing
  obtain ⟨α, hα, hα'⟩ := hband (Sum.inr i') _ (hbI b')
  have hv0 : ρ 0 • v = (a₀⁻¹ * α *
      (deriv ρ 0 * deriv h 0 * s)) • planeFraming (U y) := by
    have h1 := hW 0 (left_mem_Icc.2 hδ.le)
    have h2 := hPV 0 ⟨le_rfl, hδ⟩
    rw [endTime_zero, h0] at h2
    rw [h0, halfLineMk_of_nonpos le_rfl] at h1
    refine hΦd ?_
    have hD : D 0 = fderiv ℝ Φ (ρ 0 • U y) := by show fderiv ℝ Φ (ρ (h 0) • U y) = _; rw [h0]
    rw [← hD, ← h1, map_smul, mul_smul, ← h2, mul_smul, ← hα']
    have hface : differential (𝓡 2) (collarModel 2) B.outFace y (P.vector j) =
        differential (collarModel 2) (collarModel 2) B.outCollar (y, 0) (P.vector j, 0) :=
      DFunLike.congr_fun (((B.isLocalDiffeomorph_outCollar.mdifferentiable (by simp)
        _).hasMFDerivAt.comp y ((hasMFDerivAt_id (I := 𝓡 2) y).prodMk
          (hasMFDerivAt_const (0 : EuclideanHalfSpace 1) _))).mfderiv) (P.vector j)
    refine Eq.trans ?_ (congrArg (a₀⁻¹ • ·)
      (congrArg (differential (collarModel 2) (𝓡 3) ι _) hv)).symm
    rw [map_smul, smul_smul, inv_mul_cancel₀ ha₀.ne', one_smul, hface,
      show B.outCollar (y, 0) = G.curve (Sum.inr i') ((b' : ℕ) : ℝ) from hp.symm]
  refine mem_of_superset (Ico_mem_nhdsGE hδ) fun u hu => ?_
  obtain ⟨⟨⟨hhu, hρu, hρρ⟩, -⟩, hq, hcu⟩ := hsub (hsub' (Ico_subset_Icc_self hu))
  refine ⟨hinj (hcu.trans ?_), ρ (h u) / ρ 0 * (a₀⁻¹ * α) * deriv h 0 / deriv h u *
      (deriv ρ 0 * deriv ρ (h u) / (deriv ρ (h u) * deriv ρ (h u))), ?_, ?_⟩
  · rw [hq.self_of_nhds, halfLineCoord_mk, max_eq_left (hnn u (Ico_subset_Icc_self hu))]
  · have hne : deriv ρ (h u) ≠ 0 := fun e => by simp [e] at hρρ
    have := mul_self_pos.2 hne
    positivity
  · rw [hW u (Ico_subset_Icc_self hu), hPV u hu,
      show v = (ρ 0)⁻¹ • (ρ 0 • v) by rw [inv_smul_smul₀ hρ0.ne'], hv0, map_smul, map_smul,
      map_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    have hne : deriv ρ (h u) ≠ 0 := fun e => by simp [e] at hρρ
    field_simp

variable {d : ℕ} {V V' : ClosedOrientedManifold d}

/-- Short pieces of the two collars are collars. -/
theorem areCollars_shrink (W : Bordism V V') {η : ℝ} (hη : 0 < η) :
    W.AreCollars (W.inCollar ∘ Prod.map id (shrinkCoord η))
      (W.outCollar ∘ Prod.map id (shrinkCoord η)) where
  isOpenEmbedding_left := (W.shrinkIn hη).isOpenEmbedding_inCollar
  isOpenEmbedding_right := (W.shrinkOut hη).isOpenEmbedding_outCollar
  isLocalDiffeomorph_left := (W.shrinkIn hη).isLocalDiffeomorph_inCollar
  isLocalDiffeomorph_right := (W.shrinkOut hη).isLocalDiffeomorph_outCollar
  isOrientationPreserving := (W.shrinkIn hη).isOrientationPreserving_inCollar
  isOrientationReversing := (W.shrinkOut hη).isOrientationReversing_outCollar
  disjoint := W.disjoint_collars.mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  inFace_eq x := congrArg (fun z => W.inCollar (x, z)) (shrinkCoord_zero hη)
  outFace_eq y := congrArg (fun z => W.outCollar (y, z)) (shrinkCoord_zero hη)

end Bordism

namespace DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {R S : DecoratedSurface r}

/-- The cobordism with short pieces of its collars. -/
@[reducible]
def shrinkCollars (M : DecoratedCobordism R S) {η : ℝ} (hη : 0 < η) : DecoratedCobordism R S :=
  M.withCollars (M.bordism.areCollars_shrink hη)

variable {M : DecoratedCobordism R S} {D : Set E3} {ι : M.Carrier → E3}

/-- A planar cobordism stays planar when its framing is scaled and its collars are shortened. -/
theorem IsPlanarIn.shrinkCollars_rescale (h : M.IsPlanarIn D ι) {f : M.graph.Strand → ℝ → ℝ}
    (hf : M.graph.IsScaling f) {η : ℝ} (hη : 0 < η) :
    ((M.rescale hf).shrinkCollars hη).IsPlanarIn D ι := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, himg, hband, hzero⟩ := h
  refine ⟨h₁, h₂, h₃, h₄, h₅, fun x hx => himg x ((M.graph.image_rescale hf).subset hx),
    fun e t ht => ?_, fun p q γ hp hq hγ => ?_⟩
  · rcases e with e | e
    · obtain ⟨a, ha, hb⟩ := hband (Sum.inl e) t ht
      refine ⟨f (Sum.inl e) t * a, mul_pos (hf.pos (Sum.inl e) t ht) ha, ?_⟩
      refine (map_smul (differential (collarModel 2) (𝓡 3) ι (M.graph.curve (Sum.inl e) t))
        (f (Sum.inl e) t) _).trans ?_
      exact ((congrArg _ hb).trans (smul_smul _ _ _) : _)
    · obtain ⟨a, ha, hb⟩ := hband (Sum.inr e) t ht
      refine ⟨f (Sum.inr e) t * a, mul_pos (hf.pos (Sum.inr e) t ht) ha, ?_⟩
      refine (map_smul (differential (collarModel 2) (𝓡 3) ι (M.graph.curve (Sum.inr e) t))
        (f (Sum.inr e) t) _).trans ?_
      exact ((congrArg _ hb).trans (smul_smul _ _ _) : _)
  · have hbase : ((M.rescale hf).shrinkCollars hη).basePoints = M.basePoints := by
      show _ ∪ _ = _
      rw [Bordism.inFace_withCollars ((M.rescale hf).bordism.areCollars_shrink hη),
        Bordism.outFace_withCollars ((M.rescale hf).bordism.areCollars_shrink hη)]
      rfl
    have hp' : p.1 ∈ M.basePoints := hbase.subset hp
    have hq' : q.1 ∈ M.basePoints := hbase.subset hq
    refine ((RelativeCohomologyOne.pathValue_map _ _ γ hp hq _).trans
      (RelativeCohomologyOne.pathValue_map _ _ _ _ _ M.omega)).trans (hzero _ _ _ hp' hq' hγ)

/-- A planar cobordism whose arcs run along the lines of its collars has, after a scaling of the
framing, adapted short collars, still planar. -/
theorem IsPlanarIn.exists_adapted (h : M.IsPlanarIn D ι)
    (hin : M.bordism.reverse.RunsAlongLines M.graph R.startPoints ι)
    (hout : M.bordism.RunsAlongLines M.graph S.endPoints ι) :
    ∃ (f : M.graph.Strand → ℝ → ℝ) (hf : M.graph.IsScaling f) (η : ℝ) (hη : 0 < η),
      ((M.rescale hf).shrinkCollars hη).HasAdaptedCollar ∧
      ((M.rescale hf).shrinkCollars hη).HasAdaptedInCollar ∧
      ((M.rescale hf).shrinkCollars hη).IsPlanarIn D ι := by
  obtain ⟨hs, -, hd, -, -, -, hband, -⟩ := id h
  have key : ∀ i b, ∃ (g : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ ContDiffOn ℝ ∞ g (Icc 0 δ) ∧
      (∀ u ∈ Icc 0 δ, 0 < g u) ∧
      (∀ j e, M.graph.endpoint (i, b) = Sum.inr e →
        M.graph.curve (Sum.inr i) ((b : ℕ) : ℝ) = M.bordism.inFace (R.startPoints.point j) →
        ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ h 0 = 0 ∧ 0 < deriv h 0 ∧ ∀ u ∈ Icc 0 δ,
          M.graph.curve (Sum.inr i) (Bordism.endTime b u) =
            M.bordism.inCollar (R.startPoints.point j, halfLineMk (h u)) ∧
          g u • ((M.graph.band (Sum.inr i) (Bordism.endTime b u)).2 :
              EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
            differential (collarModel 2) (collarModel 2) M.bordism.inCollar
              (R.startPoints.point j, halfLineMk (h u)) (R.startPoints.vector j, 0)) ∧
      ∀ j e, M.graph.endpoint (i, b) = Sum.inr e →
        M.graph.curve (Sum.inr i) ((b : ℕ) : ℝ) = M.bordism.outFace (S.endPoints.point j) →
        ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ h 0 = 0 ∧ 0 < deriv h 0 ∧ ∀ u ∈ Icc 0 δ,
          M.graph.curve (Sum.inr i) (Bordism.endTime b u) =
            M.bordism.outCollar (S.endPoints.point j, halfLineMk (h u)) ∧
          g u • ((M.graph.band (Sum.inr i) (Bordism.endTime b u)).2 :
              EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
            differential (collarModel 2) (collarModel 2) M.bordism.outCollar
              (S.endPoints.point j, halfLineMk (h u)) (S.endPoints.vector j, 0) := fun i b => by
    rcases he : M.graph.endpoint (i, b) with c | e
    · exact ⟨fun _ => 1, 1, one_pos, contDiffOn_const, fun _ _ => one_pos,
        fun _ _ h => (Sum.inl_ne_inr h).elim, fun _ _ h => (Sum.inl_ne_inr h).elim⟩
    have hm := M.isMarkedEnd i b e he
    rcases hp : M.endEquiv e with p | p <;> rw [hp] at hm
    · obtain ⟨hh, g, δ, h1, h2, h3, hδ, hg, hgu⟩ :=
        hin.exists_factor hs hd hband (j := p) he hm.1.2.1
      refine ⟨g, δ, hδ, hg, fun u hu => (hgu u hu).1, fun j e' _ hj => ?_,
        fun j e' _ hj => absurd (hm.1.2.1.symm.trans hj) (M.bordism.inFace_ne_outFace _ _)⟩
      obtain rfl : p = j := R.injective_point
        (M.bordism.injective_inFace (hm.1.2.1.symm.trans hj))
      exact ⟨hh, h1, h2, h3, fun u hu => (hgu u hu).2⟩
    · obtain ⟨hh, g, δ, h1, h2, h3, hδ, hg, hgu⟩ :=
        hout.exists_factor hs hd hband (j := p) he hm.1.2.1
      refine ⟨g, δ, hδ, hg, fun u hu => (hgu u hu).1,
        fun j e' _ hj => absurd (hj.symm.trans hm.1.2.1) (M.bordism.inFace_ne_outFace _ _),
        fun j e' _ hj => ?_⟩
      obtain rfl : p = j := S.injective_point
        (M.bordism.injective_outFace (hm.1.2.1.symm.trans hj))
      exact ⟨hh, h1, h2, h3, fun u hu => (hgu u hu).2⟩
  choose g δ hδ hg hgpos hgin hgout using key
  obtain ⟨δ₀, hδ₀, hle⟩ : ∃ δ₀ > 0, ∀ i b, δ₀ ≤ δ i b :=
    ⟨(insert (1 : ℝ) (Finset.univ.image fun q : Fin M.graph.numEdges × Fin 2 =>
        δ q.1 q.2)).min' (Finset.insert_nonempty _ _),
      (Finset.lt_min'_iff _ _).2 fun z hz => by
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact one_pos
        · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hz
          exact hδ q.1 q.2,
      fun i b => Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ (i, b))))⟩
  have hsub : ∀ i b, Icc 0 δ₀ ⊆ Icc 0 (δ i b) := fun i b => Icc_subset_Icc_right (hle i b)
  obtain ⟨f, hf, δ', hδ', hfg⟩ := M.graph.exists_isScaling_of_ends hδ₀
    (fun i b => (hg i b).mono (hsub i b)) fun i b u hu => hgpos i b u (hsub i b hu)
  obtain ⟨ηI, hηI, hI⟩ := (M.rescale hf).hasGraphEnds_reverse.exists_shrink_straightEnds
    fun j i b e he hj => by
      obtain ⟨h, hh, h0, hpos, hu⟩ := hgin i b j e he hj
      refine ⟨h, hh, h0, hpos, mem_of_superset (Icc_mem_nhdsGE hδ') fun u hu' => ?_⟩
      obtain ⟨hu₀, hfu⟩ := hfg i b u hu'
      obtain ⟨hcur, hb⟩ := hu u (hsub i b hu₀)
      refine ⟨hcur, Eq.trans ?_ hb⟩
      exact congrArg (fun c : ℝ => c • ((M.graph.band (Sum.inr i) (Bordism.endTime b u)).2 :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))) hfu
  obtain ⟨ηO, hηO, hO⟩ := (M.rescale hf).hasGraphEnds.exists_shrink_straightEnds
    fun j i b e he hj => by
      obtain ⟨h, hh, h0, hpos, hu⟩ := hgout i b j e he hj
      refine ⟨h, hh, h0, hpos, mem_of_superset (Icc_mem_nhdsGE hδ') fun u hu' => ?_⟩
      obtain ⟨hu₀, hfu⟩ := hfg i b u hu'
      obtain ⟨hcur, hb⟩ := hu u (hsub i b hu₀)
      refine ⟨hcur, Eq.trans ?_ hb⟩
      exact congrArg (fun c : ℝ => c • ((M.graph.band (Sum.inr i) (Bordism.endTime b u)).2 :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))) hfu
  have hη : 0 < min ηI ηO := lt_min hηI hηO
  obtain ⟨sI, fI⟩ := hI _ hη (min_le_left _ _)
  obtain ⟨sO, fO⟩ := hO _ hη (min_le_right _ _)
  exact ⟨f, hf, _, hη,
    ⟨⟨sO.isOpenEmbedding, sO.isLocalDiffeomorph, sO.isOrientationReversing, fun _ => rfl,
      subset_rfl, sO.line_mem, sO.coupon_notMem, sO.loop_notMem, sO.strand⟩, fO⟩,
    ⟨⟨sI.isOpenEmbedding, sI.isLocalDiffeomorph, sI.isOrientationReversing, fun _ => rfl,
      subset_rfl, sI.line_mem, sI.coupon_notMem, sI.loop_notMem, sI.strand⟩, fI⟩,
    h.shrinkCollars_rescale hf hη⟩

end DecoratedCobordism

end Canon

end
