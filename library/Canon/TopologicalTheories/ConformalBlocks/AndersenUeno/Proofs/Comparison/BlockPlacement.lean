/-
Upright diffeomorphisms which place points of the equator at the standard points.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.BlockDilation
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereGeneration
import Canon.Lemmas.FloerAnalysis.BP.PlaneSeparable
import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.Lemmas.Tangle.ProductClass

/-!
# Placing points of the equator at the standard points

Increasing real numbers of the chart centred at a point of the equator go, by a shear along the
real axis which is the identity near infinity and a rotation about the polar axis, to the standard
points, and the intervals between them onto the arcs between those.

## Main results

* `FarTopology.ConformalBlocks.isUpright_of_strip`: a map which keeps the imaginary part near the
  real axis and is the identity near infinity is upright.
* `FarTopology.ConformalBlocks.exists_placement`: the diffeomorphism.
-/

open BordismB BordismB.MarkedSurface
open scoped Manifold ContDiff Topology
open Filter Set

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace FarTopology.ConformalBlocks

/-- **A diffeomorphism which keeps the height in a strip about the real axis of a chart**, and is
the identity near the antipode of its centre, is upright. -/
theorem isUpright_of_strip (α : ℝ)
    {Ψ : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier}
    (hp : (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2) Ψ) {g : ℂ → ℂ}
    (hg : Differentiable ℝ g) (he : ∀ z, Ψ (equatorChart α z) = equatorChart α (g z))
    (hstrip : ∀ x s : ℝ, |s| ≤ 1 →
      g ((x : ℂ) + (s : ℂ) * Complex.I) = ((g x).re : ℂ) + (s : ℂ) * Complex.I)
    (hinf : ∀ᶠ q in 𝓝 (equatorChart (α - Real.pi) 0), Ψ q = q) : IsUpright Ψ := by
  have hre : ∀ t : ℝ, g (t : ℂ) = ((g t).re : ℂ) := fun t => by simpa using hstrip t 0 (by simp)
  refine isUpright_of_charts α hp (fun x => ?_) ?_
  · refine ⟨α, (g x).re, 1, g, fderiv ℝ g x, one_pos, ?_, hre x, (hg x).hasFDerivAt,
      Eventually.of_forall fun t => by rw [hre t, Complex.ofReal_im], Eventually.of_forall he⟩
    have h1 : HasDerivAt (fun s : ℝ => (x : ℂ) + (s : ℂ) * Complex.I) Complex.I 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).const_add
        (x : ℂ)
    have h2 : HasDerivAt (fun s : ℝ => g ((x : ℂ) + (s : ℂ) * Complex.I))
        (fderiv ℝ g x Complex.I) 0 :=
      (hg x).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
    have h3 : HasDerivAt (fun s : ℝ => ((g x).re : ℂ) + (s : ℂ) * Complex.I) Complex.I 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).const_add
        ((g x).re : ℂ)
    rw [one_smul]
    refine h2.unique (h3.congr_of_eventuallyEq ?_)
    filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with s hs
    exact hstrip x s (abs_le.2 hs)
  · refine ⟨α - Real.pi, 0, 1, id, ContinuousLinearMap.id ℝ ℂ, one_pos, by simp, rfl,
      hasFDerivAt_id _, Eventually.of_forall fun t => Complex.ofReal_im t, ?_⟩
    rw [Complex.ofReal_zero]
    exact (contMDiff_equatorChart (α - Real.pi)).continuous.continuousAt.eventually hinf

/-- An increasing map of the line with given values at finitely many points which is the identity
outside an interval. -/
theorem exists_increasing_map_eq {N : ℕ} {a b : Fin N → ℝ} (ha : StrictMono a)
    (hb : StrictMono b) :
    ∃ (h : ℝ → ℝ) (lo hi : ℝ), lo ≤ hi ∧ ContDiff ℝ ∞ h ∧ (∀ t, 0 < deriv h t) ∧
      (∀ t ∉ Ioo lo hi, h t = t) ∧ ∀ j, h (a j) = b j := by
  obtain ⟨c, hc⟩ := ((Set.finite_range a).union (Set.finite_range b)).bddBelow
  obtain ⟨A, hA⟩ := (Set.finite_range a).bddAbove
  have hsort : ∀ {u : Fin N → ℝ}, StrictMono u → (∀ j, c - 1 < u j) →
      ((c - 1) :: List.ofFn u).Pairwise (· < ·) := fun {u} hu hlt =>
    List.pairwise_cons.2 ⟨fun y hy => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
      exact hlt j, List.pairwise_ofFn.2 fun i j hij => hu hij⟩
  obtain ⟨g, ⟨hg, hg', -⟩, hgid, hgm⟩ := TangleB.exists_isIncrDiffeo_map_eq (List.ofFn a)
    (List.ofFn b) (c - 1) (by simp)
    (hsort ha fun j => by linarith [hc (Or.inl ⟨j, rfl⟩ : a j ∈ range a ∪ range b)])
    (hsort hb fun j => by linarith [hc (Or.inr ⟨j, rfl⟩ : b j ∈ range a ∪ range b)])
  rw [List.map_ofFn, List.ofFn_inj] at hgm
  set A' := max A (c - 1)
  set B := max (g A') A' + 1
  obtain ⟨h, hh, hh', hle, hge⟩ := RibbonGraphB.exists_smooth_increasing_glue hg contDiff_id hg'
    (fun t => by simp) (show A' < B by linarith [le_max_right (g A') A'])
    (show g A' < B by linarith [le_max_left (g A') A'])
  refine ⟨h, c - 1, B, by linarith [le_max_right A (c - 1), le_max_right (g A') A'], hh, hh',
    fun t ht => ?_, fun j => ?_⟩
  · rcases not_and_or.1 ht with ht | ht
    · rw [hle t ((not_lt.1 ht).trans (le_max_right _ _)), hgid t (not_lt.1 ht)]
    · exact hge t (not_lt.1 ht)
  · rw [hle _ ((hA ⟨j, rfl⟩).trans (le_max_left _ _))]
    exact congrFun hgm j

/-- **The placement**: increasing real numbers of the chart at `α` go to the standard points by
an upright diffeomorphism, and the intervals between them onto the arcs. -/
theorem exists_placement (α : ℝ) {N : ℕ} (a : Fin N → ℝ) (ha : StrictMono a) :
    ∃ f : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (ClosedOrientedManifold.sphere 2).carrier,
      IsUpright f ∧ IsUpright f.symm ∧
      (∀ j, f (equatorChart α (a j : ℂ)) = standardPoint N j) ∧
      ∀ i j : Fin N, i ≤ j → ∀ θ ∈ Icc (standardAngle N i) (standardAngle N j),
        ∃ x ∈ Icc (a i) (a j), f (equatorChart α (x : ℂ)) = equatorChart θ 0 := by
  set mid : ℝ := Real.pi - Real.pi / N with hmid
  set T : ℝ → ℝ := fun θ => Real.tan ((θ - mid) / 2) with hT
  have hπ := Real.pi_pos
  have hrange : ∀ j : Fin N, ∀ θ, 0 ≤ θ → θ ≤ standardAngle N j →
      (θ - mid) / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun j θ h0 h1 => by
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast j.pos
    have hd : 0 < Real.pi / N := by positivity
    have hj : standardAngle N j ≤ 2 * Real.pi - 2 * (Real.pi / N) := by
      rw [standardAngle, div_le_iff₀ (by linarith), sub_mul, mul_assoc 2 (Real.pi / N),
        div_mul_cancel₀ _ (by linarith)]
      have : ((j : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
      nlinarith
    rw [hmid]
    constructor <;> linarith
  have hnn : ∀ j : Fin N, 0 ≤ standardAngle N j := fun j => by
    rw [standardAngle]
    positivity
  have hT' : ∀ θ, ∀ j : Fin N, 0 ≤ θ → θ ≤ standardAngle N j →
      chartVec mid (T θ : ℂ) = Surface.equatorPoint θ := fun θ j h0 h1 => by
    have h := chartVec_tan mid (θ - mid) (Real.cos_pos_of_mem_Ioo (hrange j θ h0 h1)).ne'
    rwa [add_sub_cancel] at h
  have hlt : ∀ {i j : Fin N}, i < j → standardAngle N i < standardAngle N j := fun {i j} hij => by
    have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    rw [standardAngle, standardAngle]
    gcongr
    exact Nat.cast_pos.2 i.pos
  have hb : StrictMono fun j => T (standardAngle N j) := fun i j hij =>
    Real.strictMonoOn_tan (hrange i _ (hnn i) le_rfl) (hrange j _ (hnn j) le_rfl)
      (by linarith [hlt hij])
  obtain ⟨h, lo, hi, hlh, hh, hh', hfix, hv⟩ := exists_increasing_map_eq ha hb
  obtain ⟨Θ, hΘ, hΘh, hΘim, -⟩ := FloerAnalysis.BP.exists_supportedFamily_coordinate
    Complex.equivRealProdCLM hh hh' hlh hfix (show (-2 : ℝ) < -1 by norm_num)
    (show (1 : ℝ) < 2 by norm_num) (O := univ) fun _ _ _ => trivial
  obtain ⟨Φ, hΦ, hΦi, hΦ0, hΦe, hΦid⟩ := exists_chartFamily α hΘ
  obtain ⟨hΘs, -, ⟨Θ', hΘ's, hinv⟩, -⟩ := hΘ
  have him : ∀ z, (Θ 1 z).im = z.im := fun z => hΘim 1 z
  have hval : ∀ z : ℂ, |z.im| ≤ 1 → (Θ 1 z).re = h z.re := fun z hz =>
    congrArg Prod.fst (hΘh z (abs_le.1 hz))
  have hΦs : ∀ z, (Φ 1).symm (equatorChart α z) = equatorChart α (Θ' 1 z) := fun z => by
    refine (Φ 1).injective (((Φ 1).apply_symm_apply _).trans ?_)
    exact (congrArg (equatorChart α) (hinv 1 z).2).symm.trans (hΦe 1 _).symm
  have him' : ∀ z, (Θ' 1 z).im = z.im := fun z => by rw [← him, (hinv 1 z).2]
  have hfar : equatorChart (α - Real.pi) 0 ∉ equatorChart α '' univ := by
    rintro ⟨z, -, hz⟩
    refine inner_chartVec_ne α z ?_
    rw [show chartVec α z = _ from congrArg Subtype.val hz, equatorChart_zero,
      show Surface.equatorPoint (α - Real.pi) = -Surface.equatorPoint α from by
        ext i
        fin_cases i <;> simp [Surface.equatorPoint],
      inner_neg_right, real_inner_self_eq_norm_sq, Surface.norm_equatorPoint, one_pow]
  have hup : IsUpright (Φ 1) := by
    refine isUpright_of_strip α (g := Θ 1)
      ((Manifold.sphereOrientation 2).preserves_of_diffeomorph_family Φ hΦ hΦ0 1)
      ((hΘs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
      (hΦe 1) (fun x s hs => ?_) (hΦid 1 _ hfar)
    apply Complex.ext
    · rw [hval _ (by simpa using hs), Complex.add_re, hval x (by simp)]
      simp
    · rw [him]
      simp
  have hup' : IsUpright (Φ 1).symm := by
    refine isUpright_of_strip α (g := Θ' 1)
      ((Manifold.sphereOrientation 2).preserves_of_diffeomorph_family
        (fun t => (Φ t).symm) hΦi (by rw [hΦ0]; rfl) 1)
      ((hΘ's.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) hΦs
      (fun x s hs => ?_) ?_
    · apply Complex.ext
      · have e : ∀ z : ℂ, |z.im| ≤ 1 → h (Θ' 1 z).re = z.re := fun z hz => by
          rw [← hval _ (by rwa [him']), (hinv 1 z).2]
        refine (strictMono_of_deriv_pos hh').injective ?_
        rw [e _ (by simpa using hs)]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        rw [e x (by simp), Complex.ofReal_re]
      · rw [him']
        simp
    · filter_upwards [hΦid 1 _ hfar] with q hq
      exact ((Φ 1).injective ((((Φ 1).apply_symm_apply q)).trans hq.symm))
  have hval' : ∀ x : ℝ, (Φ 1).trans (polarTurn (mid - α)) (equatorChart α (x : ℂ)) =
      equatorChart mid (h x : ℂ) := fun x => by
    show polarTurn (mid - α) (Φ 1 (equatorChart α (x : ℂ))) = _
    rw [hΦe, polarTurn_equatorChart, add_sub_cancel]
    exact congrArg _ (Complex.ext (by simpa using hval x (by simp)) (by simp [him]))
  refine ⟨(Φ 1).trans (polarTurn (mid - α)), hup.trans (isUpright_polarTurn _), ?_, fun j => ?_,
    fun i j hij θ hθ => ?_⟩
  · exact (isUpright_polarTurn_symm (mid - α)).trans hup'
  · rw [hval', hv, ← equatorChart_standardAngle_zero j, Complex.ofReal_zero]
    exact Subtype.ext ((hT' _ j (hnn j) le_rfl).trans (equatorChart_zero _).symm)
  · have h0 : 0 ≤ θ := (hnn i).trans hθ.1
    obtain ⟨x, hx, hxv⟩ := intermediate_value_Icc (ha.monotone hij) hh.continuous.continuousOn
      (show T θ ∈ Icc (h (a i)) (h (a j)) by
        rw [hv, hv]
        exact ⟨Real.strictMonoOn_tan.monotoneOn (hrange i _ (hnn i) le_rfl)
          (hrange j θ h0 hθ.2) (by linarith [hθ.1]), Real.strictMonoOn_tan.monotoneOn
          (hrange j θ h0 hθ.2) (hrange j _ (hnn j) le_rfl) (by linarith [hθ.2])⟩)
    refine ⟨x, hx, ?_⟩
    rw [hval', hxv]
    exact Subtype.ext ((hT' θ j h0 hθ.2).trans (equatorChart_zero _).symm)

end FarTopology.ConformalBlocks

end
