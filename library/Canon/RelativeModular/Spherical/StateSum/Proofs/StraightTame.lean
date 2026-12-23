/-
Straight sets of closed oriented 3-manifolds are tame links.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.SmoothCurves
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Lemmas.Manifold3.TubeSolidTorus
import Canon.QuantumHyperbolic.StateSum.Proofs.StraightLink
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Straight sets are tame links

A closed set of a compact oriented smooth 3-manifold which a chart makes an axis about each of its
points consists of finitely many knots, and knots of such a manifold have tubes.

## Main results

* `QuantumHyperbolic.IsStraightLink.isSmoothCurves`
* `QuantumHyperbolic.IsStraightLink.isTameLink`
-/

open Set Real
open scoped Manifold ContDiff

noncomputable section

namespace QuantumHyperbolic

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {L : Set M}

/-- A compact straight set consists of smooth arcs. -/
theorem IsStraightLink.isSmoothCurves (h : IsStraightLink L) (hL : IsCompact L) :
    BranchedCover.IsSmoothCurves (𝓡 3) L := by
  refine ⟨hL, fun y hy => ?_⟩
  obtain ⟨c, hc, hcs, hyc, hy0, hy1, hLc⟩ := h y hy
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 c.open_target (c y) (c.map_source hyc)
  -- the axis, run through at a speed that stays in the target
  set r : ℝ := δ / π with hrdef
  have hr : 0 < r := div_pos hδ pi_pos
  set a : ℝ → Fin 3 → ℝ := fun t => ![0, 0, c y 2 + r * arctan t] with hadef
  have har : ∀ t, |r * arctan t| < δ := fun t => by
    rw [abs_mul, abs_of_pos hr]
    calc r * |arctan t| < r * π := by
          refine mul_lt_mul_of_pos_left (abs_lt.2 ⟨?_, ?_⟩) hr
          · linarith [neg_pi_div_two_lt_arctan t, pi_pos]
          · linarith [arctan_lt_pi_div_two t, pi_pos]
      _ = δ := div_mul_cancel₀ δ pi_pos.ne'
  have hat : ∀ t, a t ∈ c.target := fun t => hball <| by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro i
    fin_cases i
    · simp [hadef, hy0, hδ]
    · simp [hadef, hy1, hδ]
    · simpa [hadef, abs_mul] using har t
  have ha : ContDiff ℝ ∞ a := contDiff_pi.2 fun i => by
    fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const.add (contDiff_const.mul contDiff_arctan)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c.symm ∘ a) :=
    hcs.comp_contMDiff ha.contMDiff hat
  have hcγ : ∀ t, c (c.symm (a t)) = a t := fun t => c.right_inv (hat t)
  have hinj : Function.Injective a := fun s t hst => arctan_injective <| by
    simpa [hadef, hr.ne'] using congrFun hst 2
  let U : Set M := c.source ∩ c ⁻¹' {z | |z 2 - c y 2| < r * arctan 1}
  refine ⟨U, c.symm ∘ a, ?_, ⟨hyc, ?_⟩, hγ, fun t _ h0 => ?_, ?_, ?_⟩
  · exact c.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const)
  · show |c y 2 - c y 2| < r * arctan 1
    rw [sub_self, abs_zero, arctan_one]
    positivity
  · -- the coordinate along the axis has a non-zero derivative
    have hd : HasDerivAt (fun s => c y 2 + r * arctan s) (r * (1 / (1 + t ^ 2))) t :=
      ((hasDerivAt_arctan t).const_mul r).const_add _
    have ha' : HasDerivAt a ![0, 0, r * (1 / (1 + t ^ 2))] t := hasDerivAt_pi.2 fun i => by
      fin_cases i
      · exact hasDerivAt_const t (0 : ℝ)
      · exact hasDerivAt_const t (0 : ℝ)
      · exact hd
    have hcomp : (c ∘ (c.symm ∘ a)) = a := funext hcγ
    have h5 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (I'' := 𝓘(ℝ, Fin 3 → ℝ)) t
      ((hc.contMDiffAt (c.open_source.mem_nhds (c.map_target (hat t)))).mdifferentiableAt (by simp))
      ((hγ t).mdifferentiableAt (by simp)) (1 : ℝ)
    rw [hcomp, h0] at h5
    have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) a t (1 : ℝ) = ![0, 0, r * (1 / (1 + t ^ 2))] := by
      rw [mfderiv_eq_fderiv]
      exact (fderiv_apply_one_eq_deriv (f := a)).trans ha'.deriv
    have h6 := h3.symm.trans (h5.trans (map_zero _))
    have h7 : r * (1 / (1 + t ^ 2)) = 0 := congrFun h6 2
    exact absurd h7 (by positivity)
  · exact fun s _ t _ hst => hinj (by simpa [hcγ] using congrArg c hst)
  · ext q
    constructor
    · rintro ⟨t, ⟨ht, ht'⟩, rfl⟩
      refine ⟨(hLc _ (c.map_target (hat t))).2 ⟨?_, ?_⟩, c.map_target (hat t), ?_⟩
      · rw [hcγ]; rfl
      · rw [hcγ]; rfl
      · show |c (c.symm (a t)) 2 - c y 2| < r * arctan 1
        rw [hcγ]
        simp only [hadef, Matrix.cons_val, add_sub_cancel_left, abs_mul, abs_of_pos hr]
        refine mul_lt_mul_of_pos_left (abs_lt.2 ⟨?_, arctan_strictMono ht'⟩) hr
        rw [← arctan_neg]
        exact arctan_strictMono ht
    · rintro ⟨hqL, hqs, hq2⟩
      obtain ⟨hq0, hq1⟩ := (hLc q hqs).1 hqL
      have hq2' : |(c q 2 - c y 2) / r| < arctan 1 := by
        rw [abs_div, abs_of_pos hr, div_lt_iff₀ hr, mul_comm]
        exact hq2
      obtain ⟨hlo, hhi⟩ := abs_lt.1 hq2'
      have hmem : (c q 2 - c y 2) / r ∈ Ioo (-(π / 2)) (π / 2) := by
        rw [arctan_one] at hlo hhi
        constructor <;> linarith [pi_pos]
      refine ⟨tan ((c q 2 - c y 2) / r), ⟨?_, ?_⟩, ?_⟩
      · rw [← arctan_strictMono.lt_iff_lt, arctan_tan hmem.1 hmem.2, arctan_neg]
        exact hlo
      · rw [← arctan_strictMono.lt_iff_lt, arctan_tan hmem.1 hmem.2]
        exact hhi
      · show c.symm (a _) = q
        rw [← c.left_inv hqs]
        congr 1
        funext i
        fin_cases i
        · exact hq0.symm
        · exact hq1.symm
        · show c y 2 + r * arctan _ = c q 2
          rw [c.left_inv hqs, arctan_tan hmem.1 hmem.2, mul_div_cancel₀ _ hr.ne', add_sub_cancel]

/-- **Straight sets are tame links**: a compact straight set of a compact oriented smooth
3-manifold is a tame link. -/
theorem IsStraightLink.isTameLink [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (h : IsStraightLink L) (hL : IsCompact L) :
    IsTameLink L := by
  obtain ⟨m, K, hK⟩ := (h.isSmoothCurves hL).exists_link
  refine ⟨m, fun i => range (K i), K.pairwise_disjoint_range, hK, fun i => ?_⟩
  obtain ⟨T, -⟩ := (K.component i).exists_tube_of_compactSpace o
  have hcarrier : (K.component i).carrier = range (K i) := iUnion_const (range (K i))
  exact ⟨_, hcarrier ▸ Manifold3.isTube_tubeSolidTorus T⟩

end QuantumHyperbolic
