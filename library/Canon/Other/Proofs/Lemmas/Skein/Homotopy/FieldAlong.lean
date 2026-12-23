import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.NormalCoordinates
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Fields of vectors along a map

A smooth map on a set of parameters carries a smooth field of vectors with values in given convex
sets over a compact part, as soon as it does so near each point of that part: the local fields are
blended by bump functions one after another.

## Main results

* `Canon.Skein.contMDiffWithinAt_combination`
* `Canon.Skein.exists_convex_field_along`
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A combination with smooth coefficients of two smooth fields along one map is smooth within a
set. -/
lemma contMDiffWithinAt_combination {X Y : P → TangentBundle I M} {S : Set P} {p : P}
    (hX : ContMDiffWithinAt 𝓘(ℝ, P) I.tangent ∞ X S p)
    (hY : ContMDiffWithinAt 𝓘(ℝ, P) I.tangent ∞ Y S p)
    (hproj : ∀ q ∈ S, (Y q).proj = (X q).proj) (hp : (Y p).proj = (X p).proj) {a b : P → ℝ}
    (ha : ContDiffWithinAt ℝ ∞ a S p) (hb : ContDiffWithinAt ℝ ∞ b S p) :
    ContMDiffWithinAt 𝓘(ℝ, P) I.tangent ∞ (fun q => (⟨(X q).proj,
      (a q • (modelVec (I := I) (X q).2) + b q • (modelVec (I := I) (Y q).2) : E)⟩ : TangentBundle I
          M)) S p := by
  set e := trivializationAt E (TangentSpace I : M → Type _) (X p).proj with he
  obtain ⟨h1, hX2⟩ := contMDiffWithinAt_totalSpace.1 hX
  obtain ⟨-, hY2⟩ := contMDiffWithinAt_totalSpace.1 hY
  rw [hp] at hY2
  have hlin : ∀ q, (Y q).proj = (X q).proj → (X q).proj ∈ e.baseSet →
      (e (⟨(X q).proj, (a q • (modelVec (I := I) (X q).2) + b q • (modelVec (I := I) (Y q).2) : E)⟩
          : TangentBundle I M)).2 =
        a q • (e (X q)).2 + b q • (e (Y q)).2 := by
    intro q hq hm
    let L : E →ₗ[ℝ] E := e.linearMapAt ℝ (X q).proj
    have key : ∀ z : TangentBundle I M, z.proj = (X q).proj → (e z).2 = L (modelVec (I := I) z.2) :=
        by
      rintro ⟨y, v⟩ (rfl : y = (X q).proj)
      exact (congrFun (e.coe_linearMapAt_of_mem hm) v).symm
    rw [key (Y q) hq, key (X q) rfl]
    refine (key ⟨(X q).proj,
        (a q • modelVec (I := I) (X q).2 + b q • modelVec (I := I) (Y q).2 : E)⟩ rfl).trans ?_
    show L (a q • modelVec (I := I) (X q).2 + b q • modelVec (I := I) (Y q).2) = _
    rw [L.map_add, L.map_smul, L.map_smul]
  refine contMDiffWithinAt_totalSpace.2 ⟨h1, ?_⟩
  refine ((ha.contMDiffWithinAt.smul hX2).add (hb.contMDiffWithinAt.smul hY2)).congr_of_eventuallyEq
    ?_ (hlin p hp (FiberBundle.mem_baseSet_trivializationAt' _))
  filter_upwards [self_mem_nhdsWithin, h1.continuousWithinAt.preimage_mem_nhdsWithin
    (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' _))] with q hq hm
  exact hlin q (hproj q hq) hm

variable [FiniteDimensional ℝ P]

/-- **Fields along a map.** Local smooth fields with values in convex sets over a compact set of
parameters give one field. -/
theorem exists_convex_field_along {c : P → M} {S K : Set P} (hc : ContMDiffOn 𝓘(ℝ, P) I ∞ c S)
    (hK : IsCompact K) (hKS : K ⊆ S) (Q : P → Set E) (hQ : ∀ p, Convex ℝ (Q p))
    (hloc : ∀ p ∈ K, ∃ U ∈ 𝓝 p, ∃ w : P → TangentBundle I M,
      ContMDiffOn 𝓘(ℝ, P) I.tangent ∞ w (U ∩ S) ∧
        ∀ q ∈ U ∩ S, (w q).proj = c q ∧ (q ∈ K → (modelVec (I := I) (w q).2) ∈ Q q)) :
    ∃ b : P → TangentBundle I M, ContMDiffOn 𝓘(ℝ, P) I.tangent ∞ b S ∧
      (∀ q ∈ S, (b q).proj = c q) ∧ ∀ q ∈ K, (modelVec (I := I) (b q).2) ∈ Q q := by
  classical
  choose U hU w hw hwQ using hloc
  have hr : ∀ p : K, ∃ r > 0, Metric.closedBall (p : P) r ⊆ interior (U p p.2) := fun p => by
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_ball.mem_iff.1 (hU p p.2)
    exact ⟨r / 2, half_pos hr, (Metric.closedBall_subset_ball (half_lt_self hr)).trans
      (interior_maximal hsub Metric.isOpen_ball)⟩
  choose r hr hrU using hr
  let χ : ∀ p : K, ContDiffBump (p : P) := fun p =>
    ⟨r p / 2, r p, half_pos (hr p), half_lt_self (hr p)⟩
  obtain ⟨all, hall⟩ := hK.elim_finite_subcover (fun p : K => Metric.ball (p : P) (r p / 2))
    (fun p => Metric.isOpen_ball)
    fun q hq => mem_iUnion.2 ⟨⟨q, hq⟩, Metric.mem_ball_self (half_pos (hr _))⟩
  suffices key : ∀ part : Finset K, ∃ b : P → TangentBundle I M,
      ContMDiffOn 𝓘(ℝ, P) I.tangent ∞ b S ∧ (∀ q ∈ S, (b q).proj = c q) ∧
      ∀ q ∈ K, (∃ p ∈ part, q ∈ Metric.ball (p : P) (r p / 2)) → (modelVec (I := I) (b q).2) ∈ Q q
          by
    obtain ⟨b, hb, hbp, hbQ⟩ := key all
    refine ⟨b, hb, hbp, fun q hq => hbQ q hq ?_⟩
    obtain ⟨p, hp, hpq⟩ := mem_iUnion₂.1 (hall hq)
    exact ⟨p, hp, hpq⟩
  intro part
  induction part using Finset.induction_on with
  | empty =>
    exact ⟨fun q => zeroSection E (TangentSpace I) (c q),
      (Bundle.contMDiff_zeroSection ℝ _).comp_contMDiffOn hc, fun _ _ => rfl,
      fun q _ h => by simp at h⟩
  | insert p part _ ih =>
    obtain ⟨b, hb, hbp, hbQ⟩ := ih
    let b' : P → TangentBundle I M := fun q => if χ p q = 0 then b q else
      ⟨(b q).proj, ((1 - χ p q) • (modelVec (I := I) (b q).2) + χ p q •
          (modelVec (I := I) (w p p.2 q).2) : E)⟩
    have hmem : ∀ q, χ p q ≠ 0 → q ∈ U p p.2 := fun q h => interior_subset <| hrU p
        (Metric.ball_subset_closedBall
      ((χ p).support_eq ▸ (mem_support.2 h : q ∈ support (χ p))))
    refine ⟨b', fun q hq => ?_, fun q hq => ?_, fun q hq hcov => ?_⟩
    · by_cases h : q ∈ tsupport (χ p)
      · have hqU : U p p.2 ∈ 𝓝 q := mem_interior_iff_mem_nhds.1 (hrU p ((χ p).tsupport_eq ▸ h))
        have hqs : q ∈ U p p.2 ∩ S := ⟨mem_of_mem_nhds hqU, hq⟩
        have hχ : ContDiffWithinAt ℝ ∞ (χ p) (U p p.2 ∩ S) q :=
          (χ p).contDiff.contDiffWithinAt
        refine ((contMDiffWithinAt_combination ((hb q hq).mono inter_subset_right)
          (hw p p.2 q hqs) (fun z hz => (hwQ p p.2 z hz).1.trans (hbp z hz.2).symm)
          ((hwQ p p.2 q hqs).1.trans (hbp q hq).symm)
              ((contDiffWithinAt_const (c := (1 : ℝ))).sub hχ) hχ).congr
            (fun z _ => ?_) ?_).mono_of_mem_nhdsWithin
              (inter_mem (mem_nhdsWithin_of_mem_nhds hqU) self_mem_nhdsWithin)
        all_goals
          simp only [b']
          split_ifs with h0
          · simp only [h0, sub_zero, one_smul, zero_smul, add_zero]
          · rfl
      · refine (hb q hq).congr_of_eventuallyEq ?_ (if_pos (image_eq_zero_of_notMem_tsupport h))
        filter_upwards [nhdsWithin_le_nhds (notMem_tsupport_iff_eventuallyEq.1 h)] with z hz
        exact if_pos hz
    · by_cases h : χ p q = 0
      · rw [show b' q = b q from if_pos h]; exact hbp q hq
      · rw [show b' q = _ from if_neg h]; exact hbp q hq
    · by_cases h : χ p q = 0
      · rw [show b' q = b q from if_pos h]
        refine hbQ q hq ?_
        obtain ⟨p', hp', hq'⟩ := hcov
        rcases Finset.mem_insert.1 hp' with rfl | hp'
        · exact absurd ((χ p').one_of_mem_closedBall (Metric.ball_subset_closedBall hq'))
            (by rw [h]; exact zero_ne_one)
        · exact ⟨p', hp', hq'⟩
      · rw [show b' q = _ from if_neg h]
        have hw' := (hwQ p p.2 q ⟨hmem q h, hKS hq⟩).2 hq
        rcases (χ p).le_one (x := q) |>.eq_or_lt with h1 | h1
        · show (1 - χ p q) • (modelVec (I := I) (b q).2) + χ p q • (modelVec (I := I) (w p p.2 q).2)
              ∈ Q q
          rw [h1, sub_self, zero_smul, zero_add, one_smul]
          exact hw'
        · refine hQ q (hbQ q hq ?_) hw' (sub_nonneg.2 h1.le) (χ p).nonneg (sub_add_cancel _ _)
          obtain ⟨p', hp', hq'⟩ := hcov
          rcases Finset.mem_insert.1 hp' with rfl | hp'
          · exact absurd ((χ p').one_of_mem_closedBall (Metric.ball_subset_closedBall hq')) h1.ne
          · exact ⟨p', hp', hq'⟩

end Canon.Skein

end
