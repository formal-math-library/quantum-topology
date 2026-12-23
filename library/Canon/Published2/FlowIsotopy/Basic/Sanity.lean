/-
Tests for subsets moved onto each other by flows.
-/
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Published2.FlowIsotopy.Basic
import Canon.Skein.AmbientIsotopyB
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Tests for subsets moved by flows

The relation is an equivalence relation, implies ambient isotopy on a closed manifold, keeps the
sets as they are near `K` and, on the line, keeps rays that are bounded above. Translations are
examples.
-/

namespace Published2.FlowIsotopy.Sanity

open scoped Manifold ContDiff Topology
open Set

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {K U V W : Set M}

/-- Property. Motions can be composed. -/
theorem trans (h : IsFlowMovable I K U V) (h' : IsFlowMovable I K V W) :
    IsFlowMovable I K U W := by
  induction h' with
  | refl => exact h
  | flow _ X φ hX h0 hφ hK ih => exact ih.flow X φ hX h0 hφ hK

/-- Property. A motion off a set is a motion off every smaller set. -/
theorem anti {K' : Set M} (hK' : K' ⊆ K) (h : IsFlowMovable I K U V) :
    IsFlowMovable I K' U V := by
  induction h with
  | refl => exact .refl
  | flow _ X φ hX h0 hφ hK ih => exact ih.flow X φ hX h0 hφ (hK.filter_mono (nhdsSet_mono hK'))

variable [BoundarylessManifold I M]

section Flow

variable {X : ∀ x : M, TangentSpace I x} {φ : ℝ → M → M}

/-- The flow of a vector field is a one-parameter group. -/
theorem flow_add (hX : ContMDiff I I.tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle I M))
    (h0 : ∀ x, φ 0 x = x) (hφ : ∀ x, IsMIntegralCurve (fun t => φ t x) X) (s t : ℝ) (x : M) :
    φ (s + t) x = φ s (φ t x) :=
  congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) (hX.of_le (by norm_num))
    ((hφ x).comp_add t) (hφ (φ t x)) (by simp [h0])) s

/-- A flow fixes the zeros of its field. -/
theorem flow_eq_self (hX : ContMDiff I I.tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle I M))
    (h0 : ∀ x, φ 0 x = x) (hφ : ∀ x, IsMIntegralCurve (fun t => φ t x) X) {x : M} (hx : X x = 0)
    (t : ℝ) : φ t x = x :=
  congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) (hX.of_le (by norm_num))
    (hφ x) (isMIntegralCurve_const hx) (h0 x)) t

end Flow

/-- Property. A motion can be undone: run the flow of the field `-X`. -/
theorem symm (h : IsFlowMovable I K U V) : IsFlowMovable I K V U := by
  induction h with
  | refl => exact .refl
  | @flow V _ X φ hX h0 hφ hK ih =>
    refine trans ?_ ih
    have hneg : ∀ x, IsMIntegralCurve (fun t => φ (-t) x) (-X) := fun x => by
      simpa [Function.comp_def] using (hφ x).comp_mul (-1)
    have key : IsFlowMovable I K (φ 1 '' V) ((fun x => φ (-1) x) '' (φ 1 '' V)) :=
      .flow .refl (-X) (fun t x => φ (-t) x) hX.neg_section (by simpa using h0) hneg
        (hK.mono fun x hx => by simp [hx])
    have hV : (fun x => φ (-1) x) '' (φ 1 '' V) = V := by
      simp_rw [image_image, ← flow_add hX h0 hφ]
      simp [h0]
    rwa [hV] at key

/-- Property. The motion fixes a neighbourhood of `K`: near `K` the two sets are the same. -/
theorem exists_nhdsSet_inter_eq (h : IsFlowMovable I K U V) : ∃ N ∈ 𝓝ˢ K, U ∩ N = V ∩ N := by
  induction h with
  | refl => exact ⟨univ, Filter.univ_mem, rfl⟩
  | @flow V _ X φ hX h0 hφ hK ih =>
    obtain ⟨N, hN, hUV⟩ := ih
    have hfix : ∀ x, X x = 0 → φ 1 x = x := fun x hx => flow_eq_self hX h0 hφ hx 1
    refine ⟨N ∩ {x | X x = 0}, Filter.inter_mem hN hK, ?_⟩
    rw [← inter_assoc, hUV, inter_assoc]
    ext x
    refine and_congr_left fun hx => ⟨fun hxV => ⟨x, hxV, hfix x hx.2⟩, ?_⟩
    rintro ⟨y, hy, hyx⟩
    have : φ (-1) (φ 1 y) = φ (-1) (φ 1 x) := by rw [hyx, hfix x hx.2]
    rw [← flow_add hX h0 hφ, ← flow_add hX h0 hφ] at this
    simp only [neg_add_cancel, h0] at this
    exact this ▸ hy

/-- Link. On a closed manifold a motion is an ambient isotopy. -/
theorem ambientIsotopic [FiniteDimensional ℝ E] [CompactSpace M] (h : IsFlowMovable I K U V) :
    Skein.AmbientIsotopic I U V := by
  induction h with
  | refl => exact .refl U
  | @flow V _ X φ hX h0 hφ hK ih =>
    refine ih.trans ?_
    have hc : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => φ p.1 p.2 := by
      obtain ⟨Θ, hΘ, hΘ0, hΘX, -⟩ := Manifold.exists_contMDiff_flow hX isCompact_univ
        (fun _ _ => BoundarylessManifold.isInteriorPoint) (fun x hx => absurd (mem_univ x) hx)
      convert! hΘ using 2 with p
      exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
        (hX.of_le (by norm_num)) (hφ p.2) (hΘX p.2) (by simp [h0, hΘ0])) p.1
    have hinv : ∀ s x, φ (-s) (φ s x) = x := fun s x => by
      rw [← flow_add hX h0 hφ, neg_add_cancel, h0]
    refine ⟨⟨⟨fun p => (p.1, φ p.1 p.2), fun p => (p.1, φ (-p.1) p.2), fun p => ?_, fun p => ?_⟩,
      contMDiff_fst.prodMk hc, contMDiff_fst.prodMk ?_⟩, fun _ => rfl, fun x => ?_,
      ⟨univ, isCompact_univ, fun t x hx => absurd (mem_univ x) hx⟩, rfl⟩
    · simp [hinv]
    · exact Prod.ext rfl (by simpa using hinv (-p.1) p.2)
    · exact hc.comp (contMDiff_fst.neg.prodMk contMDiff_snd)
    · exact Prod.ext rfl (h0 x)

end General

/-- Example. In a normed space every set is moved onto its translates. -/
theorem translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set E) (v : E) :
    IsFlowMovable 𝓘(ℝ, E) ∅ U ((fun x => x + v) '' U) := by
  have hv : ∀ x : E, IsMIntegralCurve (I := 𝓘(ℝ, E)) (fun t : ℝ => x + t • v) (fun _ => v) := by
    intro x t
    have h := (((hasDerivAt_id t).smul_const v).const_add x).hasFDerivAt
    rw [one_smul, ← ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] at h
    exact hasMFDerivAt_iff_hasFDerivAt.2 h
  simpa using IsFlowMovable.flow (K := ∅) (.refl (U := U)) (fun _ => v) (fun t x => x + t • v)
    (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const) (fun x => by simp) hv (by simp)

/-- Example. On the line the point `0` is moved onto the point `1`. -/
theorem isFlowMovable_zero_one : IsFlowMovable 𝓘(ℝ, ℝ) ∅ ({0} : Set ℝ) {1} := by
  simpa using translate ({0} : Set ℝ) 1

/-- Non-example. The sequence of the numbers `exp (-2 n)` is not moved onto that of the numbers
`exp (1 - 2 n)` off its limit `0`, although the flow of the field `x` carries the one onto the other
and fixes `0`. -/
theorem not_isFlowMovable_sequence :
    ¬IsFlowMovable 𝓘(ℝ, ℝ) {0} (range fun n : ℕ => Real.exp (-(2 * n)))
      (range fun n : ℕ => Real.exp (1 - 2 * n)) := by
  intro h
  obtain ⟨N, hN, hUV⟩ := exists_nhdsSet_inter_eq h
  rw [nhdsSet_singleton] at hN
  have ht : Filter.Tendsto (fun n : ℕ => Real.exp (-(2 * n))) Filter.atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  obtain ⟨n, hn⟩ := (ht.eventually hN).exists
  obtain ⟨⟨m, hm⟩, -⟩ := hUV.subset ⟨⟨n, rfl⟩, hn⟩
  have h1 : ((1 + 2 * n : ℕ) : ℝ) = (2 * m : ℕ) := by
    have := Real.exp_injective hm
    push_cast
    linarith
  have := Nat.cast_injective h1
  omega

/-- Non-example. No motion takes the empty set to a non-empty one. -/
theorem eq_empty_of_empty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K V : Set E}
    (h : IsFlowMovable 𝓘(ℝ, E) K ∅ V) : V = ∅ := by
  induction h with
  | refl => rfl
  | flow _ _ _ _ _ _ _ ih => simp [ih]

/-- Property. On the line a motion takes a set that contains with each number all smaller ones to
a set of the same kind, since orbits do not cross: a ray is not moved onto the opposite one. -/
theorem isLowerSet {K U V : Set ℝ} (h : IsFlowMovable 𝓘(ℝ, ℝ) K U V) (hU : IsLowerSet U) :
    IsLowerSet V := by
  induction h with
  | refl => exact hU
  | @flow V _ X φ hX h0 hφ hK ih =>
    rintro _ z hz ⟨x, hx, rfl⟩
    have hz' : φ 1 (φ (-1) z) = z := by rw [← flow_add hX h0 hφ]; simp [h0]
    refine ⟨φ (-1) z, ih ?_ hx, hz'⟩
    by_contra hlt
    have hc : Continuous fun t => φ t (φ (-1) z) - φ t x := (hφ _).continuous.sub (hφ x).continuous
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from
        ⟨by simpa [hz'] using hz, by simpa [h0] using (not_le.1 hlt).le⟩)
    have hinv : ∀ y, φ (-t) (φ t y) = y := fun y => by
      rw [← flow_add hX h0 hφ, neg_add_cancel, h0]
    exact hlt ((hinv _).symm.trans ((congrArg (φ (-t)) (sub_eq_zero.1 ht)).trans (hinv x))).le

/-- Non-example. On the line the negative ray is not moved onto the positive one, although a
diffeomorphism carries it there. -/
theorem not_isFlowMovable_ray (K : Set ℝ) : ¬IsFlowMovable 𝓘(ℝ, ℝ) K (Iio 0) (Ioi 0) := fun h =>
  lt_irrefl (0 : ℝ) (isLowerSet h (isLowerSet_Iio 0) zero_le_one (mem_Ioi.2 one_pos))

end Published2.FlowIsotopy.Sanity
