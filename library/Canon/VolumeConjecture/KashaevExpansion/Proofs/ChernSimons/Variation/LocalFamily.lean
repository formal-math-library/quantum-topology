/-
Local smooth families of gauges with moving holonomy.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.GaugeExistence.FirstColumn
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Variation.Cutoff
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Variation.Density

/-!
# Local families of deformed gauges

For a smooth family `L s` of lifts of representations of the group of a structure, whose
translations of each cusp fix one vector with eigenvalues `exp` of smooth periods, there is near
each parameter a smooth family of maps to `SL(2, ℂ)` that is equivariant for `L s` and high in
each cusp triangular in one coset, with the exponential of the linear function of the periods as
its first entry.

The first column is the sum of the translates of the cusp fields and of finitely many bumps with
coefficients generic at the parameter; the second is an average over the group, as the vectors of
determinant one with a given vector form an affine space.

## Main definitions

* `VolumeConjecture.Expansion.periodExponent w U`: the linear function with periods `U`.

## Main results

* `VolumeConjecture.Expansion.exists_deformedFamily`
-/

noncomputable section

open Matrix Set Filter Topology Metric MeasureTheory
open scoped MatrixGroups ContDiff ComplexConjugate

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace SpineCalculus.InfinitesimalRigidity

/-- The real linear function of the plane with the values `U` at the vectors `w`. -/
def periodExponent (w U : Fin 2 → ℂ) : ℂ →L[ℝ] ℂ :=
  ((Complex.reCLM.comp (LinearMap.toContinuousLinearMap (pairCoord w))).smulRight (U 0)) +
    (Complex.imCLM.comp (LinearMap.toContinuousLinearMap (pairCoord w))).smulRight (U 1)

/-- The value of the exponent at a point. -/
theorem periodExponent_apply (w U : Fin 2 → ℂ) (z : ℂ) :
    periodExponent w U z = (pairCoord w z).re * U 0 + (pairCoord w z).im * U 1 := by
  simp [periodExponent, Complex.real_smul]

/-- The function changes by the periods. -/
theorem periodExponent_add {w : Fin 2 → ℂ} (hw : pairDet w ≠ 0) (U : Fin 2 → ℂ) (z : ℂ)
    (m n : ℤ) :
    periodExponent w U (z + (m * w 0 + n * w 1)) = periodExponent w U z + (m * U 0 + n * U 1) := by
  rw [periodExponent_apply, periodExponent_apply, map_add, pairCoord_lattice hw, Complex.add_re,
    Complex.add_im]
  push_cast
  ring

/-- The bump is nonnegative. -/
theorem stepBump_nonneg (a : ℝ) : 0 ≤ stepBump a :=
  sub_nonneg.2 (Real.smoothTransition.monotone (by linarith))

/-- The weight of a cusp is nonnegative. -/
theorem cutoffWeight_nonneg (H : SL(2, ℂ)) (w : Fin 2 → ℂ) (T : ℝ) (y : ℂ × ℝ) :
    0 ≤ cutoffWeight H w T y :=
  mul_nonneg (mul_nonneg (stepBump_nonneg _) (stepBump_nonneg _))
    (Real.smoothTransition.nonneg _)

/-- The weight of a cusp is smooth. -/
theorem contDiffOn_cutoffWeight (H : SL(2, ℂ)) (w : Fin 2 → ℂ) (T : ℝ) :
    ContDiffOn ℝ ∞ (cutoffWeight H w T) {y | 0 < y.2} := by
  intro y hy
  have h := (contDiffOn_coordinateMap ((moebius H)⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace)).contDiffAt
    (isOpen_upperHalf.mem_nhds hy)
  exact (((contDiff_latticeWeight w).contDiffAt.comp y h.fst).mul
    ((Real.smoothTransition.contDiff (n := ⊤)).contDiffAt.comp y
      ((h.snd.div_const T).sub contDiffAt_const))).contDiffWithinAt

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- A locally finite sum of smooth functions of a parameter and a point is smooth. -/
theorem contDiffAt_tsum_of_finite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : S.Γ → ℝ × ℂ × ℝ → E} {r : ℝ} {p : UpperHalfSpace} {s : Finset S.Γ}
    (hΦ : ∀ γ, ContDiffAt ℝ ∞ (Φ γ) (r, coords p))
    (hs : ∀ᶠ q in 𝓝 p, ∀ γ ∉ s, ∀ r', Φ γ (r', coords q) = 0) :
    ContDiffAt ℝ ∞ (fun x => ∑' γ, Φ γ x) (r, coords p) := by
  refine (ContDiffAt.sum fun γ (_ : γ ∈ s) => hΦ γ).congr_of_eventuallyEq ?_
  have h : ∀ᶠ y in 𝓝 (coords p), ∀ γ ∉ s, ∀ r', Φ γ (r', y) = 0 := by
    rw [← map_coords_nhds, eventually_map]
    exact hs
  filter_upwards [h.prod_inr_nhds r] with x hx
  exact tsum_eq_sum fun γ hγ => hx γ hγ x.1

/-- A vector completing a non-zero vector to determinant one. -/
def completingVec (u : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ((Complex.normSq (u 0) + Complex.normSq (u 1) : ℝ) : ℂ)⁻¹ • ![-conj (u 1), conj (u 0)]

/-- The sum of the squared norms of a pair that is not zero is positive. -/
theorem normSq_add_pos {u : Fin 2 → ℂ} (hu : u ≠ 0) :
    0 < Complex.normSq (u 0) + Complex.normSq (u 1) := by
  rcases eq_or_ne (u 0) 0 with h | h
  · refine add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.2 fun h1 => ?_)
    exact hu (funext fun i => by fin_cases i <;> assumption)
  · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.2 h) (Complex.normSq_nonneg _)

/-- The two vectors have determinant one. -/
theorem det_completingVec {u : Fin 2 → ℂ} (hu : u ≠ 0) :
    u 0 * completingVec u 1 - completingVec u 0 * u 1 = 1 := by
  have hN : (u 0 * conj (u 0) + u 1 * conj (u 1)) ≠ 0 := by
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.2 (normSq_add_pos hu).ne'
  simp only [completingVec, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one,
    Complex.ofReal_add, ← Complex.mul_conj]
  field_simp
  ring

/-- The completing vector depends smoothly on the vector. -/
theorem contDiffAt_completingVec {u : Fin 2 → ℂ} (hu : u ≠ 0) :
    ContDiffAt ℝ ∞ completingVec u := by
  have hc : ∀ i, ContDiff ℝ ∞ fun u : Fin 2 → ℂ => conj (u i) := fun i =>
    Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ i)
  have hn : ∀ i, ContDiff ℝ ∞ fun u : Fin 2 → ℂ => Complex.normSq (u i) := fun i => by
    simp only [Complex.normSq_apply]
    have hr := Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ i) (n := ∞)
    have hi := Complex.imCLM.contDiff.comp (contDiff_apply ℝ ℂ i) (n := ∞)
    exact (hr.mul hr).add (hi.mul hi)
  refine contDiffAt_pi.2 fun i => ?_
  simp only [completingVec, Pi.smul_apply, smul_eq_mul]
  refine ((Complex.ofRealCLM.contDiff.comp ((hn 0).add (hn 1))).contDiffAt.inv
    (Complex.ofReal_ne_zero.2 (normSq_add_pos hu).ne')).mul ?_
  fin_cases i
  · exact (hc 1).neg.contDiffAt
  · exact (hc 0).contDiffAt

/-- A matrix of `SL(2, ℂ)` keeps determinants. -/
theorem det_mulVec_pair (A : SL(2, ℂ)) (a b : Fin 2 → ℂ) :
    ((A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ a) 0 * ((A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ b) 1 -
      ((A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ b) 0 * ((A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ a) 1 =
      a 0 * b 1 - b 0 * a 1 := by
  have h := A.det_coe
  rw [det_fin_two] at h
  simp only [mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (a 0 * b 1 - b 0 * a 1) * h

/-- An isometry moves the point of a parameter and a point smoothly. -/
theorem contDiffAt_coordinateMap_snd (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) {x : ℝ × ℂ × ℝ}
    (hx : 0 < x.2.2) : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ × ℝ => coordinateMap f x.2) x :=
  ((contDiffOn_coordinateMap f).contDiffAt (isOpen_upperHalf.mem_nhds hx)).comp x contDiffAt_snd

section

variable {J : Set ℝ} (hJ : IsOpen J) (L : ℝ → (S.Γ →* SL(2, ℂ)))
  (hL : ∀ γ i j, ContDiffOn ℝ ∞ (fun s => (L s γ : Matrix (Fin 2) (Fin 2) ℂ) i j) J)

include hJ hL in
/-- The lifts move a smooth family of vectors smoothly. -/
theorem contDiffAt_mulVec_lift {γ : S.Γ} {f : ℝ × ℂ × ℝ → Fin 2 → ℂ} {x : ℝ × ℂ × ℝ}
    (hx : x.1 ∈ J) (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun x => (L x.1 γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ f x) x := by
  refine contDiffAt_pi.2 fun i => ?_
  simp only [mulVec, dotProduct]
  exact ContDiffAt.sum fun j _ => (((hL γ i j).contDiffAt (hJ.mem_nhds hx)).comp x
    contDiffAt_fst).mul (contDiffAt_pi.1 hf j)

variable {ι : Type*} [Fintype ι] {H : ι → SL(2, ℂ)} {ht : ι → ℝ} (hsys : IsCuspSystem S.Γ H ht)
  {w : ι → Fin 2 → ℂ} (hw : ∀ i, pairDet (w i) ≠ 0)
  (hlat : ∀ i l, cuspTranslation (H i) l ∈ S.Γ ↔ ∃ m n : ℤ, l = m * w i 0 + n * w i 1)

omit [Fintype ι] in
include hsys hw in
/-- The cut-off weights of a cusp have locally finitely many translates. -/
theorem exists_finset_cutoffWeight (i : ι) (p : UpperHalfSpace) :
    ∃ s : Finset S.Γ, ∀ᶠ q in 𝓝 p, ∀ γ ∉ s,
      cutoffWeight (H i) (w i) (ht i) (coords (γ⁻¹ • q)) = 0 := by
  obtain ⟨F, hF⟩ := exists_isUnfolding S
  obtain ⟨s, hs, hmem⟩ := hsys.exists_finite_smul hF i (‖w i 0‖ + ‖w i 1‖) (hsys.pos i) p
  refine ⟨hs.toFinset, ?_⟩
  filter_upwards [ball_mem_nhds p one_pos] with q hq γ hγ
  by_contra hne
  obtain ⟨h1, h2⟩ := of_cutoffWeight_ne_zero (hw i) (hsys.pos i) hne
  exact hγ (hs.mem_toFinset.2 (hmem q hq γ h1 h2.le))

include hsys hw hlat in
/-- High in a cusp the translates of the weights sum to one. -/
theorem tsum_cutoffWeight_eq_one (i : ι) {q : UpperHalfSpace} (hq : 2 * ht i < q.t) :
    ∑' γ : S.Γ, ∑ j, cutoffWeight (H j) (w j) (ht j) (coords (γ⁻¹ • moebius (H i) q)) = 1 := by
  refine ((Equiv.inv S.Γ).tsum_eq fun γ =>
    ∑ j, cutoffWeight (H j) (w j) (ht j) (coords (γ • moebius (H i) q))).trans ?_
  rw [← translateSum_coords (fun y => ∑ j, cutoffWeight (H j) (w j) (ht j) y) (moebius (H i) q)]
  refine (cuspCutoff_moebius hsys hlat hw (fun j => le_rfl) i
    (by linarith [hsys.pos i])).trans (Real.smoothTransition.one_of_one_le ?_)
  rw [le_sub_iff_add_le, le_div_iff₀ (hsys.pos i)]
  linarith

include hsys hw hlat in
/-- A smooth non-negative weight with locally finitely many translates, one of them positive at
each point. -/
theorem exists_positiveWeight :
    ∃ wt : ℂ × ℝ → ℝ, (∀ y, 0 ≤ wt y) ∧ (∀ y, 0 < y.2 → ContDiffAt ℝ ∞ wt y) ∧
      (∀ p, ∃ s : Finset S.Γ, ∀ᶠ q in 𝓝 p, ∀ γ ∉ s, wt (coords (γ⁻¹ • q)) = 0) ∧
      ∀ p, ∃ γ : S.Γ, 0 < wt (coords (γ • p)) := by
  classical
  obtain ⟨K, hK, hcov⟩ := hsys.exists_isCompact_above fun i => 2 * ht i
  choose φ C hφ hC hφp hφ0 hφpos hsmall using exists_smallBump S
  obtain ⟨N, -, hN⟩ := hK.elim_nhds_subcover (fun p => {q | φ p (coords q) ≠ 0}) fun p _ =>
    (isOpen_ne_fun ((hφ p).continuous.comp continuous_coords) continuous_const).mem_nhds (hφp p)
  let cw : ι → ℂ × ℝ → ℝ := fun i => cutoffWeight (H i) (w i) (ht i)
  have hφfin : ∀ (a : N) p, ∃ s : Finset S.Γ, ∀ᶠ q in 𝓝 p, ∀ γ ∉ s,
      φ a (coords (γ⁻¹ • q)) = 0 := fun a p => by
    obtain ⟨s, hs⟩ := hasFiniteTranslates_of_isCompact S (hC a)
      (m := fun y => (φ a y : ℂ) • Pi.single 0 1) (fun q hq => by simp [hφ0 a q hq]) p
    exact ⟨s, hs.mono fun q hq γ hγ => by simpa using congrFun (hq γ hγ) 0⟩
  refine ⟨fun y => ∑ j, cw j y + ∑ a : N, φ a y ^ 2, fun y => add_nonneg
    (Finset.sum_nonneg fun j _ => cutoffWeight_nonneg _ _ _ _)
    (Finset.sum_nonneg fun a _ => sq_nonneg _), fun y hy => (ContDiffAt.sum fun j _ =>
      (contDiffOn_cutoffWeight _ _ _).contDiffAt (isOpen_upperHalf.mem_nhds hy)).add
      (ContDiffAt.sum fun a _ => (hφ a).contDiffAt.pow 2), fun p => ?_, fun p => ?_⟩
  · choose s hs using fun j => exists_finset_cutoffWeight S hsys hw j p
    choose t ht' using fun a => hφfin a p
    refine ⟨Finset.univ.biUnion s ∪ Finset.univ.biUnion t, ?_⟩
    filter_upwards [eventually_all.2 hs, eventually_all.2 ht'] with q hq hq' γ hγ
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or,
      not_exists] at hγ
    simp [cw, fun j => hq j γ (hγ.1 j), fun a => hq' a γ (hγ.2 a)]
  · obtain ⟨γ, hγ, hp | ⟨i, hi⟩⟩ := hcov p
    · obtain ⟨a, ha, hne⟩ := mem_iUnion₂.1 (hN hp)
      exact ⟨⟨γ, hγ⟩, add_pos_of_nonneg_of_pos
        (Finset.sum_nonneg fun j _ => cutoffWeight_nonneg _ _ _ _)
        (Finset.sum_pos' (fun _ _ => sq_nonneg _)
          ⟨⟨a, ha⟩, Finset.mem_univ _, lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hne).symm⟩)⟩
    · have h1 := tsum_cutoffWeight_eq_one S hsys hw hlat i hi
      rw [IsometryEquiv.apply_inv_self] at h1
      by_contra hne
      push Not at hne
      refine one_ne_zero (h1.symm.trans ((tsum_congr fun δ => ?_).trans tsum_zero))
      have h2 := hne (δ⁻¹ * ⟨γ, hγ⟩)
      rw [mul_smul] at h2
      exact le_antisymm
        ((le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => sq_nonneg _)).trans h2)
        (Finset.sum_nonneg fun j _ => cutoffWeight_nonneg _ _ _ _)

include hJ hL hsys hw hlat in
/-- **The first column**: the sum of the translates of the cusp fields and of bumps with
coefficients generic at the parameter. -/
theorem exists_familyFirstColumn {s₀ : ℝ} (hs₀ : s₀ ∈ J) (k : ι → SL(2, ℂ))
    {U : ι → ℝ → Fin 2 → ℂ} (hU : ∀ i, ContDiffOn ℝ ∞ (U i) J)
    (heig : ∀ s ∈ J, ∀ (i : ι) (γ : S.Γ) (m n : ℤ),
      (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) =
        cuspTranslation (H i) (m * w i 0 + n * w i 1) →
      (L s γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ cuspColumn (k i) =
        Complex.exp (m * U i s 0 + n * U i s 1) • cuspColumn (k i)) :
    ∃ (J' : Set ℝ) (v : ℝ → ℂ × ℝ → Fin 2 → ℂ) (T : ι → ℝ),
      IsOpen J' ∧ s₀ ∈ J' ∧ J' ⊆ J ∧ (∀ i, ht i ≤ T i) ∧
      (∀ x : ℝ × ℂ × ℝ, x.1 ∈ J → 0 < x.2.2 → ContDiffAt ℝ ∞ (fun x => v x.1 x.2) x) ∧
      (∀ s (γ : S.Γ) p,
        v s (coords (γ • p)) = (L s γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v s (coords p)) ∧
      (∀ s ∈ J', ∀ p, v s (coords p) ≠ 0) ∧
      ∀ s ∈ J, ∀ (i : ι) (q : UpperHalfSpace), T i < q.t →
        v s (coords (moebius (H i) q)) =
          Complex.exp (periodExponent (w i) (U i s) q.z) • cuspColumn (k i) := by
  classical
  -- the cusp fields
  let cw : ι → ℂ × ℝ → ℝ := fun i => cutoffWeight (H i) (w i) (ht i)
  let F₀ : ι → ℝ → ℂ × ℝ → Fin 2 → ℂ := fun i s y =>
    ((cw i y : ℂ) * Complex.exp (periodExponent (w i) (U i s)
      (coordinateMap ((moebius (H i))⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace) y).1)) •
      cuspColumn (k i)
  have hcwfin : ∀ i p, ∃ s : Finset S.Γ, ∀ᶠ q in 𝓝 p, ∀ γ ∉ s, cw i (coords (γ⁻¹ • q)) = 0 :=
    exists_finset_cutoffWeight S hsys hw
  have hF₀fin : ∀ i s, HasFiniteTranslates S.Γ (F₀ i s) := fun i s p => by
    obtain ⟨t, ht'⟩ := hcwfin i p
    exact ⟨t, ht'.mono fun q hq γ hγ => by simp [F₀, hq γ hγ]⟩
  have hF₀ : ∀ i, ∀ x : ℝ × ℂ × ℝ, x.1 ∈ J → 0 < x.2.2 →
      ContDiffAt ℝ ∞ (fun x => F₀ i x.1 x.2) x := by
    intro i x hx hx2
    have hz := ((contDiffOn_coordinateMap
      ((moebius (H i))⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace)).contDiffAt
        (isOpen_upperHalf.mem_nhds hx2)).fst.comp x contDiffAt_snd
    have hc := (LinearMap.toContinuousLinearMap (pairCoord (w i))).contDiff.contDiffAt.comp x hz
      (n := ∞)
    have hu := ((hU i).contDiffAt (hJ.mem_nhds hx)).comp x contDiffAt_fst
    have hre := Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (Complex.reCLM.contDiff.contDiffAt.comp x hc)
    have him := Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (Complex.imCLM.contDiff.contDiffAt.comp x hc)
    simp only [F₀, periodExponent_apply]
    exact (((Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (((contDiffOn_cutoffWeight (H i) (w i) (ht i)).contDiffAt
        (isOpen_upperHalf.mem_nhds hx2)).comp x contDiffAt_snd)).mul
      (Complex.contDiff_exp.contDiffAt.comp x ((hre.mul (contDiffAt_pi.1 hu 0)).add
        (him.mul (contDiffAt_pi.1 hu 1))))).smul contDiffAt_const)
  -- their sum high in a cusp
  have hdeep : ∀ s ∈ J, ∀ (i : ι) (q : UpperHalfSpace), 2 * ht i < q.t →
      ∑ j, vectorTranslateSum (L s) (F₀ j s) (coords (moebius (H i) q)) =
        Complex.exp (periodExponent (w i) (U i s) q.z) • cuspColumn (k i) := by
    intro s hs i q hq
    have hqt : ht i < q.t := by linarith [hsys.pos i]
    set p := moebius (H i) q with hp
    have hone : ∑' γ : S.Γ, ∑ j, cw j (coords (γ⁻¹ • p)) = 1 :=
      tsum_cutoffWeight_eq_one S hsys hw hlat i hq
    have hterm : ∀ (j : ι) (γ : S.Γ),
        (L s γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ F₀ j s (coords (γ⁻¹ • p)) =
          ((cw j (coords (γ⁻¹ • p)) : ℂ) * Complex.exp (periodExponent (w i) (U i s) q.z)) •
            cuspColumn (k i) := by
      intro j γ
      rcases eq_or_ne (cw j (coords (γ⁻¹ • p))) 0 with h0 | h0
      · simp [F₀, h0]
      obtain ⟨rfl, l, hl⟩ := hsys.eq_of_mem i j _ (γ⁻¹).2 q hqt
        (of_cutoffWeight_ne_zero (hw j) (hsys.pos j) h0).2
      obtain ⟨m, n, rfl⟩ := (hlat i l).1 (hl ▸ (γ⁻¹).2)
      have hz : (coordinateMap ((moebius (H i))⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
          (coords (γ⁻¹ • p))).1 = q.z + (m * w i 0 + n * w i 1) := by
        have e : γ⁻¹ • p = moebius (H i) (translation (m * w i 0 + n * w i 1) q) :=
          (congrArg (fun g : UpperHalfSpace ≃ᵢ UpperHalfSpace => g p) hl).trans
            (cuspTranslation_apply _ _ _)
        rw [coordinateMap_coords, e, IsometryEquiv.inv_apply_self]
        exact translation_apply_z _ _
      have h1 := heig s hs i γ⁻¹ m n hl
      have h2 : (L s γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
          (Complex.exp (m * U i s 0 + n * U i s 1) • cuspColumn (k i)) = cuspColumn (k i) := by
        rw [← h1, ← coe_mul_mulVec, ← map_mul, mul_inv_cancel, map_one]
        exact one_mulVec _
      simp only [F₀, hz, periodExponent_add (hw i)]
      rw [Complex.exp_add, ← mul_assoc, mul_smul, mulVec_smul, h2]
    obtain ⟨t, ht'⟩ : ∃ t : Finset S.Γ, ∀ γ ∉ t, ∀ j, cw j (coords (γ⁻¹ • p)) = 0 := by
      choose t ht' using fun j => hcwfin j p
      exact ⟨Finset.univ.biUnion t, fun γ hγ j => (ht' j).self_of_nhds γ fun h =>
        hγ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, h⟩)⟩
    have hsum : ∀ j, vectorTranslateSum (L s) (F₀ j s) (coords p) =
        ∑ γ ∈ t, ((cw j (coords (γ⁻¹ • p)) : ℂ) *
          Complex.exp (periodExponent (w i) (U i s) q.z)) • cuspColumn (k i) := fun j => by
      rw [vectorTranslateSum_coords, tsum_congr (hterm j), tsum_eq_sum fun γ hγ => by
        rw [ht' γ hγ j, Complex.ofReal_zero, zero_mul, zero_smul]]
    simp only [hsum, ← Finset.sum_smul, ← Finset.sum_mul]
    rw [← Finset.sum_comm, ← tsum_eq_sum (L := SummationFilter.unconditional S.Γ)
      (f := fun γ : S.Γ => ∑ j, ((cw j (coords (γ⁻¹ • p))) : ℂ))
      fun γ hγ => Finset.sum_eq_zero fun j _ => by rw [ht' γ hγ j, Complex.ofReal_zero]]
    simp only [← Complex.ofReal_sum, ← Complex.ofReal_tsum, hone, Complex.ofReal_one, one_mul]
  let v₀ : ℝ → ℂ × ℝ → Fin 2 → ℂ := fun s y => ∑ j, vectorTranslateSum (L s) (F₀ j s) y
  have hcoord : ∀ (γ : S.Γ) (q : UpperHalfSpace),
      coordinateMap ((γ⁻¹ : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) (coords q) =
        coords (γ⁻¹ • q) := fun γ q => coordinateMap_coords _ q
  have hv₀ : ∀ (x : ℝ × ℂ × ℝ), x.1 ∈ J → 0 < x.2.2 →
      ContDiffAt ℝ ∞ (fun x => v₀ x.1 x.2) x := by
    rintro ⟨r, y⟩ hr hy
    obtain ⟨p, rfl⟩ : y ∈ range coords := by rwa [range_coords]
    refine ContDiffAt.sum fun j _ => ?_
    obtain ⟨t, ht'⟩ := hcwfin j p
    refine contDiffAt_tsum_of_finite S (s := t)
      (fun γ => contDiffAt_mulVec_lift S hJ L hL hr ?_) ?_
    · exact (hF₀ j (r, coordinateMap ((γ⁻¹ : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) (coords p))
        hr (coordinateMap_pos _ hy)).comp (r, coords p)
          (contDiffAt_fst.prodMk (contDiffAt_coordinateMap_snd _ hy))
    · filter_upwards [ht'] with q hq γ hγ r'
      simp only [hcoord]
      simp [F₀, hq γ hγ]
  have hslice : ∀ y : ℂ × ℝ, 0 < y.2 → ContDiffAt ℝ ∞ (v₀ s₀) y := fun y hy =>
    (hv₀ (s₀, y) hs₀ hy).comp y (contDiffAt_const.prodMk contDiffAt_id)
  -- the bumps, generic at the parameter
  obtain ⟨K, hK, hcov⟩ := hsys.exists_isCompact_above fun i => 2 * ht i
  obtain ⟨m, C, hC, hmd, hmC, -, hm0⟩ := exists_genericBumps (L := L s₀) hslice
    (fun γ p => by simp only [v₀, mulVec_sum, vectorTranslateSum_smul (hF₀fin _ _)]) hK
    (θ := fun _ => 1) contDiff_const fun _ _ => one_ne_zero
  choose B hB using fun i : ι => exists_forall_t_le hsys i hC
  let T : ι → ℝ := fun i => max (2 * ht i) (B i)
  have hmfin := hasFiniteTranslates_of_isCompact S hC hmC
  let P : ℝ → ℂ × ℝ → Fin 2 → ℂ := fun s => vectorTranslateSum (L s) m
  have hP : ∀ (x : ℝ × ℂ × ℝ), x.1 ∈ J → 0 < x.2.2 →
      ContDiffAt ℝ ∞ (fun x => P x.1 x.2) x := by
    rintro ⟨r, y⟩ hr hy
    obtain ⟨p, rfl⟩ : y ∈ range coords := by rwa [range_coords]
    obtain ⟨t, ht'⟩ := hmfin p
    refine contDiffAt_tsum_of_finite S (s := t)
      (fun γ => contDiffAt_mulVec_lift S hJ L hL hr
        (hmd.contDiffAt.comp _ (contDiffAt_coordinateMap_snd _ hy))) ?_
    filter_upwards [ht'] with q hq γ hγ r'
    simp only [hcoord, hq γ hγ, mulVec_zero]
  have hPdeep : ∀ (s : ℝ) (i : ι) (q : UpperHalfSpace), T i < q.t →
      P s (coords (moebius (H i) q)) = 0 := fun s i q hq =>
    vectorTranslateSum_eq_zero fun γ => hmC _ fun hmem => by
      have h1 := hB i _ hmem γ⁻¹
      rw [inv_smul_smul, IsometryEquiv.inv_apply_self] at h1
      exact absurd h1 (not_le.2 ((le_max_right _ _).trans_lt hq))
  -- the first column
  let v : ℝ → ℂ × ℝ → Fin 2 → ℂ := fun s y => v₀ s y + P s y
  have hv : ∀ (x : ℝ × ℂ × ℝ), x.1 ∈ J → 0 < x.2.2 → ContDiffAt ℝ ∞ (fun x => v x.1 x.2) x :=
    fun x hx hx2 => (hv₀ x hx hx2).add (hP x hx hx2)
  have hve : ∀ s (γ : S.Γ) p,
      v s (coords (γ • p)) = (L s γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v s (coords p) := by
    intro s γ p
    simp only [v, v₀, P, mulVec_add, mulVec_sum,
      vectorTranslateSum_smul (hF₀fin _ _), vectorTranslateSum_smul hmfin]
  have hvdeep : ∀ s ∈ J, ∀ (i : ι) (q : UpperHalfSpace), T i < q.t →
      v s (coords (moebius (H i) q)) =
        Complex.exp (periodExponent (w i) (U i s) q.z) • cuspColumn (k i) := by
    intro s hs i q hq
    simp only [v, hPdeep s i q hq, add_zero]
    exact hdeep s hs i q ((le_max_left _ _).trans_lt hq)
  have hv₀ne : ∀ p, v s₀ (coords p) ≠ 0 := by
    intro p h0
    obtain ⟨hpK, hmp⟩ := hm0 p h0
    obtain ⟨γ, hγ, hK' | ⟨i, hi⟩⟩ := hcov p
    · exact hpK ⟨γ, hγ⟩ hK'
    · have h1 : v₀ s₀ (coords p) = 0 := by
        simpa [v, P, vectorTranslateSum_eq_zero hmp] using h0
      have h2 : v₀ s₀ (coords ((⟨γ, hγ⟩ : S.Γ) • p)) = 0 := by
        simp only [v₀, vectorTranslateSum_smul (hF₀fin _ _), ← mulVec_sum]
        rw [show ∑ j, vectorTranslateSum (L s₀) (F₀ j s₀) (coords p) = 0 from h1, mulVec_zero]
      have h3 := hdeep s₀ hs₀ i _ hi
      rw [IsometryEquiv.apply_inv_self] at h3
      exact smul_ne_zero (Complex.exp_ne_zero _) (cuspColumn_ne_zero _) (h3.symm.trans h2)
  -- near the parameter
  obtain ⟨K', hK', hcov'⟩ := hsys.exists_isCompact_above T
  have hnear : ∀ᶠ s in 𝓝 s₀, s ∈ J ∧ ∀ p, v s (coords p) ≠ 0 := by
    have h := hK'.eventually_forall_of_forall_eventually (x₀ := s₀)
      (P := fun s p => v s (coords p) ≠ 0) fun p _ => by
        have hcont : ContinuousAt (fun z : ℝ × UpperHalfSpace => v z.1 (coords z.2)) (s₀, p) :=
          ContinuousAt.comp (g := fun x : ℝ × ℂ × ℝ => v x.1 x.2)
            (f := fun z : ℝ × UpperHalfSpace => (z.1, coords z.2))
            (hv (s₀, coords p) hs₀ p.t_pos).continuousAt
            (continuous_fst.prodMk (continuous_coords.comp continuous_snd)).continuousAt
        exact hcont.eventually_ne (hv₀ne p)
    filter_upwards [h, hJ.mem_nhds hs₀] with s hs hsJ
    refine ⟨hsJ, fun p h0 => ?_⟩
    obtain ⟨γ, hγ, hp | ⟨i, hi⟩⟩ := hcov' p
    · exact hs _ hp (by rw [show γ p = (⟨γ, hγ⟩ : S.Γ) • p from rfl, hve, h0, mulVec_zero])
    · have h1 := hvdeep s hsJ i _ hi
      rw [IsometryEquiv.apply_inv_self, show γ p = (⟨γ, hγ⟩ : S.Γ) • p from rfl, hve, h0,
        mulVec_zero] at h1
      exact smul_ne_zero (Complex.exp_ne_zero _) (cuspColumn_ne_zero _) h1.symm
  obtain ⟨J', hJ'sub, hJ'o, hJ's⟩ := _root_.mem_nhds_iff.1 hnear
  exact ⟨J', v, T, hJ'o, hJ's, fun s hs => (hJ'sub hs).1,
    fun i => le_trans (by linarith [hsys.pos i]) (le_max_left _ _), hv, hve,
    fun s hs => (hJ'sub hs).2, hvdeep⟩

include hJ hL in
/-- **The second column**: an average over the group of the vectors completing the first column
to determinant one. -/
theorem exists_familySecondColumn {wt : ℂ × ℝ → ℝ} (hwt0 : ∀ y, 0 ≤ wt y)
    (hwts : ∀ y, 0 < y.2 → ContDiffAt ℝ ∞ wt y)
    (hwtfin : ∀ p, ∃ s : Finset S.Γ, ∀ᶠ q in 𝓝 p, ∀ γ ∉ s, wt (coords (γ⁻¹ • q)) = 0)
    (hwtpos : ∀ p, ∃ γ : S.Γ, 0 < wt (coords (γ • p))) {J' : Set ℝ} (hJ' : J' ⊆ J)
    {v : ℝ → ℂ × ℝ → Fin 2 → ℂ}
    (hv : ∀ x : ℝ × ℂ × ℝ, x.1 ∈ J → 0 < x.2.2 → ContDiffAt ℝ ∞ (fun x => v x.1 x.2) x)
    (hve : ∀ s (γ : S.Γ) p,
      v s (coords (γ • p)) = (L s γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v s (coords p))
    (hvne : ∀ s ∈ J', ∀ p, v s (coords p) ≠ 0) :
    ∃ c₁ : ℝ → ℂ × ℝ → Fin 2 → ℂ,
      (∀ s ∈ J', ∀ p : UpperHalfSpace,
        v s (coords p) 0 * c₁ s (coords p) 1 - c₁ s (coords p) 0 * v s (coords p) 1 = 1) ∧
      (∀ s (δ : S.Γ) p,
        c₁ s (coords (δ • p)) = (L s δ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ c₁ s (coords p)) ∧
      ∀ x : ℝ × ℂ × ℝ, x.1 ∈ J' → 0 < x.2.2 →
        ContDiffAt ℝ ∞ (fun x => c₁ x.1 x.2) x := by
  have hcoord : ∀ (γ : S.Γ) (q : UpperHalfSpace),
      coordinateMap ((γ⁻¹ : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) (coords q) =
        coords (γ⁻¹ • q) := fun γ q => coordinateMap_coords _ q
  let τ : ℂ × ℝ → ℝ := fun y =>
    ∑' γ : S.Γ, wt (coordinateMap ((γ⁻¹ : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) y)
  have hτpos : ∀ p, 0 < τ (coords p) := by
    intro p
    simp only [τ, hcoord]
    obtain ⟨s, hs⟩ := hwtfin p
    have hsum : Summable fun γ : S.Γ => wt (coords (γ⁻¹ • p)) :=
      summable_of_ne_finset_zero (s := s) fun γ hγ => hs.self_of_nhds γ hγ
    obtain ⟨γ, hγ⟩ := hwtpos p
    exact hsum.tsum_pos (fun _ => hwt0 _) γ⁻¹ (by rwa [inv_inv])
  let c₁ : ℝ → ℂ × ℝ → Fin 2 → ℂ := fun s y => (τ y : ℂ)⁻¹ • ∑' γ : S.Γ,
    (wt (coordinateMap ((γ⁻¹ : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) y) : ℂ) •
      ((L s γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
        completingVec ((L s γ⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v s y))
  have hne' : ∀ (s : ℝ) (γ : S.Γ) p, v s (coords p) ≠ 0 →
      (L s γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v s (coords p) ≠ 0 := fun s γ p hp h => by
    refine hp ?_
    rw [← one_mulVec (v s (coords p)), ← Matrix.SpecialLinearGroup.coe_one,
      ← map_one (L s), ← inv_mul_cancel γ, map_mul, coe_mul_mulVec, h, mulVec_zero]
  have hdet : ∀ s ∈ J', ∀ p : UpperHalfSpace,
      v s (coords p) 0 * c₁ s (coords p) 1 - c₁ s (coords p) 0 * v s (coords p) 1 = 1 := by
    intro s hs p
    have hv1 := hvne s hs
    obtain ⟨t, ht'⟩ := hwtfin p
    simp only [c₁, hcoord]
    have hτ : τ (coords p) = ∑ γ ∈ t, wt (coords (γ⁻¹ • p)) := by
      simp only [τ, hcoord]
      exact tsum_eq_sum fun γ hγ => ht'.self_of_nhds γ hγ
    rw [tsum_eq_sum (s := t) fun γ hγ => by
      rw [ht'.self_of_nhds γ hγ, Complex.ofReal_zero, zero_smul]]
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    have hne := (hτpos p).ne'
    rw [hτ] at hne ⊢
    refine (Finset.sum_congr rfl fun γ _ => ?_).trans
      (show ∑ γ ∈ t, ((∑ δ ∈ t, wt (coords (δ⁻¹ • p)) : ℝ) : ℂ)⁻¹ *
        (wt (coords (γ⁻¹ • p)) : ℂ) = 1 by
        rw [← Finset.mul_sum, ← Complex.ofReal_sum]
        exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hne))
    have h := det_mulVec_pair (L s γ) ((L s γ⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v s (coords p))
      (completingVec ((L s γ⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v s (coords p)))
    rw [det_completingVec (hne' s γ⁻¹ p (hv1 p)), ← coe_mul_mulVec (L s γ), ← map_mul,
      mul_inv_cancel, map_one, Matrix.SpecialLinearGroup.coe_one, one_mulVec] at h
    linear_combination (((∑ δ ∈ t, wt (coords (δ⁻¹ • p)) : ℝ) : ℂ)⁻¹ *
      (wt (coords (γ⁻¹ • p)) : ℂ)) * h
  have hc₁e : ∀ s (δ : S.Γ) p,
      c₁ s (coords (δ • p)) = (L s δ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ c₁ s (coords p) := by
    intro s δ p
    have hτe : τ (coords (δ • p)) = τ (coords p) := by
      simp only [τ, hcoord]
      rw [← (Equiv.mulLeft δ).tsum_eq]
      refine tsum_congr fun γ => ?_
      rw [Equiv.coe_mulLeft, _root_.mul_inv_rev, mul_smul, inv_smul_smul]
    simp only [c₁, hcoord, mulVec_smul, hτe]
    congr 1
    obtain ⟨t, ht'⟩ := hwtfin p
    rw [← (Equiv.mulLeft δ).tsum_eq]
    rw [tsum_eq_sum (s := t) (fun γ hγ => ?_), tsum_eq_sum (s := t) (fun γ hγ => ?_), mulVec_sum]
    · refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [Equiv.coe_mulLeft, _root_.mul_inv_rev, mul_smul, inv_smul_smul, map_mul,
        mulVec_smul, coe_mul_mulVec]
      rw [hve, ← coe_mul_mulVec (L s δ⁻¹), ← map_mul, inv_mul_cancel, map_one,
        Matrix.SpecialLinearGroup.coe_one, one_mulVec]
    · rw [ht'.self_of_nhds γ hγ, Complex.ofReal_zero, zero_smul]
    · simp only [Equiv.coe_mulLeft, _root_.mul_inv_rev, mul_smul, inv_smul_smul]
      rw [ht'.self_of_nhds γ hγ, Complex.ofReal_zero, zero_smul]
  have hc₁ : ∀ (x : ℝ × ℂ × ℝ), x.1 ∈ J' → 0 < x.2.2 →
      ContDiffAt ℝ ∞ (fun x => c₁ x.1 x.2) x := by
    rintro ⟨r, y⟩ hr hy
    obtain ⟨p, rfl⟩ : y ∈ range coords := by rwa [range_coords]
    obtain ⟨t, ht'⟩ := hwtfin p
    have hrJ : r ∈ J := hJ' hr
    have hwtd : ∀ γ : S.Γ, ContDiffAt ℝ ∞ (fun x : ℝ × ℂ × ℝ =>
        wt (coordinateMap ((γ⁻¹ : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) x.2)) (r, coords p) := by
      intro γ
      have h1 : ContDiffAt ℝ ∞ wt
          (coordinateMap ((γ⁻¹ : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) (coords p)) :=
        hwts _ (coordinateMap_pos _ hy)
      exact h1.comp (r, coords p) (contDiffAt_coordinateMap_snd _ hy)
    have hτd : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ × ℝ => τ x.2) (r, coords p) :=
      contDiffAt_tsum_of_finite S (s := t) hwtd (ht'.mono fun q hq γ hγ r' => by
        simp only [hcoord, hq γ hγ])
    refine ((Complex.ofRealCLM.contDiff.contDiffAt.comp (r, coords p) hτd).inv
      (Complex.ofReal_ne_zero.2 (hτpos p).ne')).smul (contDiffAt_tsum_of_finite S (s := t)
        (fun γ => ?_) ?_)
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp (r, coords p) (hwtd γ)).smul
        (contDiffAt_mulVec_lift S hJ L hL hrJ (ContDiffAt.comp (g := completingVec)
          (f := fun x : ℝ × ℂ × ℝ => (L x.1 γ⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v x.1 x.2)
          (r, coords p) (contDiffAt_completingVec (hne' r γ⁻¹ p (hvne r hr p)))
          (contDiffAt_mulVec_lift S hJ L hL (γ := γ⁻¹) hrJ (hv (r, coords p) hrJ hy))))
    · filter_upwards [ht'] with q hq γ hγ r'
      simp only [hcoord, hq γ hγ, Complex.ofReal_zero, zero_smul]
  exact ⟨c₁, hdet, hc₁e, hc₁⟩

end

/-- **Local families of deformed gauges.** -/
theorem exists_deformedFamily {J : Set ℝ} (hJ : IsOpen J) {s₀ : ℝ} (hs₀ : s₀ ∈ J)
    (L : ℝ → (S.Γ →* SL(2, ℂ)))
    (hL : ∀ γ i j, ContDiffOn ℝ ∞ (fun s => (L s γ : Matrix (Fin 2) (Fin 2) ℂ) i j) J)
    {ι : Type*} [Fintype ι] {H : ι → SL(2, ℂ)} {ht : ι → ℝ} (hsys : IsCuspSystem S.Γ H ht)
    {w : ι → Fin 2 → ℂ} (hw : ∀ i, pairDet (w i) ≠ 0)
    (hlat : ∀ i l, cuspTranslation (H i) l ∈ S.Γ ↔ ∃ m n : ℤ, l = m * w i 0 + n * w i 1)
    (k : ι → SL(2, ℂ)) {U : ι → ℝ → Fin 2 → ℂ} (hU : ∀ i, ContDiffOn ℝ ∞ (U i) J)
    (heig : ∀ s ∈ J, ∀ (i : ι) (γ : S.Γ) (m n : ℤ),
      (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) =
        cuspTranslation (H i) (m * w i 0 + n * w i 1) →
      (L s γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ cuspColumn (k i) =
        Complex.exp (m * U i s 0 + n * U i s 1) • cuspColumn (k i)) :
    ∃ (J' : Set ℝ) (G : ℝ → UpperHalfSpace → SL(2, ℂ)) (T : ι → ℝ),
      IsOpen J' ∧ s₀ ∈ J' ∧ J' ⊆ J ∧ (∀ i, ht i ≤ T i) ∧
      ContDiffOn ℝ ∞ (familyEntries G) (J' ×ˢ {y | 0 < y.2}) ∧
      (∀ s ∈ J', ∀ (γ : S.Γ) p, G s (γ • p) = L s γ * G s p) ∧
      ∀ s ∈ J', ∀ (i : ι) (q : UpperHalfSpace), T i < q.t →
        (((k i)⁻¹ * G s (moebius (H i) q) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 ∧
        (((k i)⁻¹ * G s (moebius (H i) q) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
          Complex.exp (periodExponent (w i) (U i s) q.z) := by
  classical
  obtain ⟨J', v, T, hJ'o, hJ's, hJ'sub, hT, hv, hve, hvne, hvdeep⟩ :=
    exists_familyFirstColumn S hJ L hL hsys hw hlat hs₀ k hU heig
  obtain ⟨wt, hwt0, hwts, hwtfin, hwtpos⟩ := exists_positiveWeight S hsys hw hlat
  obtain ⟨c₁, hdet, hc₁e, hc₁⟩ := exists_familySecondColumn S hJ L hL hwt0 hwts hwtfin hwtpos
    hJ'sub hv hve hvne
  let M : ℝ → ℂ × ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s y =>
    !![v s y 0, c₁ s y 0; v s y 1, c₁ s y 1]
  have hMdet : ∀ s ∈ J', ∀ p : UpperHalfSpace, (M s (coords p)).det = 1 := fun s hs p => by
    rw [det_fin_two_of]
    exact hdet s hs p
  let G : ℝ → UpperHalfSpace → SL(2, ℂ) := fun s p =>
    if h : s ∈ J' then ⟨M s (coords p), hMdet s h p⟩ else 1
  have hG : ∀ s ∈ J', ∀ p, (G s p : Matrix (Fin 2) (Fin 2) ℂ) = M s (coords p) := fun s hs p =>
    congrArg Subtype.val (dif_pos hs : G s p = _)
  refine ⟨J', G, T, hJ'o, hJ's, hJ'sub, hT, ?_, fun s hs γ p => ?_,
    fun s hs i q hq => ?_⟩
  · rintro ⟨r, y⟩ ⟨hr, hy⟩
    refine ContDiffAt.contDiffWithinAt ?_
    refine ContDiffAt.congr_of_eventuallyEq (f := fun x => fun i j => M x.1 x.2 i j) ?_ ?_
    · have hrJ : r ∈ J := hJ'sub hr
      refine contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_
      fin_cases i <;> fin_cases j
      · exact contDiffAt_pi.1 (hv (r, y) hrJ hy) 0
      · exact contDiffAt_pi.1 (hc₁ (r, y) hr hy) 0
      · exact contDiffAt_pi.1 (hv (r, y) hrJ hy) 1
      · exact contDiffAt_pi.1 (hc₁ (r, y) hr hy) 1
    · filter_upwards [(hJ'o.prod isOpen_upperHalf).mem_nhds
        (show (r, y) ∈ J' ×ˢ {y : ℂ × ℝ | 0 < y.2} from ⟨hr, hy⟩)] with x hx
      funext i j
      rw [familyEntries, gaugeEntries, dif_pos (show 0 < x.2.2 from hx.2), hG _ hx.1]
      rfl
  · refine Subtype.ext ?_
    rw [Matrix.SpecialLinearGroup.coe_mul, hG s hs, hG s hs]
    ext i j
    have h1 := congrFun (hve s γ p) i
    have h2 := congrFun (hc₁e s γ p) i
    fin_cases i <;> fin_cases j
    all_goals
      simp [mulVec, dotProduct, Fin.sum_univ_two] at h1 h2
      simp [M, Matrix.mul_apply, h1, h2]
  · have hk : ((((k i)⁻¹ : SL(2, ℂ))) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ cuspColumn (k i) =
        ![1, 0] := by
      have h := congrArg (fun A : SL(2, ℂ) => (A : Matrix (Fin 2) (Fin 2) ℂ))
        (inv_mul_cancel (k i))
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] at h
      have h0 := congrFun (congrFun h 0) 0
      have h1 := congrFun (congrFun h 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
        Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at h0 h1
      funext j
      fin_cases j
      · simpa [cuspColumn, mulVec, dotProduct, Fin.sum_univ_two] using h0
      · simpa [cuspColumn, mulVec, dotProduct, Fin.sum_univ_two] using h1
    have h := congrArg (fun u => (((k i)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u)
      (hvdeep s (hJ'sub hs) i q hq)
    simp only [mulVec_smul, hk] at h
    constructor
    · have h' := congrFun h 1
      simpa [Matrix.SpecialLinearGroup.coe_mul, hG s hs, M, Matrix.mul_apply, mulVec, dotProduct,
        Fin.sum_univ_two] using h'
    · have h' := congrFun h 0
      simpa [Matrix.SpecialLinearGroup.coe_mul, hG s hs, M, Matrix.mul_apply, mulVec, dotProduct,
        Fin.sum_univ_two] using h'

end VolumeConjecture.Expansion

end
