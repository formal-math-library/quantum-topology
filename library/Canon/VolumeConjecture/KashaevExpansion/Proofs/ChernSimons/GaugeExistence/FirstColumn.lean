/-
An equivariant nowhere vanishing vector field with given values high in the cusps.
-/
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.CuspEnergy
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Conjugation
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.GaugeExistence.CuspScalar
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.GaugeExistence.Translates
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The first column of a gauge

For a lift of the group of a structure with a cusp system, the sums of the translates of the cusp
fields are equivariant and vanish nowhere high in the cusps, where they are multiples of the
vectors of the cusps.  Adding the translates of finitely many bumps with generic coefficients
leaves no zero: the coefficients for which a zero occurs are differentiable images of null sets.

## Main results

* `VolumeConjecture.Expansion.exists_genericBumps`
* `VolumeConjecture.Expansion.exists_firstColumn`
-/

noncomputable section

open Matrix Set Filter Topology Metric MeasureTheory
open scoped MatrixGroups ContDiff

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace SpineCalculus.InfinitesimalRigidity

/-- The field of a cusp: its vector times a scalar, cut off above a disc and a height. -/
def cuspField (H : SL(2, ℂ)) (b : ℝ) (ψ : ContDiffBump (0 : ℂ)) (f : ℂ → ℂ) (y : ℂ × ℝ) :
    Fin 2 → ℂ :=
  ((cuspWeight H b ψ y : ℂ) *
    f (coordinateMap ((moebius H)⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace) y).1) • cuspColumn H

/-- The field of a cusp is smooth. -/
theorem contDiffOn_cuspField (H : SL(2, ℂ)) (b : ℝ) (ψ : ContDiffBump (0 : ℂ)) {f : ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f) : ContDiffOn ℝ ∞ (cuspField H b ψ f) {y | 0 < y.2} := by
  intro y hy
  have h := (contDiffOn_coordinateMap ((moebius H)⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace)).contDiffAt
    (isOpen_upperHalf.mem_nhds hy)
  have hw : ContDiffAt ℝ ∞ (cuspWeight H b ψ) y :=
    ((ψ.contDiff (n := ⊤)).contDiffAt.comp y h.fst).mul
      ((Real.smoothTransition.contDiff (n := ⊤)).contDiffAt.comp y
        ((h.snd.div_const b).sub contDiffAt_const))
  exact (((Complex.ofRealCLM.contDiff.contDiffAt.comp y hw).mul
    (hf.contDiffAt.comp y h.fst)).smul contDiffAt_const).contDiffWithinAt

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) (L : S.Γ →* SL(2, ℂ))
  {ι : Type*} {H : ι → SL(2, ℂ)} {ht : ι → ℝ}

/-- The fields of the cusps have finitely many translates near every point. -/
theorem hasFiniteTranslates_cuspField (h : IsCuspSystem S.Γ H ht) (i : ι)
    (ψ : ContDiffBump (0 : ℂ)) (f : ℂ → ℂ) :
    HasFiniteTranslates S.Γ (cuspField (H i) (ht i) ψ f) := by
  obtain ⟨F, hF⟩ := exists_isUnfolding S
  intro p
  obtain ⟨s, hs, hmem⟩ := h.exists_finite_smul hF i ψ.rOut (h.pos i) p
  refine ⟨hs.toFinset, ?_⟩
  filter_upwards [ball_mem_nhds p one_pos] with q hq γ hγ
  by_contra hne
  have hw : cuspWeight (H i) (ht i) ψ (coords (γ⁻¹ • q)) ≠ 0 := fun h0 => hne (by
    simp [cuspField, h0])
  obtain ⟨hz, hb⟩ := of_cuspWeight_ne_zero (h.pos i) hw
  exact hγ (hs.mem_toFinset.2 (hmem q hq γ hz.le hb.le))

/-- **The sum of the cusp fields high in a cusp** is a multiple of the vector of the cusp, and
higher still a non-zero one. -/
theorem exists_sum_cuspField_eq [Fintype ι] (h : IsCuspSystem S.Γ H ht)
    {D : ι → Set ℂ}
    (hmove : ∀ i z, ∃ l, cuspTranslation (H i) l ∈ S.Γ ∧ z + l ∈ D i)
    {ψ : ι → ContDiffBump (0 : ℂ)} (hψ : ∀ i, D i ⊆ closedBall 0 (ψ i).rIn)
    {f : ι → ℂ → ℂ} (hf0 : ∀ i z, f i z ≠ 0)
    (hf : ∀ (i : ι) (γ : S.Γ) (l z : ℂ),
      (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) = cuspTranslation (H i) l →
        f i z • ((L γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ cuspColumn (H i)) =
          f i (z + l) • cuspColumn (H i))
    (i : ι) (q : UpperHalfSpace) (hq : ht i < q.t) :
    ∃ c : ℂ, ∑ j, vectorTranslateSum L (cuspField (H j) (ht j) (ψ j) (f j))
        (coords (moebius (H i) q)) = c • cuspColumn (H i) ∧ (2 * ht i < q.t → c ≠ 0) := by
  classical
  set p := moebius (H i) q with hp
  have hterm : ∀ (j : ι) (γ : S.Γ), cuspWeight (H j) (ht j) (ψ j) (coords (γ⁻¹ • p)) ≠ 0 →
      j = i ∧ (L γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
          cuspField (H j) (ht j) (ψ j) (f j) (coords (γ⁻¹ • p)) =
        ((cuspWeight (H j) (ht j) (ψ j) (coords (γ⁻¹ • p)) : ℂ) * f i q.z) •
          cuspColumn (H i) := by
    intro j γ hw
    obtain ⟨rfl, l, hl⟩ := h.eq_of_mem i j _ (γ⁻¹).2 q hq (of_cuspWeight_ne_zero (h.pos j) hw).2
    have hz : (coordinateMap ((moebius (H i))⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
        (coords (γ⁻¹ • p))).1 = q.z + l := by
      have e : γ⁻¹ • p = moebius (H i) (translation l q) :=
        (congrArg (fun g : UpperHalfSpace ≃ᵢ UpperHalfSpace => g p) hl).trans
          (cuspTranslation_apply _ _ _)
      rw [coordinateMap_coords, e, IsometryEquiv.inv_apply_self]
      exact translation_apply_z _ _
    refine ⟨rfl, ?_⟩
    rw [cuspField, hz, mulVec_smul, mul_smul, mul_smul, ← mulVec_smul, ← hf i γ⁻¹ l q.z hl,
      mulVec_smul, ← coe_mul_mulVec, ← map_mul, mul_inv_cancel, map_one]
    exact congrArg _ (congrArg _ (one_mulVec _))
  obtain ⟨s, hs⟩ := hasFiniteTranslates_cuspField S h i (ψ i) (f i) p
  refine ⟨∑ γ ∈ s, (cuspWeight (H i) (ht i) (ψ i) (coords (γ⁻¹ • p)) : ℂ) * f i q.z, ?_, ?_⟩
  · rw [Finset.sum_eq_single i (fun j _ hj => ?_) (fun hi => absurd (Finset.mem_univ i) hi),
      Finset.sum_smul, vectorTranslateSum_coords,
      tsum_eq_sum fun γ hγ => by rw [hs.self_of_nhds γ hγ, mulVec_zero]]
    · refine Finset.sum_congr rfl fun γ _ => ?_
      rcases eq_or_ne (cuspWeight (H i) (ht i) (ψ i) (coords (γ⁻¹ • p))) 0 with h0 | h0
      · simp [cuspField, h0]
      · exact (hterm i γ h0).2
    · rw [vectorTranslateSum_coords]
      refine (tsum_congr fun γ => ?_).trans tsum_zero
      have h0 : cuspWeight (H j) (ht j) (ψ j) (coords (γ⁻¹ • p)) = 0 := by
        by_contra h0
        exact hj (hterm j γ h0).1
      simp [cuspField, h0]
  · intro h2
    obtain ⟨l, hl, hlD⟩ := hmove i q.z
    let γ : S.Γ := (⟨_, hl⟩ : S.Γ)⁻¹
    have hw : cuspWeight (H i) (ht i) (ψ i) (coords (γ⁻¹ • p)) = 1 := by
      have e : γ⁻¹ • p = moebius (H i) (translation l q) := by
        rw [inv_inv]
        exact cuspTranslation_apply _ _ _
      rw [cuspWeight, coordinateMap_coords, e, IsometryEquiv.inv_apply_self,
        (ψ i).one_of_mem_closedBall (by
          show (translation l q).z ∈ _
          rw [translation_apply_z]
          exact hψ i hlD),
        Real.smoothTransition.one_of_one_le (by
          show 1 ≤ (translation l q).t / ht i - 1
          rw [translation_apply_t, le_sub_iff_add_le, le_div_iff₀ (h.pos i)]
          linarith), mul_one]
    have hmem : γ ∈ s := by
      by_contra hγ
      have := hs.self_of_nhds γ hγ
      simp [cuspField, hw, hf0, cuspColumn_ne_zero] at this
    rw [← Finset.sum_mul, mul_ne_zero_iff]
    refine ⟨?_, hf0 i _⟩
    rw [← Complex.ofReal_sum, Complex.ofReal_ne_zero]
    exact (Finset.sum_pos' (fun δ _ => cuspWeight_nonneg _ _ _ _)
      ⟨γ, hmem, by rw [hw]; exact one_pos⟩).ne'

variable {S L}

/-- The heights of the translates of a compact set in a cusp are bounded. -/
theorem exists_forall_t_le (h : IsCuspSystem S.Γ H ht) (i : ι) {C : Set UpperHalfSpace}
    (hC : IsCompact C) :
    ∃ B, ∀ q ∈ C, ∀ γ : S.Γ, ((moebius (H i))⁻¹ (γ • q)).t ≤ B := by
  refine hC.induction_on (p := fun s => ∃ B, ∀ q ∈ s, ∀ γ : S.Γ,
    ((moebius (H i))⁻¹ (γ • q)).t ≤ B) ⟨0, fun q hq => absurd hq (notMem_empty q)⟩
    (fun s t hst ⟨B, hB⟩ => ⟨B, fun q hq => hB q (hst hq)⟩)
    (fun s t ⟨B, hB⟩ ⟨B', hB'⟩ => ⟨max B B', fun q hq γ => hq.elim
      (fun hs => (hB q hs γ).trans (le_max_left _ _))
      (fun ht' => (hB' q ht' γ).trans (le_max_right _ _))⟩) fun p _ => ?_
  obtain ⟨B, hB⟩ := h.exists_t_le i p
  refine ⟨ball p 1, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p one_pos), B * Real.exp 1,
    fun q hq γ => ?_⟩
  refine (t_le_mul_exp_dist _ ((moebius (H i))⁻¹ (γ • p))).trans (mul_le_mul (hB γ)
    (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le ((UpperHalfSpace.t_pos _).le.trans (hB γ)))
  rw [((moebius (H i))⁻¹).dist_eq]
  exact (γ.1.dist_eq q p).trans_le (mem_ball.1 hq).le

/-- Coefficients for which a field plus a combination has a zero where one summand is a multiple
of the standard basis form a null set. -/
theorem addHaar_zeroSet_eq_zero {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ)
    (μ : Measure (κ → Fin 2 → ℂ)) [μ.IsAddHaarMeasure] {v₀ : ℂ × ℝ → Fin 2 → ℂ}
    {P : κ → Fin 2 → ℂ × ℝ → Fin 2 → ℂ} {φ : ℂ × ℝ → ℝ}
    (hv : ∀ y : ℂ × ℝ, 0 < y.2 → DifferentiableAt ℝ v₀ y)
    (hP : ∀ k' j (y : ℂ × ℝ), 0 < y.2 → DifferentiableAt ℝ (P k' j) y)
    (hφ : ∀ y : ℂ × ℝ, 0 < y.2 → DifferentiableAt ℝ φ y) :
    μ {a | ∃ y : ℂ × ℝ, 0 < y.2 ∧ φ y ≠ 0 ∧
      (∀ j, P k j y = (φ y : ℂ) • Pi.single j 1) ∧
        v₀ y + ∑ k', ∑ j, a k' j • P k' j y = 0} = 0 := by
  let y : (κ → Fin 2 → ℂ) → ℂ × ℝ := fun a => (a k 0, (a k 1).re)
  let R : (κ → Fin 2 → ℂ) → Fin 2 → ℂ := fun a =>
    v₀ (y a) + ∑ k' ∈ Finset.univ.erase k, ∑ j, a k' j • P k' j (y a)
  let G : (κ → Fin 2 → ℂ) → κ → Fin 2 → ℂ := fun a =>
    Function.update a k fun i => -R a i * ((φ (y a) : ℂ))⁻¹
  let s : Set (κ → Fin 2 → ℂ) := {a | 0 < (y a).2 ∧ φ (y a) ≠ 0 ∧ (a k 1).im = 0}
  have hs : μ s = 0 := by
    let l : (κ → Fin 2 → ℂ) →ₗ[ℝ] ℝ :=
      Complex.imLm ∘ₗ LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 1 ∘ₗ
        LinearMap.proj (R := ℝ) (φ := fun _ : κ => Fin 2 → ℂ) k
    refine measure_mono_null (t := (LinearMap.ker l : Set (κ → Fin 2 → ℂ))) (fun a ha => ha.2.2)
      (Measure.addHaar_submodule μ _ fun htop => ?_)
    have := LinearMap.congr_fun (LinearMap.ker_eq_top.1 htop) fun _ _ => Complex.I
    simp [l] at this
  have hG : DifferentiableOn ℝ G s := by
    intro a ha
    refine DifferentiableAt.differentiableWithinAt ?_
    have hc : ∀ k' j, DifferentiableAt ℝ (fun a : κ → Fin 2 → ℂ => a k' j) a := fun k' j => by
      fun_prop
    have hy : DifferentiableAt ℝ y a :=
      (hc k 0).prodMk (Complex.reCLM.differentiableAt.comp a (hc k 1))
    have hR : DifferentiableAt ℝ R a :=
      ((hv _ ha.1).comp a hy).add (DifferentiableAt.fun_sum fun k' _ =>
        DifferentiableAt.fun_sum fun j _ => (hc k' j).smul ((hP k' j _ ha.1).comp a hy))
    refine differentiableAt_pi.2 fun k' => differentiableAt_pi.2 fun i => ?_
    rcases eq_or_ne k' k with rfl | hne
    · simp only [G, Function.update_self]
      exact (differentiableAt_pi.1 hR i).neg.mul
        ((Complex.ofRealCLM.differentiableAt.comp a ((hφ _ ha.1).comp a hy)).inv
          (Complex.ofReal_ne_zero.2 ha.2.1))
    · simp only [G, Function.update_of_ne hne]
      exact hc k' i
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ hG hs)
  rintro a ⟨z, hz, hφz, hPk, h0⟩
  let b : κ → Fin 2 → ℂ := Function.update a k ![z.1, (z.2 : ℂ)]
  have hb : y b = z := by simp [y, b]
  refine ⟨b, ⟨by rw [hb]; exact hz, by rw [hb]; exact hφz, by simp [b]⟩, ?_⟩
  funext k' i
  rcases eq_or_ne k' k with rfl | hne
  · simp only [G, Function.update_self]
    have hR : R b = v₀ z + ∑ k'' ∈ Finset.univ.erase k', ∑ j, a k'' j • P k'' j z := by
      simp only [R, hb]
      refine congrArg _ (Finset.sum_congr rfl fun k'' hk'' => ?_)
      simp [b, Function.update_of_ne (Finset.ne_of_mem_erase hk'')]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k'), add_left_comm, ← hR] at h0
    have h1 : (φ z : ℂ) * a k' i + R b i = 0 := by
      have e : ∑ j, a k' j • P k' j z = (φ z : ℂ) • a k' := by
        funext m
        simp only [hPk, Fin.sum_univ_two]
        fin_cases m <;> simp [mul_comm]
      rw [e] at h0
      exact congrFun h0 i
    rw [hb, eq_neg_of_add_eq_zero_right h1, neg_neg, mul_comm,
      inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hφz)]
  · simp [G, b, Function.update_of_ne hne]

/-- **Generic bumps**: a field of compact support, zero where `θ` is, whose translates added to
an equivariant field leave zeros only off the translates of `K` and of the support of the
field. -/
theorem exists_genericBumps {v₀ : ℂ × ℝ → Fin 2 → ℂ}
    (hv₀ : ∀ y : ℂ × ℝ, 0 < y.2 → ContDiffAt ℝ ∞ v₀ y)
    (hve : ∀ (γ : S.Γ) p,
      v₀ (coords (γ • p)) = (L γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v₀ (coords p))
    {K : Set UpperHalfSpace} (hK : IsCompact K) {θ : ℂ × ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hKθ : ∀ p ∈ K, θ (coords p) ≠ 0) :
    ∃ (m : ℂ × ℝ → Fin 2 → ℂ) (C : Set UpperHalfSpace), IsCompact C ∧ ContDiff ℝ ∞ m ∧
      (∀ p, p ∉ C → m (coords p) = 0) ∧ (∀ p, θ (coords p) = 0 → m (coords p) = 0) ∧
      ∀ p, v₀ (coords p) + vectorTranslateSum L m (coords p) = 0 →
        (∀ γ : S.Γ, γ • p ∉ K) ∧ ∀ γ : S.Γ, m (coords (γ • p)) = 0 := by
  classical
  choose φ C hφ hC hφp hφ0 hφpos hsmall using exists_smallBump S
  obtain ⟨N, -, hN⟩ := hK.elim_nhds_subcover (fun p => {q | φ p (coords q) * θ (coords q) ≠ 0})
    fun p hp => (isOpen_ne_fun (((hφ p).mul hθ).continuous.comp continuous_coords)
      continuous_const).mem_nhds (mul_ne_zero (hφp p) (hKθ p hp))
  let b : N → Fin 2 → ℂ × ℝ → Fin 2 → ℂ := fun k j y =>
    ((φ k y * θ y : ℝ) : ℂ) • Pi.single j 1
  have hbd : ∀ (k : N) j, ContDiff ℝ ∞ (b k j) := fun k j =>
    (Complex.ofRealCLM.contDiff.comp ((hφ k).mul hθ)).smul contDiff_const
  have hbfin : ∀ (k : N) j, HasFiniteTranslates S.Γ (b k j) := fun k j =>
    hasFiniteTranslates_of_isCompact S (hC k) fun q hq => by simp [b, hφ0 k q hq]
  let P : N → Fin 2 → ℂ × ℝ → Fin 2 → ℂ := fun k j => vectorTranslateSum L (b k j)
  have hPd : ∀ (k : N) (j : Fin 2) (y : ℂ × ℝ), 0 < y.2 → ContDiffAt ℝ ∞ (P k j) y :=
    fun k j y hy => contDiffAt_vectorTranslateSum (hbd k j).contDiffOn (hbfin k j) hy
  have hPval : ∀ (k : N) (j : Fin 2) q, q ∈ C k →
      P k j (coords q) = ((φ k (coords q) * θ (coords q) : ℝ) : ℂ) • Pi.single j 1 :=
    fun k j q hq => by
      rw [show P k j (coords q) = _ from vectorTranslateSum_coords L _ q,
        tsum_eq_single 1 fun γ hγ => ?_]
      · rw [inv_one, one_smul, map_one]
        exact one_mulVec _
      · simp [b, hφ0 k _ (hsmall k γ⁻¹ (inv_ne_one.2 hγ) q hq)]
  let μ : Measure (N → Fin 2 → ℂ) := Measure.addHaar
  obtain ⟨a, ha⟩ : ∃ a : N → Fin 2 → ℂ, ∀ (k : N) (y : ℂ × ℝ), 0 < y.2 → φ k y * θ y ≠ 0 →
      (∀ j, P k j y = ((φ k y * θ y : ℝ) : ℂ) • Pi.single j 1) →
        v₀ y + ∑ k', ∑ j, a k' j • P k' j y ≠ 0 := by
    let Z : N → Set (N → Fin 2 → ℂ) := fun k => {a | ∃ y : ℂ × ℝ, 0 < y.2 ∧ φ k y * θ y ≠ 0 ∧
      (∀ j, P k j y = ((φ k y * θ y : ℝ) : ℂ) • Pi.single j 1) ∧
        v₀ y + ∑ k', ∑ j, a k' j • P k' j y = 0}
    have hbad : μ (⋃ k, Z k) = 0 := measure_iUnion_null fun k => addHaar_zeroSet_eq_zero k μ
      (fun y hy => (hv₀ y hy).differentiableAt (by norm_num))
      (fun k' j y hy => (hPd k' j y hy).differentiableAt (by norm_num))
      (φ := fun y => φ k y * θ y)
      (fun y _ => ((hφ k).mul hθ).differentiable (by norm_num) y)
    obtain ⟨a, ha⟩ : ∃ a, a ∉ ⋃ k, Z k := by
      by_contra htop
      rw [not_exists] at htop
      rw [Set.eq_univ_of_forall fun a => not_not.1 (htop a)] at hbad
      exact (isOpen_univ.measure_ne_zero μ univ_nonempty) hbad
    exact ⟨a, fun k y h1 h2 h3 h4 => ha (mem_iUnion.2 ⟨k, y, h1, h2, h3, h4⟩)⟩
  have hlin : ∀ q, vectorTranslateSum L (fun y => ∑ k, ∑ j, a k j • b k j y) (coords q) =
      ∑ k, ∑ j, a k j • P k j (coords q) := fun q => by
    choose s hs using fun (k : N) (j : Fin 2) => hbfin k j q
    let t := Finset.univ.biUnion fun k => Finset.univ.biUnion (s k)
    have h0 : ∀ γ ∉ t, ∀ k j, b k j (coords (γ⁻¹ • q)) = 0 := fun γ hγ k j =>
      (hs k j).self_of_nhds γ fun h => hγ (Finset.mem_biUnion.2
        ⟨k, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, h⟩⟩)
    simp only [P, vectorTranslateSum_coords]
    rw [tsum_eq_sum (s := t) fun γ hγ => by simp [h0 γ hγ]]
    simp only [mulVec_sum, mulVec_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tsum_eq_sum (s := t) fun γ hγ => by rw [h0 γ hγ k j, mulVec_zero], Finset.smul_sum]
  refine ⟨fun y => ∑ k, ∑ j, a k j • b k j y, ⋃ k : N, C k, isCompact_iUnion fun k => hC k,
    ContDiff.sum fun k _ => ContDiff.sum fun j _ => (hbd k j).const_smul (a k j),
    fun p hp => ?_, fun p hp => by simp [b, hp], fun p h0 => ?_⟩
  · simp only [mem_iUnion, not_exists] at hp
    simp [b, fun k : N => hφ0 k p (hp k)]
  · have hin : ∀ (γ : S.Γ) (k : N), φ k (coords (γ • p)) * θ (coords (γ • p)) = 0 := fun γ k => by
      by_contra hne
      have hmem : γ • p ∈ C k := by
        by_contra hC'
        exact hne (by rw [hφ0 k _ hC', zero_mul])
      refine ha k (coords (γ • p)) (γ • p).t_pos hne (fun j => hPval k j _ hmem) ?_
      rw [← hlin, hve, vectorTranslateSum_smul (hasFiniteTranslates_of_isCompact S
        (isCompact_iUnion fun k : N => hC k) fun q hq => by
          simp only [mem_iUnion, not_exists] at hq
          simp [b, fun k : N => hφ0 k q (hq k)]), ← mulVec_add, h0, mulVec_zero]
    refine ⟨fun γ hγ => ?_, fun γ => ?_⟩
    · obtain ⟨k, hk, hne⟩ := mem_iUnion₂.1 (hN hγ)
      exact hne (hin γ ⟨k, hk⟩)
    · exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ => by
        simp only [b, hin γ k, Complex.ofReal_zero, zero_smul, smul_zero]

/-- The translates of a field vanish at a point at all whose translates it vanishes. -/
theorem vectorTranslateSum_eq_zero {m : ℂ × ℝ → Fin 2 → ℂ} {p : UpperHalfSpace}
    (h : ∀ γ : S.Γ, m (coords (γ • p)) = 0) : vectorTranslateSum L m (coords p) = 0 := by
  rw [vectorTranslateSum_coords]
  exact (tsum_congr fun γ => by rw [h, mulVec_zero]).trans tsum_zero

/-- **The first column**: an equivariant nowhere vanishing field that is a multiple of the vector
of the cusp high in each cusp. -/
theorem exists_firstColumn [Finite ι] (hsys : IsCuspSystem S.Γ H ht)
    (hL : ∀ γ, moebius (L γ) = γ) :
    ∃ (v : ℂ × ℝ → Fin 2 → ℂ) (T : ι → ℝ), (∀ i, ht i ≤ T i) ∧
      (∀ y : ℂ × ℝ, 0 < y.2 → ContDiffAt ℝ ∞ v y) ∧ (∀ p, v (coords p) ≠ 0) ∧
      (∀ (γ : S.Γ) p, v (coords (γ • p)) = (L γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v (coords p)) ∧
      ∀ (i : ι) (q : UpperHalfSpace), T i < q.t →
        ∃ c : ℂ, v (coords (moebius (H i) q)) = c • cuspColumn (H i) := by
  classical
  have := Fintype.ofFinite ι
  choose D hD hmove using hsys.cocompact
  choose R hR using fun i => (hD i).isBounded.subset_closedBall (0 : ℂ)
  let ψ : ι → ContDiffBump (0 : ℂ) := fun i =>
    ⟨max (R i) 1, max (R i) 1 + 1, lt_max_of_lt_right one_pos, lt_add_one _⟩
  choose f hfs hf0 hf using fun i => exists_cuspScalar S.properlyDiscontinuous L hL (H i)
    ⟨D i, hD i, hmove i⟩
  obtain ⟨K, hK, hcov⟩ := hsys.exists_isCompact_above fun i => 2 * ht i
  let v₀ : ℂ × ℝ → Fin 2 → ℂ := fun y =>
    ∑ j, vectorTranslateSum L (cuspField (H j) (ht j) (ψ j) (f j)) y
  have hv₀ : ∀ y : ℂ × ℝ, 0 < y.2 → ContDiffAt ℝ ∞ v₀ y := fun y hy =>
    ContDiffAt.sum fun j _ => contDiffAt_vectorTranslateSum
      (contDiffOn_cuspField _ _ _ (hfs j)) (hasFiniteTranslates_cuspField S hsys j _ _) hy
  have hve : ∀ (γ : S.Γ) p,
      v₀ (coords (γ • p)) = (L γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v₀ (coords p) := fun γ p => by
    simp only [v₀, mulVec_sum,
      vectorTranslateSum_smul (hasFiniteTranslates_cuspField S hsys _ _ _)]
  obtain ⟨m, C, hC, hmd, hmC, -, hm0⟩ := exists_genericBumps (L := L) hv₀ hve hK
    (θ := fun _ => 1) contDiff_const fun _ _ => one_ne_zero
  have hmfin := hasFiniteTranslates_of_isCompact S hC hmC
  choose B hB using fun i : ι => exists_forall_t_le hsys i hC
  have hcusp : ∀ (i : ι) (q : UpperHalfSpace), ht i < q.t → ∃ c : ℂ,
      v₀ (coords (moebius (H i) q)) = c • cuspColumn (H i) ∧ (2 * ht i < q.t → c ≠ 0) :=
    fun i q hq => exists_sum_cuspField_eq S L (ψ := ψ) hsys hmove
      (fun i => (hR i).trans (closedBall_subset_closedBall (le_max_left _ _))) hf0 hf i q hq
  have hsum : ∀ (γ : S.Γ) p,
      v₀ (coords (γ • p)) + vectorTranslateSum L m (coords (γ • p)) =
        (L γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
          (v₀ (coords p) + vectorTranslateSum L m (coords p)) := fun γ p => by
    rw [hve, vectorTranslateSum_smul hmfin, mulVec_add]
  refine ⟨fun y => v₀ y + vectorTranslateSum L m y, fun i => max (2 * ht i) (B i),
    fun i => le_trans (by linarith [hsys.pos i]) (le_max_left _ _),
    fun y hy => (hv₀ y hy).add (contDiffAt_vectorTranslateSum hmd.contDiffOn hmfin hy),
    fun p h0 => ?_, hsum, fun i q hq => ?_⟩
  · obtain ⟨γ, hγ, hK' | ⟨i, hi⟩⟩ := hcov p
    · exact (hm0 p h0).1 ⟨γ, hγ⟩ hK'
    · obtain ⟨c, hc, hc0⟩ := hcusp i _ (lt_trans (by linarith [hsys.pos i]) hi)
      have h2 : v₀ (coords ((⟨γ, hγ⟩ : S.Γ) • p)) = 0 := by
        rw [hve, show v₀ (coords p) = 0 by
          simpa [vectorTranslateSum_eq_zero (hm0 p h0).2] using h0, mulVec_zero]
      rw [IsometryEquiv.apply_inv_self] at hc
      exact smul_ne_zero (hc0 hi) (cuspColumn_ne_zero _) (hc.symm.trans h2)
  · obtain ⟨c, hc, -⟩ :=
      hcusp i q (lt_trans (by linarith [hsys.pos i]) ((le_max_left _ _).trans_lt hq))
    refine ⟨c, ?_⟩
    simp only
    rw [vectorTranslateSum_eq_zero fun γ => hmC _ fun hγ => ?_, add_zero, hc]
    have h1 := hB i _ hγ γ⁻¹
    rw [inv_smul_smul, IsometryEquiv.inv_apply_self] at h1
    exact absurd h1 (not_le.2 ((le_max_right _ _).trans_lt hq))

end VolumeConjecture.Expansion
