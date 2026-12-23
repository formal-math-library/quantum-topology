import Canon.Topology.CWComplex.Classical.SpanningTree
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

open Filter Topology Set Real

noncomputable section

namespace StronglyLocallyContractibleSpace.Sanity

/-- Every circle-valued map on a contractible space lifts through `Circle.exp : ℝ → S¹`. -/
theorem exists_lift {A : Type*} [TopologicalSpace A] [ContractibleSpace A] (g : C(A, Circle)) :
    ∃ G : C(A, ℝ), ∀ a, Circle.exp (G a) = g a := by
  obtain ⟨x, ⟨F⟩⟩ := (contractible_iff_id_nullhomotopic A).1 inferInstance
  obtain ⟨r, hr⟩ := Circle.exp_surjective (g x)
  let H : C(unitInterval × A, Circle) := g.comp F.symm.toContinuousMap
  have H0 : ∀ a, H (0, a) = Circle.exp (ContinuousMap.const A r a) := fun a => by
    simp [H, hr]
  let L := Circle.isCoveringMap_exp.liftHomotopy H (ContinuousMap.const A r) H0
  refine ⟨L.comp ⟨fun a => (1, a), by fun_prop⟩, fun a => ?_⟩
  show Circle.exp (L (1, a)) = g a
  rw [show Circle.exp (L (1, a)) = H (1, a) from
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts H _ H0) (1, a)]
  simp [H]

/-- A weight equal to `1` on the circle `Cₙ` of the Hawaiian earring and to `0` on every other
circle `Cₘ` (away from the origin, `2x / (x² + y²) = m` on `Cₘ`). -/
def weight (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  max 0 (1 - |2 * p.1 / (p.1 ^ 2 + p.2 ^ 2) - n|)

/-- `p ↦ weight n p • p`: the identity on `Cₙ`, the origin on every other circle. -/
def squash (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (weight n p * p.1, weight n p * p.2)

/-- The composite `p ↦ n • squash n p - (1, 0)`, as a complex number. -/
def toC (n : ℕ) (p : ℝ × ℝ) : ℂ :=
  ((n * (squash n p).1 - 1 : ℝ) : ℂ) + ((n * (squash n p).2 : ℝ) : ℂ) * Complex.I

/-- The standard loop around `Cₙ`. -/
def circlePath (n : ℕ) (t : ℝ) : ℝ × ℝ :=
  ((n : ℝ)⁻¹ * (1 + Real.cos t), (n : ℝ)⁻¹ * Real.sin t)

theorem weight_nonneg (n : ℕ) (p : ℝ × ℝ) : 0 ≤ weight n p := le_max_left _ _

theorem weight_le_one (n : ℕ) (p : ℝ × ℝ) : weight n p ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (abs_nonneg _))

theorem continuous_squash (n : ℕ) : Continuous (squash n) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p = 0
  · subst hp
    have h0 : squash n 0 = ((0 : ℝ), (0 : ℝ)) := by simp [squash]
    rw [ContinuousAt, h0]
    refine Tendsto.prodMk_nhds ?_ ?_
    · refine squeeze_zero_norm (a := fun q : ℝ × ℝ => ‖q.1‖) (fun q => ?_) ?_
      · rw [norm_mul, Real.norm_of_nonneg (weight_nonneg n q)]
        exact mul_le_of_le_one_left (norm_nonneg _) (weight_le_one n q)
      · exact (continuous_fst.norm.tendsto' 0 0 (by simp))
    · refine squeeze_zero_norm (a := fun q : ℝ × ℝ => ‖q.2‖) (fun q => ?_) ?_
      · rw [norm_mul, Real.norm_of_nonneg (weight_nonneg n q)]
        exact mul_le_of_le_one_left (norm_nonneg _) (weight_le_one n q)
      · exact (continuous_snd.norm.tendsto' 0 0 (by simp))
  · have hden : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by
      intro h
      apply hp
      have h1 : p.1 ^ 2 = 0 := by linarith [sq_nonneg p.1, sq_nonneg p.2]
      have h2 : p.2 ^ 2 = 0 := by linarith [sq_nonneg p.1, sq_nonneg p.2]
      exact Prod.ext (by simpa using h1) (by simpa using h2)
    have hw : ContinuousAt (weight n) p := by
      unfold weight
      exact continuousAt_const.max (continuousAt_const.sub
        ((((continuousAt_const.mul continuousAt_fst).div
          ((continuousAt_fst.pow 2).add (continuousAt_snd.pow 2)) hden).sub
            continuousAt_const).abs))
    exact (hw.mul continuousAt_fst).prodMk (hw.mul continuousAt_snd)

theorem continuous_toC (n : ℕ) : Continuous (toC n) := by
  have h := continuous_squash n
  exact (Complex.continuous_ofReal.comp
    ((continuous_const.mul (continuous_fst.comp h)).sub continuous_const)).add
      ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_snd.comp h))).mul
        continuous_const)

/-- On `Cₘ` minus the origin, `2x / (x² + y²) = m`. -/
theorem ratio_eq {m : ℕ} {p : ℝ × ℝ} (hp : p ∈ hawaiianEarringCircle m) (h0 : p ≠ 0) :
    2 * p.1 / (p.1 ^ 2 + p.2 ^ 2) = m := by
  simp only [hawaiianEarringCircle, Set.mem_ofPred_eq] at hp
  have hs : p.1 ^ 2 + p.2 ^ 2 = 2 * p.1 * (m : ℝ)⁻¹ := by linear_combination hp
  have hpos : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by
    intro h
    apply h0
    have h1 : p.1 ^ 2 = 0 := by linarith [sq_nonneg p.1, sq_nonneg p.2]
    have h2 : p.2 ^ 2 = 0 := by linarith [sq_nonneg p.1, sq_nonneg p.2]
    exact Prod.ext (by simpa using h1) (by simpa using h2)
  have hm : (m : ℝ) ≠ 0 := by
    intro hm
    apply hpos
    rw [hs, hm, inv_zero, mul_zero]
  rw [div_eq_iff hpos, hs]
  field_simp

theorem squash_of_mem {n : ℕ} {p : ℝ × ℝ} (hp : p ∈ hawaiianEarringCircle n) : squash n p = p := by
  by_cases h0 : p = 0
  · subst h0; simp [squash]
  · have hw : weight n p = 1 := by
      rw [weight, ratio_eq hp h0]; simp
    simp [squash, hw]

theorem squash_cases {n : ℕ} {p : ℝ × ℝ} (hp : p ∈ hawaiianEarring) :
    squash n p = 0 ∨ p ∈ hawaiianEarringCircle n ∧ squash n p = p := by
  simp only [hawaiianEarring, Set.mem_iUnion] at hp
  obtain ⟨m, -, hpm⟩ := hp
  by_cases h0 : p = 0
  · subst h0; left; simp [squash]
  by_cases hmn : m = n
  · subst hmn; exact Or.inr ⟨hpm, squash_of_mem hpm⟩
  left
  have hk : (1 : ℝ) ≤ |(m : ℝ) - n| := by
    rcases lt_or_gt_of_ne hmn with h | h
    · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast (h : m + 1 ≤ n)
      rw [abs_sub_comm]; exact le_abs.2 (Or.inl (by linarith))
    · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast (h : n + 1 ≤ m)
      exact le_abs.2 (Or.inl (by linarith))
  have hw : weight n p = 0 := by
    rw [weight, ratio_eq hpm h0]
    exact max_eq_left (by linarith)
  simp [squash, hw]

theorem norm_toC {n : ℕ} (hn : 1 ≤ n) {p : ℝ × ℝ} (hp : p ∈ hawaiianEarring) :
    ‖toC n p‖ = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hu : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn0
  rw [toC, Complex.norm_add_mul_I]
  rcases squash_cases (n := n) hp with h | ⟨hC, h⟩
  · simp [h]
  · rw [h]
    simp only [hawaiianEarringCircle, Set.mem_ofPred_eq] at hC
    have : ((n : ℝ) * p.1 - 1) ^ 2 + ((n : ℝ) * p.2) ^ 2 = 1 := by
      linear_combination (n : ℝ) ^ 2 * hC + 2 * (n : ℝ) * p.1 * hu
    rw [this, Real.sqrt_one]

theorem circlePath_mem (n : ℕ) (t : ℝ) : circlePath n t ∈ hawaiianEarringCircle n := by
  simp only [hawaiianEarringCircle, circlePath, Set.mem_ofPred_eq]
  linear_combination ((n : ℝ)⁻¹) ^ 2 * Real.sin_sq_add_cos_sq t

theorem toC_circlePath {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    toC n (circlePath n t) = Complex.exp (t * Complex.I) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hu : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn0
  rw [toC, squash_of_mem (circlePath_mem n t)]
  apply Complex.ext
  · simp only [circlePath, Complex.exp_ofReal_mul_I_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
    linear_combination (1 + Real.cos t) * hu
  · simp only [circlePath, Complex.exp_ofReal_mul_I_im, Complex.add_im, Complex.ofReal_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im]
    linear_combination Real.sin t * hu

/-- Every discrete space is locally contractible (the singletons form a basis of
contractible neighborhoods). Fails under the misreading ⸢contractible⸣ (a discrete space with two
points is not), see `bool`.
Catalogue: ht-def-locally-contractible-space. -/
theorem of_discrete (X : Type*) [TopologicalSpace X] [DiscreteTopology X] :
    StronglyLocallyContractibleSpace X :=
  .of_bases (p := fun _ _ => True) (s := fun x (_ : Unit) => {x})
    (fun x => by rw [nhds_discrete]; exact Filter.hasBasis_pure x) fun _ _ _ => inferInstance

/-- Test, non-contractible instance: `Bool` (discrete, two points) is locally contractible
although it is not contractible. Fails under a definition asking the space itself, or the
connected component, to be contractible.
Catalogue: ht-def-locally-contractible-space. -/
theorem bool : StronglyLocallyContractibleSpace Bool ∧ ¬ ContractibleSpace Bool := by
  refine ⟨of_discrete Bool, fun h => ?_⟩
  obtain ⟨γ⟩ := PathConnectedSpace.joined true false
  have hc : IsPreconnected (range γ) := (isConnected_range γ.continuous).isPreconnected
  have h01 : true = false := hc.subsingleton ⟨0, γ.source⟩ ⟨1, γ.target⟩
  exact absurd h01 (by decide)

/-- Non-instance: the Hawaiian earring is not locally contractible (at the origin). This rules out
any definition that a space of this shape satisfies, such as local path-connectedness, or a
condition imposed only on a dense set of points.
Catalogue: ht-def-locally-contractible-space. -/
theorem not_hawaiianEarring : ¬ StronglyLocallyContractibleSpace hawaiianEarring := by
  intro h
  let z₀ : hawaiianEarring := ⟨0, by
    simp only [hawaiianEarring, Set.mem_iUnion]
    exact ⟨1, le_rfl, by simp [hawaiianEarringCircle]⟩⟩
  obtain ⟨V, hV, hVc⟩ := (contractible_basis z₀).ex_mem
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ)
  have hnpos : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hn1 : 1 ≤ n := by exact_mod_cast hnpos
  have hu0 : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.2 hnpos
  have h2u : 2 * (n : ℝ)⁻¹ < δ := by
    have := (div_lt_iff₀ hδ).1 hn
    rw [← div_eq_mul_inv, div_lt_iff₀ hnpos]
    linarith
  have hγH : ∀ t, circlePath n t ∈ hawaiianEarring := fun t => by
    simp only [hawaiianEarring, Set.mem_iUnion]
    exact ⟨n, hn1, circlePath_mem n t⟩
  have hγV : ∀ t, (⟨circlePath n t, hγH t⟩ : hawaiianEarring) ∈ V := fun t => by
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq, max_lt_iff]
    simp only [circlePath, z₀, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero]
    have c1 := Real.cos_le_one t
    have c2 := Real.neg_one_le_cos t
    have s1 := Real.sin_le_one t
    have s2 := Real.neg_one_le_sin t
    constructor <;> rw [abs_lt] <;> constructor <;> nlinarith
  let g : C(V, Circle) :=
    ⟨fun v => ⟨toC n v.1.1, mem_sphere_zero_iff_norm.2 (norm_toC hn1 v.1.2)⟩,
      Continuous.subtype_mk ((continuous_toC n).comp
        (continuous_subtype_val.comp continuous_subtype_val)) _⟩
  obtain ⟨G, hG⟩ := exists_lift g
  let φ : ℝ → ℝ := fun t => G ⟨⟨circlePath n t, hγH t⟩, hγV t⟩
  have hφc : Continuous φ := G.continuous.comp (Continuous.subtype_mk (Continuous.subtype_mk
    (by unfold circlePath; fun_prop) _) _)
  have hφ : ∀ t, Circle.exp (φ t) = Circle.exp t := fun t => by
    rw [hG]
    exact Circle.ext (by rw [Circle.coe_exp]; exact toC_circlePath hn1 t)
  have hφ0 : Circle.exp (φ 0) = 1 := (hφ 0).trans Circle.exp_zero
  have hlin : φ = fun t => t + φ 0 :=
    Circle.isCoveringMap_exp.eq_of_comp_eq hφc (continuous_id.add continuous_const)
      (funext fun t => by
        simp only [Function.comp_apply]
        rw [hφ t, Circle.exp_add, hφ0, mul_one]) 0 (by simp)
  have hper : φ (2 * π) = φ 0 := by
    show G _ = G _
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    simp [circlePath]
  have h2 := congr_fun hlin (2 * π)
  rw [hper] at h2
  linarith [Real.pi_pos]

end StronglyLocallyContractibleSpace.Sanity
