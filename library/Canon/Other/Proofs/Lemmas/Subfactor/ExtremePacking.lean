import Canon.Other.Proofs.Lemmas.Subfactor.CentralPartition
import Mathlib.Analysis.Complex.Order
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Packing of projections under an extreme trace

Along an increasing sequence of finite dimensional ⋆-algebras the central traces of a fixed
projection tend to its trace in the trace norm if the trace is extreme: every ultrafilter limit
of the functionals `y ↦ τ (z y)` is a tracial positive functional below `τ`, hence a multiple of
it, and its value at the projection is the limit of `τ (z z)`. So projections of total trace at
most one can be packed orthogonally in a late algebra up to any given error.

## Main results

* `Canon.Subfactor.exists_packing_of_extreme`
-/

noncomputable section

open scoped ComplexOrder ComplexConjugate
open Filter Topology

namespace Canon.Subfactor

variable {U : Type*} [Ring U] [StarRing U] [Algebra ℂ U] [StarModule ℂ U] {τ : U →ₗ[ℂ] ℂ}

/-- A faithful positive functional is hermitian. -/
theorem map_star_of_star_mul_self_pos (hτ : ∀ x, x ≠ 0 → 0 < τ (star x * x)) (x : U) :
    τ (star x) = conj (τ x) := by
  have hpos : ∀ y, (τ (star y * y)).im = 0 := fun y => by
    rcases eq_or_ne y 0 with h | h
    · simp [h]
    · exact (Complex.pos_iff.1 (hτ y h)).2.symm
  have h1 := hpos (1 + x)
  have h2 := hpos (1 + Complex.I • x)
  have h0 := hpos x
  have h3 : (τ (1 : U)).im = 0 := by simpa using hpos 1
  simp only [star_add, star_one, star_smul, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
    mul_smul_comm, map_add, map_smul, smul_eq_mul, Complex.star_def, Complex.conj_I, neg_mul,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_add, zero_sub] at h1 h2
  apply Complex.ext <;> simp only [Complex.conj_re, Complex.conj_im] <;> linarith

/-- The bound `‖τ (z y)‖ ≤ 1 + τ (y⋆ y)` for a self-adjoint `z` with `τ (z z) ≤ 1`. -/
theorem norm_map_mul_le (hτ : ∀ x, x ≠ 0 → 0 < τ (star x * x)) {z : U} (hz : star z = z)
    (hzz : (τ (z * z)).re ≤ 1) (y : U) : ‖τ (z * y)‖ ≤ 1 + (τ (star y * y)).re := by
  have hu : ∀ u : ℂ, conj u * u = 1 →
      2 * (u * τ (z * y)).re ≤ 1 + (τ (star y * y)).re := fun u hu => by
    have h : 0 ≤ (τ (star (z - u • y) * (z - u • y))).re := by
      rcases eq_or_ne (z - u • y) 0 with h | h
      · simp [h]
      · exact (Complex.pos_iff.1 (hτ _ h)).1.le
    rw [star_sub, star_smul, hz, Complex.star_def, sub_mul, mul_sub, mul_sub, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hu, one_smul,
      show star y * z = star (z * y) by rw [star_mul, hz]] at h
    simp only [map_sub, map_smul, smul_eq_mul, map_star_of_star_mul_self_pos hτ, ← map_mul,
      Complex.sub_re, Complex.conj_re] at h
    linarith
  have h1 := hu 1 (by simp)
  have h2 := hu (-1) (by simp)
  have h3 := hu Complex.I (by simp)
  have h4 := hu (-Complex.I) (by simp)
  simp only [one_mul, neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, zero_sub] at h1 h2 h3 h4
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rcases abs_cases (τ (z * y)).re with ⟨e, -⟩ | ⟨e, -⟩ <;>
    rcases abs_cases (τ (z * y)).im with ⟨e', -⟩ | ⟨e', -⟩ <;> rw [e, e'] <;> linarith

/-- Projections of total trace at most one pack orthogonally in a late algebra of an increasing
sequence of finite dimensional algebras, up to any error, if every tracial positive functional
below the trace is a multiple of it there. -/
theorem exists_packing_of_extreme (hτ : ∀ x, x ≠ 0 → 0 < τ (star x * x))
    (htr : ∀ x y, τ (x * y) = τ (y * x)) (hone : τ 1 = 1) (A : ℕ → StarSubalgebra ℂ U)
    (hA : Monotone A) [∀ L, FiniteDimensional ℂ (A L)]
    (hext : ∀ φ : U →ₗ[ℂ] ℂ, (∀ L, ∀ x ∈ A L, ∀ y ∈ A L, φ (x * y) = φ (y * x)) →
      (∀ L, ∀ x ∈ A L, 0 ≤ φ (star x * x) ∧ φ (star x * x) ≤ τ (star x * x)) →
      ∀ L, ∀ x ∈ A L, φ x = φ 1 * τ x)
    {m r : ℕ} (P : Fin r → U) (hP : ∀ k, P k ∈ A m ∧ IsStarProjection (P k))
    (hsum : ∑ k, (τ (P k)).re ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L ≥ m, ∃ w : Fin r → U,
      (∀ k, w k ∈ A L ∧ IsStarProjection (star (w k) * w k) ∧
        P k * (star (w k) * w k) = star (w k) * w k ∧
        (τ (P k)).re - (τ (star (w k) * w k)).re ≤ δ) ∧
      ∀ k k', k ≠ k' → star (w k) * w k' = 0 := by
  let Q : ∀ d, Fin r → A (m + d) := fun d k => ⟨P k, hA (Nat.le_add_right m d) (hP k).1⟩
  have hlevel := fun d => exists_centralTrace_packing
    (τ := τ.comp (A (m + d)).subtype.toAlgHom.toLinearMap)
    (fun x hx => hτ x fun h => hx (Subtype.ext h)) (fun x y => htr x y) hone (Q d)
    (fun k => ⟨Subtype.ext (hP k).2.isIdempotentElem.eq,
      Subtype.ext (hP k).2.isSelfAdjoint.star_eq⟩) hsum
  choose z hzc hzs hzpos hz1 hzP hpack using hlevel
  have hz1' : ∀ d k, τ (z d k : U) = τ (P k) := hz1
  have hzP' : ∀ d k, τ ((z d k : U) * P k) = τ ((z d k : U) * z d k) := hzP
  have hle : ∀ k, (τ (P k)).re ≤ 1 := fun k =>
    (Finset.single_le_sum (fun j _ => (trace_projection_eq_re hτ (hP j).2).2.1)
      (Finset.mem_univ k)).trans hsum
  have hzz : ∀ d k, (τ ((z d k : U) * z d k)).re ≤ 1 := fun d k => by
    have h := (hzpos d k (Q d k)).2
    change τ ((z d k : U) * (star (P k) * P k)) ≤ τ (star (P k) * P k) at h
    rw [(hP k).2.isSelfAdjoint.star_eq, (hP k).2.isIdempotentElem.eq, hzP'] at h
    exact (Complex.le_def.1 h).1.trans (hle k)
  have key : ∀ k, Tendsto (fun d => (τ ((z d k : U) * z d k)).re) atTop
      (𝓝 ((τ (P k)).re ^ 2)) := by
    intro k
    refine tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒰 h𝒰 => ?_
    have hlim : ∀ y, ∃ a, Tendsto (fun d => τ ((z d k : U) * y)) 𝒰 (𝓝 a) := fun y => by
      obtain ⟨a, -, ha⟩ := (isCompact_closedBall (0 : ℂ) (1 + (τ (star y * y)).re))
        |>.ultrafilter_le_nhds (𝒰.map fun d => τ ((z d k : U) * y))
          (le_principal_iff.2 (Filter.mem_map.2 <| Filter.univ_mem' fun d => by
            show τ ((z d k : U) * y) ∈ Metric.closedBall (0 : ℂ) _
            rw [Metric.mem_closedBall, dist_zero_right]
            exact norm_map_mul_le hτ (congrArg Subtype.val (hzs d k)) (hzz d k) y))
      exact ⟨a, ha⟩
    choose φ hφ using hlim
    let φ' : U →ₗ[ℂ] ℂ :=
      { toFun := φ
        map_add' := fun x y => tendsto_nhds_unique (hφ (x + y))
          (((hφ x).add (hφ y)).congr fun d => by rw [mul_add, map_add])
        map_smul' := fun c x => tendsto_nhds_unique (hφ (c • x))
          (((hφ x).const_mul c).congr fun d => by rw [mul_smul_comm, map_smul, smul_eq_mul]) }
    have hlate : ∀ L, ∀ᶠ d in (𝒰 : Filter ℕ), L ≤ m + d := fun L =>
      h𝒰 ((eventually_ge_atTop L).mono fun d hd => hd.trans (Nat.le_add_left d m))
    have hconst : ∀ {f : ℕ → ℂ} {a b : ℂ}, Tendsto f 𝒰 (𝓝 a) → (∀ d, f d = b) → a = b :=
      fun hf hb => tendsto_nhds_unique hf (tendsto_const_nhds.congr fun d => (hb d).symm)
    have h1 : φ' 1 = τ (P k) := hconst (hφ 1) fun d => by rw [mul_one, hz1']
    have heq : φ' (P k) = φ' 1 * τ (P k) := hext φ'
      (fun L x hx y hy => tendsto_nhds_unique (hφ (x * y)) ((hφ (y * x)).congr' (by
        filter_upwards [hlate L] with d hd
        have hc : (z d k : U) * x = x * z d k :=
          congrArg Subtype.val (hzc d k ⟨x, hA hd hx⟩)
        rw [← mul_assoc, htr ((z d k : U) * y) x, ← mul_assoc x, ← hc, mul_assoc])))
      (fun L x hx => ⟨ge_of_tendsto (hφ (star x * x)) (by
          filter_upwards [hlate L] with d hd
          exact (hzpos d k ⟨x, hA hd hx⟩).1),
        le_of_tendsto (hφ (star x * x)) (by
          filter_upwards [hlate L] with d hd
          exact (hzpos d k ⟨x, hA hd hx⟩).2)⟩) m (P k) (hP k).1
    have hre := (Complex.continuous_re.tendsto _).comp
      ((hφ (P k)).congr fun d => hzP' d k)
    rwa [show φ (P k) = φ' (P k) from rfl, heq, h1, (trace_projection_eq_re hτ (hP k).2).1,
      ← Complex.ofReal_mul, Complex.ofReal_re, ← sq] at hre
  set ε : ℝ := δ / (r + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  obtain ⟨d, hd⟩ := (eventually_all.2 fun k => (key k).eventually
    (eventually_lt_nhds (show (τ (P k)).re ^ 2 < (τ (P k)).re ^ 2 + ε ^ 2 by
      linarith [pow_pos hε 2]))).exists
  obtain ⟨w, hw, hort⟩ := hpack d ε hε
  refine ⟨m + d, Nat.le_add_right m d, fun k => (w k : U), fun k => ⟨(w k).2, ?_, ?_, ?_⟩,
    fun k k' h => congrArg Subtype.val (hort k k' h)⟩
  · exact (hw k).1.map (A (m + d)).subtype
  · exact congrArg Subtype.val (hw k).2.1
  · refine (hw k).2.2.trans ?_
    calc ∑ j, (ε / 2 + ((τ ((z d j : U) * z d j)).re - (τ (P j)).re ^ 2) / (2 * ε))
        ≤ ∑ _j : Fin r, ε := Finset.sum_le_sum fun j _ => by
          have : ((τ ((z d j : U) * z d j)).re - (τ (P j)).re ^ 2) / (2 * ε) ≤ ε / 2 := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith [hd j]
          linarith
      _ ≤ δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          calc (r : ℝ) * ε ≤ (r + 1) * ε := by nlinarith
            _ = δ := mul_div_cancel₀ δ (by positivity)

end Canon.Subfactor

end
