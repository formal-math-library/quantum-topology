import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.Descent
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Subalgebras of the half that are stable under the right skew derivations

A graded subalgebra stable under all right skew derivations on which the left skew derivation of
`i` is non-zero contains `θ_i`. One that contains `θ_i` decomposes along the powers of `θ_i` over
its intersection with the kernel of the right skew derivation of `i`, with the powers on either
side.
-/

noncomputable section

open Finsupp

namespace Canon.RootDatum.TriangularModel.Pos

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] {q : kˣ}

/-- An element is the sum of its components. -/
lemma exists_sum_degreeProj (x : Pos D q) :
    ∃ s : Finset (I →₀ ℤ), ∑ η ∈ s, degreeProj D q η x = x := by
  classical
  obtain ⟨f, hf, hx⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ x).1
    (show x ∈ ⨆ η, degreePart D q η by rw [iSup_degreePart]; trivial)
  refine ⟨f.support, (Finset.sum_congr rfl fun η hη => ?_).trans hx⟩
  conv_lhs => rw [← hx]
  rw [Finsupp.sum, map_sum, Finset.sum_eq_single η
    (fun μ _ hμ => degreeProj_of_mem_ne (hf μ) hμ) (fun h => absurd hη h)]
  exact degreeProj_of_mem (hf η)

lemma degreeProj_leftDeriv (i : I) (η : I →₀ ℤ) (x : Pos D q) :
    degreeProj D q (η - single i 1) (leftDeriv D q i x) =
      leftDeriv D q i (degreeProj D q η x) := by
  refine LinearMap.congr_fun (linearMap_ext_degree
    (f := degreeProj D q (η - single i 1) ∘ₗ leftDeriv D q i)
    (g := leftDeriv D q i ∘ₗ degreeProj D q η) fun μ z hz => ?_) x
  rcases eq_or_ne μ η with rfl | h
  · simp [degreeProj_of_mem hz, degreeProj_of_mem (leftDeriv_mem hz i)]
  · simp [degreeProj_of_mem_ne hz h,
      degreeProj_of_mem_ne (leftDeriv_mem hz i) (fun e => h (sub_left_injective e))]

/-- A twist preserves a graded subspace. -/
lemma twist_mem_of_graded {S : Submodule k (Pos D q)}
    (hgr : ∀ η, ∀ x ∈ S, degreeProj D q η x ∈ S) {x : Pos D q} (hx : x ∈ S) (γ : I →₀ ℤ) :
    twist D q γ x ∈ S := by
  obtain ⟨s, hs⟩ := exists_sum_degreeProj x
  rw [← hs, map_sum]
  refine sum_mem fun η _ => ?_
  rw [twist_of_mem (degreeProj_mem η x)]
  exact Submodule.smul_mem _ _ (hgr η x hx)

variable (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)

include hq in
/-- A graded subalgebra stable under the right skew derivations contains `θ_i` if the left skew
derivation of `i` does not kill it. -/
lemma theta_mem_of_leftDeriv_ne_zero {S : Subalgebra k (Pos D q)}
    (hgr : ∀ η, ∀ x ∈ S, degreeProj D q η x ∈ S) (hstab : ∀ l, ∀ x ∈ S, rightDeriv D q l x ∈ S)
    {i : I} {x : Pos D q} (hx : x ∈ S) (hne : leftDeriv D q i x ≠ 0) : theta D q i ∈ S := by
  obtain ⟨η, hη⟩ : ∃ η, leftDeriv D q i (degreeProj D q η x) ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    obtain ⟨s, hs⟩ := exists_sum_degreeProj x
    exact hne (by rw [← hs, map_sum]; exact Finset.sum_eq_zero fun η _ => hc η)
  suffices H : ∀ (n : ℕ) (ν : I →₀ ℤ) (y : Pos D q), (ν.sum fun _ m => m).toNat = n →
      y ∈ degreePart D q ν → y ∈ S → leftDeriv D q i y ≠ 0 → theta D q i ∈ S from
    H _ η _ rfl (degreeProj_mem η x) (hgr η x hx) hη
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ν y hn hy hyS hy0
    rcases eq_or_ne ν (single i 1) with rfl | hν
    · rw [degreePart_single, Submodule.mem_span_singleton] at hy
      obtain ⟨c, rfl⟩ := hy
      have hc : c ≠ 0 := fun h => hy0 (by simp [h])
      have := S.smul_mem hyS c⁻¹
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    · obtain ⟨m, hm⟩ : ∃ m, rightDeriv D q m (leftDeriv D q i y) ≠ 0 := by
        by_contra hc
        simp only [not_exists, not_not] at hc
        exact hy0 (QuantumGroup.eq_zero_of_rightDeriv_eq_zero hq (sub_ne_zero.2 hν)
          (leftDeriv_mem hy i) hc)
      rw [← leftDeriv_rightDeriv] at hm
      have hpos : 0 ≤ ν - single m 1 := by
        by_contra hc
        have h0 := rightDeriv_mem hy m
        rw [degreePart_eq_bot hc, Submodule.mem_bot] at h0
        simp [h0] at hm
      exact ih _ (hn ▸ toNat_sum_sub_single_lt hpos) _ _ rfl (rightDeriv_mem hy m)
        (hstab m y hyS) hm

include hq in
/-- `∂ⁿ (b θ_i ^ n) = c b` with `c ≠ 0` and `∂ᵐ (b θ_i ^ n) = 0` for `m > n`, when `∂ b = 0`. -/
lemma rightDeriv_pow_mul_theta_pow {i : I} {b : Pos D q} (hb : rightDeriv D q i b = 0) (n : ℕ) :
    (∃ c : k, c ≠ 0 ∧ (rightDeriv D q i ^ n) (b * theta D q i ^ n) = c • b) ∧
      ∀ m, n < m → (rightDeriv D q i ^ m) (b * theta D q i ^ n) = 0 := by
  obtain ⟨c, hc, e⟩ := rightDeriv_pow_theta_pow hq i n
  have hiter : ∀ m, (rightDeriv D q i ^ m) (b * theta D q i ^ n) =
      b * (rightDeriv D q i ^ m) (theta D q i ^ n) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, rightDeriv_mul_of_eq_zero hb, Module.End.mul_apply]
  refine ⟨⟨c, hc, by rw [hiter, e, mul_smul_comm, mul_one]⟩, fun m hm => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hm
  rw [hiter, show n + d + 1 = d + 1 + n by omega, pow_add, Module.End.mul_apply, e, map_smul,
    pow_succ, Module.End.mul_apply, rightDeriv_one, map_zero, smul_zero, mul_zero]

include hq in
/-- `∂ⁿ (θ_i ^ n b) = c σⁿ b` with `c ≠ 0` and `∂ᵐ (θ_i ^ n b) = 0` for `m > n`, when `∂ b = 0`. -/
lemma rightDeriv_pow_theta_pow_mul {i : I} : ∀ (n : ℕ) {b : Pos D q}, rightDeriv D q i b = 0 →
    (∃ c : k, c ≠ 0 ∧ (rightDeriv D q i ^ n) (theta D q i ^ n * b) =
      c • twist D q (n • single i 1) b) ∧
      ∀ m, n < m → (rightDeriv D q i ^ m) (theta D q i ^ n * b) = 0
  | 0, b, hb => by
    refine ⟨⟨1, one_ne_zero, by simp⟩, fun m hm => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [pow_zero, one_mul, pow_succ, Module.End.mul_apply, hb, map_zero]
  | n + 1, b, hb => by
    have hb' : rightDeriv D q i (twist D q (single i 1) b) = 0 := by
      rw [twist_rightDeriv, hb, map_zero, smul_zero]
    obtain ⟨⟨c, hc, e⟩, hzero⟩ := rightDeriv_pow_theta_pow_mul n hb'
    have hstep : rightDeriv D q i (theta D q i ^ (n + 1) * b) =
        (∑ j ∈ Finset.range (n + 1), ((q ^ D.dot i i : kˣ) : k) ^ j) •
          (theta D q i ^ n * twist D q (single i 1) b) := by
      rw [rightDeriv_mul, hb, mul_zero, zero_add, rightDeriv_theta_pow, smul_mul_assoc]
    refine ⟨⟨_, mul_ne_zero (geom_dot_ne_zero (D := D) hq i n) hc, ?_⟩, fun m hm => ?_⟩
    · rw [pow_succ (rightDeriv D q i), Module.End.mul_apply, hstep, map_smul, e, smul_smul,
        twist_twist, succ_nsmul]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [pow_succ, Module.End.mul_apply, hstep, map_smul, hzero m (by omega), smul_zero]

/-- Independence of products with powers, from a triangular test. -/
lemma linearIndependent_pow_family {κ : Type*} {u : κ → Pos D q} (hu : LinearIndependent k u)
    (φ : ℕ → Pos D q →ₗ[k] Pos D q) (T : ℕ → Pos D q →ₗ[k] Pos D q)
    (σ : ℕ → Pos D q →ₗ[k] Pos D q) (hσ : ∀ n, Function.Injective (σ n))
    (hT : ∀ n, ∀ x ∈ Submodule.span k (Set.range u),
      (∃ c : k, c ≠ 0 ∧ T n (φ n x) = c • σ n x) ∧ ∀ m, n < m → T m (φ n x) = 0) :
    LinearIndependent k fun p : ℕ × κ => φ p.1 (u p.2) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg p hp
  set B := s.image Prod.snd with hB
  set x : ℕ → Pos D q := fun a => ∑ m ∈ B, (if (a, m) ∈ s then g (a, m) else 0) • u m with hx
  have hxmem : ∀ a, x a ∈ Submodule.span k (Set.range u) := fun a =>
    sum_mem fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  set A := s.sup Prod.fst + 1 with hA
  have hsum : ∑ a ∈ Finset.range A, φ a (x a) = 0 := by
    rw [← hg]
    simp only [hx, map_sum, map_smul]
    rw [← Finset.sum_product']
    rw [← Finset.sum_subset (s₁ := s) (s₂ := Finset.range A ×ˢ B) (fun r hr => ?_)
        (fun r _ hr => ?_)]
    · exact Finset.sum_congr rfl fun r hr => by simp [hr]
    · rw [Finset.mem_product]
      exact ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hr)),
        Finset.mem_image_of_mem _ hr⟩
    · simp [hr]
  have hzero : ∀ N, ∑ a ∈ Finset.range N, φ a (x a) = 0 → ∀ a < N, x a = 0 := by
    intro N
    induction N with
    | zero => intro _ a ha; omega
    | succ N ih =>
      intro h a ha
      obtain ⟨⟨c, hc, e⟩, -⟩ := hT N (x N) (hxmem N)
      have htop : T N (φ N (x N)) = 0 := by
        have h' := congrArg (T N) h
        rw [map_zero, map_sum, Finset.sum_range_succ, Finset.sum_eq_zero
          (fun b hb => (hT b (x b) (hxmem b)).2 N (Finset.mem_range.1 hb)), zero_add] at h'
        exact h'
      have hN : x N = 0 := hσ N <| by
        rw [map_zero]
        exact (smul_eq_zero.1 (e.symm.trans htop)).resolve_left hc
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha with hlt | rfl
      · exact ih (by rwa [Finset.sum_range_succ, hN, map_zero, add_zero] at h) a hlt
      · exact hN
  have := linearIndependent_iff'.1 hu B _ (hzero A hsum p.1
    (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hp))) p.2 (Finset.mem_image_of_mem _ hp)
  simpa [hp] using this

include hq in
/-- Powers of `θ_i` on the right of an independent family killed by the right skew derivation. -/
lemma linearIndependent_mul_theta_pow {i : I} {κ : Type*} {u : κ → Pos D q}
    (hu : LinearIndependent k u) (h : ∀ m, rightDeriv D q i (u m) = 0) :
    LinearIndependent k fun p : ℕ × κ => u p.2 * theta D q i ^ p.1 := by
  refine linearIndependent_pow_family hu (fun n => LinearMap.mulRight k (theta D q i ^ n))
    (fun n => rightDeriv D q i ^ n) (fun _ => LinearMap.id) (fun _ => Function.injective_id)
    fun n x hx => rightDeriv_pow_mul_theta_pow hq ?_ n
  exact (Submodule.span_le.2 (Set.range_subset_iff.2 h) :
    _ ≤ LinearMap.ker (rightDeriv D q i)) hx

include hq in
/-- Powers of `θ_i` on the left of an independent family killed by the right skew derivation. -/
lemma linearIndependent_theta_pow_mul {i : I} {κ : Type*} {u : κ → Pos D q}
    (hu : LinearIndependent k u) (h : ∀ m, rightDeriv D q i (u m) = 0) :
    LinearIndependent k fun p : ℕ × κ => theta D q i ^ p.1 * u p.2 := by
  refine linearIndependent_pow_family hu (fun n => LinearMap.mulLeft k (theta D q i ^ n))
    (fun n => rightDeriv D q i ^ n) (fun n => (twist D q (n • single i 1)).toLinearMap)
    (fun n => Function.LeftInverse.injective (g := twist D q (-(n • single i 1))) fun x => by
      simp [twist_twist]) fun n x hx => rightDeriv_pow_theta_pow_mul hq n ?_
  exact (Submodule.span_le.2 (Set.range_subset_iff.2 h) :
    _ ≤ LinearMap.ker (rightDeriv D q i)) hx

include hq in
/-- The decomposition of a stable subalgebra along the powers of `θ_i` on the right. -/
lemma le_iSup_mul_theta_pow {i : I} {S : Subalgebra k (Pos D q)} (hi : theta D q i ∈ S)
    (hstab : ∀ x ∈ S, rightDeriv D q i x ∈ S) :
    S.toSubmodule ≤ ⨆ t : ℕ, (S.toSubmodule ⊓ LinearMap.ker (rightDeriv D q i)).map
      (LinearMap.mulRight k (theta D q i ^ t)) := by
  intro x hx
  have hpow : ∀ (T : ℕ) (y : Pos D q), y ∈ S → (rightDeriv D q i ^ T) y ∈ S := by
    intro T
    induction T with
    | zero => intro y hy; exact hy
    | succ T ih => intro y hy; rw [pow_succ, Module.End.mul_apply]; exact ih _ (hstab y hy)
  have hbound : ∀ T : ℕ, ∀ y ∈ ⨆ t ∈ Finset.range T, powerPiece D q i t,
      (rightDeriv D q i ^ T) y = 0 ∧ (y ∈ S → y ∈ ⨆ t : ℕ,
        (S.toSubmodule ⊓ LinearMap.ker (rightDeriv D q i)).map
          (LinearMap.mulRight k (theta D q i ^ t))) := by
    intro T
    induction T with
    | zero => intro y hy; simp_all
    | succ T ih =>
      intro y hy
      rw [Finset.range_add_one, Finset.iSup_insert, Submodule.mem_sup] at hy
      obtain ⟨_, ⟨b, hb, rfl⟩, z, hz, rfl⟩ := hy
      have hb0 := (commutatorSubalgebra_spec hb).1
      obtain ⟨⟨c, hc, e⟩, hlt⟩ := rightDeriv_pow_mul_theta_pow hq hb0 T
      obtain ⟨hz1, hz2⟩ := ih z hz
      rw [LinearMap.mulRight_apply]
      refine ⟨?_, fun hy => ?_⟩
      · rw [map_add, hlt _ T.lt_succ_self, pow_succ', Module.End.mul_apply, hz1, map_zero,
          add_zero]
      have hbS : b ∈ S := by
        have := hpow T _ hy
        rw [map_add, e, hz1, add_zero] at this
        have := S.smul_mem this c⁻¹
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
      refine add_mem (Submodule.mem_iSup_of_mem T ⟨b, ⟨hbS, hb0⟩, rfl⟩) (hz2 ?_)
      have := S.sub_mem hy (S.mul_mem hbS (S.pow_mem hi T))
      rwa [add_sub_cancel_left] at this
  have h : x ∈ ⨆ t, powerPiece D q i t := by rw [iSup_powerPiece]; trivial
  rw [Submodule.mem_iSup_iff_exists_finset] at h
  obtain ⟨s, hs⟩ := h
  obtain ⟨T, hT⟩ := s.exists_nat_subset_range
  exact (hbound T x (SetLike.le_def.1 (biSup_mono fun t ht => hT ht) hs)).2 hx

/-- A space stable under twists and the q-commutator with `θ_i`: powers on the right can be
moved to the left. -/
lemma mul_theta_pow_mem_iSup {i : I} {P : Submodule k (Pos D q)}
    (htw : ∀ x ∈ P, twist D q (-single i 1) x ∈ P) (hcomm : ∀ x ∈ P, qComm D q i x ∈ P)
    {b : Pos D q} (hb : b ∈ P) : ∀ t : ℕ,
    b * theta D q i ^ t ∈ ⨆ s : ℕ, P.map (LinearMap.mulLeft k (theta D q i ^ s)) := by
  intro t
  induction t with
  | zero => exact Submodule.mem_iSup_of_mem 0 ⟨b, hb, by simp⟩
  | succ t ih =>
    rw [pow_succ, ← mul_assoc]
    generalize b * theta D q i ^ t = z at ih ⊢
    induction ih using Submodule.iSup_induction' with
    | mem s y hy =>
      obtain ⟨c, hc, rfl⟩ := hy
      have e : c * theta D q i = theta D q i * twist D q (-single i 1) c -
          qComm D q i (twist D q (-single i 1) c) := by
        simp [qComm_apply, twist_twist]
      rw [LinearMap.mulLeft_apply, mul_assoc, e, mul_sub, ← mul_assoc, ← pow_succ]
      exact sub_mem (Submodule.mem_iSup_of_mem (s + 1) ⟨_, htw c hc, rfl⟩)
        (Submodule.mem_iSup_of_mem s ⟨_, hcomm _ (htw c hc), rfl⟩)
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb

end Canon.RootDatum.TriangularModel.Pos

end
