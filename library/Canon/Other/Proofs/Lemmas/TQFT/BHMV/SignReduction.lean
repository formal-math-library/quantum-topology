import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutLongitude
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LongitudeColour

/-!
# Links of even class round every hole

At a root of unity of odd order the colour `N - 2` of a longitude is the identity, and an odd
number of longitudes changes the parity of winding round their hole and no other. So the state
space is spanned by the links that wind an even number of times round every hole.

## Main results

* `Canon.BHMVPlanar.span_vector_even_eq_top`
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold

namespace Canon.BHMVPlanar

variable {genera : List ℕ} {K : Type*} [Field K] {A : Kˣ}

/-- An odd number of longitudes round a hole changes the sign of winding round it and no other. -/
lemma exists_pow_apply_eq_of_odd {q : Hole genera}
    {T : Module.End K (bhmvStateSpace K A genera)} (hT : (longitudeKind q.1 q.2).Adds T)
    (L : FramedLink (𝓡 3) (standardHandlebodyUnion genera)) {k : ℕ} (hk : Odd k) :
    ∃ M, (T ^ k) (bhmvStateSpace.vector K A L) = bhmvStateSpace.vector K A M ∧
      M.windingSign (holeAngle q) = -L.windingSign (holeAngle q) ∧
      ∀ p, p ≠ q → M.windingSign (holeAngle p) = L.windingSign (holeAngle p) := by
  obtain ⟨M, C, d, hTM, hiso, -, hCmiss, hCn, hCt⟩ := exists_pow_apply_eq_union hT L k
  refine ⟨M, hTM, ?_, fun p hp => ?_⟩
  · rw [FramedLink.windingSign_eq_of_isIsotopic (continuous_holeAngle q) hiso,
      FramedLink.windingSign_union, windingSign_holeAngle_eq q C hCt hCn, hk.neg_one_pow,
      neg_one_mul]
  · rw [FramedLink.windingSign_eq_of_isIsotopic (continuous_holeAngle p) hiso,
      FramedLink.windingSign_union,
      windingSign_holeAngle_eq p C (fun i t h => absurd h (disjoint_left.1 (hCmiss p hp)
        ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, rfl⟩)) (n := 0)
        (by simp [disjoint_iff_inter_eq_empty.1 (hCmiss p hp)]),
      pow_zero, one_mul]

/-- The links of even class round every hole span, if operators add longitudes. -/
theorem span_vector_even_eq_top {N : ℕ} (hN : Odd N) (hN3 : 3 ≤ N)
    (hA : IsPrimitiveRoot (A : K) N)
    (hT : ∀ q : Hole genera, ∃ T : Module.End K (bhmvStateSpace K A genera),
      (longitudeKind q.1 q.2).Adds T) :
    Submodule.span K (bhmvStateSpace.vector K A ''
      {L : FramedLink (𝓡 3) (standardHandlebodyUnion genera) |
        ∀ q, L.windingSign (holeAngle q) = 1}) = ⊤ := by
  classical
  set W := fun S : Finset (Hole genera) => Submodule.span K (bhmvStateSpace.vector K A ''
    {L : FramedLink (𝓡 3) (standardHandlebodyUnion genera) |
      ∀ q ∈ S, L.windingSign (holeAngle q) = 1}) with hW
  suffices h : ∀ S, W S = ⊤ by simpa [hW] using h Finset.univ
  intro S
  induction S using Finset.induction with
  | empty =>
    refine eq_top_iff.2 fun w hw => ?_
    clear hw
    induction w using Submodule.Quotient.induction_on with | H z => ?_
    induction z using SkeinModule.induction_on with
    | h0 => exact zero_mem _
    | hadd x y hx hy => rw [Submodule.Quotient.mk_add]; exact add_mem hx hy
    | hmk t L =>
      rw [Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem _ t (Submodule.subset_span ⟨L, by simp, rfl⟩)
  | insert q S hq ih =>
    obtain ⟨T, hT⟩ := hT q
    obtain ⟨m, rfl⟩ : ∃ m, N = 2 * m + 3 := by
      obtain ⟨l, rfl⟩ := hN
      exact ⟨l - 1, by omega⟩
    have h2 : A ^ (2 * (2 * m + 3)) = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, mul_comm, pow_mul, hA.pow_eq_one, one_pow, Units.val_one])
    have hcol : aeval T (Chebyshev.S K ((2 * m + 1 : ℕ) : ℤ)) = 1 := by
      refine aeval_longitude_chebyshevS hT
        (fun x hx => (mul_eq_zero.1 hx).resolve_left fun h => ?_) h2
      have e : A ^ (2 : ℤ) = A ^ (-2 : ℤ) := Units.ext (sub_eq_zero.1 h)
      have h4 : A ^ 4 = 1 := by
        calc A ^ 4 = A ^ (2 : ℤ) * A ^ (2 : ℤ) := by rw [← zpow_add]; rfl
          _ = 1 := by nth_rw 2 [e]; rw [← zpow_add, add_neg_cancel, zpow_zero]
      have hdvd : 2 * m + 3 ∣ 4 := hA.dvd_of_pow_eq_one 4 (by simpa using congrArg Units.val h4)
      have := Nat.le_of_dvd (by norm_num) hdvd
      obtain rfl : m = 0 := by omega
      norm_num at hdvd
    rw [eq_top_iff, ← ih]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨L, hL, rfl⟩
    rcases Int.units_eq_one_or (L.windingSign (holeAngle q)) with hs | hs
    · exact Submodule.subset_span ⟨L, Finset.forall_mem_insert .. |>.2 ⟨hs, hL⟩, rfl⟩
    rw [SetLike.mem_coe, show bhmvStateSpace.vector K A L =
        aeval T (Chebyshev.S K ((2 * m + 1 : ℕ) : ℤ)) (bhmvStateSpace.vector K A L) by
      rw [hcol]; rfl, aeval_eq_sum_range, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [LinearMap.smul_apply]
    by_cases hc : (Chebyshev.S K ((2 * m + 1 : ℕ) : ℤ)).coeff k = 0
    · rw [hc, zero_smul]
      exact Submodule.zero_mem _
    rw [← Chebyshev.map_S (Int.castRingHom K), coeff_map] at hc
    obtain ⟨a, ha⟩ := two_dvd_of_coeff_chebyshevS_ne_zero ((2 * m + 1 : ℕ) : ℤ) k
      fun e => hc (by rw [e, map_zero])
    obtain ⟨M, hM, hMq, hMp⟩ :=
      exists_pow_apply_eq_of_odd hT L (k := k) (Nat.odd_iff.2 (by omega))
    refine Submodule.smul_mem _ _ (hM ▸ Submodule.subset_span
      ⟨M, Finset.forall_mem_insert .. |>.2 ⟨by rw [hMq, hs, neg_neg], fun p hp => ?_⟩, rfl⟩)
    rw [hMp p (ne_of_mem_of_not_mem hp hq)]
    exact hL p hp

end Canon.BHMVPlanar
