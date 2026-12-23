import Canon.RingTheory.Perfectoid.Tilt.Sequence
import Mathlib.RingTheory.Perfectoid.Untilt

open scoped NNReal

namespace PerfectionSequenceSanity

section Topology

variable {p : ℕ} [Fact p.Prime] (A : Type*) [CommRing A] [CharP A p] [TopologicalSpace A]

/-- Every projection `θ_n : R(A) → A` is continuous for the inverse-limit topology.
Catalogue: nt-con-inverse-limit-topology. -/
theorem continuous_coeff (n : ℕ) : Continuous (Perfection.coeff A p n) :=
  (continuous_apply n).comp continuous_subtype_val

/-- Over an indiscrete nonzero `A`, `R(A)` is indiscrete, so not discrete: `{0}` is not open.
Catalogue: nt-con-inverse-limit-topology. -/
theorem not_isOpen_singleton_zero [IndiscreteTopology A] [Nontrivial A] :
    ¬IsOpen ({0} : Set (Perfection A p)) := by
  have htop : Perfection.instTopologicalSpace A p = ⊤ := by
    change TopologicalSpace.induced Subtype.val Pi.topologicalSpace = ⊤
    simp only [Pi.topologicalSpace, IndiscreteTopology.eq_top A, induced_top, iInf_top]
  intro h
  rw [htop] at h
  rcases (TopologicalSpace.isOpen_top_iff _).1 h with h0 | h0
  · exact Set.singleton_ne_empty _ h0
  · have h1 : (1 : Perfection A p) ∈ ({0} : Set (Perfection A p)) := h0 ▸ Set.mem_univ _
    have h10 := congrArg (Perfection.coeff A p 0) (Set.mem_singleton_iff.1 h1)
    simp only [map_one, map_zero, one_ne_zero] at h10

/-- Over a discrete `A`, the cylinders `{x ∈ R(A) | x_n = a}` are open.
Catalogue: nt-con-inverse-limit-topology. -/
theorem isOpen_coeff_eq [DiscreteTopology A] (n : ℕ) (a : A) :
    IsOpen {x : Perfection A p | Perfection.coeff A p n x = a} := by
  have hc : Continuous fun f : Perfection A p => f.1 n :=
    (continuous_apply n).comp continuous_subtype_val
  exact (isOpen_discrete {a}).preimage hc

end Topology

section Valuation

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ)) {O : Type*} [CommRing O]
  [Algebra O K] (hv : v.expNeg.Integers O) (p : ℕ) [Fact p.Prime] [Fact (¬IsUnit (p : O))]

/-- If the `n`-th coordinate `x_n ∈ O/p` of `x ∈ R` is nonzero and `â ∈ O` lifts it, then
`v_R(x) = pⁿ · v(â)`; at `n = 0` this is `v_R(x) = v(x⁽⁰⁾)` (`v(x⁽⁰⁾) = v(â) < v(p)`).
Catalogue: nt-def-valuation-on-the-tilt-induced-by-the-0-th-coordinate. -/
theorem addVal_eq_of_coeff {x : PreTilt O p} {n : ℕ} {a : O}
    (hx : PreTilt.coeff n x = Ideal.Quotient.mk (Ideal.span {(p : O)}) a)
    (ha : Ideal.Quotient.mk (Ideal.span {(p : O)}) a ≠ 0) :
    PreTilt.addVal v hv p x = (p ^ n) • v (algebraMap O K a) := by
  have hxn : PreTilt.coeff n x ≠ 0 := hx ▸ ha
  have hval : PreTilt.val K v.expNeg O hv p x = v.expNeg (algebraMap O K a) ^ p ^ n := by
    change PreTilt.valAux K v.expNeg O p x = _
    rw [PreTilt.valAux_eq hv hxn, hx, ModP.preVal_mk hv ha]
  have hne : PreTilt.val K v.expNeg O hv p x ≠ 0 :=
    (PreTilt.map_eq_zero hv).not.2 fun h => hxn (by rw [h, map_zero])
  have htop : v (algebraMap O K a) ≠ ⊤ := by
    intro h
    apply hne
    rw [hval, AddValuation.expNeg_apply, dif_pos h,
      zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  simp only [PreTilt.addVal, AddValuation.of_apply, if_neg hne]
  conv_rhs => rw [← WithTop.coe_untop _ htop, ← WithTop.coe_nsmul]
  rw [hval, AddValuation.expNeg_apply, dif_neg htop, NNReal.coe_pow,
    Real.coe_toNNReal _ (Real.exp_pos _).le, Real.log_pow, Real.log_exp, nsmul_eq_mul]
  congr 1
  ring

/-- `v_R(x) = +∞` exactly for `x = 0`.
Catalogue: nt-def-valuation-on-the-tilt-induced-by-the-0-th-coordinate. -/
theorem addVal_eq_top_iff (x : PreTilt O p) : PreTilt.addVal v hv p x = ⊤ ↔ x = 0 := by
  simp only [PreTilt.addVal, AddValuation.of_apply]
  by_cases h : PreTilt.val K v.expNeg O hv p x = 0
  · rw [if_pos h]
    exact iff_of_true rfl ((PreTilt.map_eq_zero hv).1 h)
  · rw [if_neg h]
    exact iff_of_false WithTop.coe_ne_top fun h0 => h ((PreTilt.map_eq_zero hv).2 h0)

/-- The defining formula `v_R(x) = v(x⁽⁰⁾)`: for `O` `p`-adically complete, `x⁽⁰⁾ ∈ O` is Mathlib's
`PreTilt.untilt x = lim_m x̂_mᵖ^ᵐ`, and `v_R(x)` is the valuation of its image in `K`.
Catalogue: nt-def-valuation-on-the-tilt-induced-by-the-0-th-coordinate. -/
theorem addVal_eq_untilt [IsAdicComplete (Ideal.span {(p : O)}) O] (x : PreTilt O p) :
    PreTilt.addVal v hv p x = v (algebraMap O K (PreTilt.untilt x)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : PreTilt.untilt (0 : PreTilt O p) = 0 := Perfection.teichmuller_zero ..
    rw [h0, (algebraMap O K).map_zero, AddValuation.map_zero, AddValuation.map_zero]
  obtain ⟨n, hn⟩ : ∃ n, PreTilt.coeff n x ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (Perfection.ext fun n => (h n).trans (map_zero _).symm)
  set y := (frobeniusEquiv (PreTilt O p) p).symm^[n] x
  have hy : PreTilt.coeff n x = Ideal.Quotient.mk (Ideal.span {(p : O)}) (PreTilt.untilt y) := by
    rw [PreTilt.mk_untilt_eq_coeff_zero]
    simp only [PreTilt.coeff_iterate_frobeniusEquiv_symm, zero_add, y]
  rw [addVal_eq_of_coeff v hv p hy (hy ▸ hn), ← PreTilt.untilt_iterate_frobeniusEquiv_symm_pow x n,
    map_pow, v.map_pow]

end Valuation

end PerfectionSequenceSanity
