/-
Tests of the subalgebras of the `h`-adic quantum group over the rational functions in `v`.
-/
import Canon.Lemmas.Links3.QuantumGroup.RationalSubalgebra
import Canon.Lemmas.QuantumGroup.OfUq.Injective
import Canon.Published3.QuantumGroup.RationalSubalgebra
import Canon.QuantumGroup.EvenPart.Sanity

/-!
# Tests of the parts of the quantum group over the rational functions in `v`

* `mem_iff_mem_rationalForm`: for the generators `E_i`, `F_i`, `K_i^{±1}` the subalgebra consists of
  the elements of `U_h(𝔤)` in the quantum group `U_q` of the source.  The same holds for every set of
  generators (`Published3.UhB.mem_rationalSubalgebra_iff`).
* `mem_of_smul_mem`: one can divide by Laurent polynomials in `v`.
* `X_smul_one_notMem`: one cannot multiply by `h`, which is no rational function in `v`.
* `exists_mem_evenPart`, `K_notMem_rationalEven`: the even part agrees with the one that the library
  has for `U_q`, and it does not contain the `K_i`.
-/

namespace Published3.RationalSubalgebraSanity

open PowerSeries TensorProduct
open _root_.QuantumGroup hiding UhB
open _root_.QuantumGroup (UhB)
open Published3.UhB (laurentRing rationalSubalgebra rationalEven)

variable {I : Type*}

section Ring

variable {k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}

/-- The generators lie in the subalgebra. -/
theorem subset_rationalSubalgebra (S : Set (UhB k C t)) : S ⊆ rationalSubalgebra k C t S :=
  fun x hx => ⟨1, one_mem _, by rw [one_smul]; exact Algebra.subset_adjoin hx⟩

/-- **Division** by a Laurent polynomial in `v` that is not a zero divisor. -/
theorem mem_of_smul_mem {S : Set (UhB k C t)} {r : k⟦X⟧} (hr : r ∈ laurentRing k t)
    (h0 : r ∈ nonZeroDivisors k⟦X⟧) {x : UhB k C t} (hx : r • x ∈ rationalSubalgebra k C t S) :
    x ∈ rationalSubalgebra k C t S := by
  obtain ⟨s, hs, h⟩ := hx
  refine ⟨s * ⟨r, hr⟩, mul_mem hs h0, ?_⟩
  rw [mul_smul]
  exact h

/-- A Laurent polynomial in `v` times a power of `v` is a polynomial in `v`. -/
theorem exists_pow_mul_eq_aeval {r : k⟦X⟧} (hr : r ∈ laurentRing k t) :
    ∃ (n : ℕ) (p : Polynomial k),
      (UhB.q k t : k⟦X⟧) ^ n * r = Polynomial.aeval (UhB.q k t : k⟦X⟧) p := by
  unfold laurentRing at hr
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨0, Polynomial.X, by simp⟩
    · exact ⟨1, 1, by simp⟩
  | algebraMap c => exact ⟨0, Polynomial.C c, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, p, hp⟩ := hx
    obtain ⟨n, s, hs⟩ := hy
    refine ⟨m + n, Polynomial.X ^ n * p + Polynomial.X ^ m * s, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, Polynomial.aeval_X, ← hp, ← hs]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨m, p, hp⟩ := hx
    obtain ⟨n, s, hs⟩ := hy
    refine ⟨m + n, p * s, ?_⟩
    rw [map_mul, ← hp, ← hs]
    ring

end Ring

section Field

variable {k : Type*} [Field k] [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}

/-- The generators `E_i`, `F_i`, `K_i` and `K_i⁻¹` of the quantum group `U_q`. -/
def quantumGenerators (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧) :
    Set (UhB k C t) :=
  Set.range (UhB.E k C t) ∪ Set.range (UhB.F k C t) ∪
    Set.range (fun i => (UhB.K k C t i : UhB k C t)) ∪
    Set.range fun i => (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)

/-- **The quantum group `U_q`**: in finite type, the subalgebra of the generators `E_i`, `F_i` and
`K_i^{±1}` consists of the elements of `U_h(𝔤)` in the algebra `U_q` on which the library has
Lusztig's braid automorphisms. -/
theorem mem_iff_mem_rationalForm [Fintype I] [DecidableEq I] (hC : C.IsFiniteType)
    (ht : constantCoeff t ≠ 0) (x : UhB k C t) :
    x ∈ rationalSubalgebra k C t (quantumGenerators k C t) ↔
      Hadic.fracMk k (UhB k C t) x ∈ UhB.rationalForm k C t := by
  rw [UhB.mem_rationalSubalgebra_iff hC ht, quantumGenerators, Set.image_union, Set.image_union,
    Set.image_union, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp]
  rfl

/-- **The variable `h` is no rational function in `v`**: for `v = e^{c h}` no nonzero Laurent
polynomial `r` in `v` has a multiple `r h` among these polynomials. -/
theorem mul_X_notMem {c : k} (hc : c ≠ 0) {r : k⟦X⟧} (hr : r ∈ laurentRing k (PowerSeries.C c))
    (h0 : r ≠ 0) : r * X ∉ laurentRing k (PowerSeries.C c) := by
  have : CharZero k := algebraRat.charZero k
  intro h
  obtain ⟨m, p, hp⟩ := exists_pow_mul_eq_aeval hr
  obtain ⟨n, s, hs⟩ := exists_pow_mul_eq_aeval h
  have hv := UhB.transcendental_q k (PowerSeries.C c) (by simpa using hc)
  have h2 : rescale (2 : k) (UhB.q k (PowerSeries.C c) : k⟦X⟧) =
      (UhB.q k (PowerSeries.C c) : k⟦X⟧) ^ 2 := by
    have h3 := UhB.scalarHom_q (RingHom.id k) 2 (PowerSeries.C c)
    have h4 : PowerSeries.C (2 : k) * PowerSeries.C c = 2 • PowerSeries.C c := by
      rw [two_nsmul, ← two_mul, map_ofNat]
    rwa [UhB.scalarHom_C, RingHom.id_apply, h4, UhB.q_nsmul_eq, UhB.scalarHom, RingHom.comp_apply,
      PowerSeries.map_id, Units.val_pow_eq_pow_val] at h3
  have hv0 : (UhB.q k (PowerSeries.C c) : k⟦X⟧) ≠ 0 := Units.ne_zero _
  generalize (UhB.q k (PowerSeries.C c) : k⟦X⟧) = v at *
  have h3 : ∀ p : Polynomial k, rescale (2 : k) (Polynomial.aeval v p) =
      Polynomial.aeval v (Polynomial.expand k 2 p) := by
    intro p
    rw [Polynomial.expand_aeval, ← h2, ← coe_rescaleAlgHom]
    exact (Polynomial.aeval_algHom_apply (rescaleAlgHom (2 : k)) v p).symm
  have h4 : Polynomial.aeval v (Polynomial.X ^ n * p) * X =
      Polynomial.aeval v (Polynomial.X ^ m * s) := by
    rw [map_mul, map_mul, map_pow, map_pow, Polynomial.aeval_X, ← hp, ← hs]
    ring
  have hp0 : Polynomial.X ^ n * p ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) ?_
    rintro rfl
    rw [map_zero, mul_eq_zero] at hp
    exact hp.elim (pow_ne_zero m hv0) h0
  generalize Polynomial.X ^ n * p = p' at h4 hp0
  generalize Polynomial.X ^ m * s = s' at h4
  have h5 := congrArg (rescale (2 : k)) h4
  rw [map_mul, h3, h3, rescale_X] at h5
  have h6 : Polynomial.expand k 2 s' * p' = Polynomial.C 2 * (Polynomial.expand k 2 p' * s') := by
    refine (transcendental_iff_injective.1 hv) ?_
    rw [map_mul, map_mul, map_mul, Polynomial.aeval_C, PowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
    linear_combination (-(Polynomial.aeval v p')) * h5 +
      PowerSeries.C 2 * Polynomial.aeval v (Polynomial.expand k 2 p') * h4
  have h7 := congrArg Polynomial.leadingCoeff h6
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_expand two_pos, Polynomial.leadingCoeff_expand two_pos,
    Polynomial.leadingCoeff_C] at h7
  have h8 : p'.leadingCoeff * s'.leadingCoeff = 0 := by linear_combination -h7
  rcases mul_eq_zero.1 h8 with h | h
  · exact hp0 (Polynomial.leadingCoeff_eq_zero.1 h)
  · rw [Polynomial.leadingCoeff_eq_zero.1 h, map_zero] at h4
    exact hp0 (transcendental_iff.1 hv _ ((mul_eq_zero.1 h4).resolve_right X_ne_zero))

/-- **The element `h` of `U_h(𝔤)`** is not in the quantum group `U_q`. -/
theorem X_smul_one_notMem {c : k} (hc : c ≠ 0) :
    (X : k⟦X⟧) • (1 : UhB k C (PowerSeries.C c)) ∉
      rationalSubalgebra k C _ (quantumGenerators k C (PowerSeries.C c)) := by
  rintro ⟨r, hr, h⟩
  have key : ∀ y ∈ Algebra.adjoin (laurentRing k (PowerSeries.C c))
      (quantumGenerators k C (PowerSeries.C c)),
      UhB.counit k C _ y ∈ laurentRing k (PowerSeries.C c) := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · rw [UhB.counit_E]; exact zero_mem _
      · rw [UhB.counit_F]; exact zero_mem _
      · rw [UhB.counit_K]; exact one_mem _
      · rw [UhB.counit_K_inv]; exact one_mem _
    | algebraMap a =>
      have h1 := (UhB.counit k C (PowerSeries.C c)).commutes (a : k⟦X⟧)
      exact h1 ▸ a.2
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have h1 := key _ h
  rw [Subalgebra.smul_def, smul_smul, map_smul, map_one, smul_eq_mul, mul_one] at h1
  exact mul_X_notMem hc r.2 (nonZeroDivisors.ne_zero hr) h1

/-- **The even part**: the elements of `U_h(𝔤)` in `U_q^ev` come from the even part of the quantum
group over the field of Laurent series. -/
theorem exists_mem_evenPart [Fintype I] [DecidableEq I] (ht : constantCoeff t ≠ 0) {x : UhB k C t}
    (hx : x ∈ rationalEven k C t) :
    ∃ y ∈ Uq.evenPart (FractionRing k⟦X⟧) (UhB.qFrac k t) (RootDatum.rootLattice C),
      UhB.ofUq k C t ht y = Hadic.fracMk k (UhB k C t) x := by
  obtain ⟨r, hr, h⟩ := hx
  set E := Uq.evenPart (FractionRing k⟦X⟧) (UhB.qFrac k t) (RootDatum.rootLattice C)
  suffices h1 : ∃ y ∈ E, UhB.ofUq k C t ht y = Hadic.fracMk k (UhB k C t) (r • x) by
    obtain ⟨y, hy, e⟩ := h1
    have hr0 : algebraMap k⟦X⟧ (FractionRing k⟦X⟧) r ≠ 0 := fun h2 =>
      nonZeroDivisors.ne_zero hr
        (IsFractionRing.injective k⟦X⟧ (FractionRing k⟦X⟧) (h2.trans (map_zero _).symm))
    refine ⟨(algebraMap k⟦X⟧ (FractionRing k⟦X⟧) r)⁻¹ • y, Subalgebra.smul_mem _ hy _, ?_⟩
    rw [map_smul, e, Subalgebra.smul_def, ← Hadic.algebraMap_smul_fracMk, inv_smul_smul₀ hr0]
  generalize r • x = z at h
  induction h using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with (⟨i, rfl | rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · refine ⟨_, EvenPartSanity.K_sq_mem (Finsupp.single i 1), ?_⟩
      rw [map_pow, UhB.ofUq_K_single, map_pow]
    · refine ⟨_, EvenPartSanity.K_sq_mem (Finsupp.single i (-1)), ?_⟩
      rw [map_pow, UhB.ofUq_K_single_neg, map_pow]
    · exact ⟨_, EvenPartSanity.E_mem i, UhB.ofUq_E ht i⟩
    · refine ⟨_, EvenPartSanity.F_mul_K_mem i, ?_⟩
      rw [map_mul, UhB.ofUq_F, map_mul]
      exact congrArg _ (UhB.ofUq_K_single ht i)
  | algebraMap c =>
    refine ⟨_, Subalgebra.algebraMap_mem E (algebraMap k⟦X⟧ (FractionRing k⟦X⟧) c), ?_⟩
    rw [AlgHom.commutes]
    exact (((Hadic.fracMk k (UhB k C t)).commutes (c : k⟦X⟧)).trans
      (IsScalarTower.algebraMap_apply k⟦X⟧ (FractionRing k⟦X⟧) _ _)).symm
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hx⟩ := hx
    obtain ⟨b, hb, hy⟩ := hy
    exact ⟨a + b, add_mem ha hb, by rw [map_add, map_add, hx, hy]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, hx⟩ := hx
    obtain ⟨b, hb, hy⟩ := hy
    exact ⟨a * b, mul_mem ha hb, by rw [map_mul, map_mul, hx, hy]⟩

/-- **Not everything is even**: the elements `K_i` are not. -/
theorem K_notMem_rationalEven [Fintype I] [DecidableEq I] (hC : C.IsFiniteType)
    (ht : constantCoeff t ≠ 0) (i : I) : (UhB.K k C t i : UhB k C t) ∉ rationalEven k C t := by
  intro h
  obtain ⟨y, hy, e⟩ := exists_mem_evenPart ht h
  rw [← UhB.ofUq_K_single ht i] at e
  have : CharZero k := algebraRat.charZero k
  have : CharZero (FractionRing k⟦X⟧) :=
    charZero_of_injective_algebraMap (algebraMap k (FractionRing k⟦X⟧)).injective
  rw [UhB.ofUq_injective hC ht e, EvenPartSanity.K_mem_evenPart_iff two_ne_zero] at hy
  simpa using hy i

end Field

end Published3.RationalSubalgebraSanity
