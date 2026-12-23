import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CartanDegree
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreClosure
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CorePowers
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.Core

/-!
# The ribbon element in the closure of the core subalgebra

For standard data the closure of the core subalgebra in `U_√ℏ` is also the closure of the span of
the dual family of the clasp element. The ribbon element lies in it term by term, as its Cartan part
has degree at most `2 p` in the `H_i` at `ℏ ^ p`, and so does its inverse, as the core subalgebra is
closed under products.

## Main definitions

* `Canon.FormalQuantumGroup.coreClosure`: the closure.

## Main results

* `Canon.FormalQuantumGroup.IsRibbonSum.mem_coreClosure`: it contains the ribbon element.
* `Canon.FormalQuantumGroup.IsRibbonSum.inverse_mem_coreClosure`: and its inverse.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I}

variable (D d w) in
/-- The elements that are combinations of the dual family of the clasp element modulo every power
of the parameter. -/
def coreClosure (h : IsStandardData D d w) : Submodule (PowerSeries k) (RootPower D.a d 1) :=
  ⨅ N : ℕ, Submodule.span (PowerSeries k) (Set.range (claspDual D d w h)) ⊔
    LinearMap.range (LinearMap.lsmul (PowerSeries k) (RootPower D.a d 1) (X ^ N))

variable {h : IsStandardData D d w}

omit [CharZero k] in
theorem mem_coreClosure_iff {x : RootPower D.a d 1} :
    x ∈ coreClosure D d w h ↔ ∀ N : ℕ, ∃ y ∈ Submodule.span (PowerSeries k)
      (Set.range (claspDual D d w h)), ∃ z, x - y = (X : PowerSeries k) ^ N • z := by
  simp only [coreClosure, Submodule.mem_iInf, Submodule.mem_sup, LinearMap.mem_range,
    LinearMap.lsmul_apply]
  refine forall_congr' fun N ↦ ⟨fun ⟨y, hy, _, ⟨z, rfl⟩, e⟩ ↦ ⟨y, hy, z, by rw [← e]; abel⟩,
    fun ⟨y, hy, z, e⟩ ↦ ⟨y, hy, _, ⟨z, rfl⟩, by rw [← e]; abel⟩⟩

omit [CharZero k] in
/-- An element congruent to elements of the closure modulo every power of the parameter lies in
it. -/
theorem mem_coreClosure_of_forall {x : RootPower D.a d 1}
    (hx : ∀ N : ℕ, ∃ y ∈ coreClosure D d w h, ∃ z, x - y = (X : PowerSeries k) ^ N • z) :
    x ∈ coreClosure D d w h := by
  refine mem_coreClosure_iff.2 fun N ↦ ?_
  obtain ⟨y, hy, z, hz⟩ := hx N
  obtain ⟨y', hy', z', hz'⟩ := mem_coreClosure_iff.1 hy N
  exact ⟨y', hy', z + z', by rw [smul_add, ← hz, ← hz']; abel⟩

/-- A multiple of `F^(n) K_n y E^(m)` by a high enough power of the parameter is a combination of
the dual family, when `y` is a polynomial of small degree in the fundamental weights. -/
theorem X_pow_smul_mem_span {n m : Fin w.length → ℕ} {p e : ℕ} {y : FormalQuantumGroup D.a d}
    (hy : y ∈ degreeSpan k (fundamentalMonomial D d) p) (he : ∑ r, n r + ∑ r, m r + p ≤ e) :
    (X : PowerSeries k) ^ e •
        rootLeg D.a d (0 : Fin 1) (pbwMonomial D d w n 0 0 * y * pbwMonomial D d w 0 0 m) ∈
      Submodule.span (PowerSeries k) (Set.range (claspDual D d w h)) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨κ, hκ, rfl⟩ := hx
    set J : PBWIndex w := (m, κ, n) with hJ
    have hdeg : J.degree ≤ e := by
      simp only [hJ, PBWIndex.degree, Set.mem_ofPred_eq] at hκ ⊢
      omega
    have hu : IsUnit (HAdic.squareParameter (k := k) (claspUnit D d w J)) :=
      isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 (by
        rw [← coeff_zero_eq_constantCoeff_apply, HAdic.coeff_squareParameter]
        simpa using constantCoeff_claspUnit_ne_zero (D := D) (d := d) J))
    obtain ⟨u, hu⟩ := hu
    have hmem := Submodule.smul_mem (Submodule.span (PowerSeries k)
      (Set.range (claspDual D d w h))) ((↑u⁻¹ : PowerSeries k) * X ^ (e - J.degree))
      (Submodule.subset_span ⟨J, rfl⟩)
    rw [claspDual, smul_smul, ← hu, mul_mul_mul_comm, Units.inv_mul, one_mul, ← pow_add,
      Nat.sub_add_cancel hdeg] at hmem
    exact hmem
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, add_mul, map_add, smul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_comm]
    exact Submodule.smul_of_tower_mem _ c hx

variable (h) in
/-- The rescaled monomials lie in the closure. -/
theorem coreTensorBasis_mem_coreClosure (J : Fin 1 → PBWIndex w) :
    coreTensorBasis D d w h J ∈ coreClosure D d w h := by
  refine mem_coreClosure_iff.2 fun N ↦ ⟨_, ?_, 0, by rw [sub_self, smul_zero]⟩
  have e : pbwMonomial D d w (J 0).1 (J 0).2.1 (J 0).2.2 = pbwMonomial D d w (J 0).1 0 0 *
      cartanMonomial D.a d (J 0).2.1 * pbwMonomial D d w 0 0 (J 0).2.2 := by
    simp [pbwMonomial, mul_assoc]
  simpa [coreTensorBasis, e] using X_pow_smul_mem_span (h := h) (e := (J 0).degree)
    (cartanMonomial_mem_degreeSpan h.isUnit_det (J 0).2.1)
    (show _ ≤ _ by simp only [PBWIndex.degree]; omega)

omit [CharZero k] in
/-- The members of the dual family lie in the core subalgebra. -/
theorem claspDual_mem_coreTensorPower (J : PBWIndex w) :
    claspDual D d w h J ∈ coreTensorPower D d w h 1 := by
  rw [claspDual, mul_smul]
  refine Submodule.smul_mem _ _ ?_
  have hy := fundamentalMonomial_mem_degreeSpan (D := D) (d := d) J.2.1
  revert hy
  generalize fundamentalMonomial D d J.2.1 = y
  intro hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨κ, hκ, rfl⟩ := hx
    set J' : PBWIndex w := (J.2.2, κ, J.1) with hJ'
    have hdeg : J'.degree ≤ J.degree := by
      simp only [hJ', PBWIndex.degree, Set.mem_ofPred_eq] at hκ ⊢
      omega
    have e : pbwMonomial D d w J.2.2 0 0 * cartanMonomial D.a d κ * pbwMonomial D d w 0 0 J.1 =
        pbwMonomial D d w J'.1 J'.2.1 J'.2.2 := by
      simp [pbwMonomial, hJ', mul_assoc]
    rw [← Nat.sub_add_cancel hdeg, pow_add, mul_smul]
    refine Submodule.smul_mem _ _ ?_
    have := h.coreTensorBasis_mem_coreTensorPower (fun _ : Fin 1 ↦ J')
    simpa [coreTensorBasis, e] using this
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, add_mul, map_add, smul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_comm]
    exact Submodule.smul_of_tower_mem _ c hx

/-- The core subalgebra lies in the closure. -/
theorem coreTensorPower_le_coreClosure : coreTensorPower D d w h 1 ≤ coreClosure D d w h := by
  rintro x ⟨c, -, hx⟩
  refine mem_coreClosure_of_forall fun N ↦ ?_
  obtain ⟨s, hs⟩ := hx N
  obtain ⟨z, hz⟩ := hs s subset_rfl
  exact ⟨_, Submodule.sum_mem _ fun J _ ↦ Submodule.smul_mem _ _
    (coreTensorBasis_mem_coreClosure h J), z, hz⟩

/-- The closure is closed under products, as the core subalgebra is. -/
theorem mul_mem_coreClosure
    {x y : RootPower D.a d 1} (hx : x ∈ coreClosure D d w h) (hy : y ∈ coreClosure D d w h) :
    x * y ∈ coreClosure D d w h := by
  have hle : Submodule.span (PowerSeries k) (Set.range (claspDual D d w h)) ≤
      coreTensorPower D d w h 1 :=
    Submodule.span_le.2 (by rintro _ ⟨J, rfl⟩; exact claspDual_mem_coreTensorPower J)
  refine mem_coreClosure_of_forall fun N ↦ ?_
  obtain ⟨a, ha, z, hz⟩ := mem_coreClosure_iff.1 hx N
  obtain ⟨b, hb, z', hz'⟩ := mem_coreClosure_iff.1 hy N
  refine ⟨a * b, coreTensorPower_le_coreClosure (h.coreTensorPower_mul_mem (hle ha) (hle hb)),
    z * y + a * z', ?_⟩
  rw [smul_add, ← smul_mul_assoc, ← mul_smul_comm, ← hz, ← hz', sub_mul, mul_sub]
  abel

variable (D d) in
/-- The series `u` is, at `ℏ ^ p`, of degree at most `2 p` in the Cartan elements. -/
def IsCartanBounded (u : PowerSeries (Free I k)) : Prop :=
  ∀ p, mk D.a d (C (coeff p u)) ∈ degreeSpan k (fundamentalMonomial D d) (2 * p)

omit [CharZero k] in
theorem IsCartanBounded.mul {u v : PowerSeries (Free I k)} (hu : IsCartanBounded D d u)
    (hv : IsCartanBounded D d v) : IsCartanBounded D d (u * v) := fun p ↦ by
  rw [coeff_mul, map_sum, map_sum]
  refine Submodule.sum_mem _ fun q hq ↦ ?_
  rw [map_mul, map_mul, show 2 * p = 2 * q.1 + 2 * q.2 by
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hq; omega]
  exact mul_mem_degreeSpan fundamentalMonomial_add (hu q.1) (hv q.2)

omit [CharZero k] in
theorem isCartanBounded_expSeries {x : Free I k}
    (hx : mk D.a d (C x) ∈ degreeSpan k (fundamentalMonomial D d) 2) :
    IsCartanBounded D d (expSeries (k := k) x) := fun p ↦ by
  rw [expSeries, coeff_mk, ← smul_constant, map_smul, map_pow, map_pow, mul_comm 2 p]
  exact Submodule.smul_mem _ _
    (pow_mem_degreeSpan fundamentalMonomial_add fundamentalMonomial_zero hx p)

variable (h) in
/-- A multiple of `F^(n) K_n u E^(m)` lies in the closure for a series `u` bounded in degree. -/
theorem smul_mk_mem_coreClosure {n m : Fin w.length → ℕ} {e : ℕ} {u : PowerSeries (Free I k)}
    (hu : IsCartanBounded D d u) (he : ∑ r, n r + ∑ r, m r ≤ e) :
    (X : PowerSeries k) ^ e • rootLeg D.a d (0 : Fin 1)
        (pbwMonomial D d w n 0 0 * mk D.a d u * pbwMonomial D d w 0 0 m) ∈
      coreClosure D d w h := by
  refine mem_coreClosure_iff.2 fun N ↦ ?_
  obtain ⟨v, hv⟩ := CoreClosure.exists_sub_sum_eq u N
  rw [sub_eq_iff_eq_add'] at hv
  refine ⟨∑ p ∈ Finset.range N, (X : PowerSeries k) ^ (e + 2 * p) • rootLeg D.a d (0 : Fin 1)
      (pbwMonomial D d w n 0 0 * mk D.a d (C (coeff p u)) * pbwMonomial D d w 0 0 m),
    Submodule.sum_mem _ fun p _ ↦ X_pow_smul_mem_span (hu p) (by omega),
    (X : PowerSeries k) ^ (e + N) • rootLeg D.a d (0 : Fin 1)
      (pbwMonomial D d w n 0 0 * mk D.a d v * pbwMonomial D d w 0 0 m), ?_⟩
  conv_lhs => arg 1; rw [hv]
  simp only [map_add, map_sum, mk_X_pow_mul, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc, rootLeg_smul, HAdic.squareParameter_X_pow, smul_add,
    Finset.smul_sum, smul_smul, ← pow_add]
  rw [add_sub_cancel_left, show N + (e + N) = e + 2 * N by omega]

variable (D d w) in
omit [CharZero k] in
/-- The Cartan part of the ribbon element is bounded in degree. -/
theorem ribbonCartan_isCartanBounded (hg : IsUnit (gramMatrix D.a d).det) :
    ∃ u, IsCartanBounded D d u ∧ ribbonCartan D d w = mk D.a d u := by
  have hH : ∀ i, mk D.a d (C (freeH i)) ∈ degreeSpan k (fundamentalMonomial D d) 1 :=
    fun i ↦ H_mem_degreeSpan hg i
  refine ⟨_, (isCartanBounded_expSeries ?_).mul (isCartanBounded_expSeries ?_),
    by rw [ribbonCartan, K, ← map_mul]⟩
  · simp only [map_sum, ← smul_constant, map_smul]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (degreeSpan_mono _ one_le_two (hH i))
  · simp only [← smul_constant, map_smul, map_sum, map_mul]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_)
    refine Submodule.smul_mem _ _ ?_
    exact mul_mem_degreeSpan (p := 1) (q := 1) fundamentalMonomial_add (hH i) (hH j)

/-- The ribbon element lies in the closure of the core subalgebra. -/
theorem IsRibbonSum.mem_coreClosure {r : RootPower D.a d 1} (hr : IsRibbonSum D d w r) :
    r ∈ coreClosure D d w h := by
  obtain ⟨u, hu, hcart⟩ := ribbonCartan_isCartanBounded D d w h.isUnit_det
  refine mem_coreClosure_of_forall fun N ↦ ?_
  obtain ⟨s, hs⟩ := hr.2 N
  obtain ⟨z, hz⟩ := hs s subset_rfl
  refine ⟨_, Submodule.sum_mem _ fun n _ ↦ ?_, z, hz⟩
  rw [mul_smul, hcart]
  exact Submodule.smul_mem _ _ (smul_mk_mem_coreClosure h hu (by omega))

/-- An inverse of the ribbon element lies in the closure. -/
theorem IsRibbonSum.inverse_mem_coreClosure
    {r x : RootPower D.a d 1} (hr : IsRibbonSum D d w r) (hx : x * r = 1) :
    x ∈ coreClosure D d w h := by
  have hone : (1 : RootPower D.a d 1) ∈ coreClosure D d w h := by
    simpa [coreTensorBasis, PBWIndex.degree, pbwMonomial_zero] using
      coreTensorBasis_mem_coreClosure h (fun _ ↦ (0 : PBWIndex w))
  have hr' : r ∈ coreClosure D d w h := hr.mem_coreClosure
  have hpow : ∀ j : ℕ, (1 - r) ^ j ∈ coreClosure D d w h := fun j ↦ by
    induction j with
    | zero => simpa using hone
    | succ j ih => rw [pow_succ]; exact mul_mem_coreClosure ih (Submodule.sub_mem _ hone hr')
  refine mem_coreClosure_of_forall fun N ↦ ?_
  obtain ⟨y, hy⟩ := hr.exists_eq_one_add
  refine ⟨∑ m ∈ Finset.range N, (1 - r) ^ m, Submodule.sum_mem _ fun m _ ↦ hpow m,
    (X : PowerSeries k) ^ N • (x * (-y) ^ N), ?_⟩
  have hgeo := congrArg (x * ·) (mul_neg_geom_sum (1 - r) N)
  simp only [sub_sub_cancel, ← mul_assoc, hx, one_mul, mul_sub, mul_one] at hgeo
  rw [hgeo, sub_sub_cancel, show 1 - r = (X : PowerSeries k) ^ 2 • (-y) by
      rw [hy, smul_neg]; abel, smul_pow, ← pow_mul, mul_smul_comm, two_mul, pow_add, mul_smul]

end Canon.FormalQuantumGroup

end
