import Canon.Other.Proofs.Lemmas.Algebra.CompletedBaseChange
import Canon.Other.Proofs.Lemmas.Algebra.TopologicalBasis
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreUniqueness
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.Basic
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TopologicalSpanning

/-!
# Coordinates in the completed tensor powers of `U_ℏ`

If the PBW monomials of a word are a topological basis of `U_ℏ`, their tensor products are one of
each completed tensor power, and the rescaled lattice consists of the elements whose coordinate
at each monomial is divisible by `ℏ` to the power of its degree.

## Main results

* `Canon.FormalQuantumGroup.isTopologicalBasis_pbwTensor`: the topological basis.
* `Canon.FormalQuantumGroup.mem_rescaledLattice_iff_coeff`: the lattice by coordinates.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

section Complete

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ} {n : ℕ}

/-- Multiplying by a power of the parameter is multiplying the series by it. -/
theorem X_pow_smul_tensorMk (N : ℕ) (u : PowerSeries (⨂[k] _ : Fin n, Free I k)) :
    ((X : PowerSeries k) ^ N) • tensorMk a d u = tensorMk a d (X ^ N * u) := by
  rw [smul_tensorMk]
  congr 2
  simp [scalarSeries]

/-- The completed tensor powers of `U_ℏ` are separated and complete. -/
theorem isAdicComplete_tensorPower :
    IsAdicComplete (Ideal.span {(X : PowerSeries k)}) (TensorPower a d n) := by
  refine isAdicComplete_of_separated_of_sums (fun x hx ↦ ?_) fun z ↦ ?_
  · obtain ⟨u, rfl⟩ := tensorMk_surjective (a := a) (d := d) x
    rw [← map_zero (tensorMk (n := n) a d), tensorMk_eq_tensorMk_iff, sub_zero]
    refine (TwoSidedIdeal.mem_iInf _).2 fun N ↦ ?_
    obtain ⟨y, hy⟩ := hx N
    obtain ⟨v, rfl⟩ := tensorMk_surjective (a := a) (d := d) y
    rw [X_pow_smul_tensorMk, tensorMk_eq_tensorMk_iff] at hy
    rw [show u = (u - X ^ N * v) + X ^ N * v by abel]
    exact TwoSidedIdeal.add_mem _ ((TwoSidedIdeal.mem_iInf _).1 hy N)
      (TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span (Or.inr rfl)))
  · choose v hv using fun m ↦ tensorMk_surjective (a := a) (d := d) (z m)
    set s : PowerSeries (⨂[k] _ : Fin n, Free I k) :=
      PowerSeries.mk fun m ↦ ∑ j ∈ Finset.range (m + 1), coeff (m - j) (v j)
    refine ⟨tensorMk a d s, fun N ↦ ?_⟩
    obtain ⟨y, hy⟩ : X ^ N ∣ s - ∑ j ∈ Finset.range N, X ^ j * v j := by
      refine X_pow_dvd_iff.2 fun m hm ↦ ?_
      simp only [map_sub, map_sum, s, coeff_mk, coeff_X_pow_mul', sub_eq_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (Finset.ext fun j ↦ ?_) fun _ _ ↦ rfl
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    refine ⟨tensorMk a d y, ?_⟩
    simp only [← hv, X_pow_smul_tensorMk, ← map_sum, ← map_sub, hy]

/-- The substitution into `U_√ℏ` takes sums to sums. -/
theorem hasAdicSum_tensorToRoot {ι : Type*} {f : ι → TensorPower a d n} {x : TensorPower a d n}
    (h : HasAdicSum (X : PowerSeries k) f x) :
    HasAdicSum (X : PowerSeries k) (fun i ↦ tensorToRoot a d n (f i)) (tensorToRoot a d n x) :=
  fun N ↦ by
  obtain ⟨s, hs⟩ := h N
  refine ⟨s, fun s' h' ↦ ?_⟩
  obtain ⟨y, hy⟩ := hs s' h'
  refine ⟨(X : PowerSeries k) ^ N • tensorToRoot a d n y, ?_⟩
  rw [← map_sum, ← map_sub, hy, tensorToRoot_smul, HAdic.squareParameter_X_pow, two_mul, pow_add,
    mul_smul]

end Complete

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} {n : ℕ}
  (hb : IsTopologicalBasis (k := k)
    fun p : PBWIndex w ↦ pbwMonomial D d w p.1 p.2.1 p.2.2)

include hb in
/-- A functional on a completed tensor power isolates each monomial. -/
theorem exists_pbwTensorCoordinate [DecidableEq (PBWIndex w)] (P : Fin n → PBWIndex w) :
    ∃ χ : TensorPower D.a d n →ₗ[PowerSeries k] PowerSeries k, ∀ J : Fin n → PBWIndex w,
      χ (pbwTensor D d w J) = if J = P then 1 else 0 := by
  choose χ hχ using IsTopologicalBasis.exists_coordinate hb
  obtain ⟨Φ, hΦ⟩ := exists_rootCoordinate fun i ↦ χ (P i)
  refine ⟨{ toFun := fun x ↦ HAdic.evenPart (Φ (tensorToRoot D.a d n x))
            map_add' := fun x y ↦ by rw [map_add, map_add, HAdic.evenPart_add]
            map_smul' := fun r x ↦ by
              rw [tensorToRoot_smul, map_smul, smul_eq_mul, (HAdic.parts_mul _ _).1,
                HAdic.evenPart_squareParameter, HAdic.oddPart_squareParameter, zero_mul, mul_zero,
                add_zero, RingHom.id_apply, smul_eq_mul] }, fun J ↦ ?_⟩
  change HAdic.evenPart (Φ (tensorToRoot D.a d n (pbwTensor D d w J))) = _
  rw [tensorToRoot_pbwTensor, hΦ, HAdic.evenPart_squareParameter]
  simp only [hχ, List.prod_ofFn]
  by_cases h : J = P
  · simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), if_neg h]

/-- The product over the legs, as a multilinear map. -/
def legProduct :
    MultilinearMap (PowerSeries k) (fun _ : Fin n ↦ FormalQuantumGroup D.a d)
      (TensorPower D.a d n) :=
  (MultilinearMap.mkPiAlgebraFin (PowerSeries k) n (TensorPower D.a d n)).compLinearMap
    fun i ↦ (tensorLeg D.a d i).toLinearMap

/-- Modulo `ℏ` a series is its constant term. -/
private theorem eq_C_add_X_mul {A : Type*} [Ring A] (u : PowerSeries A) :
    ∃ v, u = C (constantCoeff u) + X * v :=
  ⟨PowerSeries.mk fun j ↦ coeff (j + 1) u,
    (eq_shift_mul_X_add_const u).trans (by rw [commute_X _, add_comm])⟩

include hb in
/-- Modulo `ℏ` the monomials span the completed tensor power. -/
private theorem exists_mod_X (x : TensorPower D.a d n) :
    ∃ (c : (Fin n → PBWIndex w) →₀ k) (y : TensorPower D.a d n),
      x = (c.sum fun J t ↦ (C t : PowerSeries k) • pbwTensor D d w J) +
        (X : PowerSeries k) • y := by
  classical
  set W : Submodule (PowerSeries k) (TensorPower D.a d n) :=
    Submodule.span (PowerSeries k) (Set.range (pbwTensor D d w (n := n))) ⊔
      LinearMap.range (LinearMap.lsmul (PowerSeries k) (TensorPower D.a d n) X)
  have hX : ∀ y, (X : PowerSeries k) • y ∈ W := fun y ↦
    Submodule.mem_sup_right ⟨y, rfl⟩
  have hprod : ∀ g : Fin n → FormalQuantumGroup D.a d, legProduct g ∈ W := by
    suffices ∀ (s : Finset (Fin n)) (g : Fin n → FormalQuantumGroup D.a d),
        (∀ i ∉ s, ∃ J : PBWIndex w, g i = pbwMonomial D d w J.1 J.2.1 J.2.2) →
        legProduct g ∈ W from fun g ↦ this Finset.univ g fun i hi ↦
          absurd (Finset.mem_univ i) hi
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro g hg
      choose J hJ using fun i ↦ hg i (Finset.notMem_empty i)
      refine Submodule.mem_sup_left (Submodule.subset_span ⟨J, ?_⟩)
      simp [legProduct, pbwTensor, hJ]
    | insert i s hi ih =>
      intro g hg
      rw [← Function.update_eq_self i g]
      obtain ⟨c, hc, -⟩ := hb.existsUnique (g i)
      obtain ⟨t, -, y, hy⟩ := hc 1
      have e : g i = (∑ J ∈ t, c J • pbwMonomial D d w J.1 J.2.1 J.2.2) +
          (X : PowerSeries k) ^ 1 • y := by rw [← hy]; abel
      rw [e, pow_one]
      change ((legProduct (D := D) (d := d)).toLinearMap g i) _ ∈ W
      rw [map_add, map_sum, map_smul]
      refine W.add_mem (W.sum_mem fun J _ ↦ ?_) (hX _)
      rw [map_smul]
      refine W.smul_mem _ (ih _ fun j hj ↦ ?_)
      rcases eq_or_ne j i with rfl | hne
      · exact ⟨J, by rw [Function.update_self]⟩
      · rw [Function.update_of_ne hne]
        exact hg j (by simp [hne, hj])
  have hC : ∀ z : ⨂[k] _ : Fin n, Free I k, tensorMk D.a d (C z) ∈ W := fun z ↦ by
    induction z using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      have e : (C (r • PiTensorProduct.tprod k f) : PowerSeries (⨂[k] _ : Fin n, Free I k)) =
          scalarSeries (C r) * C (PiTensorProduct.tprod k f) := by
        rw [scalarSeries, map_C, ← map_mul, ← Algebra.smul_def]
      rw [e, ← smul_tensorMk, tprod_eq_prod_single, map_list_prod, List.map_ofFn, map_list_prod,
        List.map_ofFn]
      refine W.smul_mem _ ?_
      convert hprod fun i ↦ mk D.a d (C (f i)) using 1
      simp only [legProduct, MultilinearMap.compLinearMap_apply,
        MultilinearMap.mkPiAlgebraFin_apply]
      refine congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_))
      change tensorMk D.a d (C _) = tensorLeg D.a d i (mk D.a d (C (f i)))
      rw [tensorLeg_mk, legSeries_C_apply]
    | add y z hy hz => rw [map_add, map_add]; exact W.add_mem hy hz
  obtain ⟨u, rfl⟩ := tensorMk_surjective (a := D.a) (d := d) x
  have hu : tensorMk D.a d u ∈ W := by
    obtain ⟨v, hv⟩ := eq_C_add_X_mul u
    rw [hv, map_add]
    refine W.add_mem (hC _) ?_
    rw [← pow_one X, ← X_pow_smul_tensorMk, pow_one]
    exact hX _
  obtain ⟨p, hp, q, ⟨y, rfl⟩, hpq⟩ := Submodule.mem_sup.1 hu
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hp
  choose v hv using fun J ↦ eq_C_add_X_mul (c J)
  refine ⟨c.mapRange constantCoeff (map_zero _),
    (∑ J ∈ c.support, v J • pbwTensor D d w J) + y, ?_⟩
  rw [← hpq, Finsupp.sum_mapRange_index (fun J ↦ by rw [map_zero, zero_smul]), Finsupp.sum,
    Finsupp.sum, smul_add, Finset.smul_sum, ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun J _ ↦ by rw [← mul_smul, ← add_smul, ← hv]

include hb in
/-- The tensor products of the monomials are a topological basis of the completed tensor power. -/
theorem isTopologicalBasis_pbwTensor :
    IsTopologicalBasis (k := k) fun J : Fin n → PBWIndex w ↦ pbwTensor D d w J := by
  classical
  choose χ hχ using exists_pbwTensorCoordinate (n := n) hb
  refine IsTopologicalBasis.of_separates isAdicComplete_tensorPower
    (exists_convergent_combination_of_mod_X (exists_mod_X hb)) χ ?_
  have e : (fun J P ↦ constantCoeff (χ P (pbwTensor D d w J))) =
      fun J : Fin n → PBWIndex w ↦ Pi.single J (1 : k) := by
    funext J P
    rw [hχ, Pi.single_apply]
    rcases eq_or_ne J P with rfl | h
    · simp
    · simp [h, h.symm]
  rw [e]
  exact Pi.linearIndependent_single_one _ k

include hb in
/-- Every element is the sum of an expansion with coefficients tending to zero. -/
theorem exists_hasAdicSum_pbwTensor (x : TensorPower D.a d n) :
    ∃ c : (Fin n → PBWIndex w) → PowerSeries k, IsAdicNull (X : PowerSeries k) c ∧
      HasAdicSum (X : PowerSeries k) (fun J ↦ c J • pbwTensor D d w J) x := by
  classical
  obtain ⟨c, hc, -⟩ := (isTopologicalBasis_pbwTensor (n := n) hb).existsUnique x
  refine ⟨c, fun N ↦ ?_, fun N ↦ ?_⟩
  · obtain ⟨s, hs, -⟩ := hc N
    refine s.finite_toSet.subset fun J hJ ↦ ?_
    by_contra h
    exact hJ (hs J h)
  · obtain ⟨s, hs, y, hy⟩ := hc N
    refine ⟨s, fun s' hss ↦ ?_⟩
    choose g hg using hs
    refine ⟨y - ∑ J ∈ s' \ s,
      (if h : J ∉ s then g J h else 0) • pbwTensor D d w J, ?_⟩
    rw [← Finset.sum_sdiff hss, add_comm, ← sub_sub, hy, smul_sub, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun J hJ ↦ by
      rw [dif_pos (Finset.mem_sdiff.1 hJ).2, smul_smul, ← hg]

include hb in
/-- The coefficients of an expansion in the monomials are unique, null or not. -/
theorem pbwTensor_coeff_unique {c e : (Fin n → PBWIndex w) → PowerSeries k}
    {x : TensorPower D.a d n}
    (hc : HasAdicSum (X : PowerSeries k) (fun J ↦ c J • pbwTensor D d w J) x)
    (he : HasAdicSum (X : PowerSeries k) (fun J ↦ e J • pbwTensor D d w J) x) : c = e := by
  classical
  funext P
  obtain ⟨χ, hχ⟩ := exists_pbwTensorCoordinate hb P
  simpa using (hc.apply_eq χ hχ).symm.trans (he.apply_eq χ hχ)

include hb in
/-- An element lies in the rescaled lattice exactly when the coefficient of each monomial in its
expansion is divisible by `ℏ` to the power of the degree. -/
theorem mem_rescaledLattice_iff_coeff (h : IsStandardData D d w)
    {c : (Fin n → PBWIndex w) → PowerSeries k} {x : TensorPower D.a d n}
    (hc : HasAdicSum (X : PowerSeries k) (fun J ↦ c J • pbwTensor D d w J) x) :
    x ∈ rescaledLattice D d w h n ↔
      ∀ J, (X : PowerSeries k) ^ (∑ i, (J i).degree) ∣ c J := by
  refine ⟨fun ⟨e, he⟩ J ↦ ?_, fun hd ↦ ?_⟩
  · rw [congrFun (pbwTensor_coeff_unique hb hc he) J]
    exact dvd_mul_left _ _
  · choose e he using hd
    exact ⟨e, by simpa [he, mul_comm] using hc⟩

end Canon.FormalQuantumGroup

end
