import Canon.RepresentationTheory.QuantumGroup.HabiroLe.KillingForm

noncomputable section

open PowerSeries TensorProduct

universe u

namespace KillingFormSanity

section Dilatation

variable {k : Type u} [Field k]

/-- `k[[h]] ≅ k⟦h⟧` as `k⟦h⟧`-modules. -/
def selfEquiv : PowerSeriesModule k k ≃ₗ[PowerSeries k] PowerSeries k where
  toFun x := HahnSeries.toPowerSeries ((HahnModule.of k).symm x)
  invFun p := HahnModule.of k (HahnSeries.toPowerSeries.symm p)
  left_inv x := by
    change HahnModule.of k (HahnSeries.toPowerSeries.symm
      (HahnSeries.toPowerSeries ((HahnModule.of k).symm x))) = x
    rw [RingEquiv.symm_apply_apply]
    rfl
  right_inv p := by simp only [Equiv.symm_apply_apply, RingEquiv.apply_symm_apply]
  map_add' x y := map_add HahnSeries.toPowerSeries ((HahnModule.of k).symm x) _
  map_smul' c x := by
    have hc : HahnSeries.toPowerSeries (HahnSeries.ofPowerSeries ℕ k c) = c := by
      ext n
      rw [HahnSeries.coeff_toPowerSeries]
      simpa only [Nat.cast_id] using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℕ) c n
    change HahnSeries.toPowerSeries
        (HahnSeries.ofPowerSeries ℕ k c * (HahnModule.of k).symm x) = _
    rw [map_mul, hc]
    rfl

/-- `{1}` is a topological basis of `k⟦h⟧`. -/
theorem isTopologicalBasis_one :
    Module.IsTopologicalBasis (k := k) (fun _ : PUnit.{u + 1} => (1 : PowerSeries k)) := by
  refine ⟨k, inferInstance, inferInstance, Module.Basis.singleton PUnit k, selfEquiv, fun i => ?_⟩
  change HahnSeries.toPowerSeries ((HahnModule.of k).symm (HahnModule.of k
    (HahnSeries.single 0 (Module.Basis.singleton PUnit k i)))) = 1
  rw [Equiv.symm_apply_apply, Module.Basis.singleton_apply, HahnSeries.single_zero_one, map_one]

/-- The dilatation triple `(k⟦h⟧, √h k⟦√h⟧, h k⟦h⟧)` of `e = 1`, `a = h`, `√a = √h`. -/
def hTriple : TopologicalDilatationTriple k (PowerSeries k) PUnit.{u + 1} where
  basis _ := 1
  isTopologicalBasis := isTopologicalBasis_one
  dil _ := X
  dil_ne_zero _ := X_ne_zero
  dil_zeroConvergent _ := Filter.eventually_cofinite.2 (Set.toFinite _)
  sqrtDil _ := SqrtPowerSeries.sqrtH k
  sqrtDil_sq _ := (expand_X 2 two_ne_zero).symm

/-- `x` lies in the h-adic closure of `V(a)` iff it is approximated by `V(a)` modulo
every `hⁿ V`. -/
theorem mem_rescaledClosure_iff {V : Type*} [AddCommGroup V] [Module (PowerSeries k) V]
    {I : Type*} (e : I → V) (a : I → PowerSeries k) (x : V) :
    x ∈ Submodule.rescaledClosure e a ↔ ∀ n : ℕ, ∃ y ∈ Submodule.rescaled e a,
      x - y ∈ (Ideal.span {(X : PowerSeries k)} ^ n • ⊤ : Submodule (PowerSeries k) V) := by
  let _ : TopologicalSpace (PowerSeries k) := (Ideal.span {(X : PowerSeries k)}).adicTopology
  let _ : TopologicalSpace V := (Ideal.span {(X : PowerSeries k)}).adicModuleTopology V
  have hb := ((Ideal.span {(X : PowerSeries k)}).ringFilterBasis.moduleFilterBasis
    ((Ideal.span {(X : PowerSeries k)}).adic_module_basis V)).toAddGroupFilterBasis.nhds_hasBasis x
  rw [Submodule.rescaledClosure, mem_closure_iff_nhds_basis hb]
  constructor
  · intro h n
    obtain ⟨y, hy, z, hz, rfl⟩ := h _ ⟨n, rfl⟩
    refine ⟨x + z, hy, ?_⟩
    rw [sub_add_cancel_left]
    exact Submodule.neg_mem _ hz
  · rintro h _ ⟨n, rfl⟩
    obtain ⟨y, hy, hxy⟩ := h n
    refine ⟨y, hy, y - x, ?_, add_sub_cancel _ _⟩
    rw [← neg_sub]
    exact Submodule.neg_mem _ hxy

/-- If every `a(i) e(i)` lies in `h k⟦h⟧`, so does the topological completion `V(a)`. -/
theorem rescaled_le_smul_top {I : Type*} (e a : I → PowerSeries k)
    (h : ∀ i, a i • e i ∈ (Ideal.span {(X : PowerSeries k)} ^ 1 • ⊤ :
      Submodule (PowerSeries k) (PowerSeries k))) :
    Submodule.rescaled e a ≤ (Ideal.span {(X : PowerSeries k)} ^ 1 • ⊤ :
      Submodule (PowerSeries k) (PowerSeries k)) := by
  rintro y ⟨z, hz⟩
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (z.val 1)
  have h1 := congrArg (fun t => t.val 1) hz
  simp only [AdicCompletion.map_val_apply, AdicCompletion.of_apply, ← hw,
    LinearMap.reduceModIdeal_apply] at h1
  have hwy := (Submodule.Quotient.eq _).1 h1
  have hw' : ((w : _) : PowerSeries k) ∈ (Ideal.span {(X : PowerSeries k)} ^ 1 • ⊤ :
      Submodule (PowerSeries k) (PowerSeries k)) :=
    (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i)) w.2
  simpa only [pow_one, smul_eq_mul, Ideal.mul_top, Submodule.subtype_apply, sub_sub_cancel] using
    Submodule.sub_mem _ hw' hwy

/-- `√a(i) e(i) ∈ V(√a)` for every dilatation triple: the topological basis of `V(√a)` is made of
the square-root rescalings, not of `a(i) e(i)`. -/
theorem sqrtDil_smul_mem_sqrtDilatation {V : Type*} [AddCommGroup V] [Module (PowerSeries k) V]
    {I : Type*} (D : TopologicalDilatationTriple k V I) (i : I) :
    D.sqrtDil i • SqrtHExtension.incl k (D.basis i) ∈ D.sqrtDilatation :=
  ⟨AdicCompletion.of _ _ ⟨_, Submodule.subset_span ⟨i, rfl⟩⟩, AdicCompletion.map_of _ _ _⟩

/-- The members of the topological basis are not zero. -/
theorem basis_ne_zero {V : Type*} [AddCommGroup V] [Module (PowerSeries k) V] {I : Type*}
    (D : TopologicalDilatationTriple k V I) (i : I) : D.basis i ≠ 0 := by
  obtain ⟨A, _, _, b, f, hf⟩ := D.isTopologicalBasis
  intro h
  rw [← hf, LinearEquiv.map_eq_zero_iff] at h
  have h1 : HahnSeries.single 0 (b i) = (0 : HahnSeries ℕ A) := (HahnModule.of k).injective h
  exact b.ne_zero i (HahnSeries.single_eq_zero_iff.1 h1)

/-- `V(√a)` is the same for the square roots `√a(i)` and for their negatives. -/
theorem sqrtRescaled_neg {V : Type*} [AddCommGroup V] [Module (PowerSeries k) V] {I : Type*}
    (e : I → V) (s : I → SqrtPowerSeries k) :
    SqrtHExtension.sqrtRescaled k e (-s) = SqrtHExtension.sqrtRescaled k e s := by
  have : Submodule.span (SqrtPowerSeries k)
      (Set.range fun i => (-s) i • SqrtHExtension.incl k (e i)) =
      Submodule.span (SqrtPowerSeries k)
        (Set.range fun i => s i • SqrtHExtension.incl k (e i)) := by
    apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨i, rfl⟩
    · have h := Submodule.neg_mem _ (Submodule.subset_span (R := SqrtPowerSeries k)
        (Set.mem_range_self (f := fun i => s i • SqrtHExtension.incl k (e i)) i))
      simpa only [Pi.neg_apply, neg_smul, SetLike.mem_coe] using h
    · have h := Submodule.neg_mem _ (Submodule.subset_span (R := SqrtPowerSeries k)
        (Set.mem_range_self (f := fun i => (-s) i • SqrtHExtension.incl k (e i)) i))
      simpa only [Pi.neg_apply, neg_smul, neg_neg, SetLike.mem_coe] using h
  unfold SqrtHExtension.sqrtRescaled
  rw [this]

/-- For `V = k⟦h⟧`, `e = 1`, `a = h`: `1 ∉ V(a) = h k⟦h⟧`. -/
theorem one_not_mem_dilatation_hTriple : (1 : PowerSeries k) ∉ (hTriple (k := k)).dilatation := by
  intro h
  obtain ⟨y, hy, hxy⟩ := (mem_rescaledClosure_iff _ _ _).1 h 1
  have hX : (X : PowerSeries k) • (1 : PowerSeries k) ∈ (Ideal.span {(X : PowerSeries k)} ^ 1 • ⊤ :
      Submodule (PowerSeries k) (PowerSeries k)) :=
    Submodule.smul_mem_smul (by rw [pow_one]; exact Ideal.mem_span_singleton_self X)
      Submodule.mem_top
  have h1 := Submodule.add_mem _ hxy (rescaled_le_smul_top _ _ (fun _ => hX) hy)
  rw [sub_add_cancel] at h1
  have hle : (Ideal.span {(X : PowerSeries k)} ^ 1 • ⊤ : Submodule (PowerSeries k) (PowerSeries k))
      ≤ Ideal.span {(X : PowerSeries k)} := Submodule.smul_le.2 fun r hr n _ => by
    rw [pow_one] at hr; exact Ideal.mul_mem_right n _ hr
  have h2 := hle h1
  rw [Ideal.mem_span_singleton, X_dvd_iff, map_one] at h2
  exact one_ne_zero h2

end Dilatation

section Inhabitants

variable {k : Type u} [Field k]

/-- The standard basis `e(i) = δ_i` of `k^{(ℕ)}`, embedded as constant series in
`k^{(ℕ)}[[h]]`. -/
def deltaSeries (i : ℕ) : PowerSeriesModule k (ℕ →₀ k) :=
  PowerSeriesModule.const (Finsupp.basisSingleOne i)

/-- `{δ_i}_{i ∈ ℕ}` is a topological basis of `k^{(ℕ)}[[h]]` (the identity is the
isomorphism `A[[h]] ≅ V` for `A = k^{(ℕ)}`). -/
theorem isTopologicalBasis_deltaSeries :
    Module.IsTopologicalBasis (k := k) (deltaSeries (k := k)) :=
  ⟨ℕ →₀ k, inferInstance, inferInstance, Finsupp.basisSingleOne, LinearEquiv.refl _ _,
    fun _ => rfl⟩

/-- `hⁱ ∈ hⁿ k⟦h⟧` for `i ≥ n`, so `{hⁱ}_{i ∈ ℕ}` is 0-convergent. -/
theorem isZeroConvergent_X_pow :
    PowerSeries.IsZeroConvergent k (fun i : ℕ => (X : PowerSeries k) ^ i) := by
  intro n
  rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
  refine ⟨n, fun i hi => ?_⟩
  have h : (X : PowerSeries k) ^ i ∈ Ideal.span {(X : PowerSeries k)} ^ n := by
    rw [← Nat.add_sub_of_le hi, pow_add]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self X) n)
  simpa only [smul_eq_mul, mul_one] using
    Submodule.smul_mem_smul h (Submodule.mem_top (x := (1 : PowerSeries k)))

/-- The topological dilatation triple `(k^{(ℕ)}[[h]], V(√a), V(a))` of the standard topological
basis `e(i) = δ_i` and the dilatation factors `a(i) = hⁱ`, `√a(i) = (√h)ⁱ`: the infinite-rank
shadow of the source's `(U_h, X_h, V_h)` with `a(n) = h^{‖n‖}` (§4.4, (88)), `‖n‖` replaced by
`i`. A genuine model: `V(a)` is the formal series module with formal basis `{hⁱ δ_i}` and
`V(√a)` the topologically free `k⟦√h⟧`-module with topological basis `{(√h)ⁱ δ_i}`. -/
def hPowTriple : TopologicalDilatationTriple k (PowerSeriesModule k (ℕ →₀ k)) ℕ where
  basis := deltaSeries
  isTopologicalBasis := isTopologicalBasis_deltaSeries
  dil i := X ^ i
  dil_ne_zero i := pow_ne_zero i X_ne_zero
  dil_zeroConvergent := isZeroConvergent_X_pow
  sqrtDil i := SqrtPowerSeries.sqrtH k ^ i
  sqrtDil_sq i := by
    have hX : algebraMap (PowerSeries k) (SqrtPowerSeries k) X = SqrtPowerSeries.sqrtH k ^ 2 :=
      expand_X 2 two_ne_zero
    rw [map_pow, hX, ← pow_mul, ← pow_mul, mul_comm]

end Inhabitants

end KillingFormSanity

