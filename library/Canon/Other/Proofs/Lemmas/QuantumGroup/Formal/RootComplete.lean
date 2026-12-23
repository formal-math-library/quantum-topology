import Canon.Other.Proofs.Algebra.AdicSum
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootSplitting
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Series

/-!
# Completeness of the extension to series in a square root

The completed tensor powers of `U_√ℏ` are separated, every family tending to zero has a sum, and
`U_ℏ` sits in `U_√ℏ` as the even half.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {a : I → I → ℤ} {d : I → kˣ} {n : ℕ}

/-- Multiplying by a power of the parameter is multiplying the series by it. -/
theorem X_pow_smul_rootMk (N : ℕ) (u : PowerSeries (⨂[k] _ : Fin n, Free I k)) :
    ((X : PowerSeries k) ^ N) • rootMk a d n u = rootMk a d n (X ^ N * u) := by
  rw [Algebra.smul_def, algebraMap_rootPower, ← map_mul]
  congr 2
  simp [scalarSeries]

/-- The completed tensor powers of `U_√ℏ` are separated. -/
theorem rootPower_eq_zero (x : RootPower a d n)
    (h : ∀ N : ℕ, ∃ y, x = (X : PowerSeries k) ^ N • y) : x = 0 := by
  obtain ⟨u, rfl⟩ := rootMk_surjective (a := a) (d := d) x
  rw [← map_zero (rootMk a d n), rootMk_eq_rootMk_iff, sub_zero]
  refine (TwoSidedIdeal.mem_iInf _).2 fun N ↦ ?_
  obtain ⟨y, hy⟩ := h N
  obtain ⟨v, rfl⟩ := rootMk_surjective (a := a) (d := d) y
  rw [X_pow_smul_rootMk, rootMk_eq_rootMk_iff] at hy
  rw [show u = (u - X ^ N * v) + X ^ N * v by abel]
  exact TwoSidedIdeal.add_mem _ ((TwoSidedIdeal.mem_iInf _).1 hy N)
    (TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span (Or.inr rfl)))

/-- Sums in a completed tensor power of `U_√ℏ` are unique. -/
theorem hasAdicSum_rootPower_unique {ι : Type*} {f : ι → RootPower a d n} {x z : RootPower a d n}
    (hx : HasAdicSum (X : PowerSeries k) f x) (hz : HasAdicSum (X : PowerSeries k) f z) : x = z :=
  hx.unique rootPower_eq_zero hz

/-- A family of multiples of growing powers of the parameter has a sum. -/
theorem exists_hasAdicSum {ι : Type*} (e : ι → ℕ) (he : ∀ N, {i | e i < N}.Finite)
    (g : ι → RootPower a d n) :
    ∃ x, HasAdicSum (X : PowerSeries k) (fun i ↦ (X : PowerSeries k) ^ e i • g i) x := by
  classical
  choose u hu using fun i ↦ rootMk_surjective (a := a) (d := d) (g i)
  refine ⟨rootMk a d n
      (PowerSeries.mk fun m ↦ ∑ i ∈ (he (m + 1)).toFinset, coeff m (X ^ e i * u i)),
    fun N ↦ ⟨(he N).toFinset, fun s hs ↦ ?_⟩⟩
  have hdvd : (X : PowerSeries (⨂[k] _ : Fin n, Free I k)) ^ N ∣
      (PowerSeries.mk fun m ↦ ∑ i ∈ (he (m + 1)).toFinset, coeff m (X ^ e i * u i)) -
        ∑ i ∈ s, X ^ e i * u i := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, PowerSeries.coeff_mk, map_sum, sub_eq_zero]
    refine Finset.sum_subset (fun i hi ↦ hs ?_) fun i _ hi ↦ ?_
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi ⊢
      omega
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hi
      rw [coeff_X_pow_mul', if_neg (by omega)]
  obtain ⟨v, hv⟩ := hdvd
  refine ⟨rootMk a d n v, ?_⟩
  simp_rw [← hu, X_pow_smul_rootMk]
  rw [← map_sum, ← map_sub, hv]

/-- The single leg of a one-fold tensor power. -/
def oneLeg : PowerSeries (⨂[k] _ : Fin 1, Free I k) →ₐ[k] PowerSeries (Free I k) :=
  mapAlgHom (tensorPowerLift (fun _ ↦ AlgHom.id k (Free I k))
    fun i j hij _ _ ↦ absurd (Subsingleton.elim i j) hij)

omit [Algebra ℚ k] in
/-- The single leg inverts the inclusion of the leg. -/
theorem oneLeg_legSeries (u : PowerSeries (Free I k)) : oneLeg (legSeries (k := k) 0 u) = u := by
  ext m
  simp [oneLeg, legSeries, PowerSeries.mapAlgHom_apply, -PiTensorProduct.singleAlgHom_apply]

/-- The single leg takes the ideal of relations into the defining ideal. -/
theorem oneLeg_mem {u : PowerSeries (⨂[k] _ : Fin 1, Free I k)} (hu : u ∈ relationIdeal d a 1) :
    oneLeg u ∈ definingIdeal a d := by
  refine (TwoSidedIdeal.mem_iInf _).2 fun N ↦ (TwoSidedIdeal.mem_comap _).1
    ((TwoSidedIdeal.span_le.2 ?_) ((TwoSidedIdeal.mem_iInf _).1 hu N))
  rintro y (⟨i, r, hr, rfl⟩ | rfl) <;> refine (TwoSidedIdeal.mem_comap _).2 ?_
  · rw [Subsingleton.elim i 0, oneLeg_legSeries]
    exact TwoSidedIdeal.subset_span (Or.inl hr)
  · refine TwoSidedIdeal.subset_span (Or.inr ?_)
    simp [oneLeg, PowerSeries.mapAlgHom_apply]

variable (a d) in
/-- The even half of an element of `U_√ℏ`, an element of `U_ℏ`. -/
def evenValue : RootPower a d 1 →+ FormalQuantumGroup a d where
  toFun := Quotient.lift (fun u ↦ FormalQuantumGroup.mk a d (oneLeg (HAdic.evenPart u)))
    fun u v huv ↦ by
      refine FormalQuantumGroup.mk_eq_mk_iff.2 ?_
      rw [← map_sub]
      exact oneLeg_mem ((rootMk_eq_iff_parts u v).1 (Quotient.sound huv)).1
  map_zero' := by
    change FormalQuantumGroup.mk a d (oneLeg (HAdic.evenPart 0)) = 0
    rw [show HAdic.evenPart (0 : PowerSeries (⨂[k] _ : Fin 1, Free I k)) = 0 by
      ext; simp [HAdic.evenPart], map_zero, map_zero]
  map_add' := by
    rintro ⟨u⟩ ⟨v⟩
    change FormalQuantumGroup.mk a d (oneLeg (HAdic.evenPart (u + v))) =
      FormalQuantumGroup.mk a d (oneLeg (HAdic.evenPart u)) +
        FormalQuantumGroup.mk a d (oneLeg (HAdic.evenPart v))
    rw [HAdic.evenPart_add, map_add, map_add]

/-- The even half of an element of `U_ℏ` is itself. -/
theorem evenValue_rootLeg (x : FormalQuantumGroup a d) : evenValue a d (rootLeg a d 0 x) = x := by
  obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal a d).ringCon) x
  change FormalQuantumGroup.mk a d
    (oneLeg (HAdic.evenPart (HAdic.squareParameter (k := k) (legSeries (k := k) 0 u)))) = _
  rw [HAdic.evenPart_squareParameter, oneLeg_legSeries]
  rfl

/-- `U_ℏ` embeds in `U_√ℏ`. -/
theorem rootLeg_injective : Function.Injective (rootLeg a d (0 : Fin 1)) :=
  Function.LeftInverse.injective evenValue_rootLeg

/-- The even half of a multiple of the parameter is a multiple of `ℏ`. -/
theorem exists_evenValue_X_smul (y : RootPower a d 1) :
    ∃ z, evenValue a d ((X : PowerSeries k) • y) =
      (X : PowerSeries k) • z := by
  obtain ⟨u, rfl⟩ := rootMk_surjective (a := a) (d := d) y
  have h := X_pow_smul_rootMk (a := a) (d := d) 1 u
  rw [pow_one, pow_one] at h
  refine ⟨FormalQuantumGroup.mk a d (oneLeg (HAdic.oddPart u)), ?_⟩
  rw [h, Algebra.smul_def]
  change FormalQuantumGroup.mk a d (oneLeg (HAdic.evenPart (X * u))) =
    FormalQuantumGroup.mk a d (scalarSeries X) * FormalQuantumGroup.mk a d (oneLeg _)
  rw [HAdic.evenPart_X_mul, ← map_mul, map_mul oneLeg]
  congr 2
  simp [oneLeg, scalarSeries, PowerSeries.mapAlgHom_apply]

/-- The even half is semilinear for the substitution `ℏ ↦ (√ℏ) ^ 2`. -/
theorem evenValue_squareParameter_smul (c : PowerSeries k) (y : RootPower a d 1) :
    evenValue a d (HAdic.squareParameter (k := k) c • y) = c • evenValue a d y := by
  obtain ⟨u, rfl⟩ := rootMk_surjective (a := a) (d := d) y
  have h : scalarSeries (A := ⨂[k] _ : Fin 1, Free I k) (HAdic.squareParameter (k := k) c) =
      HAdic.squareParameter (k := k) (scalarSeries c) := by
    ext m
    by_cases hm : Even m <;> simp [scalarSeries, HAdic.coeff_squareParameter, hm]
  rw [Algebra.smul_def, algebraMap_rootPower, ← map_mul, h, Algebra.smul_def]
  change FormalQuantumGroup.mk a d (oneLeg (HAdic.evenPart _)) =
    FormalQuantumGroup.mk a d (scalarSeries c) * FormalQuantumGroup.mk a d (oneLeg _)
  rw [(HAdic.parts_mul _ _).1, HAdic.evenPart_squareParameter, HAdic.oddPart_squareParameter,
    zero_mul, mul_zero, add_zero, ← map_mul, map_mul oneLeg]
  congr 2
  ext m
  simp [oneLeg, scalarSeries, PowerSeries.mapAlgHom_apply]

/-- The class of a scalar series times a series. -/
theorem mk_scalarSeries_mul (r : PowerSeries k) (u : PowerSeries (Free I k)) :
    mk a d (scalarSeries r * u) = r • mk a d u := by
  rw [map_mul, Algebra.smul_def]
  rfl

/-- Multiplying a series by a power of the parameter multiplies its class. -/
theorem mk_X_pow_mul (N : ℕ) (u : PowerSeries (Free I k)) :
    mk a d (X ^ N * u) = ((X : PowerSeries k) ^ N) • mk a d u := by
  rw [Algebra.smul_def, map_mul]
  congr 1
  change _ = mk a d (scalarSeries (X ^ N))
  simp [scalarSeries]

/-- The leg inclusions are semilinear for the substitution `ℏ ↦ (√ℏ) ^ 2`. -/
theorem rootLeg_smul (i : Fin n) (r : PowerSeries k) (x : FormalQuantumGroup a d) :
    rootLeg a d i (r • x) = HAdic.squareParameter (k := k) r • rootLeg a d i x := by
  rw [Algebra.smul_def, map_mul, rootLeg_algebraMap, Algebra.smul_def]

end Canon.FormalQuantumGroup

end
