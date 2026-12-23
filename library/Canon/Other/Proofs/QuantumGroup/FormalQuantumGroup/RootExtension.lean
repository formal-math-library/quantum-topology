import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup

/-!
# The quantum group over formal series in a square root of the parameter

`U_√ℏ` is the completed extension of scalars of `U_ℏ` from `k[[ℏ]]` to `k[[√ℏ]]`. It and its
completed tensor powers over `k[[√ℏ]]` are presented as `U_ℏ` is, by series in `√ℏ` over tensor
powers of the free algebra, modulo the closed ideal of the relations with `ℏ` read as `(√ℏ) ^ 2`.

## Main definitions

* `Canon.HAdic.squareParameter`: the substitution `ℏ ↦ (√ℏ) ^ 2` in series.
* `Canon.FormalQuantumGroup.RootPower`: the completed tensor powers of `U_√ℏ`.
* `Canon.FormalQuantumGroup.rootLeg`: an element of `U_ℏ` in one leg of such a power.
-/

open scoped TensorProduct

noncomputable section

namespace Canon

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

namespace HAdic

open PowerSeries Finset

/-- The substitution `ℏ ↦ t ^ 2`: the coefficient of `t ^ (2 n)` is that of `ℏ ^ n` and odd
powers of `t` have coefficient zero. -/
def squareParameter : PowerSeries A →ₐ[k] PowerSeries A where
  toFun u := mk fun n ↦ if Even n then coeff (n / 2) u else 0
  map_one' := by
    ext n
    rcases n.even_or_odd' with ⟨m, rfl | rfl⟩ <;> simp [coeff_one] <;> grind
  map_mul' u v := by
    ext n
    simp only [coeff_mk, coeff_mul]
    rcases n.even_or_odd' with ⟨m, rfl | rfl⟩
    · rw [if_pos (even_two_mul m), Nat.mul_div_cancel_left m two_pos]
      symm
      refine sum_of_injOn (fun p ↦ (2 * p.1, 2 * p.2)) ?_ ?_ ?_ ?_ |>.symm
      · intro p _ q _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (by omega) (by omega)
      · intro p hp
        simp only [mem_coe, mem_antidiagonal] at hp ⊢
        omega
      · intro p hp hne
        by_cases h : Even p.1
        · obtain ⟨i, hi⟩ := h
          rw [mem_antidiagonal] at hp
          refine absurd ?_ hne
          exact ⟨(i, m - i), by simp; omega, Prod.ext (by simp; omega) (by simp; omega)⟩
        · simp [h]
      · intro p _
        simp
    · rw [if_neg (by simp)]
      refine (sum_eq_zero fun p hp ↦ ?_).symm
      rw [mem_antidiagonal] at hp
      rcases p.1.even_or_odd with h | h
      · have : ¬ Even p.2 := fun h' ↦ by
          have := h.add h'
          rw [hp] at this
          simp at this
        simp [this]
      · simp [Nat.not_even_iff_odd.2 h]
  map_zero' := by ext n; simp
  map_add' u v := by ext n; by_cases h : Even n <;> simp [h]
  commutes' r := by
    ext n
    rw [coeff_mk]
    rcases n.even_or_odd' with ⟨m, rfl | rfl⟩ <;>
      simp [PowerSeries.algebraMap_apply, coeff_C]

theorem coeff_squareParameter (u : PowerSeries A) (n : ℕ) :
    coeff n (squareParameter (k := k) u) = if Even n then coeff (n / 2) u else 0 :=
  coeff_mk n fun m ↦ if Even m then coeff (m / 2) u else 0

theorem squareParameter_X_pow (N : ℕ) :
    squareParameter (k := k) ((X : PowerSeries A) ^ N) = X ^ (2 * N) := by
  ext n
  rw [coeff_squareParameter]
  rcases n.even_or_odd' with ⟨m, rfl | rfl⟩
  · simp [coeff_X_pow]
  · simp [coeff_X_pow]; omega

end HAdic

namespace FormalQuantumGroup

variable [Algebra ℚ k] {I : Type*} (a : I → I → ℤ) (d : I → kˣ)

/-- The closed ideal of the relations in the `n`-th completed tensor power over `k[[√ℏ]]`: the
relators in any leg, with `ℏ` the square of the parameter. -/
def rootRelationIdeal (n : ℕ) : TwoSidedIdeal (PowerSeries (⨂[k] _ : Fin n, Free I k)) :=
  HAdic.closedSpan (HAdic.squareParameter (k := k) ''
    {x | ∃ (i : Fin n) (r : _), Rel d a r ∧ legSeries (k := k) i r = x})

/-- The `n`-th completed tensor power over `k[[√ℏ]]` of `U_√ℏ`, the extension of scalars of
`U_ℏ` to series in a square root of `ℏ`, completed.


-/
def RootPower (n : ℕ) : Type _ := (rootRelationIdeal a d n).ringCon.Quotient

variable {n : ℕ}

instance : Ring (RootPower a d n) :=
  inferInstanceAs (Ring (rootRelationIdeal a d n).ringCon.Quotient)

instance : Algebra k (RootPower a d n) :=
  inferInstanceAs (Algebra k (rootRelationIdeal a d n).ringCon.Quotient)

variable (n) in
/-- The quotient map from series in `√ℏ` over the tensor power of the free algebra. -/
def rootMk : PowerSeries (⨂[k] _ : Fin n, Free I k) →ₐ[k] RootPower a d n :=
  (rootRelationIdeal a d n).ringCon.mkₐ k

/-- A series in `√ℏ` of scalars acts as its class. -/
instance : Algebra (PowerSeries k) (RootPower a d n) :=
  RingHom.toAlgebra' ((rootMk a d n).toRingHom.comp scalarSeries) fun r x ↦ by
    obtain ⟨y, rfl⟩ := RingCon.mk'_surjective (c := (rootRelationIdeal a d n).ringCon) x
    change rootMk a d n (scalarSeries r) * rootMk a d n y
      = rootMk a d n y * rootMk a d n (scalarSeries r)
    rw [← map_mul, ← map_mul]
    congr 1
    ext m : 1
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
    simp [scalarSeries, Algebra.commutes]

instance : IsScalarTower k (PowerSeries k) (RootPower a d n) :=
  IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap k (RootPower a d n) c
      = rootMk a d n (scalarSeries (algebraMap k _ c))
    rw [← (rootMk a d n).commutes c]
    congr 1

variable {a d}

theorem algebraMap_rootPower (r : PowerSeries k) :
    algebraMap (PowerSeries k) (RootPower a d n) r = rootMk a d n (scalarSeries r) := rfl

theorem rootMk_surjective : Function.Surjective (rootMk a d n) :=
  RingCon.mk'_surjective (c := (rootRelationIdeal a d n).ringCon)

theorem rootMk_eq_rootMk_iff {x y : PowerSeries (⨂[k] _ : Fin n, Free I k)} :
    rootMk a d n x = rootMk a d n y ↔ x - y ∈ rootRelationIdeal a d n :=
  Quotient.eq''.trans (TwoSidedIdeal.rel_iff _ _ _)

/-- An element of the free series in one leg, with `ℏ` the square of the parameter, respects the
relations. -/
theorem squareParameter_legSeries_mem (i : Fin n) {x : PowerSeries (Free I k)}
    (hx : x ∈ definingIdeal a d) :
    HAdic.squareParameter (k := k) (legSeries (k := k) i x) ∈ rootRelationIdeal a d n := by
  refine (TwoSidedIdeal.mem_iInf _).2 fun N ↦ ?_
  let f : PowerSeries (Free I k) →ₐ[k] PowerSeries (⨂[k] _ : Fin n, Free I k) :=
    (HAdic.squareParameter (k := k)).comp (legSeries (k := k) i)
  set J := TwoSidedIdeal.span (HAdic.squareParameter (k := k) ''
    {x | ∃ (i : Fin n) (r : _), Rel d a r ∧ legSeries (k := k) i r = x} ∪ {PowerSeries.X ^ N})
  refine (TwoSidedIdeal.mem_comap f).1 ((TwoSidedIdeal.span_le.2 ?_)
    ((TwoSidedIdeal.mem_iInf _).1 hx N))
  rintro y (hy | rfl)
  · exact (TwoSidedIdeal.mem_comap f).2
      (TwoSidedIdeal.subset_span (Or.inl ⟨_, ⟨i, y, hy, rfl⟩, rfl⟩))
  · refine (TwoSidedIdeal.mem_comap f).2 ?_
    have : f (PowerSeries.X ^ N) = PowerSeries.X ^ N * PowerSeries.X ^ N := by
      rw [← pow_add, ← two_mul, ← HAdic.squareParameter_X_pow (k := k)]
      simp [f, legSeries, PowerSeries.mapAlgHom_apply]
    rw [this]
    exact J.mul_mem_left _ _ (TwoSidedIdeal.subset_span (Or.inr rfl))

variable (a d) in
/-- An element of `U_ℏ` placed in the `i`-th leg of the completed tensor power of `U_√ℏ`; for
`n = 1` this is the inclusion of `U_ℏ` in `U_√ℏ`. -/
def rootLeg (i : Fin n) : FormalQuantumGroup a d →ₐ[k] RootPower a d n :=
  (definingIdeal a d).ringCon.liftₐ
    ((rootMk a d n).comp ((HAdic.squareParameter (k := k)).comp (legSeries (k := k) i))) fun x y hxy ↦ by
      refine rootMk_eq_rootMk_iff.2 ?_
      simp only [AlgHom.comp_apply, RingHom.coe_coe]
      rw [← map_sub, ← map_sub]
      exact squareParameter_legSeries_mem i ((TwoSidedIdeal.rel_iff _ _ _).1 hxy)

theorem rootLeg_mk (i : Fin n) (x : PowerSeries (Free I k)) :
    rootLeg a d i (mk a d x) = rootMk a d n (HAdic.squareParameter (k := k) (legSeries (k := k) i x)) :=
  rfl

/-- The leg inclusions are semilinear for `ℏ ↦ (√ℏ) ^ 2`. -/
theorem rootLeg_algebraMap (i : Fin n) (r : PowerSeries k) :
    rootLeg a d i (algebraMap (PowerSeries k) _ r) =
      algebraMap (PowerSeries k) _ (HAdic.squareParameter (k := k) r) := by
  change rootLeg a d i (mk a d (scalarSeries r)) = _
  rw [rootLeg_mk, algebraMap_rootPower]
  congr 1
  ext m
  simp only [HAdic.coeff_squareParameter, scalarSeries, legSeries, PowerSeries.coeff_map,
    PowerSeries.mapAlgHom_apply]
  by_cases h : Even m <;> simp [h]

end FormalQuantumGroup

end Canon

end
