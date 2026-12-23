import Canon.RingTheory.Kaehler.Meromorphic
import Mathlib.Tactic.LinearCombination

noncomputable section

open scoped LaurentSeries PowerSeries TensorProduct

namespace LaurentSeries

section Differentials

variable {F : Type*} [Field F]

/-- The `tⁿ dt`-coefficient of `d f` is `(n + 1) a_{n+1}`: `d` is the termwise derivative.
Catalogue: nt-def-the-module-of-meromorphic-k-hler-differentials-1-k-infty-t-k. -/
theorem coeff_meromorphicD (f : F⸨X⸩) (n : ℤ) :
    (meromorphicD F f).coeff n = ((n : F) + 1) * f.coeff (n + 1) := by
  simp only [meromorphicD, derivative_apply, hasseDeriv_coeff, Nat.cast_one, Ring.choose_one_right,
    zsmul_eq_mul, Int.cast_add, Int.cast_one]

/-- A power series has no coefficients in negative degree. -/
theorem coeff_coe_neg (P : F⟦X⟧) {n : ℤ} (hn : n < 0) : (P : F⸨X⸩).coeff n = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨m, hm⟩
  simp only [Nat.castOrderEmbedding_apply] at hm
  omega

/-- `d(t⁻¹) = -t⁻² dt`: the derivation sees the polar part.
Catalogue: nt-def-the-module-of-meromorphic-k-hler-differentials-1-k-infty-t-k. -/
theorem meromorphicD_single_neg_one :
    meromorphicD F (HahnSeries.single (-1 : ℤ) (1 : F)) = -HahnSeries.single (-2 : ℤ) (1 : F) := by
  ext n
  rw [coeff_meromorphicD, HahnSeries.coeff_neg, HahnSeries.coeff_single, HahnSeries.coeff_single]
  by_cases h : n = -2
  · subst h; norm_num
  · rw [if_neg (show n + 1 ≠ -1 by omega), if_neg h]; simp

/-- `d t = dt`. -/
theorem meromorphicD_X : meromorphicD F (HahnSeries.single (1 : ℤ) (1 : F)) = 1 := by
  ext n
  rw [coeff_meromorphicD, HahnSeries.coeff_single, HahnSeries.coeff_one]
  by_cases h : n = 0
  · subst h; norm_num
  · rw [if_neg (show n + 1 ≠ 1 by omega), if_neg h, mul_zero]

/-- On `F[[t]] ⊆ F((t))`, `d` is Mathlib's derivative of power series: `d f = f' dt`.
Catalogue: nt-def-the-module-of-meromorphic-k-hler-differentials-1-k-infty-t-k. -/
theorem meromorphicD_coe (P : F⟦X⟧) :
    meromorphicD F P = ((PowerSeries.derivative F P : F⟦X⟧) : F⸨X⸩) := by
  ext n
  rw [coeff_meromorphicD]
  rcases lt_trichotomy n (-1) with h | h | h
  · rw [coeff_coe_neg P (show n + 1 < 0 by omega), coeff_coe_neg _ (show n < 0 by omega), mul_zero]
  · subst h
    rw [coeff_coe_neg _ (show (-1 : ℤ) < 0 by norm_num)]
    simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, by omega⟩
    rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) from (Nat.cast_succ k).symm, coeff_coe_powerSeries,
      coeff_coe_powerSeries, PowerSeries.coeff_derivative]
    push_cast
    ring

/-- `d(tᵏ f) = k tᵏ⁻¹ f dt + tᵏ d f`. -/
theorem meromorphicD_single_mul (k : ℤ) (f : F⸨X⸩) :
    meromorphicD F (HahnSeries.single k 1 * f) =
      HahnSeries.single (k - 1) (k : F) * f + HahnSeries.single k 1 * meromorphicD F f := by
  ext n
  simp only [HahnSeries.coeff_add, coeff_meromorphicD, HahnSeries.coeff_single_mul]
  rw [show n - (k - 1) = n + 1 - k by ring, show n - k + 1 = n + 1 - k by ring]
  push_cast
  ring

/-- `d` is a derivation: `d(xy) = x dy + y dx` on all of `F((t))`.
Catalogue: nt-def-the-module-of-meromorphic-k-hler-differentials-1-k-infty-t-k. -/
theorem meromorphicD_mul (x y : F⸨X⸩) :
    meromorphicD F (x * y) = x * meromorphicD F y + y * meromorphicD F x := by
  have key : ∀ (a : ℤ) (P : F⟦X⟧), meromorphicD F (HahnSeries.single a 1 * (P : F⸨X⸩)) =
      HahnSeries.single (a - 1) (a : F) * (P : F⸨X⸩) +
        HahnSeries.single a 1 * ((PowerSeries.derivative F P : F⟦X⟧) : F⸨X⸩) := by
    intro a P
    rw [meromorphicD_single_mul, meromorphicD_coe]
  obtain ⟨a, P, rfl⟩ : ∃ (a : ℤ) (P : F⟦X⟧), x = HahnSeries.single a 1 * (P : F⸨X⸩) :=
    ⟨x.order, x.powerSeriesPart, x.single_order_mul_powerSeriesPart.symm⟩
  obtain ⟨b, Q, rfl⟩ : ∃ (b : ℤ) (Q : F⟦X⟧), y = HahnSeries.single b 1 * (Q : F⸨X⸩) :=
    ⟨y.order, y.powerSeriesPart, y.single_order_mul_powerSeriesPart.symm⟩
  have h2 : HahnSeries.single (a + b) (1 : F) = HahnSeries.single a 1 * HahnSeries.single b 1 := by
    rw [HahnSeries.single_mul_single, mul_one]
  have hxy : HahnSeries.single a 1 * (P : F⸨X⸩) * (HahnSeries.single b 1 * (Q : F⸨X⸩)) =
      HahnSeries.single (a + b) 1 * ((P * Q : F⟦X⟧) : F⸨X⸩) := by
    rw [map_mul, h2]; ring
  have h1 : HahnSeries.single (a + b - 1) ((a + b : ℤ) : F) =
      HahnSeries.single (a - 1) (a : F) * HahnSeries.single b 1 +
        HahnSeries.single a 1 * HahnSeries.single (b - 1) (b : F) := by
    rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, mul_one, one_mul,
      show a - 1 + b = a + b - 1 by ring, show a + (b - 1) = a + b - 1 by ring,
      ← HahnSeries.single_add, Int.cast_add]
  rw [hxy, key, key, key]
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  rw [h1, h2]
  ring

/-- `d 1 = 0`. -/
theorem meromorphicD_one : meromorphicD F 1 = 0 := by
  have h := meromorphicD_mul (F := F) 1 1
  simpa using h

/-- `F[[t]] dt ⊆ Ω⁺`: every `f dt` with `f ∈ F[[t]]` is a logarithmic differential.
Catalogue: nt-def-the-module-of-logarithmic-k-hler-differentials. -/
theorem coe_mem_logarithmicDifferentials (P : F⟦X⟧) :
    (P : F⸨X⸩) ∈ logarithmicDifferentials F := by
  rw [logarithmicDifferentials, Submodule.mem_span_singleton]
  refine ⟨PowerSeries.X * P, ?_⟩
  rw [Algebra.smul_def, coe_algebraMap, map_mul, HahnSeries.ofPowerSeries_X, dtOverT, mul_comm,
    ← mul_assoc, HahnSeries.single_mul_single]
  simp

/-- `t⁻² dt ∉ Ω⁺`: a double pole is not logarithmic.
Catalogue: nt-def-the-module-of-logarithmic-k-hler-differentials. -/
theorem single_neg_two_not_mem_logarithmicDifferentials :
    HahnSeries.single (-2 : ℤ) (1 : F) ∉ logarithmicDifferentials F := by
  rw [logarithmicDifferentials, Submodule.mem_span_singleton]
  rintro ⟨a, ha⟩
  have h := congrArg (fun z : F⸨X⸩ => z.coeff (-2)) ha
  simp only [Algebra.smul_def, dtOverT, coe_algebraMap, HahnSeries.coeff_mul_single,
    HahnSeries.coeff_single_same, mul_one] at h
  rw [coeff_coe_neg a (n := -2 - -1) (by norm_num)] at h
  exact zero_ne_one h

/-- `d t = dt = t · (dt/t)` in `Ω⁺`.
Catalogue: nt-def-the-module-of-logarithmic-k-hler-differentials. -/
theorem logD_X : (logD F PowerSeries.X : F⸨X⸩) = 1 := by
  show (PowerSeries.X * PowerSeries.derivative F PowerSeries.X) • dtOverT F = 1
  rw [PowerSeries.derivative_X, mul_one, Algebra.smul_def, coe_algebraMap,
    HahnSeries.ofPowerSeries_X, dtOverT, HahnSeries.single_mul_single]
  simp

/-- `d : F[[t]] → Ω⁺` is the restriction of `d : F((t)) → Ω¹_{F((t))/F}`.
Catalogue: nt-def-the-module-of-logarithmic-k-hler-differentials. -/
theorem logD_coe (P : F⟦X⟧) : (logD F P : F⸨X⸩) = meromorphicD F P := by
  rw [meromorphicD_coe]
  show (PowerSeries.X * PowerSeries.derivative F P) • dtOverT F = _
  rw [Algebra.smul_def, coe_algebraMap, map_mul, HahnSeries.ofPowerSeries_X, dtOverT,
    mul_right_comm, HahnSeries.single_mul_single]
  simp

/-- The Leibniz rule for `d : F[[t]] → Ω⁺`. -/
theorem logD_mul (a b : F⟦X⟧) : logD F (a * b) = a • logD F b + b • logD F a := by
  apply Subtype.ext
  simp only [logD, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Submodule.coe_add, Submodule.coe_smul,
    Derivation.leibniz, smul_eq_mul, smul_smul]
  rw [← add_smul]
  congr 1
  ring

end Differentials

end LaurentSeries

open LaurentSeries

section Connections

variable {F : Type*} [Field F] [CharZero F]

/-- The connection `v ↦ 1 ⊗ dv` on `F((t))`. -/
def dConnection : MeromorphicConnection F F⸨X⸩ where
  toAddMonoidHom :=
    { toFun := fun v => (1 : F⸨X⸩) ⊗ₜ meromorphicD F v
      map_zero' := by rw [map_zero, TensorProduct.tmul_zero]
      map_add' := fun v w => by rw [map_add, TensorProduct.tmul_add] }
  leibniz a v := by
    show (1 : F⸨X⸩) ⊗ₜ meromorphicD F (a • v) =
      v ⊗ₜ meromorphicD F a + a • ((1 : F⸨X⸩) ⊗ₜ meromorphicD F v)
    rw [smul_eq_mul, meromorphicD_mul, TensorProduct.tmul_add,
      ← smul_eq_mul a (meromorphicD F v), ← smul_eq_mul v (meromorphicD F a),
      ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, smul_eq_mul v 1, mul_one,
      TensorProduct.smul_tmul', add_comm]

/-- `(F((t)), 1 ⊗ d)` is a meromorphic connection.
Catalogue: nt-def-meromorphic-connection. -/
theorem dConnection_apply (v : F⸨X⸩) :
    (dConnection (F := F)).toAddMonoidHom v = (1 : F⸨X⸩) ⊗ₜ meromorphicD F v :=
  rfl

/-- The zero map on `F((t))` is not a meromorphic connection: `∇(t · 1) = 1 ⊗ dt ≠ 0`.
Catalogue: nt-def-meromorphic-connection. -/
theorem not_exists_meromorphicConnection_zero :
    ¬ ∃ nabla : MeromorphicConnection F F⸨X⸩, ∀ v, nabla.toAddMonoidHom v = 0 := by
  rintro ⟨nabla, h⟩
  have h1 := nabla.leibniz (HahnSeries.single (1 : ℤ) (1 : F)) 1
  rw [h, h, smul_zero, add_zero, meromorphicD_X] at h1
  have h2 := congrArg (TensorProduct.lid F⸨X⸩ (MeromorphicDifferential F)) h1
  rw [map_zero, TensorProduct.lid_tmul, smul_eq_mul, mul_one] at h2
  exact zero_ne_one h2

/-- The logarithmic connection `m ↦ 1 ⊗ dm` on `F[[t]]`. -/
def dLogConnection : LogarithmicConnection F F⟦X⟧ where
  toAddMonoidHom :=
    { toFun := fun m => (1 : F⟦X⟧) ⊗ₜ logD F m
      map_zero' := by rw [map_zero, TensorProduct.tmul_zero]
      map_add' := fun m m' => by rw [map_add, TensorProduct.tmul_add] }
  leibniz a m := by
    show (1 : F⟦X⟧) ⊗ₜ logD F (a • m) = m ⊗ₜ logD F a + a • ((1 : F⟦X⟧) ⊗ₜ logD F m)
    rw [smul_eq_mul, logD_mul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul,
      ← TensorProduct.smul_tmul, smul_eq_mul m 1, mul_one, TensorProduct.smul_tmul', add_comm]

/-- `d` itself, on `F[[t]]` as a module over itself, is a logarithmic connection.
Catalogue: nt-def-logarithmic-connection. -/
theorem dLogConnection_apply (m : F⟦X⟧) :
    (dLogConnection (F := F)).toAddMonoidHom m = (1 : F⟦X⟧) ⊗ₜ logD F m :=
  rfl

/-- The zero map on `F[[t]]` is not a logarithmic connection: `∇(t · 1) = 1 ⊗ dt ≠ 0`.
Catalogue: nt-def-logarithmic-connection. -/
theorem not_exists_logarithmicConnection_zero :
    ¬ ∃ nabla : LogarithmicConnection F F⟦X⟧, ∀ m, nabla.toAddMonoidHom m = 0 := by
  rintro ⟨nabla, h⟩
  have h1 := nabla.leibniz PowerSeries.X 1
  rw [h, h, smul_zero, add_zero] at h1
  have h2 := congrArg (TensorProduct.lid F⟦X⟧ (logarithmicDifferentials F)) h1
  rw [map_zero, TensorProduct.lid_tmul, one_smul] at h2
  have h3 := congrArg Subtype.val h2
  rw [logD_X] at h3
  exact zero_ne_one h3

/-- The residue-`1/2` connection `v ↦ 1 ⊗ dv + v ⊗ (1/2) dt/t` on `F((t))`; its horizontal
sections would be multiples of `t^{-1/2}`. -/
def halfConnection : MeromorphicConnection F F⸨X⸩ where
  toAddMonoidHom :=
    { toFun := fun v => (1 : F⸨X⸩) ⊗ₜ meromorphicD F v +
        v ⊗ₜ (HahnSeries.single (-1 : ℤ) (2⁻¹ : F) : MeromorphicDifferential F)
      map_zero' := by rw [map_zero, TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero]
      map_add' := fun v w => by
        rw [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul]; abel }
  leibniz a v := by
    have h := (dConnection (F := F)).leibniz a v
    change (1 : F⸨X⸩) ⊗ₜ meromorphicD F (a • v) =
      v ⊗ₜ meromorphicD F a + a • ((1 : F⸨X⸩) ⊗ₜ meromorphicD F v) at h
    show (1 : F⸨X⸩) ⊗ₜ meromorphicD F (a • v) +
        (a • v) ⊗ₜ (HahnSeries.single (-1 : ℤ) (2⁻¹ : F) : MeromorphicDifferential F) =
      v ⊗ₜ meromorphicD F a + a • ((1 : F⸨X⸩) ⊗ₜ meromorphicD F v +
        v ⊗ₜ (HahnSeries.single (-1 : ℤ) (2⁻¹ : F) : MeromorphicDifferential F))
    rw [h, smul_add, ← TensorProduct.smul_tmul', add_assoc]

/-- `halfConnection` has no nonzero horizontal section. -/
theorem halfConnection_eq_zero (v : F⸨X⸩) (hv : (halfConnection (F := F)).toAddMonoidHom v = 0) :
    v = 0 := by
  have h1 := congrArg (TensorProduct.lid F⸨X⸩ (MeromorphicDifferential F)) hv
  change TensorProduct.lid F⸨X⸩ (MeromorphicDifferential F) ((1 : F⸨X⸩) ⊗ₜ meromorphicD F v +
      v ⊗ₜ (HahnSeries.single (-1 : ℤ) (2⁻¹ : F) : MeromorphicDifferential F)) = _ at h1
  rw [map_add, TensorProduct.lid_tmul, TensorProduct.lid_tmul, map_zero, one_smul,
    smul_eq_mul] at h1
  ext n
  have h2 := congrArg (fun z : F⸨X⸩ => z.coeff (n - 1)) h1
  simp only [HahnSeries.coeff_add, coeff_meromorphicD, HahnSeries.coeff_mul_single,
    HahnSeries.coeff_zero] at h2
  rw [sub_add_cancel, sub_neg_eq_add, sub_add_cancel] at h2
  push_cast at h2
  rw [HahnSeries.coeff_zero]
  have hne : (n : F) + 2⁻¹ ≠ 0 := by
    intro hc
    have h3 : ((2 * n + 1 : ℤ) : F) = 0 := by push_cast; linear_combination 2 * hc
    have h4 : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast h3
    omega
  have h5 : ((n : F) + 2⁻¹) * v.coeff n = 0 := by linear_combination h2
  exact (mul_eq_zero.mp h5).resolve_left hne

/-- `(F((t)), 1 ⊗ d)` is trivial: `1` is a horizontal basis.
Catalogue: nt-def-trivial-connection. -/
theorem dConnection_isTrivial : (dConnection (F := F)).IsTrivial := by
  refine ⟨Unit, Module.Basis.singleton Unit F⸨X⸩, fun _ => ?_⟩
  rw [MeromorphicConnection.horizontal, AddMonoidHom.mem_ker, Module.Basis.singleton_apply,
    dConnection_apply, meromorphicD_one, TensorProduct.tmul_zero]

/-- The residue-`1/2` connection `d + (1/2) dt/t` on `F((t))` is not trivial (its solutions
`t^{-1/2}` do not lie in `F((t))`).
Catalogue: nt-def-trivial-connection. -/
theorem halfConnection_not_isTrivial : ¬ (halfConnection (F := F)).IsTrivial := by
  rintro ⟨ι, b, hb⟩
  obtain ⟨i⟩ := b.index_nonempty
  exact b.ne_zero i (halfConnection_eq_zero _ (AddMonoidHom.mem_ker.mp (hb i)))

end Connections

section Inhabitants

/-- The trivial meromorphic connection `(ℚ((t)), v ↦ 1 ⊗ dv)` over `F = ℚ`: the rank-one space
with its derivation `d`, the unit object of Brinon–Conrad §15.4. -/
def dConnectionRat : MeromorphicConnection ℚ ℚ⸨X⸩ :=
  dConnection

/-- The logarithmic connection `(ℚ[[t]], m ↦ 1 ⊗ dm)` over `F = ℚ`: the derivation `d` on
`F[[t]]`, viewed as a module over itself. -/
def dLogConnectionRat : LogarithmicConnection ℚ ℚ⟦X⟧ :=
  dLogConnection

end Inhabitants

