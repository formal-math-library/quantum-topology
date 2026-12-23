import Canon.RepresentationTheory.GeometricLanglands.Oper.Local
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

open PowerSeries

noncomputable section

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Oper.Local

/-- `ℚ⟦t⟧`, to be given its `t`-adic topology. -/
def AdicPowerSeries : Type := ℚ⟦X⟧

instance : CommRing AdicPowerSeries := inferInstanceAs (CommRing ℚ⟦X⟧)

/-- The ideal `(t)` defining the topology. -/
instance : WithIdeal AdicPowerSeries := ⟨Ideal.span {(X : ℚ⟦X⟧)}⟩

/-- The `n`-th basic open ideal `(t)^n`. -/
def basicOpen (n : ℕ) :
    {U : Submodule AdicPowerSeries AdicPowerSeries // IsOpen (U : Set AdicPowerSeries)} :=
  ⟨(WithIdeal.i : Ideal AdicPowerSeries) ^ n, (Ideal.openAddSubgroup _ n).isOpen'⟩

/-- `f ∈ (t)^n` iff the first `n` coefficients of `f` vanish. -/
theorem mem_span_X_pow_iff (n : ℕ) (f : ℚ⟦X⟧) :
    f ∈ (Ideal.span {(X : ℚ⟦X⟧)}) ^ n ↔ ∀ m < n, coeff m f = 0 := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact X_pow_dvd_iff

/-- Membership in `(t)^n` is divisibility by `t^n`, i.e. the first `n` coefficients vanish. -/
theorem mem_basicOpen_iff (n : ℕ) (f : AdicPowerSeries) :
    f ∈ (basicOpen n).1 ↔ ∀ m < n, coeff (R := ℚ) m f = 0 :=
  mem_span_X_pow_iff n f

/-- Every open submodule contains some `(t)^n`. -/
theorem exists_basicOpen_le (U : {U : Submodule AdicPowerSeries AdicPowerSeries //
    IsOpen (U : Set AdicPowerSeries)}) : ∃ n, (basicOpen n).1 ≤ U.1 := by
  have hU : (U.1 : Set AdicPowerSeries) ∈ nhds (0 : AdicPowerSeries) :=
    U.2.mem_nhds U.1.zero_mem
  obtain ⟨n, -, hn⟩ :=
    (Ideal.hasBasis_nhds_zero_adic (WithIdeal.i : Ideal AdicPowerSeries)).mem_iff.1 hU
  exact ⟨n, hn⟩

/-- Two power series with the same class modulo `(t)^(m+1)` have the same `m`-th coefficient. -/
theorem coeff_eq_of_mk_eq {m : ℕ} {f g : AdicPowerSeries}
    (h : (Submodule.Quotient.mk f : _ ⧸ (basicOpen (m + 1)).1) = Submodule.Quotient.mk g) :
    coeff (R := ℚ) m f = coeff (R := ℚ) m g := by
  rw [Submodule.Quotient.eq, mem_basicOpen_iff] at h
  have := h m (Nat.lt_succ_self m)
  rw [show coeff (R := ℚ) m (f - g) = coeff m f - coeff m g from map_sub _ _ _] at this
  exact sub_eq_zero.1 this

/-- `O = ℚ⟦t⟧` with the `t`-adic topology is a topological `O`-module (Frenkel–Gaitsgory §19.1:
the ring of the formal disc, complete and separated in the topology of its open ideals). -/
theorem isCompleteTopModule_adicPowerSeries :
    IsCompleteTopModule AdicPowerSeries AdicPowerSeries where
  isTopologicalAddGroup := inferInstance
  isLinearTopology := inferInstance
  exists_ideal_smul_le U hU := ⟨U, hU, Submodule.smul_le.2 fun a ha v _ => by
    rw [smul_eq_mul, mul_comm]; exact U.smul_mem v ha⟩
  separated v hv := by
    refine PowerSeries.ext (R := ℚ) fun n => ?_
    exact (mem_basicOpen_iff (n + 1) v).1 (hv _ (basicOpen (n + 1)).2) n (Nat.lt_succ_self n)
  complete x hx := by
    choose y hy using fun n => Submodule.mkQ_surjective _ (x (basicOpen n))
    have hcompat (n m : ℕ) (h : m < n) :
        coeff (R := ℚ) m (y n) = coeff (R := ℚ) m (y (m + 1)) := by
      refine coeff_eq_of_mk_eq ?_
      have hle : (basicOpen n).1 ≤ (basicOpen (m + 1)).1 :=
        Ideal.pow_le_pow_right (Nat.succ_le_of_lt h)
      have := hx (basicOpen n) (basicOpen (m + 1)) hle
      rw [← hy n, ← hy (m + 1)] at this
      exact this
    let v : AdicPowerSeries := PowerSeries.mk fun m => coeff (R := ℚ) m (y (m + 1))
    have hv (n : ℕ) :
        (Submodule.Quotient.mk v : _ ⧸ (basicOpen n).1) = x (basicOpen n) := by
      rw [← hy n, Submodule.mkQ_apply, Submodule.Quotient.eq, mem_basicOpen_iff]
      intro m hm
      rw [show coeff (R := ℚ) m (v - y n) = coeff m v - coeff m (y n) from map_sub _ _ _,
        hcompat n m hm, sub_eq_zero]
      exact coeff_mk _ _
    refine ⟨v, fun U => ?_⟩
    obtain ⟨n, hn⟩ := exists_basicOpen_le U
    rw [← hx (basicOpen n) U hn, ← hv n]
    rfl

end RT.Witnesses.RepresentationTheory.GeometricLanglands.Oper.Local
