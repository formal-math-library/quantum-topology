import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.Defect
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TopologicalPBW

/-!
# The completed tensor powers have no torsion

For standard data over a field of characteristic zero the completed tensor powers of `U_ℏ` have no
`ℏ`-torsion, as representations separate them. So the lattice of elements with divisible defects
contains `ℏ⁻¹ [x, y]` for `x` and `y` in it.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.tensorPower_eq_zero_of_X_smul`
* `Canon.FormalQuantumGroup.IsStandardData.mem_defectLattice_of_X_smul_eq`
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup.IsStandardData

variable {I : Type*} [Finite I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} {n : ℕ}

/-- The completed tensor powers of `U_ℏ` of standard data have no `ℏ`-torsion. -/
theorem tensorPower_eq_zero_of_X_smul (h : IsStandardData D d w) {x : TensorPower D.a d n}
    (hx : (X : PowerSeries k) • x = 0) : x = 0 := by
  classical
  cases nonempty_fintype I
  have hd : ∀ i, (d i : k) = 1 * D.d i := fun i ↦ by rw [one_mul, h.coe_scaling]
  choose size Λ top hΛ using
    exists_extremalLattice (D := D) (d := d) h.isFiniteType one_ne_zero hd h.isLongestWord
  have hΔ : ∀ r, Rel d D.a r → HAdic.extend (comul d) r ∈ relationIdeal d D.a 2 :=
    fun r hr ↦ extend_comul_rel h.symmetric D.a_self (fun _ _ hij ↦ D.a_nonpos hij) hr
  choose s hs using exists_mk_coeff_pbwLift_eq_smul D d w
  have hind := linearIndependent_entries_lattice h.isFiniteType h.isLongestWord Λ top hΛ (comul d)
    hΔ coeff_zero_comul_symbol (b := fun p ↦ coeff 0 (pbwLift D d w p))
    (s₀ := fun p ↦ Units.mk0 (s p) (hs p).1) fun p ↦ (hs p).2
  let φ : ∀ l : Bool × (I → ℕ), MatrixRep D.a d (size l.2) := fun l ↦
    (bif l.1 then Λ l.2 else (Λ l.2).exchange).toMatrixRep
  let pair : (I → ℕ) × (I → ℕ) → Fin 2 → Bool × (I → ℕ) := fun s ↦ ![(false, s.1), (true, s.2)]
  obtain ⟨u, rfl⟩ := tensorMk_surjective x
  rw [smul_tensorMk, ← map_zero (tensorMk D.a d), tensorMk_eq_tensorMk_iff, sub_zero] at hx
  rw [← map_zero (tensorMk D.a d), tensorMk_eq_tensorMk_iff, sub_zero]
  refine mem_relationIdeal_of_separates
    (size := fun s ↦ Fintype.card (∀ i, Fin (size (pair s i).2)))
    (span_coeff_pbwLift_sup_eq_top D d w h.isFiniteType h.isLongestWord.2)
    (fun s ↦ MatrixRep.tensor φ (comul d) hΔ (pair s)) hind fun l ↦ ?_
  set f := kroneckerRep (fun s ↦ (MatrixRep.tensor φ (comul d) hΔ (pair s)).action) l
  have h0 : HAdic.extend f (scalarSeries (X : PowerSeries k) * u) = 0 := by
    refine HAdic.extend_eq_zero_of_mem_closedSpan f ?_ hx
    rintro _ ⟨i, r, hr, rfl⟩
    rw [HAdic.extend_kroneckerRep_legSeries, (MatrixRep.tensor φ (comul d) hΔ
      (pair (l i))).rel r hr,
      map_zero]
  rw [map_mul, HAdic.extend_scalarSeries, scalarSeries, map_X] at h0
  exact PowerSeries.ext fun m ↦ by
    simpa [coeff_succ_X_mul] using congrArg (coeff (m + 1)) h0

/-- Powers of the parameter cancel in the completed tensor powers. -/
theorem tensorPower_X_pow_smul_cancel (h : IsStandardData D d w) {m : ℕ}
    {x y : TensorPower D.a d n} (hxy : (X : PowerSeries k) ^ m • x = (X : PowerSeries k) ^ m • y) :
    x = y := by
  induction m with
  | zero => simpa using hxy
  | succ m ih =>
    refine ih (sub_eq_zero.1 (h.tensorPower_eq_zero_of_X_smul ?_))
    rw [smul_sub, smul_smul, smul_smul, ← pow_succ', hxy, sub_self]

/-- If `ℏ z = x y - y x` with `x` and `y` in the lattice, then `z` is in the lattice. -/
theorem mem_defectLattice_of_X_smul_eq (h : IsStandardData D d w)
    {x y z : FormalQuantumGroup D.a d} (hx : x ∈ h.defectLattice) (hy : y ∈ h.defectLattice)
    (hz : (X : PowerSeries k) • z = x * y - y * x) : z ∈ h.defectLattice := by
  refine mem_defectLattice_iff.2 fun n S ↦ ?_
  obtain ⟨v, hv⟩ := h.exists_defect_commutator hx hy S
  rw [← hz, map_smul, pow_succ', mul_smul] at hv
  exact ⟨v, h.tensorPower_X_pow_smul_cancel (m := 1) (by rw [pow_one]; exact hv)⟩

end Canon.FormalQuantumGroup.IsStandardData

end
