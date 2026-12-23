import Canon.RingTheory.QuantumTorus.Ore
import Mathlib.Algebra.Group.UniqueProds.Basic

noncomputable section

namespace LinearMap.BilinForm.QuantumTorus

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] {ω : Rˣ}
  {β : LinearMap.BilinForm ℤ L}

/-- `X_a X_b = ω^{β(a,b)} • X_{a+b}`, in the preferred base. -/
theorem basis_mul_basis_eq (a b : L) :
    basis ω β a * basis ω β b = (↑(ω ^ β a b) : R) • basis ω β (a + b) := by
  rw [basis, Module.Basis.coe_mk, monomial_mul_monomial_eq, Algebra.smul_def]

open Classical in
/-- The coefficients of `X_a X_b`. -/
theorem repr_basis_mul_basis_eq (a b c : L) :
    (basis ω β).repr (basis ω β a * basis ω β b) c =
      if a + b = c then (↑(ω ^ β a b) : R) else 0 := by
  rw [basis_mul_basis_eq, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

open Classical in
/-- The coefficients of a product: `(x y)_c = Σ_{a + b = c} x_a y_b ω^{β(a,b)}`. -/
theorem repr_mul_eq_sum (x y : QuantumTorus R ω β) (c : L) :
    (basis ω β).repr (x * y) c = ∑ a ∈ ((basis ω β).repr x).support,
      ∑ b ∈ ((basis ω β).repr y).support, if a + b = c then
        (basis ω β).repr x a * (basis ω β).repr y b * ↑(ω ^ β a b) else 0 := by
  conv_lhs => rw [← (basis ω β).linearCombination_repr x, ← (basis ω β).linearCombination_repr y]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, Finset.mul_sum,
    smul_mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul, repr_basis_mul_basis_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> ring

/-- At a uniquely attained sum `a₀ + b₀` of support points,
`(x y)_{a₀+b₀} = x_{a₀} y_{b₀} ω^{β(a₀,b₀)}`. -/
theorem repr_mul_of_uniqueAdd {x y : QuantumTorus R ω β} {a₀ b₀ : L}
    (ha : a₀ ∈ ((basis ω β).repr x).support) (hb : b₀ ∈ ((basis ω β).repr y).support)
    (h : UniqueAdd ((basis ω β).repr x).support ((basis ω β).repr y).support a₀ b₀) :
    (basis ω β).repr (x * y) (a₀ + b₀) =
      (basis ω β).repr x a₀ * (basis ω β).repr y b₀ * ↑(ω ^ β a₀ b₀) := by
  classical
  rw [repr_mul_eq_sum, Finset.sum_eq_single a₀, Finset.sum_eq_single b₀, if_pos rfl]
  · exact fun b hb' hne => if_neg fun he => hne (h ha hb' he).2
  · exact fun hb' => absurd hb hb'
  · exact fun a ha' hne => Finset.sum_eq_zero fun b hb' => if_neg fun he => hne (h ha' hb' he).1
  · exact fun ha' => absurd ha ha'

/-- A quantum torus over a nontrivial ring is nontrivial: `1 = X_0 ≠ 0`. -/
theorem nontrivial_of_nontrivial [Nontrivial R] : Nontrivial (QuantumTorus R ω β) := by
  refine ⟨⟨1, 0, ?_⟩⟩
  have h0 : monomial R ω β 0 = 1 :=
    Eq.trans (RingQuot.mkAlgHom_rel R (Or.inr ⟨rfl, rfl⟩)) (map_one _)
  have h := (basis ω β).ne_zero 0
  rwa [basis, Module.Basis.coe_mk, h0] at h

/-- Every free `ℤ`-module has unique sums (it embeds additively in some `ι →₀ ℤ`). -/
theorem uniqueSums_of_moduleFree [Module.Free ℤ L] : UniqueSums L :=
  UniqueSums.of_injective_addHom (Module.Free.chooseBasis ℤ L).repr.toAddMonoidHom.toAddHom
    (Module.Free.chooseBasis ℤ L).repr.injective inferInstance

/-- A quantum torus over a domain on a group with unique sums has no zero divisors. -/
theorem noZeroDivisors_of_uniqueSums [IsDomain R] [UniqueSums L] :
    NoZeroDivisors (QuantumTorus R ω β) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    by_contra! h
    have hx : ((basis ω β).repr x).support.Nonempty :=
      Finsupp.support_nonempty_iff.2 ((basis ω β).repr.map_ne_zero_iff.2 h.1)
    have hy : ((basis ω β).repr y).support.Nonempty :=
      Finsupp.support_nonempty_iff.2 ((basis ω β).repr.map_ne_zero_iff.2 h.2)
    obtain ⟨a₀, ha, b₀, hb, hu⟩ := UniqueSums.uniqueAdd_of_nonempty hx hy
    have key := repr_mul_of_uniqueAdd ha hb hu
    rw [hxy, map_zero, Finsupp.zero_apply] at key
    exact mul_ne_zero (mul_ne_zero (Finsupp.mem_support_iff.1 ha) (Finsupp.mem_support_iff.1 hb))
      (Units.ne_zero _) key.symm

variable (R L ω β) in
/-- A quantum torus over a domain on a free abelian group of finite rank has no zero divisors
(the statement `NoZeroDivisorsOfFree`; finiteness is not needed). -/
theorem noZeroDivisorsOfFree : NoZeroDivisorsOfFree R L ω β := fun hR hL _ => by
  have := hR
  have := hL
  have := uniqueSums_of_moduleFree (L := L)
  exact noZeroDivisors_of_uniqueSums

end LinearMap.BilinForm.QuantumTorus
