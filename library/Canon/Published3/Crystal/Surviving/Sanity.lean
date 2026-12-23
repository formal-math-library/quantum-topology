/-
Tests of the part of `B(∞)` that survives in an integrable highest weight module.
-/
import Canon.Published3.Crystal.GlobalElement.Sanity
import Canon.Published3.Crystal.Surviving
import Canon.Lemmas.Crystal.Loop.Residues

/-!
# The part of `B(∞)` that survives in `V(λ)`, tested

A member `b` of `B(∞)`, the class of an element `x` of `L(∞)`, survives in `V(λ)` exactly when the
class of `x v_λ` in `L(λ) / q L(λ)` is not zero, and sending `b` to this class is a bijection from
the members that survive onto `B(λ)`.  The class of `1` survives in every `V(λ)`, and the class of
the divided power `θ_i^(n)` survives exactly when `n ≤ ⟨h_i, λ⟩`.
-/

namespace Published3.SurvivingSanity

open QuantumGroup QuantumGroup.LusztigAlgebraB BasisCrystal
open scoped Pointwise

variable {I P : Type*} [AddCommGroup P] {C : CartanDatum I} (W : WeightLattice C P) (lam : P)
  (hlam : W.IsDominant lam)

/-- A member of `B(∞)`, the class of an element `x` of `L(∞)`, survives in `V(λ)` exactly when
`x v_λ` does not lie in `q L(λ)`. -/
theorem mem_surviving_iff (b : crystal C) (x : crystalLattice C)
    (hx : Submodule.Quotient.mk x = b.1) :
    b ∈ surviving W lam hlam ↔ (x : LusztigAlgebraB C) • IntegrableModule.vector W lam hlam ∉
      (RatFunc.X : RatFunc ℚ) • IntegrableModule.crystalLattice W lam hlam := by
  rw [IntegrableModule.crystalLattice_eq]
  change globalElement b • IntegrableModule.RootForm.vector C (IntegrableModule.labels W lam) ≠ 0 ↔
    (x : LusztigAlgebraB C) • IntegrableModule.RootForm.vector C (IntegrableModule.labels W lam) ∉ _
  have hout := IntegrableModule.RootForm.loopOutput C
  have hbal := ((global_basis_existence_of_globalInv hout
    (toSubmodule_rationalForm_le_iSup C) (globalInv C)
    (IntegrableModule.RootForm.globalInv C)).2.2.2.2.2.2 (IntegrableModule.labels W lam)).1
  obtain ⟨h1, h2, y, hy, hyb⟩ := (eq_globalElement_iff b _).mp rfl
  have hG : globalElement b ∈ globalBasis C := by
    rw [← IntegralGlobalBasisSanity.eq_globalBasis]
    exact ⟨h1, hy ▸ y.2, h2, y, hy, hyb ▸ b.2⟩
  have hsub := hout.smul_vector_mem_X_smul ((Submodule.Quotient.eq _).mp
    ((Crystal.mk_eq_mk_iff _ _).mp (hyb.trans hx.symm))) (IntegrableModule.labels W lam)
  rw [sub_smul, hy] at hsub
  constructor
  · intro hne hxv
    have hm := (IntegrableModule.RootForm.smul_vector_mem_globalBasis_or_eq_zero C _ hbal
      hG).resolve_right hne
    refine (IntegrableModule.RootForm.mk_mem_crystalImage_iff.mp
      (IntegrableModule.RootForm.mk_mem_crystalImage_of_mem_globalBasis hm)).1 ?_
    have h := add_mem hsub hxv
    rwa [sub_add_cancel] at h
  · intro hxv h0
    rw [h0, zero_sub] at hsub
    exact hxv (neg_mem_iff.mp hsub)

/-- Sending a member of `B(∞)`, the class of an element `x` of `L(∞)`, to the class of `x v_λ` is a
bijection from the members that survive in `V(λ)` onto the crystal `B(λ)`. -/
theorem exists_bijOn_surviving :
    ∃ π : crystal C → (↥(IntegrableModule.crystalLattice W lam hlam) ⧸
        Submodule.comap (IntegrableModule.crystalLattice W lam hlam).subtype
          ((RatFunc.X : RatFunc ℚ) • IntegrableModule.crystalLattice W lam hlam)),
      (∀ (b : crystal C) (x : crystalLattice C) (y : IntegrableModule.crystalLattice W lam hlam),
        Submodule.Quotient.mk x = b.1 →
          (y : IntegrableModule W lam hlam) =
            (x : LusztigAlgebraB C) • IntegrableModule.vector W lam hlam →
          π b = Submodule.Quotient.mk y) ∧
      Set.BijOn π (surviving W lam hlam) (IntegrableModule.crystal W lam hlam) := by
  refine IntegrableModule.crystal_induction W lam hlam (motive := fun L B =>
    ∃ π : crystal C → (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)),
      (∀ (b : crystal C) (x : crystalLattice C) (y : L), Submodule.Quotient.mk x = b.1 →
        (y : IntegrableModule W lam hlam) =
          (x : LusztigAlgebraB C) • IntegrableModule.vector W lam hlam →
        π b = Submodule.Quotient.mk y) ∧ Set.BijOn π (surviving W lam hlam) B) ?_
  obtain ⟨π, hπ, hinto, honto, -, hinj, -, -⟩ :=
    (IntegrableModule.RootForm.loopOutput C).exists_inducedMap (IntegrableModule.labels W lam)
  have key : ∀ b : crystal C, b ∈ surviving W lam hlam ↔ π b.1 ≠ 0 := by
    intro b
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ b.1
    have hv := (IntegrableModule.RootForm.loopOutput C).smul_vector_mem x.2
      (IntegrableModule.labels W lam)
    rw [mem_surviving_iff W lam hlam b x hx, IntegrableModule.crystalLattice_eq, ← hx,
      hπ x ⟨_, hv⟩ rfl, ne_eq, Submodule.Quotient.mk_eq_zero]
    rfl
  refine ⟨fun b => π b.1, fun b x y hx hy => (congrArg π hx.symm).trans (hπ x y hy),
    fun b hb => ?_, ?_, fun b' hb' => ?_⟩
  · exact (hinto b.1 b.2).resolve_right ((key b).mp hb)
  · exact fun b hb b' _ h => Subtype.ext (hinj b.1 b.2 b'.1 b'.2 ((key b).mp hb) h)
  · obtain ⟨b, hb, rfl⟩ := honto b' hb'
    exact ⟨⟨b, hb⟩, (key _).mpr hb'.1, rfl⟩

/-- The class of the divided power `θ_i^(n)` survives in `V(λ)` exactly when `n ≤ ⟨h_i, λ⟩`. -/
theorem dividedPower_mem_surviving_iff (i : I) (n : ℕ) (b : crystal C) (x : crystalLattice C)
    (hx : (x : LusztigAlgebraB C) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n)
    (hb : Submodule.Quotient.mk x = b.1) :
    b ∈ surviving W lam hlam ↔ (n : ℤ) ≤ W.coroot i lam := by
  rw [← IntegrableModule.le_labels_iff W hlam i n]
  change globalElement b •
    IntegrableModule.RootForm.vector C (IntegrableModule.labels W lam) ≠ 0 ↔ _
  rw [GlobalElementSanity.globalElement_dividedPower i n b x hx hb]
  refine ⟨fun h => Nat.le_of_not_lt fun hn => h ?_, fun h h0 => ?_⟩
  · exact IntegrableModule.RootForm.dividedPower_theta_smul_vector_eq_zero C _ i hn
  · refine IntegrableModule.RootForm.dividedPower_theta_smul_vector_not_mem_smul_crystalLattice C _
      i h ?_
    rw [h0]
    exact zero_mem _

/-- For two indices with `⟨h_i, α_j⟩ < 0` the class of `θ_i θ_j` survives in `V(λ)` when
`⟨h_j, λ⟩ > 0`, also when `⟨h_i, λ⟩ = 0`. -/
theorem theta_mul_theta_mem_surviving {i j : I} (hij : C.cartan i j < 0)
    (hj : 0 < W.coroot j lam) (b : crystal C) (x : crystalLattice C)
    (hx : (x : LusztigAlgebraB C) = theta C i * theta C j) (hb : Submodule.Quotient.mk x = b.1) :
    b ∈ surviving W lam hlam := by
  have hne : j ≠ i := by
    rintro rfl
    rw [C.cartan_diag] at hij
    exact absurd hij (by norm_num)
  change globalElement b • IntegrableModule.RootForm.vector C (IntegrableModule.labels W lam) ≠ 0
  rw [GlobalElementSanity.globalElement_theta_mul_theta hne b x hx hb, mul_smul]
  intro h0
  have h1 := IntegrableModule.RootForm.kashiwaraE_dividedPower_succ_smul C
    (IntegrableModule.labels W lam) i (m := 0) (by omega)
    (IntegrableModule.RootForm.opE_theta_smul_vector_of_ne C _ hne)
    (IntegrableModule.RootForm.opK_theta_smul_vector_of_ne C _ hne)
  rw [zero_add, dividedPower_one, h0, map_zero, dividedPower_zero, one_smul] at h1
  have h2 := IntegrableModule.RootForm.dividedPower_theta_smul_vector_ne_zero C
    (IntegrableModule.labels W lam) j ((IntegrableModule.le_labels_iff W hlam j 1).mpr hj)
  rw [dividedPower_one] at h2
  exact h2 h1.symm

/-- The class of `1` survives in every `V(λ)`. -/
theorem one_mem_surviving (b : crystal C) (x : crystalLattice C) (hx : (x : LusztigAlgebraB C) = 1)
    (hb : Submodule.Quotient.mk x = b.1) : b ∈ surviving W lam hlam := by
  rw [mem_surviving_iff W lam hlam b x hb, hx, one_smul, IntegrableModule.crystalLattice_eq]
  exact IntegrableModule.RootForm.vector_not_mem_smul_crystalLattice C _

end Published3.SurvivingSanity
