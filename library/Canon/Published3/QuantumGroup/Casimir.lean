/-
The quantum Casimir operator.
-/
import Canon.QuantumGroup.AntipodeCop
import Canon.QuantumGroup.CanonicalElement
import Canon.Lemmas.Links.QuantumGroup.PlusMinusRelations
import Canon.Lemmas.QuantumGroup.CanonicalElement
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The quantum Casimir operator

Let `U` be the quantum group of a Cartan datum.  Its positive part `U⁺` is graded: `U⁺_ν` is
spanned by the monomials in the `E_i` of degree `ν`.  On a module in which every vector is killed
by `U⁺_ν` for all but finitely many `ν`, Lusztig defines an operator `Ω` as the sum of the
elements `Ω_ν = (-1)^|ν| v_ν ∑ S(b⁻) (b*)⁺` of `U`, where `b` runs through a basis of the part `f_ν`
of the algebra `f` and `b*` is the dual basis.  It satisfies `Ω E_i = K_i⁻² E_i Ω` and
`Ω F_i = F_i Ω K_i²`, and it fixes the highest weight vectors.

## Main definitions

* `Published3.QuantumGroup.IsPositivelyBounded q R M`: the condition on the module `M`.
* `Published3.QuantumGroup.quantumCasimir R hM`: the operator `Ω` of a module `M` with this
  property.
-/

namespace Published3.QuantumGroup

open Published.QuantumGroup _root_.QuantumGroup

noncomputable section

variable {I : Type*} {C : CartanDatum I} {Λ : Type*} [AddCommGroup Λ]

/-- A module `M` of the quantum group is **positively bounded** when every vector of `M` is killed
by the part `U⁺_ν` of the positive part, for all but finitely many degrees `ν`: for only finitely
many `ν` is there a monomial `E_{i₁} ⋯ E_{i_n}` of degree `α_{i₁} + ⋯ + α_{i_n} = ν` that does not
kill the vector.

See more: Clark–Hill–Wang, Quantum supergroups I, arXiv:1301.1665, §2.6
Convention: for a finite index set this is Lusztig's condition that the `U⁺_ν` with `ν` of large height kill the vector. The modules need not be sums of weight spaces. Any field, any unit `q`, any lattice data. -/
def IsPositivelyBounded {k : Type*} [Field k] (q : kˣ) (R : LatticeDatum C Λ) (M : Type*)
    [AddCommGroup M] [Module (Uq k q R) M] : Prop :=
  ∀ m : M, {ν : I →₀ ℕ | ∃ w : List I, LusztigFree.weight w = ν ∧
    (w.map (Uq.E k q R)).prod • m ≠ 0}.Finite

variable (R : LatticeDatum C Λ)

/-- The term `Ω_ν = (-1)^|ν| v_ν ∑ S(b⁻) (b*)⁺` of the quantum Casimir operator: `b` runs through a
basis of the part `f_ν` of Lusztig's algebra `f` and `b*` through the dual basis for Lusztig's form,
`x ↦ x⁻` and `x ↦ x⁺` are the two embeddings of `f` in the quantum group, `S` is the antipode with
`S(E_i) = -K_i⁻¹ E_i` and `S(F_i) = -F_i K_i`, the number `|ν|` is `∑ ν_i`, and `v_ν` is
`v ^ (∑ d_i ν_i)` for Lusztig's parameter `v`, the inverse of the variable `q` of `f`. -/
def casimirTerm (ν : I →₀ ℕ) : Uq (RatFunc ℚ) (genericParameter ℚ)⁻¹ R :=
  ((-1) ^ (ν.sum fun _ n => n) *
      (((genericParameter ℚ)⁻¹ ^ (ν.sum fun i n => n * C.d i) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) •
    TensorProduct.lift
      ((LinearMap.mul (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ)⁻¹ R)).compl₁₂
        (Uq.antipodeCop (RatFunc ℚ) (genericParameter ℚ)⁻¹ R ∘ₗ
          (minusHom (Or.inr rfl) R).toLinearMap)
        (plusHom (Or.inr rfl) R).toLinearMap)
      (LusztigAlgebraB.canonicalElement C ν)

variable {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
  [Module (Uq (RatFunc ℚ) (genericParameter ℚ)⁻¹ R) M]
  [IsScalarTower (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ)⁻¹ R) M]

/-- A vector killed by the monomials of degree `ν` in the `E_i` is killed by `x⁺` for `x` in
`f_ν`. -/
theorem plusHom_smul_eq_zero {m : M} {ν : I →₀ ℕ}
    (h : ∀ w : List I, LusztigFree.weight w = ν →
      (w.map (Uq.E (RatFunc ℚ) (genericParameter ℚ)⁻¹ R)).prod • m = 0)
    {x : LusztigAlgebraB C} (hx : x ∈ LusztigAlgebraB.weightSpace C ν) :
    plusHom (Or.inr rfl) R x • m = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w, hw, rfl⟩
    rw [plusHom_word]
    exact h w hw
  · rw [map_zero, zero_smul]
  · intro x y _ _ hx hy
    rw [map_add, add_smul, hx, hy, add_zero]
  · intro a x _ hx
    rw [map_smul, smul_assoc, hx, smul_zero]

/-- A vector killed by the monomials of degree `ν` in the `E_i` is killed by `Ω_ν`. -/
theorem casimirTerm_smul_eq_zero {m : M} {ν : I →₀ ℕ}
    (h : ∀ w : List I, LusztigFree.weight w = ν →
      (w.map (Uq.E (RatFunc ℚ) (genericParameter ℚ)⁻¹ R)).prod • m = 0) :
    casimirTerm R ν • m = 0 := by
  obtain ⟨t, ht⟩ := LusztigAlgebraB.canonicalElement_mem_range C ν
  rw [casimirTerm, ← ht, smul_assoc]
  refine smul_eq_zero_of_right _ ?_
  clear ht
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, zero_smul]
  | tmul a b =>
    rw [TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
      LinearMap.mul_apply', mul_smul]
    exact (congrArg _ (plusHom_smul_eq_zero R h b.2)).trans (smul_zero _)
  | add s t hs ht => rw [map_add, map_add, add_smul, hs, ht, add_zero]

/-- On a positively bounded module only finitely many of the `Ω_ν` act on a vector by a non-zero
value. -/
theorem finite_support_casimirTerm_smul
    (hM : IsPositivelyBounded (genericParameter ℚ)⁻¹ R M) (m : M) :
    (Function.support fun ν : I →₀ ℕ => casimirTerm R ν • m).Finite := by
  refine (hM m).subset fun ν hν => ?_
  by_contra h
  refine hν (casimirTerm_smul_eq_zero R fun w hw => ?_)
  by_contra h1
  exact h ⟨w, hw, h1⟩

/-- Lusztig's **quantum Casimir operator** `Ω` on a positively bounded module `M` of the quantum
group: `Ω m = ∑_ν Ω_ν m`, where `ν` runs through all degrees and only finitely many terms are not
zero, with `Ω_ν = (-1)^|ν| v_ν ∑ S(b⁻) (b*)⁺` for a basis `b` of `f_ν` and its dual basis `b*`.

See more: Clark–Hill–Wang, Quantum supergroups I, arXiv:1301.1665, §3.2; Voigt–Yuncken, Complex
semisimple quantum groups and representation theory, arXiv:1705.05661
Convention: over `ℚ(q)`, the quantum group being taken at Lusztig's parameter `v = q⁻¹`, for which the form on `f` is his. `Ω` is not yet central: on a sum of weight spaces it becomes so by composition with a power of `v` that depends on the weight. -/
def quantumCasimir (hM : IsPositivelyBounded (genericParameter ℚ)⁻¹ R M) :
    Module.End (RatFunc ℚ) M where
  toFun m := ∑ᶠ ν : I →₀ ℕ, casimirTerm R ν • m
  map_add' x y := by
    simp_rw [smul_add]
    exact finsum_add_distrib (finite_support_casimirTerm_smul R hM x)
      (finite_support_casimirTerm_smul R hM y)
  map_smul' c x := by
    simp_rw [smul_comm _ c x, RingHom.id_apply]
    exact (smul_finsum' c (finite_support_casimirTerm_smul R hM x)).symm

end

end Published3.QuantumGroup
