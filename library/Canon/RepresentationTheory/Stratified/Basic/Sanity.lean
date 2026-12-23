import Canon.Lemmas.Stratified.RegularFiltration
import Canon.Lemmas.Stratified.TriangularTorsionStratification
import Canon.Lemmas.Stratified.TriangularTwoOppositeModules
import Canon.Lemmas.Stratified.TriangularTwoStratification
import Canon.Lemmas.Stratified.Trivial
import Canon.Lemmas.Stratified.TwistedDual
import Canon.RepresentationTheory.Stratified.Basic

/-!
# Tests for standardly stratified algebras

`StandardStratification A`: idempotents `e₀, …, eₙ₋₁` of the ring `A` whose chain of two-sided
ideals `Jᵢ = (e₀, …, eᵢ₋₁)` reaches `A` and has layers `Jᵢ₊₁ / Jᵢ` projective over `A / Jᵢ`.

The chain of ideals: it begins with the zero ideal, increases, and `eᵢ` lies in `Jᵢ₊₁`. Every layer
`Jᵢ₊₁ / Jᵢ` is a standard module of the stratum `i`, so that the chain is a filtration of the regular
module by standard modules: the projective module `A`, and every free module `Aⁿ`, is filtered by
standard modules, in the order of the strata.

Examples and non-examples:

* every ring, with the single idempotent `1`;
* the upper triangular `2 × 2` matrices over a field with the chain `e₂₂, e₁₁`, whose first ideal
  is the second column, and with the chain `e₁₁, e₂₂`, whose first ideal is the first row: there
  the second layer is projective over the quotient by the first row and not over the algebra;
* the idempotent `e₂₂` of the upper triangular matrices alone is no stratification: its ideal is
  not the algebra;
* the triangular ring of the matrices `[[a, b], [0, c]]` with `a` an integer and `b`, `c` integers
  modulo `2` has no stratification that begins with `e₁₁`, though `e₁₁`, `e₂₂` generate the ring:
  the ideal of `e₁₁` is not projective.

The standardization functors: the standardization of the regular module of a stratum is the
bimodule `(A / Jᵢ) ēᵢ`, and that of the zero module is zero; for the upper triangular matrices
with the chain `e₂₂, e₁₁` the bimodule of the first stratum is the second column, and a matrix
acts on the bimodule of the second stratum, which is not zero, through its entry `(1, 1)`; with
the chain `e₁₁, e₂₂` the bimodule of the first stratum is the first column, and a matrix acts on
that of the second stratum through its entry `(2, 2)`: it is the quotient by the first row, not
the second column `A e₂₂`.

The twisted dual: the action is `(a • f) m = f (ψ a • m)`; for the transposition of the upper
triangular matrices along the anti-diagonal, the dual of a module on which the matrices act
through the entry `(1, 1)` is one on which they act through the entry `(2, 2)`, and the second
column is isomorphic to its dual.
-/

namespace StandardStratification

namespace BasicSanity

universe u

open TriangularTwo

section Chain

variable {A : Type u} [Ring A] (S : StandardStratification A)

/-- Property. The chain of ideals begins with the zero ideal. -/
theorem ideal_zero : S.ideal 0 = ⊥ :=
  chainIdeal_zero _

/-- Property. The chain of ideals increases. -/
theorem ideal_mono {i j : ℕ} (h : i ≤ j) : S.ideal i ≤ S.ideal j :=
  chainIdeal_mono S.idem h

/-- Property. The idempotent of a stratum lies in the next ideal of the chain. -/
theorem idem_mem_ideal_succ (i : Fin S.length) : S.idem i ∈ S.ideal (i + 1) :=
  S.idem_mem_ideal_succ i

/-- Property. Every layer `Jᵢ₊₁ / Jᵢ` of the chain is a standard module of its own stratum `i`:
the standardization of a projective module over the algebra `Cᵢ` of the stratum. -/
theorem exists_layer_equiv_standardModule (i : Fin S.length) :
    ∃ x : (j : Fin S.length) × {P : ModuleCat.{u} (S.StratumRing j) //
        Module.Projective (S.StratumRing j) P},
      x.1 = i ∧ Nonempty (((S.ideal (i + 1)).map (Ideal.Quotient.mk (S.ideal i))) ≃ₗ[A]
        S.standardModule x) :=
  S.exists_standardModule_equiv_layer i

/-- Property. The regular module of a standardly stratified ring has a finite filtration by
standard modules, the chain of ideals `0 = J₀ ⊆ J₁ ⊆ ⋯ ⊆ Jₙ = A`. -/
theorem hasFiltration_standardModule_regular :
    Tilting.HasFiltration A (fun x => S.standardModule x) A :=
  S.hasFiltration_standardModule_self

/-- Property. Every free module of finite rank over a standardly stratified ring has a finite
filtration by standard modules: the projective modules `Aⁿ` are filtered by standard modules. -/
theorem hasFiltration_standardModule_free (n : ℕ) :
    Tilting.HasFiltration A (fun x => S.standardModule x) (Fin n → A) := by
  induction n with
  | zero => exact Tilting.hasFiltration_of_subsingleton _
  | succ n ih =>
    exact (S.hasFiltration_standardModule_self.prod ih).of_linearEquiv
      (Fin.consLinearEquiv A fun _ : Fin (n + 1) => A)

/-- Value. The standardization of the regular module of a stratum is the bimodule
`(A / Jᵢ) ēᵢ`. -/
theorem nonempty_standardization_regular_equiv (i : Fin S.length) :
    Nonempty ((S.standardization i).obj (ModuleCat.of (S.StratumRing i) (S.StratumRing i)) ≃ₗ[A]
      S.standardBimodule i) :=
  ⟨S.standardizationRegular i⟩

/-- Value. The standardization of the zero module is zero. -/
theorem subsingleton_standardization_obj (i : Fin S.length) (Q : ModuleCat.{u} (S.StratumRing i))
    [Subsingleton Q] : Subsingleton ((S.standardization i).obj Q) :=
  Bimodule.balancedTensor.subsingleton_of_right

end Chain

section OneStratum

variable (A : Type u) [Ring A]

/-- Example. Every ring has the stratification with the single idempotent `1`. -/
theorem trivial_idem (i : Fin (trivial A).length) : (trivial A).idem i = 1 :=
  rfl

/-- Value. For the stratification with one stratum, the standardization of a module has the
same underlying group: the standardization functor is the identity up to the isomorphism of the
stratum algebra with the ring. -/
theorem nonempty_standardization_trivial_addEquiv (i : Fin (trivial A).length)
    (Q : ModuleCat.{u} ((trivial A).StratumRing i)) :
    Nonempty (((trivial A).standardization i).obj Q ≃+ Q) :=
  ⟨(trivial A).standardizationAddEquiv i (stratumIdem_trivial A i) Q⟩

end OneStratum

section TriangularTwo

variable (k : Type u) [Field k]

/-- Value. In the upper triangular matrices the ideal of `e₂₂` is the second column. -/
theorem mem_chainIdeal_e₂₂_e₁₁_one_iff (x : TriangularTwo k) :
    x ∈ chainIdeal ![e₂₂ k, e₁₁ k] 1 ↔ x.a = 0 :=
  mem_chainIdeal_one_iff k x

/-- Example. The upper triangular matrices over the rationals, stratified by `e₂₂`, then
`e₁₁`. -/
noncomputable def triangularTwoRat : StandardStratification (TriangularTwo ℚ) :=
  stratification ℚ

-- inhabitant: StandardStratification triangularTwoRat

/-- Example. The upper triangular matrices are standardly stratified by `e₂₂`, then `e₁₁`. -/
theorem exists_stratification_e₂₂_e₁₁ :
    ∃ S : StandardStratification (TriangularTwo k), ∃ h : S.length = 2,
      ∀ i, S.idem i = ![e₂₂ k, e₁₁ k] (Fin.cast h i) :=
  ⟨stratification k, rfl, fun _ => rfl⟩

/-- Example. The upper triangular matrices are standardly stratified by `e₁₁`, then `e₂₂`, as
well: the second layer is the quotient by the first row, projective over that quotient and not
over the algebra. -/
theorem exists_stratification_e₁₁_e₂₂ :
    ∃ S : StandardStratification (TriangularTwo k), ∃ h : S.length = 2,
      ∀ i, S.idem i = ![e₁₁ k, e₂₂ k] (Fin.cast h i) :=
  ⟨stratificationOpposite k, rfl, fun _ => rfl⟩

/-- Value. In the upper triangular matrices the ideal of `e₁₁` is the first row. -/
theorem mem_chainIdeal_e₁₁_e₂₂_one_iff (x : TriangularTwo k) :
    x ∈ chainIdeal ![e₁₁ k, e₂₂ k] 1 ↔ x.c = 0 :=
  mem_chainIdeal_opposite_one_iff k x

/-- Non-example. The idempotent `e₂₂` alone is no standard stratification of the upper
triangular matrices: its ideal, the second column, is not the algebra. -/
theorem not_exists_stratification_e₂₂ :
    ¬ ∃ S : StandardStratification (TriangularTwo k),
      S.length = 1 ∧ ∀ i, S.idem i = e₂₂ k := by
  rintro ⟨S, -, hS⟩
  have h1 : (1 : TriangularTwo k) ∈ chainIdeal S.idem S.length := by
    rw [S.chainIdeal_length]; trivial
  have h2 : chainIdeal S.idem S.length ≤ (TwoSidedIdeal.ker (fstHom k).toRingHom).asIdeal := by
    refine TwoSidedIdeal.asIdeal.monotone (TwoSidedIdeal.span_le.2 ?_)
    rintro _ ⟨j, -, rfl⟩
    rw [hS j]
    exact (TwoSidedIdeal.mem_ker _).2 rfl
  exact one_ne_zero ((TwoSidedIdeal.mem_ker _).1 (TwoSidedIdeal.mem_asIdeal.1 (h2 h1)))

/-- Value. For the chain `e₂₂, e₁₁` the bimodule `(A / J₀) ē₀` of the first stratum is the second
column. -/
theorem nonempty_standardBimodule_stratumZero_equiv :
    Nonempty ((stratification k).standardBimodule (stratumZero k) ≃ₗ[TriangularTwo k] colTwo k) :=
  ⟨standardBimoduleZeroEquiv k⟩

/-- Value. For the chain `e₂₂, e₁₁` the bimodule of the second stratum is not zero, and a matrix
acts on it through its entry `(1, 1)`. -/
theorem smul_standardBimodule_stratumOne' :
    Nontrivial ((stratification k).standardBimodule (stratumOne k)) ∧
      ∀ (x : TriangularTwo k) (l : (stratification k).standardBimodule (stratumOne k)),
        x • l = x.a • l :=
  ⟨nontrivial_standardBimodule_stratumOne k, smul_standardBimodule_stratumOne k⟩

/-- Value. For the chain `e₁₁, e₂₂` the bimodule `(A / J₀) ē₀` of the first stratum is the first
column. -/
theorem nonempty_standardBimodule_oppositeZero_equiv :
    Nonempty ((stratificationOpposite k).standardBimodule (oppositeZero k) ≃ₗ[TriangularTwo k]
      colOne k) :=
  ⟨standardBimoduleOppositeZeroEquiv k⟩

/-- Value. For the chain `e₁₁, e₂₂` the bimodule `(A / J₁) ē₁` of the second stratum is not zero,
and a matrix acts on it through its entry `(2, 2)`: it is the quotient of the algebra by the first
row `J₁`, of dimension one, and not the left ideal `A e₂₂`, the second column. -/
theorem smul_standardBimodule_oppositeOne' :
    Nontrivial ((stratificationOpposite k).standardBimodule (oppositeOne k)) ∧
      ∀ (x : TriangularTwo k) (l : (stratificationOpposite k).standardBimodule (oppositeOne k)),
        x • l = x.c • l :=
  smul_standardBimodule_oppositeOne k

end TriangularTwo

section Torsion

/-- Non-example. The triangular ring of the matrices `[[a, b], [0, c]]` with `a` an integer and
`b`, `c` integers modulo `2` has no standard stratification that begins with `e₁₁`: the ideal of
`e₁₁`, the first row, is not a projective module. -/
theorem not_exists_stratification_triangularTorsion :
    ¬ ∃ S : StandardStratification TriangularTorsion, ∃ h : 0 < S.length,
      S.idem ⟨0, h⟩ = TriangularTorsion.e₁₁ :=
  TriangularTorsion.not_exists_stratification

/-- The chain of `e₁₁`, `e₂₂` in the triangular ring with torsion does reach the ring: only the
projectivity of the first layer fails. -/
theorem chainIdeal_triangularTorsion_two :
    chainIdeal ![TriangularTorsion.e₁₁, TriangularTorsion.e₂₂] 2 = ⊤ :=
  TriangularTorsion.chainIdeal_two

end Torsion

section Dual

variable {k : Type*} [Field k]

/-- Property. The action on the twisted dual: `(a • f) m = f (ψ a • m)`. -/
theorem twistedDual_smul_apply {A : Type*} [Ring A] [Algebra k A] (ψ : A ≃ₐ[k] Aᵐᵒᵖ)
    {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] (a : A)
    (f : Module.TwistedDual ψ M) (m : M) :
    (show Module.Dual k M from a • f) m = (show Module.Dual k M from f) ((ψ a).unop • m) :=
  rfl

/-- Value. For the transposition of the upper triangular matrices along the anti-diagonal, the
dual of a module on which every matrix acts through its entry `(1, 1)` is a module on which
every matrix acts through its entry `(2, 2)`. -/
theorem smul_twistedDual_flip {M : Type*} [AddCommGroup M] [Module k M]
    [Module (TriangularTwo k) M] [IsScalarTower k (TriangularTwo k) M]
    (hM : ∀ (x : TriangularTwo k) (m : M), x • m = x.a • m) (x : TriangularTwo k)
    (f : Module.TwistedDual (flip k) M) : x • f = x.c • f :=
  smul_twistedDual_of_smul_eq_a k hM x f

/-- Value. The second column of the upper triangular matrices is isomorphic to its dual. -/
theorem nonempty_twistedDual_colTwo_equiv :
    Nonempty (Module.TwistedDual (flip k) (colTwo k) ≃ₗ[TriangularTwo k] colTwo k) :=
  ⟨twistedDualColTwoEquiv k⟩

/-- Property. Isomorphic modules have isomorphic duals. -/
theorem nonempty_twistedDual_equiv {A : Type*} [Ring A] [Algebra k A] (ψ : A ≃ₐ[k] Aᵐᵒᵖ)
    {M M' : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [AddCommGroup M'] [Module k M'] [Module A M'] [IsScalarTower k A M'] (e : M ≃ₗ[A] M') :
    Nonempty (Module.TwistedDual ψ M ≃ₗ[A] Module.TwistedDual ψ M') :=
  ⟨Module.TwistedDual.congr ψ e⟩

end Dual

end BasicSanity

end StandardStratification
