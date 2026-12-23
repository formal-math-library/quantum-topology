import Canon.Quantum.FockSpace
import Canon.Quantum.FermionFock.Sanity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Data.Sum.Order
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Tests for the fermionic Fock space

It is the exterior algebra of the modes, creation being exterior multiplication; it has one state
for each set of modes, `n.choose k` of them with `k` particles, so a mode holds at most one fermion;
the vacuum is cyclic for the creation operators and is the only vector that all annihilation
operators kill; the canonical anticommutation relations hold on each of its vectors with the
coefficient one, so they hold for no rescaled annihilation operator and these operators have norm
one; they act irreducibly, a mode's operators carrying the Jordan–Wigner string of the modes before
it; the inner product of two products of creation operators is the determinant of the inner
products of their modes, and the increasing products give an orthonormal basis; over two sets of
modes in succession it is the tensor product of the two spaces, the later modes carrying the parity
of the earlier ones.
-/

namespace Quantum.FockSpaceTest
open Fermion FermionFockTest
open scoped InnerProductSpace

variable {M : Type*} [Fintype M] [LinearOrder M]

omit [LinearOrder M] in
/-- There is one state for each set of modes: `2 ^ |M|` in all. -/
theorem finrank_fockSpace : Module.finrank ℂ (FockSpace M) = 2 ^ Fintype.card M := by
  simp [FockSpace]

/-- Three modes have eight states, as many as three two-level systems. -/
theorem finrank_three : Module.finrank ℂ (FockSpace (Fin 3)) = 8 := by
  simp [FockSpace]

/-- Without modes the space is not zero: it is spanned by the vacuum. -/
theorem not_subsingleton_empty : ¬ Subsingleton (FockSpace (Fin 0)) := fun h => by
  have h' := congrArg (fun v : FockSpace (Fin 0) => v ∅)
    (h.elim (EuclideanSpace.single ∅ 1) 0)
  simp at h'

/-- The state with exactly the modes of `S` occupied. -/
noncomputable def occupied (S : Finset M) : FockSpace M := EuclideanSpace.single S 1

/-- The state without particles. -/
noncomputable def vacuum : FockSpace M := occupied ∅

/-- Operators agreeing on the basis are equal. -/
theorem linearMap_ext {E : Type*} [AddCommGroup E] [Module ℂ E] {A B : FockSpace M →ₗ[ℂ] E}
    (h : ∀ S, A (EuclideanSpace.single S 1) = B (EuclideanSpace.single S 1)) : A = B :=
  (EuclideanSpace.basisFun (Finset M) ℂ).toBasis.ext fun S => by simpa using h S

/-- A creation operator of a combination of modes. -/
noncomputable def creation : (M → ℂ) →ₗ[ℂ] Module.End ℂ (FockSpace M) :=
  Fintype.linearCombination ℂ fun i => (star (annihilation i)).toLinearMap

/-- The creation of a combination of modes is the combination of the creations. -/
theorem creation_apply (v : M → ℂ) (x : FockSpace M) :
    creation v x = ∑ i, v i • star (annihilation i) x := by
  simp [creation, Fintype.linearCombination_apply]

/-- Creation operators anticommute on vectors. -/
theorem creation_anticomm (i j : M) (x : FockSpace M) :
    star (annihilation i) (star (annihilation j) x) +
      star (annihilation j) (star (annihilation i) x) = 0 := by
  have h := congrArg ContinuousLinearMap.adjoint (anticomm j i)
  rw [map_add, map_zero, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp] at h
  simpa [ContinuousLinearMap.star_eq_adjoint] using
    congrArg (fun A : FockSpace M →L[ℂ] FockSpace M => A x) h

/-- Creation of the same combination twice gives zero: the exclusion principle. -/
theorem creation_sq (v : M → ℂ) : creation v * creation v = 0 := by
  refine LinearMap.ext fun x => ?_
  have h : creation v (creation v x) + creation v (creation v x) = 0 := by
    simp only [creation_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
    nth_rewrite 2 [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [mul_comm (v j) (v i), ← smul_add, creation_anticomm, smul_zero]
  simpa [← two_smul ℂ (creation v (creation v x))] using h

/-- The exterior algebra acting on the vacuum by creation operators. -/
noncomputable def ofExterior : ExteriorAlgebra ℂ (M → ℂ) →ₗ[ℂ] FockSpace M :=
  LinearMap.applyₗ (EuclideanSpace.single ∅ 1 : FockSpace M) ∘ₗ
    (ExteriorAlgebra.lift ℂ ⟨creation, creation_sq⟩).toLinearMap

/-- Exterior multiplication by a vector is its creation operator. -/
theorem ofExterior_ι_mul (v : M → ℂ) (x : ExteriorAlgebra ℂ (M → ℂ)) :
    ofExterior (ExteriorAlgebra.ι ℂ v * x) = creation v (ofExterior x) := by
  simp [ofExterior]

/-- The vacuum is cyclic for the creation operators. -/
theorem ofExterior_surjective : Function.Surjective (ofExterior (M := M)) := by
  have hmem : ∀ S : Finset M,
      (EuclideanSpace.single S 1 : FockSpace M) ∈ LinearMap.range (ofExterior (M := M)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, by simp [ofExterior]⟩
    | @insert i S hi ih =>
      obtain ⟨x, hx⟩ := ih
      have h : creation (Pi.single i 1) (EuclideanSpace.single S 1 : FockSpace M) =
          (-1 : ℂ) ^ (S.filter (· < i)).card • EuclideanSpace.single (insert i S) 1 := by
        rw [creation_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj])
          (fun h => absurd (Finset.mem_univ i) h)]
        simp [star_annihilation_single, hi]
      refine ⟨(-1 : ℂ) ^ (S.filter (· < i)).card • (ExteriorAlgebra.ι ℂ (Pi.single i 1) * x), ?_⟩
      rw [map_smul, ofExterior_ι_mul, hx, h, smul_smul, ← pow_add,
        Even.neg_one_pow (Even.add_self _), one_smul]
  intro y
  rw [← (EuclideanSpace.basisFun (Finset M) ℂ).sum_repr y, ← LinearMap.mem_range]
  exact Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ (by simpa using hmem S)

/-- It is the exterior algebra of the modes, with creation as exterior multiplication. -/
theorem exteriorAlgebra_equiv :
    ∃ e : ExteriorAlgebra ℂ (M → ℂ) ≃ₗ[ℂ] FockSpace M,
      e 1 = EuclideanSpace.single ∅ 1 ∧
        ∀ i x, e (ExteriorAlgebra.ι ℂ (Pi.single i 1) * x) = star (annihilation i) (e x) := by
  have : Module.Finite ℂ (ExteriorAlgebra ℂ (M → ℂ)) :=
    .of_basis (Pi.basisFun ℂ M).ExteriorAlgebra
  have hr : Module.finrank ℂ (ExteriorAlgebra ℂ (M → ℂ)) = Module.finrank ℂ (FockSpace M) := by
    rw [Module.finrank_eq_card_basis (Pi.basisFun ℂ M).ExteriorAlgebra, finrank_fockSpace]
    simp
  have hinj : Function.Injective (ofExterior (M := M)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).2 ofExterior_surjective
  refine ⟨LinearEquiv.ofBijective _ ⟨hinj, ofExterior_surjective⟩, by simp [ofExterior],
    fun i x => ?_⟩
  show ofExterior (ExteriorAlgebra.ι ℂ (Pi.single i 1) * x) = star (annihilation i) (ofExterior x)
  rw [ofExterior_ι_mul, creation_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

/-- The states with `k` particles. -/
noncomputable def sector (k : ℕ) : Submodule ℂ (FockSpace M) :=
  Module.End.eigenspace (charge (Finset.univ : Finset M) : FockSpace M →ₗ[ℂ] FockSpace M) (k : ℂ)

/-- With `k` particles there are `n.choose k` states. -/
theorem finrank_sector (k : ℕ) :
    Module.finrank ℂ (sector k : Submodule ℂ (FockSpace M)) = (Fintype.card M).choose k := by
  rw [sector]
  classical
  have hd : ∀ (w : FockSpace M) T, charge (Finset.univ : Finset M) w T = (T.card : ℂ) * w T := by
    intro w T
    conv_lhs => rw [← (EuclideanSpace.basisFun (Finset M) ℂ).sum_repr w]
    simp [map_sum, charge_single, Pi.single_apply, mul_comm]
  let e : Module.End.eigenspace
      (charge (Finset.univ : Finset M) : FockSpace M →ₗ[ℂ] FockSpace M) (k : ℂ) ≃ₗ[ℂ]
      ({S : Finset M // S.card = k} → ℂ) :=
    { toFun := fun w S => w.1 S.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨WithLp.toLp 2 fun S => if h : S.card = k then f ⟨S, h⟩ else 0, by
        rw [Module.End.mem_eigenspace_iff]
        refine PiLp.ext fun T => ?_
        by_cases hT : T.card = k <;> simp [hd, hT]⟩
      left_inv := fun w => Subtype.ext (PiLp.ext fun T => by
        by_cases hT : T.card = k
        · simp [hT]
        · have h := congrArg (fun v : FockSpace M => v T) (Module.End.mem_eigenspace_iff.1 w.2)
          simp [hd] at h
          rcases h with h | h
          · exact absurd (by exact_mod_cast h) hT
          · simp [hT, h])
      right_inv := fun f => funext fun S => by simp [S.2] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]
  simp [Fintype.card_finset_len]

/-- The vacuum is, up to a factor, the only state without particles. -/
theorem eq_vacuum (w : FockSpace M) (h : ∀ i, annihilation i w = 0) :
    w = w ∅ • EuclideanSpace.single ∅ 1 := by
  refine PiLp.ext fun T => ?_
  rcases T.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  · have hT : T ≠ ∅ := Finset.ne_empty_of_mem hi
    suffices w T = 0 by simp [this, hT]
    have hinner : ⟪EuclideanSpace.single T (1 : ℂ), (star (annihilation i) * annihilation i) w⟫_ℂ
        = 0 := by simp [mul_apply_eq_comp, h i]
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      star_mul, star_star, numberOp_single, if_pos hi] at hinner
    simpa [EuclideanSpace.inner_single_left] using hinner

/-- The canonical anticommutation relations `{aᵢ, aⱼ*} = δᵢⱼ` and `{aᵢ, aⱼ} = 0` on every
vector of the Fock space. -/
theorem anticomm_mixed (i j : M) (x : FockSpace M) :
    annihilation i (star (annihilation j) x) + star (annihilation j) (annihilation i x) =
        (if i = j then x else 0) ∧
      annihilation i (annihilation j x) + annihilation j (annihilation i x) = 0 := by
  constructor
  · have h := congrArg (fun A : FockSpace M →L[ℂ] FockSpace M => A x) (anticomm_star i j)
    by_cases hij : i = j <;> simpa [mul_apply_eq_comp, hij] using h
  · simpa [mul_apply_eq_comp] using
      congrArg (fun A : FockSpace M →L[ℂ] FockSpace M => A x) (anticomm i j)

/-- A multiple `c • a` of an annihilation operator has anticommutator one with its adjoint on the
vacuum only if `|c| = 1`: the normalisation is that of the relations. -/
theorem rescaled_anticomm_iff (i : M) (c : ℂ) :
    let b : FockSpace M →L[ℂ] FockSpace M := c • annihilation i
    b (star b vacuum) + star b (b vacuum) = vacuum ↔ ‖c‖ = 1 := by
  intro b
  have h : b (star b vacuum) + star b (b vacuum) =
      ((‖c‖ ^ 2 : ℝ) : ℂ) • (vacuum : FockSpace M) := by
    have hb : ∀ x, b x = c • annihilation i x := fun _ => rfl
    have hb' : ∀ x, star b x = starRingEnd ℂ c • star (annihilation i) x := by
      intro x
      simp [b, ContinuousLinearMap.star_eq_adjoint]
    rw [hb, hb', hb vacuum, hb', map_smul, map_smul, smul_smul, smul_smul,
      mul_comm (starRingEnd ℂ c) c, ← smul_add, (anticomm_mixed i i vacuum).1, if_pos rfl,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h]
  constructor
  · intro hv
    have h1 := congrArg (fun v : FockSpace M => v ∅) hv
    simp [vacuum, occupied] at h1
    refine h1.resolve_right fun hn => ?_
    have h2 := congrArg Complex.re hn
    simp at h2
    linarith [norm_nonneg c]
  · intro hc; simp [hc]

/-- One mode: annihilation takes the occupied state to the vacuum and creation the vacuum to the
occupied state, both with coefficient one, and each kills the other state. -/
theorem one_mode :
    annihilation (0 : Fin 1) (occupied {0}) = vacuum ∧ annihilation (0 : Fin 1) vacuum = 0 ∧
      star (annihilation (0 : Fin 1)) vacuum = occupied {0} ∧
      star (annihilation (0 : Fin 1)) (occupied {0}) = 0 := by
  simp [vacuum, occupied, annihilation_single, star_annihilation_single]

/-- Two modes: exchanging the two creations changes the sign. -/
theorem two_modes :
    star (annihilation (0 : Fin 2)) (star (annihilation 1) vacuum) = occupied {0, 1} ∧
      star (annihilation (1 : Fin 2)) (star (annihilation 0) vacuum) = -occupied {0, 1} := by
  constructor <;>
    simp [vacuum, occupied, star_annihilation_single, Finset.pair_comm, Finset.filter_singleton]

/-- Emptying and filling a mode split a vector into orthogonal parts of the same total norm. -/
theorem norm_sq_add_norm_sq (i : M) (x : FockSpace M) :
    ‖annihilation i x‖ ^ 2 + ‖star (annihilation i) x‖ ^ 2 = ‖x‖ ^ 2 := by
  have e : ∀ y : FockSpace M, (‖y‖ : ℂ) ^ 2 = ⟪y, y⟫_ℂ := fun y =>
    (inner_self_eq_norm_sq_to_K y).symm
  suffices (‖annihilation i x‖ : ℂ) ^ 2 + (‖star (annihilation i) x‖ : ℂ) ^ 2 = (‖x‖ : ℂ) ^ 2 by
    exact_mod_cast this
  simp only [e, ContinuousLinearMap.star_eq_adjoint]
  rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left,
    ← inner_add_right, ← ContinuousLinearMap.star_eq_adjoint, add_comm,
    (anticomm_mixed i i x).1, if_pos rfl]

/-- An annihilation operator has norm one. -/
theorem norm_annihilation (i : M) : ‖(annihilation i : FockSpace M →L[ℂ] FockSpace M)‖ = 1 ∧
    ∀ x : FockSpace M, ‖annihilation i x‖ ≤ ‖x‖ := by
  have hle : ∀ x : FockSpace M, ‖annihilation i x‖ ≤ ‖x‖ := fun x =>
    pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1
      (norm_sq_add_norm_sq i x ▸ le_add_of_nonneg_right (sq_nonneg _))
  refine ⟨le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simpa using hle x) ?_, hle⟩
  simpa [occupied, annihilation_single, Finset.filter_singleton] using
    (annihilation i).le_opNorm (occupied {i})

/-- The Jordan–Wigner form: emptying a mode multiplies by the product over the modes before it of
`1 - 2 nⱼ`, which is `-1` for an occupied mode and `1` for an empty one. -/
theorem annihilation_string {i : M} {S : Finset M} (hi : i ∈ S) :
    annihilation i (occupied S) =
      (∏ j ∈ Finset.univ.filter (· < i), (1 - 2 * if j ∈ S then (1 : ℂ) else 0)) •
        occupied (S.erase i) := by
  rw [occupied, occupied, annihilation_single, if_pos hi]
  congr 1
  rw [Finset.prod_congr rfl (g := fun j => if j ∈ S then (-1 : ℂ) else 1)
      (fun j _ => by split_ifs <;> norm_num), Finset.prod_ite]
  simp only [Finset.prod_const, Finset.filter_filter, one_pow, mul_one]
  congr 2
  ext j
  simp [and_comm]

/-- The product of the creation operators of a set in increasing order takes the vacuum to the
basis vector of the set, with no sign. -/
theorem foldr_creation_vacuum (S : Finset M) :
    (S.sort (· ≤ ·)).foldr (fun i x => star (annihilation i) x) (vacuum : FockSpace M) =
      occupied S := by
  rw [vacuum, occupied, occupied]
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert a S ha ih =>
    have ha' : a ∉ S := fun h => lt_irrefl a (ha a h)
    rw [Finset.sort_insert (· ≤ ·) (fun b hb => (ha b hb).le) ha', List.foldr_cons, ih,
      star_annihilation_single, if_neg ha', Finset.filter_false_of_mem fun b hb =>
        lt_asymm (ha b hb)]
    simp

/-- The basis of sets of modes is orthonormal. -/
theorem inner_single (S T : Finset M) :
    ⟪occupied S, occupied T⟫_ℂ = if S = T then 1 else 0 := by
  simp [occupied, EuclideanSpace.inner_single_left]

/-- The operators of all modes act irreducibly: only scalars commute with them. -/
theorem commutant_eq_scalar (A : FockSpace M →ₗ[ℂ] FockSpace M)
    (h : ∀ i x, A (annihilation i x) = annihilation i (A x))
    (h' : ∀ i x, A (star (annihilation i) x) = star (annihilation i) (A x)) :
    ∃ c : ℂ, A = c • LinearMap.id := by
  refine ⟨A vacuum ∅, linearMap_ext fun S => ?_⟩
  have hv : A vacuum = A vacuum ∅ • vacuum := eq_vacuum (A vacuum) fun i => by
    rw [← h, vacuum, occupied, annihilation_single]; simp
  show A (occupied S) = A vacuum ∅ • occupied S
  induction S using Finset.induction_on_min with
  | empty => exact hv
  | insert a S ha ih =>
    have ha' : a ∉ S := fun h => lt_irrefl a (ha a h)
    have e : star (annihilation a) (occupied S) = occupied (insert a S) := by
      rw [occupied, occupied, star_annihilation_single, if_neg ha',
        Finset.filter_false_of_mem fun b hb => lt_asymm (ha b hb)]
      simp
    rw [← e, h', ih, map_smul]

/-- The annihilation operator of a combination of modes, conjugate-linear in it. -/
noncomputable def annihilationOf (u : M → ℂ) : FockSpace M →ₗ[ℂ] FockSpace M :=
  ∑ i, starRingEnd ℂ (u i) • (annihilation i).toLinearMap

/-- The annihilation of a combination is the combination of the annihilations. -/
theorem annihilationOf_apply (u : M → ℂ) (x : FockSpace M) :
    annihilationOf u x = ∑ i, starRingEnd ℂ (u i) • annihilation i x := by
  simp [annihilationOf]

/-- Annihilation of a combination is the adjoint of its creation. -/
theorem inner_creation_left (u : M → ℂ) (x y : FockSpace M) :
    ⟪creation u x, y⟫_ℂ = ⟪x, annihilationOf u y⟫_ℂ := by
  simp [creation_apply, annihilationOf_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- The relations for combinations: `a(u) a*(v) + a*(v) a(u) = ⟨u, v⟩`. -/
theorem anticomm_combination (u v : M → ℂ) (x : FockSpace M) :
    annihilationOf u (creation v x) + creation v (annihilationOf u x) =
      (∑ i, starRingEnd ℂ (u i) * v i) • x := by
  simp only [annihilationOf_apply, creation_apply, map_sum, map_smul, Finset.smul_sum, smul_smul,
    Finset.sum_smul]
  nth_rewrite 2 [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
  · rw [mul_comm (v i), ← smul_add, (anticomm_mixed i i x).1, if_pos rfl]
  · intro j _ hj
    rw [mul_comm (v i), ← smul_add, (anticomm_mixed j i x).1, if_neg hj, smul_zero]
  · simp

/-- The product state `a*(v₀) ⋯ a*(vₖ₋₁)` on the vacuum. -/
noncomputable def wedge {k : ℕ} (v : Fin k → M → ℂ) : FockSpace M :=
  (List.ofFn v).foldr (fun u x => creation u x) vacuum

/-- The first factor of a product state is created last. -/
theorem wedge_succ {k : ℕ} (v : Fin (k + 1) → M → ℂ) :
    wedge v = creation (v 0) (wedge fun a => v a.succ) := by
  simp [wedge, List.ofFn_succ]

/-- Annihilation expands a product state with alternating signs. -/
theorem annihilationOf_wedge (u : M → ℂ) {k : ℕ} (w : Fin (k + 1) → M → ℂ) :
    annihilationOf u (wedge w) = ∑ b : Fin (k + 1),
      ((-1 : ℂ) ^ (b : ℕ) * ∑ i, starRingEnd ℂ (u i) * w b i) • wedge (w ∘ b.succAbove) := by
  induction k with
  | zero =>
    have h := anticomm_combination u (w 0) vacuum
    have h0 : annihilationOf u (vacuum : FockSpace M) = 0 := by
      simp [annihilationOf_apply, vacuum, occupied, annihilation_single]
    rw [h0, map_zero, add_zero] at h
    rw [wedge_succ]
    simpa [wedge] using h
  | succ k ih =>
    rw [wedge_succ, eq_sub_of_add_eq (anticomm_combination u (w 0) _), ih, map_sum,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    conv_rhs => rw [Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) (by simp [Function.comp_def]) (Finset.sum_congr rfl fun b _ => ?_)
    rw [map_smul, wedge_succ (w ∘ b.succ.succAbove), ← neg_smul]
    simp [Function.comp_def, pow_succ]

/-- The inner product of two product states is the determinant of the inner products of their
modes: the exterior algebra of `ℓ²(M)` as a Hilbert space. -/
theorem inner_wedge {k : ℕ} (v w : Fin k → M → ℂ) :
    ⟪wedge v, wedge w⟫_ℂ = (Matrix.of fun a b => ∑ i, starRingEnd ℂ (v a i) * w b i).det := by
  induction k with
  | zero => simp [wedge, vacuum, occupied]
  | succ k ih =>
    rw [wedge_succ v, inner_creation_left, annihilationOf_wedge, inner_sum,
      Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [inner_smul_right, ih]
    rfl

/-- An exterior product of modes goes to their product state, so it has the inner products of an
exterior power of `ℓ²(M)`. -/
theorem inner_exterior {k : ℕ} (v w : Fin k → M → ℂ) :
    ⟪ofExterior (ExteriorAlgebra.ιMulti ℂ k v), ofExterior (ExteriorAlgebra.ιMulti ℂ k w)⟫_ℂ =
      (Matrix.of fun a b => ∑ i, starRingEnd ℂ (v a i) * w b i).det := by
  have h : ∀ {k} (v : Fin k → M → ℂ), ofExterior (ExteriorAlgebra.ιMulti ℂ k v) = wedge v := by
    intro k v
    induction k with
    | zero => simp [ofExterior, wedge, vacuum, occupied]
    | succ k ih =>
      rw [ExteriorAlgebra.ιMulti_succ_apply, ofExterior_ι_mul, ih, wedge_succ]
      rfl
  rw [h, h, inner_wedge]

/-- The norm is the Hilbert one: the equal superposition of the two states of one mode has norm
`√2`. -/
theorem norm_uniform :
    dist (0 : FockSpace (Fin 1)) (WithLp.toLp _ fun _ => 1) ^ 2 = 2 := by
  simp [dist_eq_norm, EuclideanSpace.norm_sq_eq]

section Factorisation
open scoped TensorProduct

variable {N : Type*} [Fintype N] [LinearOrder N]

/-- A set of modes of `M` followed by `N`: one set from each part. -/
def join : Finset M × Finset N ≃ Finset (M ⊕ₗ N) :=
  Finset.sumEquiv.symm.toEquiv.trans toLex.finsetCongr

omit [Fintype M] [Fintype N] [LinearOrder M] [LinearOrder N] in
/-- The modes of a joined set are the modes of its parts. -/
theorem mem_join (S : Finset M) (T : Finset N) :
    (∀ i, toLex (Sum.inl i) ∈ join (S, T) ↔ i ∈ S) ∧
      (∀ j, toLex (Sum.inr j) ∈ join (S, T) ↔ j ∈ T) := by
  constructor <;> intro i <;> simp [join]

omit [Fintype M] [Fintype N] in
/-- Before an earlier mode only earlier modes count. -/
theorem count_inl (S : Finset M) (T : Finset N) (i : M) :
    ((join (S, T)).filter (· < toLex (Sum.inl i))).card = (S.filter (· < i)).card := by
  rw [show (join (S, T)).filter (· < toLex (Sum.inl i)) = join (S.filter (· < i), ∅) from ?_]
  · simp [join]
  · ext x
    obtain ⟨x | x, rfl⟩ := toLex.surjective x <;> simp [(mem_join _ _).1, (mem_join _ _).2]

omit [Fintype M] [Fintype N] in
/-- Before a later mode every earlier occupied mode counts. -/
theorem count_inr (S : Finset M) (T : Finset N) (j : N) :
    ((join (S, T)).filter (· < toLex (Sum.inr j))).card =
      S.card + (T.filter (· < j)).card := by
  rw [show (join (S, T)).filter (· < toLex (Sum.inr j)) = join (S, T.filter (· < j)) from ?_]
  · simp [join]
  · ext x
    obtain ⟨x | x, rfl⟩ := toLex.surjective x <;> simp [(mem_join _ _).1, (mem_join _ _).2]

/-- Some isometry takes a joined basis vector to the product of the basis vectors of its parts. -/
theorem exists_isometry :
    ∃ e : FockSpace (M ⊕ₗ N) ≃ₗᵢ[ℂ] FockSpace M ⊗[ℂ] FockSpace N,
      ∀ S T, e (EuclideanSpace.single (join (S, T)) 1) =
          EuclideanSpace.single S 1 ⊗ₜ EuclideanSpace.single T 1 :=
  ⟨(EuclideanSpace.basisFun (Finset (M ⊕ₗ N)) ℂ).equiv
    ((EuclideanSpace.basisFun (Finset M) ℂ).tensorProduct (EuclideanSpace.basisFun (Finset N) ℂ))
    join.symm, fun S T => by
    simpa using OrthonormalBasis.equiv_apply_basis
      (EuclideanSpace.basisFun (Finset (M ⊕ₗ N)) ℂ)
      ((EuclideanSpace.basisFun (Finset M) ℂ).tensorProduct (EuclideanSpace.basisFun (Finset N) ℂ))
      join.symm (join (S, T))⟩

/-- The Fock space of two sets of modes, one after the other, is the tensor product of theirs: an
operator of an earlier mode acts on the first factor, one of a later mode on the second, times the
parity of the first. -/
theorem exists_factorisation :
    ∃ e : FockSpace (M ⊕ₗ N) ≃ₗᵢ[ℂ] FockSpace M ⊗[ℂ] FockSpace N,
      (∀ S T, e (EuclideanSpace.single (join (S, T)) 1) =
          EuclideanSpace.single S 1 ⊗ₜ EuclideanSpace.single T 1) ∧
      (∀ i x, e (annihilation (toLex (Sum.inl i)) x) =
          TensorProduct.map (annihilation i).toLinearMap LinearMap.id (e x)) ∧
      (∀ j x, e (annihilation (toLex (Sum.inr j)) x) =
          TensorProduct.map (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (Matrix.diagonal fun S : Finset M => ((-1 : ℂ) ^ S.card))).toLinearMap
            (annihilation j).toLinearMap (e x)) := by
  obtain ⟨e, he⟩ := exists_isometry (M := M) (N := N)
  let E := e.toLinearEquiv.toLinearMap
  refine ⟨e, he, fun i x => ?_, fun j x => ?_⟩
  on_goal 1 =>
    refine LinearMap.congr_fun (?_ : E ∘ₗ (annihilation (toLex (Sum.inl i))).toLinearMap =
      TensorProduct.map (annihilation i).toLinearMap LinearMap.id ∘ₗ E) x
    refine linearMap_ext fun R => ?_
  on_goal 2 =>
    refine LinearMap.congr_fun (?_ : E ∘ₗ (annihilation (toLex (Sum.inr j))).toLinearMap =
      TensorProduct.map (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (Matrix.diagonal fun S : Finset M => ((-1 : ℂ) ^ S.card))).toLinearMap
        (annihilation j).toLinearMap ∘ₗ E) x
    refine linearMap_ext fun R => ?_
  · obtain ⟨⟨S, T⟩, rfl⟩ := join.surjective R
    have hj : (join (S, T)).erase (toLex (Sum.inl i)) = join (S.erase i, T) := by
      ext x
      obtain ⟨x | x, rfl⟩ := toLex.surjective x <;> simp [(mem_join _ _).1, (mem_join _ _).2]
    show e (annihilation (toLex (Sum.inl i)) (EuclideanSpace.single (join (S, T)) 1)) =
      TensorProduct.map (annihilation i).toLinearMap LinearMap.id
        (e (EuclideanSpace.single (join (S, T)) 1))
    rw [he S T, TensorProduct.map_tmul, ContinuousLinearMap.coe_coe, LinearMap.id_apply]
    erw [annihilation_single, annihilation_single]
    simp only [(mem_join _ _).1, count_inl]
    split_ifs
    · erw [map_smul, hj, he]; rw [TensorProduct.smul_tmul']
    · simp
  · obtain ⟨⟨S, T⟩, rfl⟩ := join.surjective R
    have hj : (join (S, T)).erase (toLex (Sum.inr j)) = join (S, T.erase j) := by
      ext x
      obtain ⟨x | x, rfl⟩ := toLex.surjective x <;> simp [(mem_join _ _).1, (mem_join _ _).2]
    have hP : Matrix.toEuclideanCLM (𝕜 := ℂ)
        (Matrix.diagonal fun S : Finset M => ((-1 : ℂ) ^ S.card)) (EuclideanSpace.single S 1) =
        (-1 : ℂ) ^ S.card • EuclideanSpace.single S 1 := by
      ext U
      by_cases hU : U = S <;> simp [Matrix.mulVec, dotProduct, Matrix.diagonal, hU,
        PiLp.single_apply]
    show e (annihilation (toLex (Sum.inr j)) (EuclideanSpace.single (join (S, T)) 1)) =
      TensorProduct.map (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (Matrix.diagonal fun S : Finset M => ((-1 : ℂ) ^ S.card))).toLinearMap
        (annihilation j).toLinearMap (e (EuclideanSpace.single (join (S, T)) 1))
    rw [he S T, TensorProduct.map_tmul, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.coe_coe, hP]
    erw [annihilation_single, annihilation_single]
    simp only [(mem_join _ _).2, count_inr]
    split_ifs
    · erw [map_smul, hj, he]; simp [TensorProduct.smul_tmul', pow_add, smul_smul, mul_comm]
    · simp

end Factorisation

end Quantum.FockSpaceTest
