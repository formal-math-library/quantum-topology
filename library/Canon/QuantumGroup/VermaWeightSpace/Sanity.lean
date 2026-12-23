/-
Tests of the weight subspaces of a Verma module of a quantum group.
-/
import Canon.QuantumGroup.VermaWeightSpace
import Canon.Lemmas.QuantumGroup.VermaWeightSpace

/-!
# Tests of the weight space decomposition of a Verma module

* In general: the vector `f^n η` lies in the weight subspace of `μ` exactly when
  `λ - ∑ r, n r • γ_r = μ`; the Verma module is the internal direct sum of its weight subspaces;
  the weight subspace of `μ` is the space of the vectors on which every `K_ν` acts by
  `q ^ (ν | μ)`, so that it does not depend on the reduced word; it is finite-dimensional; the
  generators `F_i`, `E_i` lower and raise the weight by the simple root `α_i`; the weight subspace
  of `λ` is the line of `η`; the subspace is spanned by the PBW vectors of the given weight;
  the weights are those by which the diagonal part of the R-matrix is formed.
* In type `A₁`: the weight subspace of `λ - 2 a` is the line of `F^a η`, and the weight subspaces
  of `λ + 2` and of `λ - 1` are zero.
* In type `A₂`, for the word `[0, 1, 0]`: the weight subspace of `λ - α_0 - α_1` is the plane
  of the two vectors `f^n η` of exponents `(0, 1, 0)` and `(1, 0, 1)`.
* In type `B₂`, where the Cartan matrix is not symmetric, for the word `[0, 1, 0, 1]`: the weight
  subspace of `λ - α_1`, with `α_1 = -2 ϖ_0 + 2 ϖ_1` the long simple root, is a line, and that of
  `λ + ϖ_0 - 2 ϖ_1`, which the transposed Cartan matrix would give, is zero.
* Over the source's field `ℚ(v)`, at `q = v`: the decomposition, and the subspaces of type `A₁`.
-/

namespace QuantumGroup

namespace VermaWeightSpaceSanity

open VermaModuleB

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ} (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I} (hw : C.IsLongestWord w) (x : I → ℤ)

/-! ### The vectors of the PBW basis -/

/-- The PBW basis consists of the vectors `f^n η`. -/
theorem pbwBasis_apply (n : Fin w.length → ℕ) :
    pbwBasis hq hw x n =
      Uq.negPBWMonomial k q C w n • vermaVac q (RootDatum.rootLattice C) (C.weight x) :=
  Module.Basis.mk_apply _ _ n

/-- The vector `f^n η` lies in the weight subspace of `μ` exactly when `λ - ∑ r, n r • γ_r` is
`μ`. -/
theorem negPBWMonomial_smul_vermaVac_mem_pbwWeightSpace_iff (n : Fin w.length → ℕ) (μ : I → ℤ) :
    Uq.negPBWMonomial k q C w n • vermaVac q (RootDatum.rootLattice C) (C.weight x) ∈
        pbwWeightSpace hq hw x μ ↔
      x - ∑ r, (n r : ℤ) • C.toWeight ⇑(C.wordRoot w r) = μ := by
  rw [← pbwBasis_apply hq hw x n]
  exact basis_mem_span_image_fiber_iff (pbwBasis hq hw x) (pbwWeight C w x) n μ

/-- The vector `f^n η` lies in the weight subspace of its weight `λ - ∑ r, n r • γ_r`. -/
theorem negPBWMonomial_smul_vermaVac_mem_pbwWeightSpace (n : Fin w.length → ℕ) :
    Uq.negPBWMonomial k q C w n • vermaVac q (RootDatum.rootLattice C) (C.weight x) ∈
      pbwWeightSpace hq hw x (x - ∑ r, (n r : ℤ) • C.toWeight ⇑(C.wordRoot w r)) :=
  (negPBWMonomial_smul_vermaVac_mem_pbwWeightSpace_iff hq hw x n _).mpr rfl

/-- The generator `η` lies in the weight subspace of the highest weight. -/
theorem vermaVac_mem_pbwWeightSpace :
    vermaVac q (RootDatum.rootLattice C) (C.weight x) ∈ pbwWeightSpace hq hw x x := by
  rw [← pbwBasis_zero hq hw x]
  exact (basis_mem_span_image_fiber_iff (pbwBasis hq hw x) (pbwWeight C w x) 0 x).mpr
    (pbwWeight_zero w x)

/-! ### The decomposition -/

/-- The Verma module is the internal direct sum of its weight subspaces. -/
theorem isInternal_pbwWeightSpace : DirectSum.IsInternal (pbwWeightSpace hq hw x) :=
  isInternal_span_image_fiber (pbwBasis hq hw x) (pbwWeight C w x)

/-- The weight subspace of `μ` is the weight space of `μ` for the action of the `K_ν`. -/
theorem pbwWeightSpace_eq_weightSpace (μ : I → ℤ) :
    pbwWeightSpace hq hw x μ =
      weightSpace q (RootDatum.rootLattice C)
        (VermaModuleB q (RootDatum.rootLattice C) (C.weight x)) (C.weight μ) :=
  span_pbwBasis_image_eq_weightSpace hq hw x μ

/-- The weight subspaces do not depend on the longest reduced word. -/
theorem pbwWeightSpace_eq_of_isLongestWord {w' : List I} (hw' : C.IsLongestWord w')
    (μ : I → ℤ) : pbwWeightSpace hq hw x μ = pbwWeightSpace hq hw' x μ := by
  rw [pbwWeightSpace_eq_weightSpace, pbwWeightSpace_eq_weightSpace]

/-- On the weight subspace of `μ` the element `K_i` acts by `q ^ (d_i μ_i)`, which is
`v ^ (α_i, μ)`. -/
theorem K_smul_of_mem_pbwWeightSpace {μ : I → ℤ}
    {y : VermaModuleB q (RootDatum.rootLattice C) (C.weight x)}
    (hy : y ∈ pbwWeightSpace hq hw x μ) (i : I) :
    Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1) • y =
      ((q ^ ((C.d i : ℤ) * μ i) : kˣ) : k) • y := by
  rw [pbwWeightSpace_eq_weightSpace] at hy
  have h := hy (Finsupp.single i 1)
  rw [CartanDatum.weight_single, one_mul] at h
  exact h

/-- The generator `F_i` maps the weight subspace of `μ` into that of `μ - α_i`. -/
theorem F_smul_mem_pbwWeightSpace (i : I) {μ : I → ℤ}
    {y : VermaModuleB q (RootDatum.rootLattice C) (C.weight x)}
    (hy : y ∈ pbwWeightSpace hq hw x μ) :
    Uq.F k q (RootDatum.rootLattice C) i • y ∈ pbwWeightSpace hq hw x (μ - C.simpleRoot i) := by
  rw [pbwWeightSpace_eq_weightSpace] at hy ⊢
  have h := F_smul_mem_weightSpace hy i
  rw [LatticeDatum.rootLattice_pairing, ← CartanDatum.weight_sub] at h
  exact h

/-- The generator `E_i` maps the weight subspace of `μ` into that of `μ + α_i`. -/
theorem E_smul_mem_pbwWeightSpace (i : I) {μ : I → ℤ}
    {y : VermaModuleB q (RootDatum.rootLattice C) (C.weight x)}
    (hy : y ∈ pbwWeightSpace hq hw x μ) :
    Uq.E k q (RootDatum.rootLattice C) i • y ∈ pbwWeightSpace hq hw x (μ + C.simpleRoot i) := by
  rw [pbwWeightSpace_eq_weightSpace] at hy ⊢
  have h := E_smul_mem_weightSpace hy i
  rw [LatticeDatum.rootLattice_pairing, ← CartanDatum.weight_add] at h
  exact h

/-- The weight subspace of the highest weight is the line of the generator `η`. -/
theorem pbwWeightSpace_self :
    pbwWeightSpace hq hw x x =
      Submodule.span k {vermaVac q (RootDatum.rootLattice C) (C.weight x)} := by
  rw [pbwWeightSpace_eq_weightSpace]
  exact Uq.weightSpace_highest_eq_span (CartanDatum.IsLongestWord.isFiniteType C hw) hq
    (K_smul_vermaVac q _ _) (E_smul_vermaVac q _ _) (span_vermaVac q _ _)

/-- The weight subspaces are finite-dimensional. -/
theorem finiteDimensional_pbwWeightSpace (μ : I → ℤ) :
    FiniteDimensional k (pbwWeightSpace hq hw x μ) := by
  rw [pbwWeightSpace_eq_weightSpace]
  exact Uq.finiteDimensional_weightSpace_of_span (CartanDatum.IsLongestWord.isFiniteType C hw) hq
    (K_smul_vermaVac q _ _) (E_smul_vermaVac q _ _) (span_vermaVac q _ _) _

/-- The weights of the vectors `f^n η` are those, `pbwWeight`, by which the diagonal part of the
R-matrix is formed. -/
theorem pbwWeightSpace_eq_span_image_pbwWeight (μ : I → ℤ) :
    pbwWeightSpace hq hw x μ =
      Submodule.span k (pbwBasis hq hw x '' {n | pbwWeight C w x n = μ}) :=
  rfl

/-! ### Type `A₁` -/

section TypeAOne

open CartanDatum

variable (x : Fin 1 → ℤ)

/-- In type `A₁` the weight subspace of `λ - 2 a` is the line of `F^a η`. -/
theorem pbwWeightSpace_typeAOne (a : ℕ) :
    pbwWeightSpace hq isLongestWord_typeA_one x (fun _ => x 0 - 2 * (a : ℤ)) =
      Submodule.span k {Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ a •
        vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)} :=
  typeAOne_span_pbwBasis_image hq x a

/-- In type `A₁` the weight subspace of `λ - 2 a` has dimension `1`. -/
theorem finrank_pbwWeightSpace_typeAOne (a : ℕ) :
    Module.finrank k
      (pbwWeightSpace hq isLongestWord_typeA_one x (fun _ => x 0 - 2 * (a : ℤ))) = 1 := by
  rw [pbwWeightSpace_typeAOne, finrank_span_singleton]
  rw [← typeAOne_pbwBasis hq x fun _ => a]
  exact (pbwBasis hq isLongestWord_typeA_one x).ne_zero _

/-- In type `A₁` the weight subspace of `λ + 2`, a weight above the highest weight, is zero. -/
theorem pbwWeightSpace_typeAOne_add_two :
    pbwWeightSpace hq isLongestWord_typeA_one x (fun _ => x 0 + 2) = ⊥ :=
  typeAOne_span_pbwBasis_image_eq_bot hq x fun a => by omega

/-- In type `A₁` the weight subspace of `λ - 1`, which is not `λ` minus a multiple of the root,
is zero. -/
theorem pbwWeightSpace_typeAOne_sub_one :
    pbwWeightSpace hq isLongestWord_typeA_one x (fun _ => x 0 - 1) = ⊥ :=
  typeAOne_span_pbwBasis_image_eq_bot hq x fun a => by omega

/-- In type `A₁` the vector `F η` does not lie in the weight subspace of the highest weight. -/
theorem F_smul_vermaVac_notMem_pbwWeightSpace_typeAOne :
    Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 •
        vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) ∉
      pbwWeightSpace hq isLongestWord_typeA_one x x := by
  intro h
  have h1 := typeAOne_pbwBasis hq x fun _ => 1
  rw [pow_one] at h1
  rw [← h1] at h
  have h2 := (basis_mem_span_image_fiber_iff (pbwBasis hq isLongestWord_typeA_one x)
    (pbwWeight (typeA 1) [0] x) (fun _ => 1) x).mp h
  rw [typeAOne_pbwWeight] at h2
  have h3 := congrFun h2 0
  simp at h3

end TypeAOne

/-! ### Type `A₂` -/

section TypeATwo

open CartanDatum

variable (x : Fin 2 → ℤ)

/-- In type `A₂`, for the word `[0, 1, 0]` with the roots `α_0`, `α_0 + α_1`, `α_1`: the weight
subspace of `λ - α_0 - α_1` is spanned by the two vectors `f^n η` of exponents `(0, 1, 0)` and
`(1, 0, 1)`. -/
theorem pbwWeightSpace_typeATwo :
    pbwWeightSpace hq isLongestWord_typeA_two x
        (x - (typeA 2).simpleRoot 0 - (typeA 2).simpleRoot 1) =
      Submodule.span k
        {Uq.negPBWMonomial k q (typeA 2) [0, 1, 0] ![0, 1, 0] •
            vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x),
          Uq.negPBWMonomial k q (typeA 2) [0, 1, 0] ![1, 0, 1] •
            vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)} := by
  rw [← pbwBasis_apply hq isLongestWord_typeA_two x, ← pbwBasis_apply hq isLongestWord_typeA_two x]
  exact typeATwo_span_pbwBasis_image hq x

/-- In type `A₂` the weight subspace of `λ - α_0 - α_1` has dimension `2`. -/
theorem finrank_pbwWeightSpace_typeATwo :
    Module.finrank k (pbwWeightSpace hq isLongestWord_typeA_two x
      (x - (typeA 2).simpleRoot 0 - (typeA 2).simpleRoot 1)) = 2 := by
  rw [pbwWeightSpace_typeATwo, ← pbwBasis_apply hq isLongestWord_typeA_two x,
    ← pbwBasis_apply hq isLongestWord_typeA_two x]
  exact typeATwo_finrank_span_pbwBasis_pair hq x

end TypeATwo

/-! ### Type `B₂` -/

section TypeBTwo

open CartanDatum

variable (x : Fin 2 → ℤ)

/-- In type `B₂`, with `α_0` short and `α_1` long, for the word `[0, 1, 0, 1]` with the roots
`α_0`, `2α_0 + α_1`, `α_0 + α_1`, `α_1`: the weight subspace of `λ - α_1`, the weight with
coordinates `(x 0 + 2, x 1 - 2)`, is the line of the vector `f^n η` of exponents
`(0, 0, 0, 1)`. -/
theorem pbwWeightSpace_typeBTwo :
    pbwWeightSpace hq isLongestWord_typeB2 x ![x 0 + 2, x 1 - 2] =
      Submodule.span k
        {Uq.negPBWMonomial k q typeB2 [0, 1, 0, 1] ![0, 0, 0, 1] •
          vermaVac q (RootDatum.rootLattice typeB2) (typeB2.weight x)} := by
  rw [← pbwBasis_apply hq isLongestWord_typeB2 x]
  exact typeBTwo_span_pbwBasis_image hq x

/-- In type `B₂` the weight subspace of the weight with coordinates `(x 0 + 1, x 1 - 2)`, which
is `λ` minus the row, and not the column, of the long simple root in the Cartan matrix, is
zero. -/
theorem pbwWeightSpace_typeBTwo_add_one :
    pbwWeightSpace hq isLongestWord_typeB2 x ![x 0 + 1, x 1 - 2] = ⊥ :=
  typeBTwo_span_pbwBasis_image_eq_bot hq x

end TypeBTwo

/-! ### The source's ground field -/

section RatFunc

open CartanDatum

/-- Over the source's field `ℚ(v)`, at `q = v`, the Verma module is the internal direct sum of
its weight subspaces. -/
theorem isInternal_pbwWeightSpace_ratFunc :
    DirectSum.IsInternal (pbwWeightSpace ratFuncUnit_pow_ne_one hw x) :=
  isInternal_pbwWeightSpace ratFuncUnit_pow_ne_one hw x

/-- Over the source's field `ℚ(v)`, at `q = v`, in type `A₁`: the weight subspace of `λ - 2 a`
is the line of `F^a η`. -/
theorem pbwWeightSpace_ratFunc_typeAOne (x : Fin 1 → ℤ) (a : ℕ) :
    pbwWeightSpace ratFuncUnit_pow_ne_one isLongestWord_typeA_one x
        (fun _ => x 0 - 2 * (a : ℤ)) =
      Submodule.span (RatFunc ℚ)
        {Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
            (RootDatum.rootLattice (typeA 1)) 0 ^ a •
          vermaVac (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)} :=
  pbwWeightSpace_typeAOne ratFuncUnit_pow_ne_one x a

end RatFunc

end VermaWeightSpaceSanity

end QuantumGroup
