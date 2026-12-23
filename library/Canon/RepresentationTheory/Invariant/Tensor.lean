import Canon.LinearAlgebra.TensorProduct.Elementary
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Multilinear.TensorProduct
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Semisimple

open TensorProduct

namespace MultilinearMap

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- `Sym^n`: the multilinear forms `f : Mⁿ → R` that are symmetric in all `n` arguments,
`f (x_{σ 1}, …, x_{σ n}) = f (x₁, …, xₙ)` for every permutation `σ`.
See more: Charles–Marché, *Multicurves and regular functions on the representation variety of a
surface in SU(2)* (charles-marche-multicurves), §6, unnumbered (p. 21, prose).
Catalogue: qt-con-space-of-multilinear-forms-on-a-vector-space. -/
def symmetricForms (n : ℕ) : Submodule R (MultilinearMap R (fun _ : Fin n => M) R) where
  carrier := {f | ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → M), f (v ∘ σ) = f v}
  add_mem' hf hg σ v := by simp only [add_apply, hf σ v, hg σ v]
  zero_mem' σ v := by simp only [zero_apply]
  smul_mem' c f hf σ v := by simp only [smul_apply, hf σ v, smul_eq_mul]

variable {R M} in
/-- `Mult_{n,k}`: the span of the forms
`(x₁, …, xₙ) ↦ P (x_{e 1}, …, x_{e k}) · ω (x_{e (k+1)}, x_{e (k+2)}) ⋯ ω (x_{e (n-1)}, x_{e n})`
with `P ∈ Sym^k`, over all bijections `e` of `{1, …, k} ⊔ {pairs}` with `{1, …, n}`
(equivalently, all permutations `σ`). With `m = (n - k) / 2` pairs such a bijection exists only
when `k ≤ n` and `n ≡ k (mod 2)`; otherwise the span is `⊥`.
The source defines `Mult_{n,k}` only on that range (p. 21), and its Lemma 6.2 (p. 22) sums over
`0 ⩽ k ⩽ n`, `k = n mod 2`. The value `⊥` at the other `(n, k)` is this library's own
extension: there the truncated subtraction `n - k`, or the floor of the division by `2`, gives a
number of pairs for which no bijection exists.
The declaration is wider than the source in its coefficients and in its form. The source takes
`V = ℂ²` (p. 20) with its symplectic form (p. 21); in this declaration `R` may be any
commutative semiring, `M` any module and `ω` any bilinear form, not required to be alternating
or nondegenerate.
See more: Charles–Marché, *Multicurves and regular functions on the representation variety of a
surface in SU(2)*, §6, unnumbered (p. 21, prose).
Catalogue: qt-con-subspace-mult-n-k-of-symmetrized-products-of-a-symmetric-for. -/
def symmetrizedPairingForms (ω : LinearMap.BilinForm R M) (n k : ℕ) :
    Submodule R (MultilinearMap R (fun _ : Fin n => M) R) :=
  Submodule.span R {f | ∃ P ∈ symmetricForms R M k,
    ∃ e : Fin k ⊕ (Σ _ : Fin ((n - k) / 2), Unit ⊕ Unit) ≃ Fin n,
      f = ((TensorProduct.lid R R).toLinearMap.compMultilinearMap (P.domCoprod
        ((MultilinearMap.mkPiAlgebra R (Fin ((n - k) / 2)) R).compMultilinearMap fun _ =>
          (TensorProduct.lift ω).compMultilinearMap
            ((ofSubsingleton R M M () LinearMap.id).domCoprod
              (ofSubsingleton R M M () LinearMap.id)) :
          MultilinearMap R (fun _ : Σ _ : Fin ((n - k) / 2), Unit ⊕ Unit => M) R))).domDomCongr e}

end MultilinearMap

namespace Representation

variable {k G V W : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] (ρ : Representation k G V) (σ : Representation k G W)

/-- The tensor product of invariants `Inv(V) ⊗ Inv(W) → Inv(V ⊗ W)`, `v ⊗ w ↦ v ⊗ w`.
See more: Kuperberg, *Spiders for rank 2 Lie algebras* (kuperberg-spiders), §1, unnumbered (item 1).
Catalogue: qt-con-tensor-product-of-invariants. -/
noncomputable def invariantsTensor :
    ρ.invariants ⊗[k] σ.invariants →ₗ[k] (ρ.tprod σ).invariants :=
  LinearMap.codRestrict _
      (_root_.TensorProduct.map ρ.invariants.subtype σ.invariants.subtype) fun x =>
    (mem_invariants _ _).2 fun g => by
      induction x using _root_.TensorProduct.induction_on with
      | zero => simp only [tprod_apply, map_zero]
      | tmul v w =>
        simp only [tprod_apply, map_tmul, Submodule.subtype_apply, (mem_invariants ρ _).1 v.2 g,
          (mem_invariants σ _).1 w.2 g]
      | add x y hx hy => simp only [map_add, hx, hy]

/-- Contraction of invariants `Inv(V ⊗ (V* ⊗ W)) → Inv(W)`, `v ⊗ f ⊗ w ↦ f(v) w`.
See more: Kuperberg, *Spiders for rank 2 Lie algebras* (kuperberg-spiders), §1, unnumbered (item 3).
Catalogue: qt-con-contraction-of-invariants. -/
noncomputable def invariantsContract :
    (ρ.tprod (ρ.dual.tprod σ)).invariants →ₗ[k] σ.invariants :=
  LinearMap.codRestrict _ ((_root_.TensorProduct.lid k W).toLinearMap ∘ₗ
      (contractRight k V).rTensor W ∘ₗ
      (_root_.TensorProduct.assoc k V (Module.Dual k V) W).symm.toLinearMap ∘ₗ
      (ρ.tprod (ρ.dual.tprod σ)).invariants.subtype) fun x =>
    (mem_invariants _ _).2 fun g => by
      have hx := (mem_invariants _ _).1 x.2 g
      simp only [LinearMap.comp_apply, Submodule.subtype_apply]
      conv_rhs => rw [← hx]
      generalize (x : V ⊗[k] (Module.Dual k V ⊗[k] W)) = y
      induction y using _root_.TensorProduct.induction_on with
      | zero => simp only [map_zero, tprod_apply, dual_apply]
      | tmul v z =>
        induction z using _root_.TensorProduct.induction_on with
        | zero => simp only [tmul_zero, map_zero, tprod_apply, dual_apply]
        | tmul f w =>
          simp only [LinearEquiv.coe_coe, assoc_symm_tmul, LinearMap.rTensor_tmul,
            contractRight_apply, lid_tmul, map_smul, tprod_apply, dual_apply, map_tmul,
            Module.Dual.transpose_apply, LinearMap.coe_comp, Function.comp_apply, inv_self_apply]
        | add z z' hz hz' => simp only [_root_.TensorProduct.tmul_add, map_add, hz, hz']
      | add y y' hy hy' => simp only [map_add, hy, hy']

/-- Cyclic permutation of invariants `Inv(V ⊗ W) → Inv(W ⊗ V)`, `v ⊗ w ↦ w ⊗ v`.
See more: Kuperberg, *Spiders for rank 2 Lie algebras* (kuperberg-spiders), §1, unnumbered (item 2).
Catalogue: qt-con-cyclic-permutation-of-invariants. -/
noncomputable def invariantsComm : (ρ.tprod σ).invariants →ₗ[k] (σ.tprod ρ).invariants :=
  LinearMap.codRestrict _ ((_root_.TensorProduct.comm k V W).toLinearMap ∘ₗ
      (ρ.tprod σ).invariants.subtype) fun x =>
    (mem_invariants _ _).2 fun g => by
      have hx := (mem_invariants _ _).1 x.2 g
      simp only [LinearMap.comp_apply, Submodule.subtype_apply]
      conv_rhs => rw [← hx]
      generalize (x : V ⊗[k] W) = y
      induction y using _root_.TensorProduct.induction_on with
      | zero => simp only [tprod_apply, map_zero]
      | tmul v w => simp only [tprod_apply, LinearEquiv.coe_coe, comm_tmul, map_tmul]
      | add y y' hy hy' => simp only [map_add, hy, hy']

end Representation

namespace LieModule

variable {R L M N : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- The tensor product of invariants of Lie modules `Inv(M) ⊗ Inv(N) → Inv(M ⊗ N)`,
`v ⊗ w ↦ v ⊗ w`, with `Inv` the maximal trivial submodule (`⁅x, m⁆ = 0` for all `x : L`).
See more: Kuperberg, *Spiders for rank 2 Lie algebras* (kuperberg-spiders), §1, unnumbered (item 1).
Catalogue: qt-con-tensor-product-of-invariants. -/
noncomputable def maxTrivTensor :
    maxTrivSubmodule R L M ⊗[R] maxTrivSubmodule R L N →ₗ[R]
      maxTrivSubmodule R L (M ⊗[R] N) :=
  LinearMap.codRestrict (maxTrivSubmodule R L (M ⊗[R] N)).toSubmodule
      (_root_.TensorProduct.map (maxTrivSubmodule R L M).toSubmodule.subtype
        (maxTrivSubmodule R L N).toSubmodule.subtype) fun t =>
    (mem_maxTrivSubmodule R L _ _).2 fun x => by
      induction t using _root_.TensorProduct.induction_on with
      | zero => simp only [map_zero, lie_zero]
      | tmul v w =>
        show ⁅x, (v : M) ⊗ₜ[R] (w : N)⁆ = 0
        have hv : ⁅x, (v : M)⁆ = 0 := v.2 x
        have hw : ⁅x, (w : N)⁆ = 0 := w.2 x
        simp only [TensorProduct.LieModule.lie_tmul_right, hv, hw, zero_tmul, tmul_zero,
          add_zero]
      | add s t hs ht => simp only [map_add, lie_add, hs, ht, add_zero]

/-- Contraction of invariants of Lie modules `Inv(M ⊗ M* ⊗ N) → Inv(N)`, `v ⊗ f ⊗ w ↦ f(v) w`,
where `M* = Module.Dual R M` carries the dual action `⁅x, f⁆ = -f ∘ ⁅x, ·⁆`. The tensor is
bracketed `(M ⊗ M*) ⊗ N`. The contraction is the Lie module map `lid ∘ (contractRight ⊗ id)`,
restricted to invariants by `maxTrivHom`.
See more: Kuperberg, *Spiders for rank 2 Lie algebras* (kuperberg-spiders), §1, unnumbered (item 3).
Catalogue: qt-con-contraction-of-invariants. -/
noncomputable def maxTrivContract :
    maxTrivSubmodule R L ((M ⊗[R] Module.Dual R M) ⊗[R] N) →ₗ[R] maxTrivSubmodule R L N :=
  (maxTrivHom
    { (_root_.TensorProduct.lid R N).toLinearMap ∘ₗ (contractRight R M).rTensor N with
      map_lie' := fun {x t} => by
        induction t using _root_.TensorProduct.induction_on with
        | zero => simp only [lie_zero, AddHom.toFun_eq_coe, map_zero]
        | tmul u w =>
          induction u using _root_.TensorProduct.induction_on with
          | zero => simp only [zero_tmul, lie_zero, AddHom.toFun_eq_coe, map_zero]
          | tmul v f =>
            simp only [TensorProduct.LieModule.lie_tmul_right, AddHom.toFun_eq_coe,
              LinearMap.coe_toAddHom, LinearMap.coe_comp, LinearEquiv.coe_coe,
              Function.comp_apply, map_add, LinearMap.rTensor_tmul, contractRight_apply,
              Module.Dual.lie_apply, add_neg_cancel, zero_tmul, map_zero, zero_add, lid_tmul,
              lie_smul]
          | add u u' hu hu' =>
            simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom] at hu hu' ⊢
            simp only [add_tmul, lie_add, map_add, hu, hu']
        | add s t hs ht =>
          simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom] at hs ht ⊢
          simp only [lie_add, map_add, hs, ht] } : _ →ₗ⁅R,L⁆ _).toLinearMap

/-- Cyclic permutation of invariants of Lie modules `Inv(M ⊗ N) → Inv(N ⊗ M)`, `v ⊗ w ↦ w ⊗ v`:
the swap `TensorProduct.comm` is a Lie module map, restricted to invariants by `maxTrivHom`.
See more: Kuperberg, *Spiders for rank 2 Lie algebras* (kuperberg-spiders), §1, unnumbered (item 2).
Catalogue: qt-con-cyclic-permutation-of-invariants. -/
noncomputable def maxTrivComm :
    maxTrivSubmodule R L (M ⊗[R] N) →ₗ[R] maxTrivSubmodule R L (N ⊗[R] M) :=
  (maxTrivHom
    { (_root_.TensorProduct.comm R M N).toLinearMap with
      map_lie' := fun {x t} => by
        induction t using _root_.TensorProduct.induction_on with
        | zero => simp only [lie_zero, AddHom.toFun_eq_coe, map_zero]
        | tmul m n =>
          simp only [TensorProduct.LieModule.lie_tmul_right, add_comm, AddHom.toFun_eq_coe,
            LinearMap.coe_toAddHom, LinearEquiv.coe_coe, map_add, comm_tmul]
        | add s t hs ht =>
          simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom] at hs ht ⊢
          simp only [lie_add, map_add, hs, ht] } : _ →ₗ⁅R,L⁆ _).toLinearMap

end LieModule

namespace Matrix.GeneralLinearGroup

variable {K : Type*} [Field K] {N : ℕ}

/-- A subgroup `G ≤ GL_N(K)`, any subgroup over any field `K`, is linearly reductive if every
regular representation `ρ : G → GL_n(K)` (a homomorphism whose matrix entries are polynomials in
the entries of `g` times a power of `(det g)⁻¹`) is completely reducible: every subrepresentation
of `Kⁿ` has an invariant complement.
See more: Sikora, *Character varieties*, §2, p. 5, prose (definition of a linearly reductive
algebraic group).
Wider than the source in two ways: `G` is any subgroup of `GL_N(K)` and is not asked to be
Zariski closed, where the source has an algebraic group; `K` is any field, where the source has
`GL(n, ℂ)`-representations.
Not proved in this library: for `K = ℂ` and `G` Zariski closed the regular representations are
the source's representations, so the predicate is the source's notion there; and for any `G` it
holds of `G` exactly when it holds of the Zariski closure of `G` (a regular representation and
its invariant subspaces pass to the closure and back), so that over a field which is not
algebraically closed it reads an algebraic group through its `K`-points only.
Catalogue: qt-def-linearly-reductive-group. -/
def IsLinearlyReductive (G : Subgroup (Matrix.GeneralLinearGroup (Fin N) K)) : Prop :=
  ∀ (n : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K),
    (∃ (d : ℕ) (P : Fin n → Fin n → MvPolynomial (Fin N × Fin N) K), ∀ (g : G) (i j : Fin n),
      (ρ g : Matrix (Fin n) (Fin n) K) i j =
        MvPolynomial.eval
            (fun p => ((g : Matrix.GeneralLinearGroup (Fin N) K) :
              Matrix (Fin N) (Fin N) K) p.1 p.2)
            (P i j) *
          (Matrix.det ((g : Matrix.GeneralLinearGroup (Fin N) K) :
            Matrix (Fin N) (Fin N) K))⁻¹ ^ d) →
    Representation.IsSemisimpleRepresentation
      ((Units.coeHom (Module.End K (Fin n → K))).comp (toLin.toMonoidHom.comp ρ))

end Matrix.GeneralLinearGroup

namespace LinearMap.BilinForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The trace function of a word: for a word `w` in the letters `aᵢ` (`(i, false)`) and `aᵢ*`
(`(i, true)`), `a ↦ tr (w(a))`, where `w(a)` is the product in `End V` (leftmost letter outermost)
and `a*` is the adjoint for the nondegenerate form `ω`.
See more: Charles–Marché, *Multicurves and regular functions on the representation variety of a
surface in SU(2)* (charles-marche-multicurves), equation (5), §6 (p. 21).
Catalogue: qt-not-trace-function-of-a-word-in-a1-an-and-their-adjoints. -/
noncomputable def wordTrace (ω : LinearMap.BilinForm K V) (hω : ω.Nondegenerate) {ι : Type*}
    (w : FreeMonoid (ι × Bool)) (a : ι → Module.End K V) : K :=
  LinearMap.trace K V (FreeMonoid.lift (fun p : ι × Bool =>
    if p.2 then ω.leftAdjointOfNondegenerate hω (a p.1) else a p.1) w)

end LinearMap.BilinForm
