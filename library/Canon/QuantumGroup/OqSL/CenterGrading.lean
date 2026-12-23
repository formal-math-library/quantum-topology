/-
The grading of the comodules over the quantized coordinate ring of `SL_n` by the characters of
the centre of `SL_n`.
-/
import Canon.Comodule.Monoidal
import Canon.QuantumGroup.OqSL
import Canon.TensorCat.Graded
import Canon.Lemmas.Comodule.GroupGrading
import Canon.Lemmas.TensorCat.Grading
import Canon.Lemmas.QuantumMatrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# The grading of `O_q(SL_n)`-comodules by `ℤ/n`

The centre of `SL_n` is the group of scalar matrices `ζ • 1` with `ζ ^ n = 1`; its characters
`ζ ↦ ζ ^ a` form a cyclic group of order `n`, written here `Multiplicative (ZMod n)`. Restricting
functions on `SL_n` to the centre is the map of bialgebras `O_q(SL_n) → k[ℤ/n]` that sends the
generator `x i j` to the generator `z` of `ℤ/n` when `i = j` and to `0` otherwise; it exists for
every `q`.

* `QuantumGroup.OqSL.centerMap q n`: this map of bialgebras.
* `QuantumGroup.OqSL.centerGrading q n`: the grading of the finite-dimensional comodules over
  `O_q(SL_n)` by `Multiplicative (ZMod n)` that it induces.
-/

open scoped TensorProduct

universe u

namespace QuantumGroup

namespace OqSL

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ)

theorem prod_ofFn_single_ofAdd_one :
    (List.ofFn fun _ : Fin n =>
      (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) (1 : k))).prod = 1 := by
  rw [List.ofFn_const, List.prod_replicate, MonoidAlgebra.single_pow, one_pow, ← ofAdd_nsmul,
    nsmul_one, ZMod.natCast_self, ofAdd_zero, MonoidAlgebra.one_def]

/-- The algebra map `O_q(SL_n) → k[ℤ/n]` with `x i i ↦ z`, the generator of `ℤ/n`, and
`x i j ↦ 0` for `i ≠ j`. -/
noncomputable def centerAlgHom : (OqSL k q n).1 →ₐ[k] MonoidAlgebra k (Multiplicative (ZMod n)) :=
  lift (fun i j => if i = j then MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) (1 : k)
      else 0)
    (rel_diagonal q (fun _ => MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) (1 : k))
      (fun _ _ => rfl) (prod_ofFn_single_ofAdd_one n))

theorem centerAlgHom_x (i j : Fin n) :
    centerAlgHom q n (x i j) =
      if i = j then MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) (1 : k) else 0 :=
  lift_x _ _ i j

theorem counit_comp_centerAlgHom :
    (Bialgebra.counitAlgHom k (MonoidAlgebra k (Multiplicative (ZMod n)))).comp
      (centerAlgHom q n) = Bialgebra.counitAlgHom k (OqSL k q n).1 := by
  apply hom_ext
  intro i j
  simp only [AlgHom.comp_apply, centerAlgHom_x, Bialgebra.counitAlgHom_apply, coalgebra_counit_x]
  split_ifs <;> simp

theorem map_centerAlgHom_comp_comul :
    (Algebra.TensorProduct.map (centerAlgHom q n) (centerAlgHom q n)).comp
        (Bialgebra.comulAlgHom k (OqSL k q n).1) =
      (Bialgebra.comulAlgHom k (MonoidAlgebra k (Multiplicative (ZMod n)))).comp
        (centerAlgHom q n) := by
  apply hom_ext
  intro i j
  simp only [AlgHom.comp_apply, centerAlgHom_x, Bialgebra.comulAlgHom_apply, coalgebra_comul_x,
    map_sum, Algebra.TensorProduct.map_tmul]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb), TensorProduct.zero_tmul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · rw [if_neg hij, map_zero]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hib : i = b
    · subst hib
      rw [if_neg hij, TensorProduct.tmul_zero]
    · rw [if_neg hib, TensorProduct.zero_tmul]

/-- The map of bialgebras `O_q(SL_n) → k[ℤ/n]` that restricts functions to the centre of
`SL_n`: it sends `x i i` to the generator `z` of `ℤ/n` and `x i j`, `i ≠ j`, to `0`. -/
noncomputable def centerMap : (OqSL k q n).1 →ₐc[k] MonoidAlgebra k (Multiplicative (ZMod n)) :=
  BialgHom.ofAlgHom (centerAlgHom q n) (counit_comp_centerAlgHom q n)
    (map_centerAlgHom_comp_comul q n)

theorem centerMap_x (i j : Fin n) :
    centerMap q n (x i j) =
      if i = j then MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) (1 : k) else 0 :=
  lift_x _ _ i j

/-- The restriction to the centre is cocentral: composing the comultiplication with it on the
first factor gives the same map whether or not the two factors are swapped first. -/
theorem centerMap_cocentral :
    (centerMap q n : (OqSL k q n).1 →ₗ[k] MonoidAlgebra k (Multiplicative (ZMod n))).rTensor
        (OqSL k q n).1 ∘ₗ Coalgebra.comul =
      (centerMap q n : (OqSL k q n).1 →ₗ[k] MonoidAlgebra k (Multiplicative (ZMod n))).rTensor
        (OqSL k q n).1 ∘ₗ (TensorProduct.comm k (OqSL k q n).1 (OqSL k q n).1).toLinearMap ∘ₗ
          Coalgebra.comul := by
  have h : (Algebra.TensorProduct.map (centerAlgHom q n) (AlgHom.id k (OqSL k q n).1)).comp
      (Bialgebra.comulAlgHom k (OqSL k q n).1) =
      (Algebra.TensorProduct.map (centerAlgHom q n) (AlgHom.id k (OqSL k q n).1)).comp
        ((Algebra.TensorProduct.comm k (OqSL k q n).1 (OqSL k q n).1).toAlgHom.comp
          (Bialgebra.comulAlgHom k (OqSL k q n).1)) := by
    apply hom_ext
    intro i j
    have hc : ∀ a b : (OqSL k q n).1,
        (Algebra.TensorProduct.comm k (OqSL k q n).1 (OqSL k q n).1).toAlgHom (a ⊗ₜ[k] b) =
          b ⊗ₜ[k] a := fun a b => rfl
    simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, coalgebra_comul_x, map_sum,
      Algebra.TensorProduct.map_tmul, centerAlgHom_x, AlgHom.id_apply, hc]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · rw [if_pos rfl, if_pos rfl]
    · intro b _ hb
      rw [if_neg hb, TensorProduct.zero_tmul]
    · intro h
      exact absurd (Finset.mem_univ j) h
    · intro b _ hb
      rw [if_neg (Ne.symm hb), TensorProduct.zero_tmul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  exact congrArg AlgHom.toLinearMap h

/-- The grading of the category of finite-dimensional comodules over `O_q(SL_n)` by the cyclic
group `ℤ/n`, written multiplicatively, of the characters of the centre of `SL_n`. Over `ℂ` it is
the grading by the character group of the centre:
`QuantumGroup.OqSL.exists_mulEquiv_centreCharacters`. A comodule
`M` is homogeneous of degree `a` when the coaction followed by restriction to the centre,
`x i j ↦ δ_ij z`, is `m ↦ m ⊗ z ^ a`: the centre acts on `M` through its character `ζ ↦ ζ ^ a`.
The comodule of the vector representation has the degree of the generator, and a tensor
product of `r` copies of it, with each of its subcomodules, has degree `r` modulo `n`.

Convention: the character group of the centre of `SL_n`, the scalar matrices `ζ` with `ζ ^ n = 1`, is written `ℤ/n` by `a ↦ (ζ ↦ ζ ^ a)`, so that the vector comodule has degree `1`; the grading is defined for every nonzero `q`.

See more: egno-tensor-categories p.283 -/
noncomputable def centerGrading [NeZero n] :
    TensorCat.Grading (Multiplicative (ZMod n)) (FDComod k (OqSL k q n).1) :=
  TensorCat.Grading.ofTensorAdditive
    (component := fun a M => ∀ m : M,
      (centerMap q n : (OqSL k q n).1 →ₗ[k] MonoidAlgebra k (Multiplicative (ZMod n))).lTensor M
        (M.coact m) = m ⊗ₜ[k] MonoidAlgebra.single a (1 : k))
    (tensor_mem := fun hX hY =>
      FDComod.HasDegree.tensor
        (centerMap q n : (OqSL k q n).1 →ₐ[k] MonoidAlgebra k (Multiplicative (ZMod n))) hX hY)
    (eq_zero_of_ne := fun hgh _ _ hX hY f => by
      classical
      exact FDComod.HasDegree.hom_eq_zero hgh hX hY f)
    (exists_decomposition := fun M => by
      classical
      exact FDComod.exists_decomposition_of_cocentral
        (CoalgHomClass.map_comp_comul (centerMap q n)) (CoalgHomClass.counit_comp (centerMap q n))
        (centerMap_cocentral q n) M)
    (biproduct_mem := fun _ _ _ b hb h => FDComod.HasDegree.of_isBilimit b hb h)

end OqSL

end QuantumGroup
