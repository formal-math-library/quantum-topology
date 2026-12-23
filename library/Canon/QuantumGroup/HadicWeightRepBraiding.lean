/-
The monoidal category of weight representations of the h-adic quantum group and the braidings
given by the universal R-matrix.
-/
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Transport
import Canon.QuantumGroup.HadicWeightRepTensor
import Canon.QuantumGroup.QNumber

/-!
# The tensor category of weight representations of the h-adic quantum group

The tensor product of weight representations, through the coproduct of the quantum group
`U_ħ(𝔤)`, makes the category `QuantumGroup.HadicWeightRep Λ B α` a monoidal category whose unit
is the trivial representation.  The universal R-matrix gives braidings `M ⊗ N → N ⊗ M`.

## Main definitions

* `QuantumGroup.HadicWeightRep.trivial`: the trivial representation on `ℂ⟦X⟧`.
* the instance `MonoidalCategory (HadicWeightRep Λ B α)`.
* `QuantumGroup.HadicWeightRep.IsRMatrixBraiding c`: the morphism `c : M ⊗ N ⟶ N ⊗ M` is the flip
  composed with the action of the universal R-matrix, given by properties that determine it, with
  the series of the R-matrix along each simple root.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace QuantumGroup

namespace HadicWeightRep

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

variable (Λ B α) in
/-- The trivial representation of the h-adic quantum group: the module `ℂ⟦X⟧`, on which the
elements of `𝔥` and the generators `E_i`, `F_i` act by zero and the `K_μ` by the identity.  It is
the unit of the tensor product. -/
def trivial : HadicWeightRep Λ B α where
  M := ℂ⟦X⟧
  H := 0
  E := fun _ => 0
  F := fun _ => 0
  K := fun _ => 1
  iSup_weightSpace := iSup_weightSpace_zero
  mem_of_weightSpace_ne_bot := fun l h => by
    rw [eq_zero_of_weightSpace_zero_ne_bot h]
    exact zero_mem Λ
  K_apply := one_apply_of_mem_weightSpace_zero B
  lie_H_E := fun _ _ => by simp
  lie_H_F := fun _ _ => by simp
  lie_E_F := fun _ _ => by simp
  serre_E := fun _ _ _ _ _ => qSerre_zero_right _ _ _
  serre_F := fun _ _ _ _ _ => qSerre_zero_right _ _ _

/-- The isomorphism of weight representations given by a linear equivalence that commutes with
the operators `H x`, `E i` and `F i`. -/
def isoOfLinearEquiv {M N : HadicWeightRep Λ B α} (e : M.M ≃ₗ[ℂ⟦X⟧] N.M)
    (hH : ∀ x, e.toLinearMap ∘ₗ M.H x = N.H x ∘ₗ e.toLinearMap)
    (hE : ∀ i, e.toLinearMap ∘ₗ M.E i = N.E i ∘ₗ e.toLinearMap)
    (hF : ∀ i, e.toLinearMap ∘ₗ M.F i = N.F i ∘ₗ e.toLinearMap) : M ≅ N where
  hom := ⟨e.toLinearMap, hH, hE, hF⟩
  inv := ⟨e.symm.toLinearMap,
    fun x => LinearMap.ext fun v => e.injective (by
      simpa using (LinearMap.congr_fun (hH x) (e.symm v)).symm),
    fun i => LinearMap.ext fun v => e.injective (by
      simpa using (LinearMap.congr_fun (hE i) (e.symm v)).symm),
    fun i => LinearMap.ext fun v => e.injective (by
      simpa using (LinearMap.congr_fun (hF i) (e.symm v)).symm)⟩
  hom_inv_id := Hom.ext (LinearMap.ext fun v => e.symm_apply_apply v)
  inv_hom_id := Hom.ext (LinearMap.ext fun v => e.apply_symm_apply v)

instance monoidalCategoryStruct : MonoidalCategoryStruct (HadicWeightRep Λ B α) where
  tensorObj := tensorObj
  whiskerLeft M _ _ f :=
    ⟨TensorProduct.map LinearMap.id f.hom, map_comp_tensorH (𝟙 M) f, map_comp_tensorE (𝟙 M) f,
      map_comp_tensorF (𝟙 M) f⟩
  whiskerRight f N :=
    ⟨TensorProduct.map f.hom LinearMap.id, map_comp_tensorH f (𝟙 N), map_comp_tensorE f (𝟙 N),
      map_comp_tensorF f (𝟙 N)⟩
  tensorHom f g :=
    ⟨TensorProduct.map f.hom g.hom, map_comp_tensorH f g, map_comp_tensorE f g,
      map_comp_tensorF f g⟩
  tensorUnit := trivial Λ B α
  associator M N P :=
    isoOfLinearEquiv (TensorProduct.assoc ℂ⟦X⟧ M.M N.M P.M) (assoc_comp_H M N P)
      (assoc_comp_E M N P) (assoc_comp_F M N P)
  leftUnitor M :=
    isoOfLinearEquiv (TensorProduct.lid ℂ⟦X⟧ M.M) (fun x => lid_comp M (M.H x) 1)
      (fun i => lid_comp M (M.E i) (M.K (α i))) (fun i => lid_comp M (M.F i) 1)
  rightUnitor M :=
    isoOfLinearEquiv (TensorProduct.rid ℂ⟦X⟧ M.M) (fun x => rid_comp M (M.H x) 1)
      (fun i => rid_comp M (M.E i) 1) (fun i => rid_comp M (M.F i) (M.K (-α i)))

instance : (forget (Λ := Λ) (B := B) (α := α)).Faithful where
  map_injective h := Hom.ext (ModuleCat.hom_ext_iff.mp h)

/-- The weight representations of the h-adic quantum group form a monoidal category, with the
tensor product `tensorObj` and the trivial representation as unit; the associativity and unit
constraints are those of the tensor product of modules over `ℂ⟦X⟧`. -/
instance monoidalCategory : MonoidalCategory (HadicWeightRep Λ B α) :=
  Monoidal.induced forget
    { μIso := fun _ _ => Iso.refl _
      εIso := Iso.refl _
      whiskerLeft_eq := fun _ _ _ _ => by simp; rfl
      whiskerRight_eq := fun _ _ => by simp; rfl
      tensorHom_eq := fun _ _ => by simp; rfl
      associator_eq := fun _ _ _ =>
        ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
      leftUnitor_eq := fun _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
      rightUnitor_eq := fun _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl) }

/-- The morphism `c : M ⊗ N ⟶ N ⊗ M` of weight representations of the h-adic quantum group is the
**braiding given by the universal R-matrix** `R = R₀ Θ`: the map `v ⊗ w ↦ flip (R (v ⊗ w))`.

The factor `R₀ = exp (X t₀)`, for the Casimir tensor `t₀` of the form on `𝔥`, multiplies `v ⊗ w`
by `q ^ (l, m)` for `v` of weight `l` and `w` of weight `m`, and `Θ = 1 ⊗ 1 + ⋯` is a sum of terms
with products of the `E_i` in the first factor and products of the `F_i` in the second. The terms
in which only one index `i` occurs are those of the R-matrix of quantum `sl₂` at
`q_i = q ^ ((α_i, α_i) / 2)`,
`∑ q_i ^ (n (n - 1) / 2) (q_i - q_i⁻¹) ^ n / [n]_{q_i}! E_i ^ n ⊗ F_i ^ n`.

Being a morphism, `c` commutes with the quantum group, which acts on a tensor product through the
coproduct `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`. In addition:

* `c` sends `v ⊗ w` to `q ^ (l, m) • w ⊗ v` whenever `v` is a vector of weight `l` killed by every
  `E i` and `w` is a vector of weight `m`: of `Θ` only the term `1 ⊗ 1` contributes;
* for an index `i`, such vectors `v` and `w` and a natural number `k`, only the terms of `Θ` with
  the index `i` alone contribute on `F_i ^ k v ⊗ w`, and `c` sends it to the flip of the sum over
  `n ≤ k` of
  `q_i ^ (n (n - 1) / 2) (q_i - q_i⁻¹) ^ n / [n]_{q_i}! q ^ (l - (k - n) α_i, m - n α_i)` times
  `E_i ^ n F_i ^ k v ⊗ F_i ^ n w`.

These properties leave no freedom on any pair of representations, and the first one alone
suffices. A morphism is determined by its values on the tensors `v ⊗ w` with `v` a weight vector
killed by every `E i`: the identity `c (F_i u ⊗ w) = F_i (c (u ⊗ w)) - c (K_i⁻¹ u ⊗ F_i w)` gives
from them the values on the products of the `F i` applied to `v`, and for every Cartan datum these
products span each representation `M` of finite rank. So neither the root vectors in `Θ` of the
roots that are not simple nor the series along one index are further conditions.

This is the counterpart over `ℂ⟦X⟧`, for a Cartan datum of a reductive Lie algebra, of
`QuantumGroup.IsRMatrixBraiding`. Here `q = exp X`: the variable `X` is the `ħ` of Ben-Zvi,
Brochier and Jordan and half the `ħ` of Etingof et al., where `q = exp (ħ / 2)`.

See more: egno-tensor-categories p.286
See more: bzbj-integrating-quantum-groups p.15
Convention: formal q = exp X, as in both passages (for q in a field: QuantumGroup.IsRMatrixBraiding, linked by a test). EGNO coproduct. flip ∘ R is given in equivalent form: equivariant, q^(l,m) flip on highest weight v ⊗ w, which fixes all values as F-words on such v span M (proved); one-index series follows. -/
def IsRMatrixBraiding {M N : HadicWeightRep Λ B α} (c : M ⊗ N ⟶ N ⊗ M) : Prop :=
  (∀ (l m : Module.Dual ℂ 𝔥) (v : M.M) (w : N.M), v ∈ weightSpace M.H l → (∀ i, M.E i v = 0) →
    w ∈ weightSpace N.H m →
      c.hom (v ⊗ₜ[ℂ⟦X⟧] w) = (hadicPow (pairing B l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v)) ∧
    ∀ (i : ι) (l m : Module.Dual ℂ 𝔥) (v : M.M) (w : N.M) (k : ℕ), v ∈ weightSpace M.H l →
      (∀ j, M.E j v = 0) → w ∈ weightSpace N.H m →
        c.hom ((M.F i ^ k) v ⊗ₜ[ℂ⟦X⟧] w) =
          TensorProduct.comm ℂ⟦X⟧ M.M N.M (∑ n ∈ Finset.range (k + 1),
            ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) ^ (n * (n - 1) / 2) *
                ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) -
                  (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) ^ n *
                (qFactorial (hadicPow (B (α i) (α i) / 2)) n)⁻¹ *
                (hadicPow (pairing B (l - k • α i + n • α i) (m - n • α i)) : ℂ⟦X⟧)) •
              ((M.E i ^ n) ((M.F i ^ k) v) ⊗ₜ[ℂ⟦X⟧] (N.F i ^ n) w))

end HadicWeightRep

end QuantumGroup
