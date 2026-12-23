import Canon.Other.Proofs.TQFT.Labelling
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finite.Sum
import Mathlib.GroupTheory.Perm.Sign

/-!
# Labelled tensors

For a space `M` with finitely many components and a module `A`, `labelledTensor k A M` consists of
the families, indexed by the numberings of the components, of elements of `A^⊗n` which differ by
the permutations relating the numberings. It is the state space that an algebra `A` attaches to
a closed one-manifold.

## Main definitions

* `labelledTensor k A M`: the module of compatible families.
* `labelledTensor.evalEquiv`: a family is determined by its value at any one labelling.
* `labelledTensor.mapHomeomorph`: transport along a homeomorphism.
* `labelledTensor.sumEquiv`: juxtaposition for a disjoint union.
* `labelledTensor.map`: the map induced by a linear map `A → B`.
* `labelledTensor.connectedEquiv`, `labelledTensor.emptyEquiv`: one component, no component.
-/

noncomputable section

open scoped TensorProduct

namespace Canon.TQFT

universe u v v' v'' w w'

variable (k : Type u) [CommRing k] (A : Type v) [AddCommGroup A] [Module k A]
  {B : Type v'} [AddCommGroup B] [Module k B]
  (M : Type w) [TopologicalSpace M] {N : Type w'} [TopologicalSpace N]

instance [Finite (ConnectedComponents M)] : Nonempty (Labelling M) :=
  ⟨(Finite.equivFin (ConnectedComponents M)).symm⟩

section

variable {M}

/-- The permutation of the numbers which carries the first labelling to the second: `i` goes to
the number that the second labelling gives to the component numbered `i` by the first. -/
abbrev Labelling.change (φ ψ : Labelling M) :
    Fin (componentCount M) ≃ Fin (componentCount M) :=
  Equiv.trans φ (Equiv.symm ψ)

lemma Labelling.change_self (φ : Labelling M) : φ.change φ = Equiv.refl _ :=
  Equiv.self_trans_symm φ

lemma Labelling.change_trans (φ ψ χ : Labelling M) :
    (φ.change ψ).trans (ψ.change χ) = φ.change χ := by
  ext i
  simp [Labelling.change]

end

/-- The families of elements of `A^⊗n`, indexed by the labellings of the `n` components of `M`,
whose values at two labellings differ by the permutation of factors between these labellings:
a factor stays with its component.



-/
def labelledTensor [Finite (ConnectedComponents M)] :
    Submodule k (Labelling M → ⨂[k]^(componentCount M) A) where
  carrier := {a | ∀ φ ψ, a ψ = PiTensorProduct.reindex k (fun _ => A) (φ.change ψ) (a φ)}
  add_mem' {a b} ha hb φ ψ := by
    rw [Pi.add_apply, Pi.add_apply, map_add, ← ha φ ψ, ← hb φ ψ]
  zero_mem' φ ψ := (map_zero _).symm
  smul_mem' c a ha φ ψ := by
    rw [Pi.smul_apply, Pi.smul_apply, map_smul, ← ha φ ψ]

variable {k A M}

namespace labelledTensor

variable [Finite (ConnectedComponents M)] [Finite (ConnectedComponents N)]

lemma apply_eq_reindex (a : labelledTensor k A M) (φ ψ : Labelling M) :
    a.1 ψ = PiTensorProduct.reindex k (fun _ => A) (φ.change ψ) (a.1 φ) :=
  a.2 φ ψ

/-- A compatible family is determined by its value at one labelling, and every tensor is such a
value.

-/
def evalEquiv (φ : Labelling M) :
    labelledTensor k A M ≃ₗ[k] ⨂[k]^(componentCount M) A where
  toFun a := a.1 φ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x :=
    ⟨fun ψ => PiTensorProduct.reindex k (fun _ => A) (φ.change ψ) x, fun ψ χ => by
      dsimp only
      rw [← Labelling.change_trans φ ψ χ]
      exact (PiTensorProduct.reindex_reindex _ _ _).symm⟩
  left_inv a := Subtype.ext (funext fun ψ => (apply_eq_reindex a φ ψ).symm)
  right_inv x := by
    dsimp only
    rw [Labelling.change_self, PiTensorProduct.reindex_refl]
    rfl

lemma evalEquiv_apply (φ : Labelling M) (a : labelledTensor k A M) : evalEquiv φ a = a.1 φ := rfl

lemma ext_of_apply {a b : labelledTensor k A M} (φ : Labelling M) (h : a.1 φ = b.1 φ) : a = b :=
  (evalEquiv φ).injective h

end labelledTensor

namespace Labelling

variable (d : M ≃ₜ N)

/-- The bijection of components induced by a homeomorphism. -/
def componentsEquiv : ConnectedComponents M ≃ ConnectedComponents N where
  toFun := d.continuous.connectedComponentsMap
  invFun := d.symm.continuous.connectedComponentsMap
  left_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    simp [Continuous.connectedComponentsMap_mk]
  right_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    simp [Continuous.connectedComponentsMap_mk]

lemma componentCount_eq (d : M ≃ₜ N) : componentCount M = componentCount N :=
  Nat.card_congr (componentsEquiv d)

/-- The composite of a labelling with a homeomorphism, labelling the components of the target. -/
def push (φ : Labelling M) : Labelling N :=
  ((finCongr (componentCount_eq d).symm).trans φ).trans (componentsEquiv d)

/-- The labelling of the source which a homeomorphism carries to the given one. -/
def pull (ψ : Labelling N) : Labelling M :=
  ((finCongr (componentCount_eq d)).trans ψ).trans (componentsEquiv d).symm

lemma pull_push (φ : Labelling M) : pull d (push d φ) = φ := by
  refine Equiv.ext fun i => ?_
  simp [pull, push]

lemma push_pull (ψ : Labelling N) : push d (pull d ψ) = ψ := by
  refine Equiv.ext fun i => ?_
  simp [pull, push]

end Labelling

namespace labelledTensor

variable [Finite (ConnectedComponents M)] [Finite (ConnectedComponents N)]

/-- Transporting a compatible family along a homeomorphism gives a compatible family. -/
lemma pull_mem (d : M ≃ₜ N) (a : labelledTensor k A M) :
    (fun ψ => TensorPower.cast k A (Labelling.componentCount_eq d) (a.1 (Labelling.pull d ψ))) ∈
      labelledTensor k A N := fun ψ χ => by
  dsimp only
  rw [apply_eq_reindex a (Labelling.pull d ψ) (Labelling.pull d χ)]
  unfold TensorPower.cast
  refine (PiTensorProduct.reindex_reindex ((Labelling.pull d ψ).change (Labelling.pull d χ))
    (finCongr (Labelling.componentCount_eq d)) (a.1 (Labelling.pull d ψ))).trans
    (Eq.trans ?_ (PiTensorProduct.reindex_reindex (finCongr (Labelling.componentCount_eq d))
      (ψ.change χ) (a.1 (Labelling.pull d ψ))).symm)
  refine congrArg (fun e => PiTensorProduct.reindex k (fun _ => A) e
    (a.1 (Labelling.pull d ψ))) ?_
  refine Equiv.ext fun i => ?_
  simp [Labelling.pull]

/-- Transport of compatible families along a homeomorphism `d`: the value of the new family at
`d ∘ φ` is the value of the old one at `φ`.

-/
def mapHomeomorph (d : M ≃ₜ N) : labelledTensor k A M →ₗ[k] labelledTensor k A N where
  toFun a :=
    ⟨fun ψ => TensorPower.cast k A (Labelling.componentCount_eq d) (a.1 (Labelling.pull d ψ)),
      pull_mem d a⟩
  map_add' a b := Subtype.ext (funext fun ψ => map_add _ _ _)
  map_smul' c a := Subtype.ext (funext fun ψ =>
    map_smul (TensorPower.cast k A (Labelling.componentCount_eq d)) c
      (a.1 (Labelling.pull d ψ)))

lemma mapHomeomorph_apply_push (d : M ≃ₜ N) (a : labelledTensor k A M) (φ : Labelling M) :
    (mapHomeomorph d a).1 (Labelling.push d φ) =
      TensorPower.cast k A (Labelling.componentCount_eq d) (a.1 φ) := by
  change TensorPower.cast k A _ (a.1 (Labelling.pull d (Labelling.push d φ))) = _
  rw [Labelling.pull_push]

end labelledTensor

namespace Labelling

/-- The components of a disjoint union are those of the first space and those of the second. -/
def sumComponentsEquiv (M : Type w) (N : Type w') [TopologicalSpace M] [TopologicalSpace N] :
    ConnectedComponents (M ⊕ N) ≃ ConnectedComponents M ⊕ ConnectedComponents N where
  toFun := Continuous.connectedComponentsLift
    (f := Sum.map ConnectedComponents.mk ConnectedComponents.mk)
    (ConnectedComponents.continuous_coe.sumMap ConnectedComponents.continuous_coe)
  invFun := Sum.elim continuous_inl.connectedComponentsMap continuous_inr.connectedComponentsMap
  left_inv c := by
    obtain ⟨x | x, rfl⟩ := ConnectedComponents.surjective_coe c <;>
      simp [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsLift_apply_coe]
  right_inv c := by
    rcases c with c | c <;> obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c <;>
      simp [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsLift_apply_coe]

variable [Finite (ConnectedComponents M)] [Finite (ConnectedComponents N)]

instance : Finite (ConnectedComponents (M ⊕ N)) := Finite.of_equiv _ (sumComponentsEquiv M N).symm

lemma componentCount_sum (M : Type w) (N : Type w') [TopologicalSpace M] [TopologicalSpace N]
    [Finite (ConnectedComponents M)] [Finite (ConnectedComponents N)] :
    componentCount (M ⊕ N) = componentCount M + componentCount N :=
  (Nat.card_congr (sumComponentsEquiv M N)).trans Nat.card_sum

/-- The juxtaposition of two labellings: the components of the first space keep their numbers and
those of the second are numbered after them.

-/
def append (φ : Labelling M) (ψ : Labelling N) : Labelling (M ⊕ N) :=
  ((finCongr (componentCount_sum M N)).trans finSumFinEquiv.symm).trans
    ((Equiv.sumCongr φ ψ).trans (sumComponentsEquiv M N).symm)

end Labelling

namespace labelledTensor

variable [Finite (ConnectedComponents M)] [Finite (ConnectedComponents N)]

variable (k A M N) in
/-- The isomorphism from the tensor product of the spaces of two spaces to that of their disjoint
union, which sends `a ⊗ b` to the family with value `a φ ⊗ b ψ` at the juxtaposition of `φ` and
`ψ`, for all labellings `φ` and `ψ`.



-/
def sumEquiv :
    labelledTensor k A M ⊗[k] labelledTensor k A N ≃ₗ[k] labelledTensor k A (M ⊕ N) :=
  let φ := Classical.arbitrary (Labelling M)
  let ψ := Classical.arbitrary (Labelling N)
  (TensorProduct.congr (evalEquiv φ) (evalEquiv ψ)).trans
    ((TensorPower.mulEquiv.trans
      (TensorPower.cast k A (Labelling.componentCount_sum M N).symm)).trans
      (evalEquiv (Labelling.append φ ψ)).symm)

lemma change_append (φ φ' : Labelling M) (ψ ψ' : Labelling N) :
    (Equiv.sumCongr (φ.change φ') (ψ.change ψ')).trans
        (finSumFinEquiv.trans (finCongr (Labelling.componentCount_sum M N).symm)) =
      (finSumFinEquiv.trans (finCongr (Labelling.componentCount_sum M N).symm)).trans
        ((Labelling.append φ ψ).change (Labelling.append φ' ψ')) := by
  refine Equiv.ext fun i => ?_
  rcases i with i | i <;> simp [Labelling.change, Labelling.append]

/-- Juxtaposition has the stated value at every pair of labellings. -/
lemma sumEquiv_tmul_apply (a : labelledTensor k A M) (b : labelledTensor k A N) (φ : Labelling M)
    (ψ : Labelling N) :
    (sumEquiv k A M N (a ⊗ₜ b)).1 (Labelling.append φ ψ) =
      TensorPower.cast k A (Labelling.componentCount_sum M N).symm
        (TensorPower.mulEquiv (a.1 φ ⊗ₜ b.1 ψ)) := by
  set φ₀ := Classical.arbitrary (Labelling M)
  set ψ₀ := Classical.arbitrary (Labelling N)
  change PiTensorProduct.reindex k (fun _ => A)
      ((Labelling.append φ₀ ψ₀).change (Labelling.append φ ψ))
      (TensorPower.cast k A _ (TensorPower.mulEquiv (a.1 φ₀ ⊗ₜ b.1 ψ₀))) = _
  rw [apply_eq_reindex a φ₀ φ, apply_eq_reindex b ψ₀ ψ]
  generalize a.1 φ₀ = x
  generalize b.1 ψ₀ = y
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod s g =>
      simp only [map_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      simp only [TensorPower.mulEquiv, TensorPower.cast, LinearEquiv.trans_apply,
        PiTensorProduct.reindex_tprod, PiTensorProduct.tmulEquiv_apply,
        PiTensorProduct.reindex_tprod]
      congr 3
      funext i
      obtain ⟨j, rfl⟩ := ((Equiv.sumCongr (φ₀.change φ) (ψ₀.change ψ)).trans
        (finSumFinEquiv.trans (finCongr (Labelling.componentCount_sum M N).symm))).surjective i
      conv_lhs => rw [change_append φ₀ φ ψ₀ ψ]
      rcases j with j | j <;> simp
      · exact congrArg f
          ((congrArg φ₀.symm (Equiv.apply_symm_apply φ _)).trans (Equiv.symm_apply_apply φ₀ _)).symm
      · exact congrArg g
          ((congrArg ψ₀.symm (Equiv.apply_symm_apply ψ _)).trans (Equiv.symm_apply_apply ψ₀ _)).symm
    | add y y' hy hy' => simp only [map_add, TensorProduct.tmul_add, hy, hy']
  | add x x' hx hx' => simp only [map_add, TensorProduct.add_tmul, hx, hx']

/-- Applying a linear map to every factor of a compatible family gives a compatible family. -/
lemma map_mem (h : A →ₗ[k] B) (a : labelledTensor k A M) :
    (fun φ => PiTensorProduct.map (fun _ => h) (a.1 φ)) ∈ labelledTensor k B M := fun φ ψ => by
  dsimp only
  rw [apply_eq_reindex a φ ψ]
  exact PiTensorProduct.map_reindex (fun _ => h) (φ.change ψ) (a.1 φ)

/-- The map of families induced by a linear map `h`, applying `h` to every tensor factor at every
labelling.

-/
def map (h : A →ₗ[k] B) : labelledTensor k A M →ₗ[k] labelledTensor k B M where
  toFun a := ⟨fun φ => PiTensorProduct.map (fun _ => h) (a.1 φ), map_mem h a⟩
  map_add' a b := Subtype.ext (funext fun φ => map_add _ _ _)
  map_smul' c a := Subtype.ext (funext fun φ => map_smul (PiTensorProduct.map fun _ => h) c (a.1 φ))

lemma map_apply (h : A →ₗ[k] B) (a : labelledTensor k A M) (φ : Labelling M) :
    (map h a).1 φ = PiTensorProduct.map (fun _ => h) (a.1 φ) := rfl

variable (k A M) in
/-- For a connected space there is one labelling, and the space of families is the module itself.

-/
def connectedEquiv [ConnectedSpace M] : labelledTensor k A M ≃ₗ[k] A :=
  haveI : Subsingleton (ConnectedComponents M) := inferInstance
  haveI : Nonempty (ConnectedComponents M) := ⟨ConnectedComponents.mk (Classical.arbitrary M)⟩
  (evalEquiv (Classical.arbitrary (Labelling M))).trans
    ((TensorPower.cast k A Nat.card_unique).trans (PiTensorProduct.subsingletonEquiv (0 : Fin 1)))

variable (k A M) in
/-- For the empty space the space of families is the ground ring.

-/
def emptyEquiv [IsEmpty M] : labelledTensor k A M ≃ₗ[k] k :=
  haveI : IsEmpty (ConnectedComponents M) := ConnectedComponents.surjective_coe.isEmpty
  haveI : IsEmpty (Fin (componentCount M)) :=
    Equiv.isEmpty (Classical.arbitrary (Labelling M))
  (evalEquiv (Classical.arbitrary (Labelling M))).trans
    (PiTensorProduct.isEmptyEquiv (Fin (componentCount M)))

end labelledTensor

end Canon.TQFT
