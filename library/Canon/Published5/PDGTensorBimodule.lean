/-
Tensor products of p-DG bimodules.
-/
import Canon.Published5.PDGTensor

/-!
# Tensor products of p-DG bimodules

The tensor product `X ⊗_B Y` of a p-DG bimodule over `A` and `B` with a p-DG bimodule over `B` and
`C` is a p-DG bimodule over `A` and `C`.

## Main definitions

* `Published5.PDG.tensorBimodule X Y`: the bimodule `X ⊗_B Y`.
-/

noncomputable section

open CategoryTheory MulOpposite TensorProduct

namespace Published5.PDG

open _root_.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B C : Alg k p δ}

/-- The module over `A` underlying a module over `A ⊗ B`: the action of `B` is forgotten. -/
def left (X : Mod (Alg.tensor A B)) : Mod A :=
  letI : _root_.Module A.carrier X.carrier := _root_.Module.compHom _ (inl A B).toRingHom
  haveI : IsScalarTower k A.carrier X.carrier :=
    ⟨fun r a x => (congrArg (· • x) (map_smul (inl A B) r a)).trans (smul_assoc r _ x)⟩
  { carrier := X.carrier
    grading := X.grading
    d := X.d
    isInternal := X.isInternal
    smul_mem := fun _ _ _ _ ha hx => X.smul_mem (inl_mem ha) hx
    map_mem := X.map_mem
    leibniz := fun a x => (X.leibniz _ x).trans (congrArg (· • x + _) (d_inl a))
    pow_eq_zero := X.pow_eq_zero }

/-- Right multiplication by an element of `C` on a bimodule, a map of left modules. -/
def rightMul (Y : Bimodule B C) (c : (opposite C).carrier) :
    (left Y).carrier →ₗ[B.carrier] (left Y).carrier where
  toFun y := (show Y.carrier from inr B (opposite C) c • (show Y.carrier from y))
  map_add' := smul_add (inr B (opposite C) c) (A := Y.carrier)
  map_smul' b y := by
    exact (smul_smul (inr B (opposite C) c) (inl B (opposite C) b) (show Y.carrier from y)).trans
      ((congrArg (· • (show Y.carrier from y)) (inl_mul_inr b c).symm).trans (smul_smul _ _ _).symm)

/-- The right action of `C` on `X ⊗_B Y`, through `Y`. -/
def tensorRightAction (X : Bimodule A B) (Y : Bimodule B C) :
    (opposite C).carrier →ₐ[k] Module.End k (tensor X (left Y)).carrier :=
  AlgHom.ofLinearMap
    { toFun := fun c => (tensorMap LinearMap.id (rightMul Y c)).restrictScalars k
      map_add' := fun c c' => tensor_ext fun x (y : Y.carrier) =>
        (congrArg (tmul X (left Y) x) ((congrArg (· • y) (map_add (inr B (opposite C)) c c')).trans
          (add_smul _ _ y))).trans (map_add (tmul X (left Y) x) _ _)
      map_smul' := fun r c => tensor_ext fun x (y : Y.carrier) =>
        (congrArg (tmul X (left Y) x) ((congrArg (· • y) (map_smul (inr B (opposite C)) r c)).trans
          (smul_assoc r _ y))).trans (map_smul (tmul X (left Y) x) r _) }
    (tensor_ext fun x (y : Y.carrier) => congrArg (tmul X (left Y) x)
      ((congrArg (· • y) (map_one (inr B (opposite C)))).trans (one_smul _ y)))
    fun c c' => tensor_ext fun x (y : Y.carrier) => congrArg (tmul X (left Y) x)
      ((congrArg (· • y) (map_mul (inr B (opposite C)) c c')).trans (mul_smul _ _ y))

/-- The tensor product `X ⊗_B Y` of two bimodules: the tensor product of `X` with the left module
`Y`, with the right action of `C` on `Y`.

See more: qi-hopfological-algebra p.38
See more: qi-hopfological-algebra p.40 -/
def tensorBimodule (X : Bimodule A B) (Y : Bimodule B C) : Bimodule A C :=
  ofRightAction (tensor X (left Y)) (tensorRightAction X Y)
    (fun a c z => ((tensorMap LinearMap.id (rightMul Y c)).map_smul a z).symm)
    (fun i j c hc z hz => tensor_map_mem (tensorRightAction X Y c) (fun a b hab x hx y hy => by
      rw [← hab, add_left_comm]
      exact tmul_mem hx (Y.smul_mem (inr_mem hc) hy)) hz)
    fun c => LinearMap.congr_fun (tensor_ext
      (f := (tensor X (left Y)).d ∘ₗ tensorRightAction X Y c)
      (g := tensorRightAction X Y ((opposite C).d c) +
        tensorRightAction X Y c ∘ₗ (tensor X (left Y)).d) fun x (y : Y.carrier) => by
      let t := tmul X (left Y)
      let ρ := fun c => (rightMul Y c).restrictScalars k
      have h : (left Y).d (ρ c y) = ρ ((opposite C).d c) y + ρ c (Y.d y) :=
        (Y.leibniz _ y).trans (congrArg (· • y + _) (d_inr (A := B) c))
      change t (X.d x) (ρ c y) + t x ((left Y).d (ρ c y)) = t x (ρ ((opposite C).d c) y) +
        tensorRightAction X Y c (t (X.d x) y + t x (Y.d y))
      rw [h, map_add, map_add, add_left_comm]
      rfl)

end Published5.PDG
