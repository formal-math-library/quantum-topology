import Canon.Hopf.DualHopfAlgCat
import Canon.RingTheory.HopfAlgebra.Drinfeld.DualHopf
import Mathlib.RingTheory.Bialgebra.Equiv
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.GroupTheory.Perm.Fin

noncomputable section

open TensorProduct

namespace RingTheory.HopfAlgebra.Drinfeld.DualHopf.Sanity

section General

variable (R : Type) [CommRing R] (A : Type) [Ring A] [HopfAlgebra R A] [Module.Free R A]
  [Module.Finite R A]

/-- The three instances are found by inference. -/
example : Coalgebra R (WithConv (Module.Dual R A)) := inferInstance
example : Bialgebra R (WithConv (Module.Dual R A)) := inferInstance
example : HopfAlgebra R (WithConv (Module.Dual R A)) := inferInstance

/-- The maps are the standing ones: the body of `dualComul` is not replaced. -/
example : (Coalgebra.comul (R := R) (A := WithConv (Module.Dual R A))) =
    HopfAlgebra.dualComul R A := rfl
example : (Coalgebra.counit (R := R) (A := WithConv (Module.Dual R A))) =
    HopfAlgebra.dualCounit R A := rfl
example : (HopfAlgebra.antipode R (A := WithConv (Module.Dual R A))) =
    HopfAlgebra.dualAntipode R (B := A) := rfl

/-- The product is Mathlib's convolution product. -/
example (f g : WithConv (Module.Dual R A)) :
    f * g = WithConv.toConv (LinearMap.mul' R R ∘ₗ TensorProduct.map f.ofConv g.ofConv ∘ₗ
      Coalgebra.comul) := rfl

/-- The coproduct of `A*` is the transpose of the product of `A`: `⟨Δ f, a ⊗ b⟩ = f (a * b)`. -/
example (f : WithConv (Module.Dual R A)) (a b : A) :
    TensorProduct.dualDistrib R A A
        (TensorProduct.map (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap
          (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap (Coalgebra.comul f)) (a ⊗ₜ b) =
      f.ofConv (a * b) :=
  HopfAlgebra.dualDistrib_dualComul f a b

/-- The unit of `A*` is the counit of `A`. -/
example (a : A) : (1 : WithConv (Module.Dual R A)).ofConv a = Coalgebra.counit (R := R) a := by
  simp [LinearMap.convOne_def]

/-- `algebraMap R A*` sends `r` to `r • ε`. -/
example (r : R) (a : A) :
    (algebraMap R (WithConv (Module.Dual R A)) r).ofConv a = r * Coalgebra.counit (R := R) a := by
  simp [Algebra.algebraMap_eq_smul_one, LinearMap.convOne_def]

/-- The counit of `A*` is evaluation at `1`. -/
example (f : WithConv (Module.Dual R A)) : Coalgebra.counit (R := R) f = f.ofConv 1 := rfl

end General

/-- Link. The linear forms with this structure are the dual Hopf algebra `Hopf.dualHopfAlgebra`: the
identity on linear forms is an isomorphism of bialgebras. -/
theorem exists_bialgEquiv_dualHopfAlgebra {R A : Type*} [CommRing R] [Ring A] [HopfAlgebra R A]
    [Module.Free R A] [Module.Finite R A] :
    ∃ e : WithConv (Module.Dual R A) ≃ₐc[R] Hopf.dualHopfAlgebra R A,
      ∀ (f : WithConv (Module.Dual R A)) (a : A),
        Hopf.Dual.linearEquiv R A (e f) a = f.ofConv a := by
  let e : WithConv (Module.Dual R A) ≃ₐ[R] Hopf.Dual R A :=
    AlgEquiv.ofLinearEquiv ((WithConv.linearEquiv R (Module.Dual R A)).trans
      (Hopf.Dual.linearEquiv R A).symm) rfl fun _ _ => rfl
  refine ⟨BialgEquiv.ofAlgEquiv e (AlgHom.ext fun _ => rfl) (AlgHom.ext fun f =>
    Hopf.Dual.tensor_ext fun x y => ?_), fun _ _ => rfl⟩
  have h (t : WithConv (Module.Dual R A) ⊗[R] WithConv (Module.Dual R A)) :
      Hopf.Dual.dualDistrib R A (TensorProduct.map e.toLinearMap e.toLinearMap t) =
        TensorProduct.dualDistrib R A A
          (TensorProduct.map (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap
            (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap t) := by
    induction t with
    | zero => simp
    | tmul f g => rfl
    | add s t hs ht => simp only [map_add, hs, ht]
  exact (congrArg (fun φ => φ (x ⊗ₜ y)) (h _)).trans
    ((HopfAlgebra.dualDistrib_dualComul f x y).trans
      (Hopf.Dual.dualDistrib_comul_tmul R A (e f) x y).symm)

section GroupAlgebra

variable (k : Type) [Field k] (G : Type) [Group G] [Fintype G]

/-- Example: the dual of the group algebra of a finite group is a Hopf algebra. -/
example : HopfAlgebra k (WithConv (Module.Dual k (MonoidAlgebra k G))) := inferInstance

/-- A computed row: the product on `k[G]*` is pointwise on the group elements. -/
example (f g : WithConv (Module.Dual k (MonoidAlgebra k G))) (x : G) :
    (f * g).ofConv (MonoidAlgebra.single x 1) =
      f.ofConv (MonoidAlgebra.single x 1) * g.ofConv (MonoidAlgebra.single x 1) := by
  simp [LinearMap.convMul_apply]

/-- `Fun(G)`, taken as `k[G]*` (the print: `(Fun(G))*` is the group algebra of `G`), is finite
over `k`. -/
instance instFiniteFun : Module.Finite k (WithConv (Module.Dual k (MonoidAlgebra k G))) :=
  Module.Finite.equiv (WithConv.linearEquiv k _).symm

/-- The source's own example: `A = Fun(G)`; its dual `A*` is a Hopf algebra. -/
example :
    HopfAlgebra k (WithConv (Module.Dual k (WithConv (Module.Dual k (MonoidAlgebra k G))))) :=
  inferInstance

/-- The element of `Fun(G)*` given by evaluation at `a ∈ k[G]`. -/
def ev (a : MonoidAlgebra k G) :
    WithConv (Module.Dual k (WithConv (Module.Dual k (MonoidAlgebra k G)))) :=
  WithConv.toConv (Module.Dual.eval k (MonoidAlgebra k G) a ∘ₗ
    (WithConv.linearEquiv k (Module.Dual k (MonoidAlgebra k G))).toLinearMap)

/-- Evaluation is multiplicative: `ev a * ev b = ev (a * b)` in `Fun(G)*`. -/
theorem ev_mul (a b : MonoidAlgebra k G) : ev k G a * ev k G b = ev k G (a * b) := by
  refine WithConv.ext (LinearMap.ext fun φ => ?_)
  have key : ∀ t : WithConv (Module.Dual k (MonoidAlgebra k G)) ⊗[k]
      WithConv (Module.Dual k (MonoidAlgebra k G)),
      LinearMap.mul' k k (TensorProduct.map (ev k G a).ofConv (ev k G b).ofConv t) =
        TensorProduct.dualDistrib k _ _
          (TensorProduct.map
            (WithConv.linearEquiv k (Module.Dual k (MonoidAlgebra k G))).toLinearMap
            (WithConv.linearEquiv k (Module.Dual k (MonoidAlgebra k G))).toLinearMap t)
          (a ⊗ₜ b) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul g h => rfl
    | add x y hx hy => simp only [map_add, hx, hy, LinearMap.add_apply]
  rw [LinearMap.convMul_apply, key]
  exact HopfAlgebra.dualDistrib_dualComul φ a b

/-- For `G` non-commutative, `A* = Fun(G)*` is non-commutative (the print: `(Fun(G))*` is
commutative iff `G` is). -/
theorem funDual_not_comm (x y : G) (h : x * y ≠ y * x) :
    ev k G (MonoidAlgebra.single x 1) * ev k G (MonoidAlgebra.single y 1) ≠
      ev k G (MonoidAlgebra.single y 1) * ev k G (MonoidAlgebra.single x 1) := by
  classical
  rw [ev_mul, ev_mul, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
  intro hxy
  have := congrArg (fun F => F.ofConv (WithConv.toConv (Finsupp.lapply (x * y) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap))) hxy
  simp [ev, MonoidAlgebra.coeffLinearEquiv, h.symm] at this

/-- A concrete non-commutative `G`: the symmetric group on three letters. -/
example : ∃ f g : WithConv (Module.Dual k (WithConv (Module.Dual k
    (MonoidAlgebra k (Equiv.Perm (Fin 3)))))), f * g ≠ g * f :=
  ⟨_, _, funDual_not_comm k (Equiv.Perm (Fin 3)) (Equiv.swap 0 1) (Equiv.swap 1 2) (by decide)⟩

end GroupAlgebra

end RingTheory.HopfAlgebra.Drinfeld.DualHopf.Sanity
