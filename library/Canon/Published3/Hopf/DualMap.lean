/-
The transpose of a homomorphism of finite free bialgebras.
-/
import Canon.Hopf.DualHopfAlgebra

/-!
# The transpose of a homomorphism of bialgebras

The dual of a bialgebra that is finite and free as a module is again a bialgebra, and a homomorphism
of such bialgebras has a transpose, which goes the other way. For the coordinate rings of finite
group schemes the duals are the group algebras, and the transpose of the comorphism of a
homomorphism `G → G'` is the map from the group algebra of `G` to that of `G'`.

## Main definition

* `Published3.dualMap f`: the transpose of `f`.
-/

namespace Published3

open TensorProduct

variable {R H K : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring K] [Bialgebra R K]

/-- The transpose of a homomorphism of bialgebras as a homomorphism of the dual algebras. -/
noncomputable def dualAlgHom (f : H →ₐc[R] K) : Hopf.Dual R K →ₐ[R] Hopf.Dual R H :=
  AlgHom.ofLinearMap
    ((Hopf.Dual.linearEquiv R H).symm.toLinearMap ∘ₗ (f : H →ₗ[R] K).dualMap ∘ₗ
      (Hopf.Dual.linearEquiv R K).toLinearMap)
    (by ext x; simp)
    fun φ ψ => congrArg WithConv.toConv
      (LinearMap.convMul_comp_coalgHom_distrib φ ψ (f : H →ₗc[R] K))

/-- The values of the transpose. -/
theorem dualAlgHom_apply (f : H →ₐc[R] K) (φ : Hopf.Dual R K) (x : H) :
    dualAlgHom f φ x = φ (f x) :=
  rfl

/-- The **transpose** of a homomorphism `f : H → K` of bialgebras that are finite and free as
modules: the homomorphism `φ ↦ φ ∘ f` from the dual bialgebra of `K` to that of `H`.

Original citation: Jantzen, Representations of Algebraic Groups.
See more: Grinberg–Reiner, Hopf Algebras in Combinatorics, arXiv:1409.8356, Section 1.6; Exercise
1.6.1(d) -/
noncomputable def dualMap [Module.Free R H] [Module.Finite R H] [Module.Free R K]
    [Module.Finite R K] (f : H →ₐc[R] K) : Hopf.Dual R K →ₐc[R] Hopf.Dual R H :=
  BialgHom.ofAlgHom (dualAlgHom f)
    (AlgHom.ext fun φ => by
      change dualAlgHom f φ 1 = φ 1
      rw [dualAlgHom_apply, map_one])
    (AlgHom.ext fun φ => Hopf.Dual.tensor_ext fun x y => by
      have key (t : Hopf.Dual R K ⊗[R] Hopf.Dual R K) :
          Hopf.Dual.dualDistrib R H
              (Algebra.TensorProduct.map (dualAlgHom f) (dualAlgHom f) t) (x ⊗ₜ y) =
            Hopf.Dual.dualDistrib R K t (f x ⊗ₜ f y) := by
        induction t with
        | zero => simp
        | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
        | tmul a b => simp [dualAlgHom_apply]
      refine (key _).trans ?_
      refine (Hopf.Dual.dualDistrib_comul_tmul R K φ (f x) (f y)).trans ?_
      refine Eq.trans ?_ (Hopf.Dual.dualDistrib_comul_tmul R H (dualAlgHom f φ) x y).symm
      rw [dualAlgHom_apply, map_mul f])

end Published3
