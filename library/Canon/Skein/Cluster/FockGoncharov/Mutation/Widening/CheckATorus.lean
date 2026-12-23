import Canon.Skein.Cluster.FockGoncharov.Mutation
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

namespace ClusterEnsemble.LatticeSeed

open AlgebraicGeometry CategoryTheory MonObj

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] (s : LatticeSeed I Λ)

omit [DecidableEq I] in
/-- The group law of the seed A-torus `A_Λ = Spec ℤ[Λ°]` over `Spec ℤ` (Mathlib's group-scheme
structure on `A_Λ`, from the Hopf algebra `ℤ[Λ°]`) is `Spec` of the comultiplication of `ℤ[Λ°]`,
and this comultiplication sends each monomial `X^v` to `X^v ⊗ X^v`; its unit is `Spec` of the
counit, which sends each `X^v` to `1`. This is the statement `xTorus_groupLaw` of the seed X-torus
with the lattice `Λ` replaced by `Λ°`, for every seed.
Catalogue: qt-def-cluster-a-torus-of-a-seed. -/
theorem aTorus_groupLaw :
    μ[s.aTorus.asOver (Spec (.of ℤ))].left =
      (pullbackSpecIso ℤ (AddMonoidAlgebra ℤ s.quasidualLattice)
          (AddMonoidAlgebra ℤ s.quasidualLattice)).hom ≫
        Spec.map (CommRingCat.ofHom
          (Bialgebra.comulAlgHom ℤ (AddMonoidAlgebra ℤ s.quasidualLattice))) ∧
    (∀ v : s.quasidualLattice,
      Bialgebra.comulAlgHom ℤ (AddMonoidAlgebra ℤ s.quasidualLattice)
          (AddMonoidAlgebra.single v 1) =
        AddMonoidAlgebra.single v 1 ⊗ₜ[ℤ] AddMonoidAlgebra.single v 1) ∧
    η[s.aTorus.asOver (Spec (.of ℤ))].left =
      Spec.map (CommRingCat.ofHom
        (Bialgebra.counitAlgHom ℤ (AddMonoidAlgebra ℤ s.quasidualLattice))) ∧
    ∀ v : s.quasidualLattice,
      Bialgebra.counitAlgHom ℤ (AddMonoidAlgebra ℤ s.quasidualLattice)
        (AddMonoidAlgebra.single v 1) = 1 :=
  ⟨mul_spec_asOver_spec_left, fun v => by simp, one_spec_asOver_spec_left, fun v => by simp⟩

/-- For every seed and every commutative ring `K`, the map sending an additive map
`a : Λ° →+ Additive Kˣ` to the family `(a(f_i))_{i ∈ I}` of its values on the quasidual basis
`f_i` is a bijection onto `I → Kˣ`. So the points `Hom(Λ°, Kˣ)` of the seed A-torus are the points
`(Kˣ)^I` of the feed A-torus `(𝔾_m)^I`, the coordinate `i` being `A_i = a(f_i)`.
Catalogue: qt-def-cluster-a-torus-of-a-seed. -/
theorem aTorus_points_family_bijective {K : Type} [CommRing K] :
    Function.Bijective fun a : s.quasidualLattice →+ Additive Kˣ =>
      fun i : I => (a (s.quasidualBasis i)).toMul := by
  refine ⟨fun a b h => ?_, fun f => ?_⟩
  · refine AddMonoidHom.toIntLinearMap_injective (s.quasidualBasis.ext fun i => ?_)
    exact Additive.toMul.injective (congrFun h i)
  · refine ⟨(s.quasidualBasis.constr ℤ fun i => Additive.ofMul (f i)).toAddMonoidHom,
      funext fun i => ?_⟩
    simp only [LinearMap.toAddMonoidHom_coe, Module.Basis.constr_basis, toMul_ofMul]

end ClusterEnsemble.LatticeSeed
