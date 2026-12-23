import Canon.RingTheory.Frobenius.Form
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Restriction, induction and `(Res, Ind)` adjunctions

For a ring `A` on which a ring `B` acts through the ring map `b ↦ b • 1`, this file defines the
restriction functor from `A`-modules to `B`-modules, the induction functor `M ↦ A ⊗_B M` in the
other direction, and the type of adjunctions in which the restriction is the left adjoint and
the induction the right adjoint.
-/

universe u v w w'

open CategoryTheory TensorProduct

namespace Module.Induced

variable (B : Type u) (A : Type v) [Ring B] [Ring A] [Module B A] [IsScalarTower B A A]
  {M : Type w} {N : Type w'} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]

/-- The `A`-linear map `A ⊗_B M → A ⊗_B N` induced by a `B`-linear map `g : M → N`: it sends the
class of `a ⊗ m` to the class of `a ⊗ g(m)`. -/
noncomputable def map (g : M →ₗ[B] N) : Induced B A M →ₗ[A] Induced B A N :=
  Submodule.mapQ _ _ (AlgebraTensorModule.lTensor A A g.toAddMonoidHom.toIntLinearMap)
    (Submodule.span_le.2 <| by
      rintro _ ⟨⟨a, b, m⟩, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      refine Submodule.subset_span ⟨(a, b, g m), ?_⟩
      simp only [AlgebraTensorModule.coe_lTensor, map_sub, LinearMap.lTensor_tmul,
        AddMonoidHom.coe_toIntLinearMap, LinearMap.toAddMonoidHom_coe, map_smul])

end Module.Induced

namespace ModuleCat

variable (B : Type u) (A : Type v) [Ring B] [Ring A] [Module B A] [IsScalarTower B A A]

/-- The restriction functor `Res^A_B` from `A`-modules to `B`-modules: the restriction of
scalars along the ring map `b ↦ b • 1` from `B` to `A`. It regards an `A`-module as a
`B`-module and leaves the maps unchanged. -/
noncomputable abbrev ResIndAdjunction.res : ModuleCat.{w} A ⥤ ModuleCat.{w} B :=
  restrictScalars (RingHom.smulOneHom : B →+* A)

/-- The induction functor `Ind^A_B` from `B`-modules to `A`-modules: it sends a `B`-module `M`
to `A ⊗_B M`, on which `A` acts by left multiplication on the first factor, and a `B`-linear
map `g` to `a ⊗ m ↦ a ⊗ g(m)`. -/
noncomputable def ResIndAdjunction.ind : ModuleCat.{w} B ⥤ ModuleCat.{max v w} A where
  obj M := of A (Module.Induced B A M)
  map g := ofHom (Module.Induced.map B A g.hom)
  map_id _ := hom_ext <| Submodule.linearMap_qext _ <| AlgebraTensorModule.ext fun _ _ => rfl
  map_comp _ _ := hom_ext <| Submodule.linearMap_qext _ <| AlgebraTensorModule.ext fun _ _ => rfl

/-- A `(Res, Ind)` adjunction for a ring `A` over a ring `B`: an adjunction between the
restriction functor `Res^A_B` from `A`-modules to `B`-modules and the induction functor
`Ind^A_B`, `M ↦ A ⊗_B M`, from `B`-modules to `A`-modules, in which the restriction is the left
adjoint and the induction the right adjoint.
Convention: the map `B → A` is `b ↦ b • 1` for an action of `B` on `A` with `b • (a a') = (b • a) a'` (every ring map `B → A` arises so; no base ring `k` is fixed), and `A ⊗_B M` is `Module.Induced B A M`, a quotient of `A ⊗_ℤ M`.
See more: rouquier-2-kac-moody p.16 -/
def ResIndAdjunction : Type _ :=
  ResIndAdjunction.res.{u, v, max v w} B A ⊣ ResIndAdjunction.ind.{u, v, max v w} B A

end ModuleCat
