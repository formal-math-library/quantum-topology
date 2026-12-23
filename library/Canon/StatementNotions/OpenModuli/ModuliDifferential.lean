/-
The category of chains on the moduli spaces of open surfaces as a differential graded category.
-/
import Canon.StatementNotions.OpenModuli.ModuliChains

/-!
# Chains on the moduli spaces of open surfaces as a differential graded category

## Main definitions

* `StatementNotions.OpenModuli.ModuliChains.chainDGCategory`: degrees and boundaries of chains.
-/

open CategoryTheory ChainFactorization

universe u

noncomputable section

namespace StatementNotions.OpenModuli.ModuliChains

open SurfaceChains

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

instance : Preadditive (ModuliChains K d L) where
  homGroup X Y :=
    inferInstanceAs (AddCommGroup ((moduliComplex K _ _).obj (det K d X.boundary Y.boundary)))
  add_comp _ _ _ f f' g := (SurfaceChains.comp K d _ _ _ g).map_add f f'
  comp_add _ _ _ f g g' := LinearMap.congr_fun ((SurfaceChains.comp K d _ _ _).map_add g g') f

instance : Linear K (ModuliChains K d L) where
  homModule X Y :=
    inferInstanceAs (Module K ((moduliComplex K _ _).obj (det K d X.boundary Y.boundary)))
  smul_comp _ _ _ r f g := (SurfaceChains.comp K d _ _ _ g).map_smul r f
  comp_smul _ _ _ f r g := LinearMap.congr_fun ((SurfaceChains.comp K d _ _ _).map_smul r g) f

/-- The category `O^d_Λ` of chains as a differential graded category.  A chain on the moduli space
has the dimension of its simplices plus the degree of its determinant lines as its degree, and the
alternating sum of its faces as its boundary.

See more: costello-tcft-calabi-yau p.20
Convention: composition is written with the first morphism first, so `d (f ≫ g) = f ≫ d g + (-1)^|g| d f ≫ g`. Disjoint union is given by a definition of its own. -/
instance chainDGCategory : ChainDGCategory K (ModuliChains K d L) where
  homDeg X Y := (moduliComplex K _ _).deg (det K d X.boundary Y.boundary)
  decomposition X Y := (moduliComplex K _ _).decomposition (det K d X.boundary Y.boundary)
  d X Y := (moduliComplex K _ _).d (det K d X.boundary Y.boundary)
  d_mem := (moduliComplex K _ _).d_mem
  d_d := (moduliComplex K _ _).d_d
  id_mem X := strips_mem (.refl X.boundary.1)
  comp_mem hf hg := by
    rw [add_comm]
    exact SurfaceChains.comp_mem hg hf
  d_comp f g hg := boundary_comp hg f

end StatementNotions.OpenModuli.ModuliChains

end
