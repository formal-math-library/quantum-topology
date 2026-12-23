import Canon.CategoryTheory.Monoidal.Fusion.Grading
import Canon.CategoryTheory.Monoidal.TensorCategory.Multiring
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.RepresentationTheory.FDRep

namespace QT.Witnesses.CategoryTheory.Monoidal.Fusion.Subcategory

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.Limits

variable {k : Type} [Field k] {G : Type} [Group G]

/-- The representations on which every element of `N` acts trivially; for `N` normal
this is `Rep(G/N) ⊆ Rep(G)`. -/
def trivialOn (N : Subgroup G) : ObjectProperty (Action (FGModuleCat k) G) :=
  fun X => ∀ n ∈ N, X.ρ n = 𝟙 X.V

/-- The permutation representation `ℚ[Fin 3]` of `S₃`. -/
noncomputable abbrev permRep : FDRep ℚ (Equiv.Perm (Fin 3)) :=
  FDRep.of (Representation.ofMulAction ℚ (Equiv.Perm (Fin 3)) (Fin 3))

/-- Non-instance: `A₃` acts non-trivially on `ℚ[Fin 3]`, so `Rep_ℚ(S₃/A₃) ≠ Rep_ℚ(S₃)`. -/
theorem permRep_not_mem_repS3A3 :
    ¬ trivialOn (k := ℚ) (Subgroup.zpowers (finRotate 3)) permRep := fun h => by
  have h1 : Representation.ofMulAction ℚ (Equiv.Perm (Fin 3)) (Fin 3) (finRotate 3) =
      LinearMap.id := by
    have := congrArg (fun f => f.hom.hom) (h _ (Subgroup.mem_zpowers _))
    exact this
  have h2 := LinearMap.congr_fun h1 (MonoidAlgebra.single (0 : Fin 3) (1 : ℚ))
  rw [Representation.ofMulAction_single, LinearMap.id_apply] at h2
  have h3 := MonoidAlgebra.single_left_injective (one_ne_zero (α := ℚ)) h2
  exact absurd h3 (by decide)

end QT.Witnesses.CategoryTheory.Monoidal.Fusion.Subcategory
