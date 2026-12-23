/-
The braiding that an R-matrix gives on the modules of a Hopf monad.
-/
import Canon.Lemmas.CategoryTheory.RMatrixBraiding

/-!
# The braided category of modules of a quasitriangular Hopf monad

Let `R` be an R-matrix of a Hopf monad `T` on a monoidal category with duals.

* `Published.HopfMonad.moduleBraiding`: the isomorphism `(s ⊗ r) R_{M,N} : M ⊗ N ≅ N ⊗ M` of two
  modules `(M, r)` and `(N, s)`.
* `Published.HopfMonad.modulesBraidedCategory`: the monoidal category of modules, braided by these
  isomorphisms.
-/

universe v u

noncomputable section

open CategoryTheory MonoidalCategory Monad

namespace Published.HopfMonad

attribute [local instance] Monad.Algebra.monoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {T : Monad C} [T.toFunctor.OplaxMonoidal] [T.IsHopfMonad]
  {R : ∀ X Y : C, X ⊗ Y ⟶ T.obj Y ⊗ T.obj X}

/-- The *braiding of two modules* `(M, r)` and `(N, s)` of a Hopf monad with an R-matrix `R`: the
isomorphism of modules `(s ⊗ r) R_{M,N} : M ⊗ N ≅ N ⊗ M`.

See more: bruguieres-virelizier-quantum-double-hopf p.15 -/
def moduleBraiding (hR : T.IsRMatrix R) (M N : T.Algebra) : M ⊗ N ≅ N ⊗ M :=
  haveI := isIso_rMatrixAction_of_rightRigid hR.natural hR.tensor_left hR.unit_left M N
  Algebra.isoMk (asIso (R M.A N.A ≫ (N.a ⊗ₘ M.a)))
    (hR.action_linear M.assoc.symm N.assoc.symm)

/-- The braidings of two modules are those of a braided category. -/
theorem exists_braiding_eq (hR : T.IsRMatrix R) :
    ∃ b : BraidedCategory T.Algebra, b.braiding = moduleBraiding hR := by
  obtain ⟨b, hb⟩ := hR.exists_braidedCategory
  refine ⟨b, ?_⟩
  ext M N
  exact hb M N

/-- The *braided category of modules* of a Hopf monad with an R-matrix `R`: the monoidal category of
modules with the braiding `(s ⊗ r) R_{M,N}` of the modules `(M, r)` and `(N, s)`.

See more: bruguieres-virelizier-quantum-double-hopf p.15 -/
@[instance_reducible]
def modulesBraidedCategory (hR : T.IsRMatrix R) : BraidedCategory T.Algebra where
  braiding := moduleBraiding hR
  braiding_naturality_right M _ _ f := by
    obtain ⟨b, hb⟩ := exists_braiding_eq hR
    simpa only [← hb] using b.braiding_naturality_right M f
  braiding_naturality_left f N := by
    obtain ⟨b, hb⟩ := exists_braiding_eq hR
    simpa only [← hb] using b.braiding_naturality_left f N
  hexagon_forward M N P := by
    obtain ⟨b, hb⟩ := exists_braiding_eq hR
    simpa only [← hb] using b.hexagon_forward M N P
  hexagon_reverse M N P := by
    obtain ⟨b, hb⟩ := exists_braiding_eq hR
    simpa only [← hb] using b.hexagon_reverse M N P

end Published.HopfMonad
