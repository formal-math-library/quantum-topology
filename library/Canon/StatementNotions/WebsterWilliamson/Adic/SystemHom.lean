import Canon.Lemmas.StatementNotions.WebsterWilliamson.DualComplex.HomModules

/-!
# The complex of the maps between two complexes of `ℓ`-adic systems

Let `O` be the ring of integers of an extension of the field of `ℓ`-adic numbers. The maps between
two complexes of modules over the projective system of the rings `O / ℓ ^ m` form a complex of such
modules.

## Main definitions

* `WebsterWilliamson.Adic.homSystem S F E`: the complex `Hom(K, L)` of `ℓ`-adic systems, as a functor
  of the complexes `K` and `L`.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.Adic

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

/-- The complex of the maps between two complexes of `ℓ`-adic systems, as a complex of Weil
sheaves. -/
def weilHom : (CochainComplex (ModuleSystem S F E) ℤ)ᵒᵖ × CochainComplex (ModuleSystem S F E) ℤ ⥤
    CochainComplex (WeilSystem S F (IntegerRing E)) ℤ :=
  ((IsModule ℓ).ι.mapHomologicalComplex _).op.prod ((IsModule ℓ).ι.mapHomologicalComplex _) ⋙
    Weil.homSystem S F (IntegerRing E)

/-- The complex `Hom(K, L)` of the maps between two complexes `K` and `L` of modules over the
projective system of the rings `O / ℓ ^ m`, as a functor. -/
def homSystem : (CochainComplex (ModuleSystem S F E) ℤ)ᵒᵖ × CochainComplex (ModuleSystem S F E) ℤ ⥤
    CochainComplex (ModuleSystem S F E) ℤ :=
  liftComplexes (weilHom S F E) (isModule_homSystem rfl)

end WebsterWilliamson.Adic
