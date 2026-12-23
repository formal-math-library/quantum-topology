import Canon.RepresentationTheory.GeometricLanglands.Oper.Module

universe u

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction Opposite Functor.OplaxLeftLinear

namespace AlgebraicGeometry.OpModule

/-- The empty space: no point with values in any ring. -/
def sanityEmptySpace : CommRingCat.{0} ⥤ Type := (Functor.const _).obj PEmpty

/-- On the empty space there is at most one map between two `O^p`-modules: `Mp(∅, O)` is the
terminal category up to equivalence. -/
theorem hom_subsingleton_emptySpace (P Q : OpModule sanityEmptySpace) : Subsingleton (P ⟶ Q) :=
  ⟨fun f g => by
    ext a
    exact PEmpty.elim a.unop.unop.2⟩

/-- Support spreads along base change: if an `O^p`-module vanishes at a test scheme `Spec R → X`,
it vanishes at every `Spec S → Spec R → X`, since `P(S) ≅ S ⊗_R P(R)`. -/
theorem subsingleton_obj_of_map {X : CommRingCat.{u} ⥤ Type u} (P : OpModule X)
    {a b : (X.Elements)ᵒᵖᵒᵖ} (f : a ⟶ b) [Subsingleton (P.obj.obj a)] :
    Subsingleton (P.obj.obj b) := by
  have : IsIso (P.obj.baseChangeComparison f) := P.property f
  have : (ModuleCat.extendScalars.{u, u, u}
      ((testRing X ⋙ forget₂ _ RingCat).map f).hom).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} _).isLeftAdjoint
  have hz : IsZero ((ModuleCat.extendScalars.{u, u, u}
      ((testRing X ⋙ forget₂ _ RingCat).map f).hom).obj (P.obj.obj a)) :=
    Functor.map_isZero _ (ModuleCat.isZero_of_subsingleton _)
  exact ModuleCat.subsingleton_of_isZero (hz.of_iso (asIso (P.obj.baseChangeComparison f)).symm)

/-- The unit `O_X` of `Mp(X, O)` is flat: each value `R` is flat over `R` (not over the base). -/
theorem isFlat_unit (X : CommRingCat.{u} ⥤ Type u) : OpModule.isFlat (𝟙_ (OpModule X)) :=
  fun a => inferInstanceAs (Module.Flat ((testRing X ⋙ forget₂ _ RingCat).obj a)
    ((testRing X ⋙ forget₂ _ RingCat).obj a))

end AlgebraicGeometry.OpModule

namespace AlgebraicGeometry.FlatOpModule

/-- The inflation `P' → P` of a conflation of `Mp_fl(X, O)` is injective at every test scheme
`Spec R → X`: conflations are short exact, not merely exact in the middle. -/
theorem IsConflation.injective_f {X : CommRingCat.{u} ⥤ Type u}
    {S : ShortComplex (FlatOpModule X)} (hS : IsConflation S) (e : (X.Elements)ᵒᵖᵒᵖ) :
    Function.Injective (S.f.hom.hom.app e).hom :=
  (ModuleCat.mono_iff_injective _).1 (hS e).mono_f

end AlgebraicGeometry.FlatOpModule

namespace CategoryTheory.ModuleFunctor

/-- For the regular module (`A = B = M = N`, `π = 𝟭`), (3.16) sends `m` to `b ↦ b ⊗ m`, whose
`A`-linear structure `(a ⊗ b) ⊗ m ≅ a ⊗ (b ⊗ m)` is the associator. -/
theorem tautological_regular_δₗ {C : Type*} [Category* C] [MonoidalCategory C] (m a b : C) :
    δₗ ((tautological C (𝟭 C) (fun g a b => associator_naturality_right a b g)).obj
      m).toFunctor a b = (α_ a b m).hom :=
  Category.comp_id _

/-- (3.16) evaluated at the unit of `B` recovers `π`: `(3.16)(m)(𝟙) = π(𝟙 ⊙ m) ≅ π(m)`. -/
theorem tautological_obj_unit_iso (A : Type*) [Category* A] [MonoidalCategory A] {B : Type*}
    [Category* B] [MonoidalCategory B] {M N : Type*} [Category* M] [Category* N]
    [MonoidalLeftAction A B] [MonoidalLeftAction B M] [MonoidalLeftAction A M]
    [MonoidalLeftAction A N] [∀ m : M, (actionRight B m).LeftLinear A] (π : M ⥤ N)
    [π.LeftLinear A]
    (hnat : ∀ {m m' : M} (g : m ⟶ m') (a : A) (b : B),
      ((curriedAction B M).flip.map g).app (a ⊙ₗ b) ≫ δₗ (actionRight B m') a b =
        δₗ (actionRight B m) a b ≫ a ⊴ₗ ((curriedAction B M).flip.map g).app b)
    (m : M) : Nonempty (((tautological A π hnat).obj m).toFunctor.obj (𝟙_ B) ≅ π.obj m) :=
  ⟨π.mapIso (λₗ[B] m)⟩

end CategoryTheory.ModuleFunctor
