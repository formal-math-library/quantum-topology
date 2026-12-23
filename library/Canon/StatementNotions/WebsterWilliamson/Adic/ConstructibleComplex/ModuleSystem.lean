import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.ScaledSystem
import Canon.StatementNotions.WebsterWilliamson.Coefficients
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.CategoryTheory.Abelian.Subcategory

/-!
# Systems of modules over the quotients by the powers of a prime number

Let `O` be the ring of integers of an extension of the field of `ℓ`-adic numbers. The rings
`O / ℓ ^ m` form a projective system. It is a ring in the topos of the projective systems of Weil
sheaves on a quotient stack, and its modules are the systems where `ℓ ^ m` kills the `m`-th sheaf.
They form an abelian category with enough injective objects.

A complex of flat modules is normalised, if the reduction of its members modulo `ℓ ^ m` is the
member before, up to quasi-isomorphism.

## Main definitions

* `WebsterWilliamson.Adic.IsModule ℓ`: the modules over the projective system of the rings
  `R / ℓ ^ m`.
* `WebsterWilliamson.Adic.ModuleSystem S F E`: those over the integers of an extension `E`.
* `WebsterWilliamson.Adic.IsTorsionFree V`: the `ℓ`-adic sheaf `V` has no torsion.
* `Supplements.ModuleSystem.IsFlat V`: the members of `V` are flat.
* `Supplements.ModuleSystem.IsNormalised P`: the complex `P` is normalised.
-/

open CategoryTheory Limits Opposite FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Adic

variable {k : Type} [Field k] [Fintype k]

section

variable {S : QuotientStack k} {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  {R : Type} [CommRing R] (ℓ : ℕ)

/-- A Weil system of sheaves of `R`-modules is a module over the projective system of the rings
`R / ℓ ^ m`, if `ℓ ^ m` kills its `m`-th member. -/
def IsModule : ObjectProperty (WeilSystem S F R) := fun V ↦
  ∀ m : ℕ, ℓ ^ m • 𝟙 (V.obj.a.obj (op m)) = 0

instance : (IsModule ℓ : ObjectProperty (WeilSystem S F R)).IsClosedUnderSubobjects :=
  isClosedUnderSubobjects_of_smul fun _ ↦ Iff.rfl

instance : (IsModule ℓ : ObjectProperty (WeilSystem S F R)).IsClosedUnderQuotients :=
  isClosedUnderQuotients_of_smul fun _ ↦ Iff.rfl

instance : (IsModule ℓ : ObjectProperty (WeilSystem S F R)).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape _ _ := isClosedUnderLimitsOfShape_of_smul (fun _ ↦ Iff.rfl) _

instance : (IsModule ℓ : ObjectProperty (WeilSystem S F R)).ContainsZero where
  exists_zero := ⟨_, isZero_zero _, fun m ↦
    ((forgetSystem S F R ⋙ (evaluation _ _).obj (op m)).map_isZero (isZero_zero _)).eq_of_src _ _⟩

instance : Abelian (IsModule ℓ : ObjectProperty (WeilSystem S F R)).FullSubcategory := inferInstance

/-- A shortcut: with the other path to this instance, the zero morphisms of functors take minutes to
check. -/
instance : HasZeroMorphisms (IsModule ℓ : ObjectProperty (WeilSystem S F R)).FullSubcategory :=
  Preadditive.preadditiveHasZeroMorphisms

instance : EnoughInjectives (IsModule ℓ : ObjectProperty (WeilSystem S F R)).FullSubcategory :=
  enoughInjectives_of_smul fun _ ↦ Iff.rfl

instance : HasDerivedCategory (IsModule ℓ : ObjectProperty (WeilSystem S F R)).FullSubcategory :=
  .standard _

end

/-- The Weil systems that are modules over the projective system of the rings `O / ℓ ^ m`, for the
ring `O` of integers of an extension `E` of the field of `ℓ`-adic numbers. -/
abbrev ModuleSystem (S : QuotientStack k) (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F]
    {ℓ : ℕ} [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) : Type 1 :=
  (IsModule ℓ : ObjectProperty (WeilSystem S F (IntegerRing E))).FullSubcategory

/-- An `ℓ`-adic sheaf has no torsion, if a section of the next member that `ℓ` kills vanishes in the
`m`-th member, that is, modulo `ℓ ^ m`. -/
def IsTorsionFree {S : QuotientStack k} {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
    {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
    (V : ModuleSystem S F E) : Prop :=
  ∀ (m : ℕ) (p : (QuotientStack.LisseEtale S F)ᵒᵖ) (s : (V.obj.obj.a.obj (op (m + 1))).obj.obj p),
    ℓ • s = 0 → (V.obj.obj.a.map (homOfLE m.le_succ).op).hom.app p s = 0

end WebsterWilliamson.Adic

namespace Supplements.ModuleSystem

open WebsterWilliamson Adic

variable {k : Type} [Field k] [Fintype k]

section

variable (S : QuotientStack k) (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ}
  [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

/-- The `m`-th member of a system of modules: a sheaf of modules over `O / ℓ ^ m`. -/
abbrev member (m : ℕ) : ModuleSystem S F E ⥤
    Sheaf (QuotientStack.lisseEtaleTopology S F) (ModuleCat.{0} (IntegerRing E)) :=
  ObjectProperty.ι _ ⋙ forgetSystem S F _ ⋙ (evaluation _ _).obj (op m)

/-- The transition map of a system of modules from the member after the `m`-th one to the `m`-th
member. -/
abbrev transition (m : ℕ) : member S F E (m + 1) ⟶ member S F E m :=
  Functor.whiskerLeft _ (Functor.whiskerLeft _ ((evaluation _ _).map (homOfLE m.le_succ).op))

end

variable {S : QuotientStack k} {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ}
  [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

/-- A system consists of flat modules over the rings `O / ℓ ^ m`, if the following holds for every
factorisation `a * b = ℓ ^ m` in `O`: the elements of the `m`-th member that `a` kills are the
multiples of `b`. By `Supplements.ModuleSystem.isFlat_iff_flat_stalk` this means that the stalks
of the `m`-th member are flat modules over `O / ℓ ^ m`. -/
def IsFlat (V : ModuleSystem S F E) : Prop :=
  ∀ (m : ℕ) (a b : IntegerRing E), a * b = ℓ ^ m →
    ∃ h, (ShortComplex.mk (b • 𝟙 ((member S F E m).obj V)) (a • 𝟙 _) h).Exact

/-- A complex of flat modules is normalised, if its `m`-th member is the tensor product of the next
member with `ℤ / ℓ ^ m`, up to quasi-isomorphism. -/
def IsNormalised (P : CochainComplex (ModuleSystem S F E) ℤ) : Prop :=
  ∀ m : ℕ, ∃ h : (ℓ ^ m • 𝟙 _) ≫
    (NatTrans.mapHomologicalComplex (transition S F E m) (.up ℤ)).app P = 0,
      QuasiIso (cokernel.desc _ _ h)

end Supplements.ModuleSystem
