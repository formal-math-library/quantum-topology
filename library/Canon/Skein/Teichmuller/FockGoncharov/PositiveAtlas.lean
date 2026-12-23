import Canon.Skein.QuantumTrace.ChekhovFock
import Canon.Topology.Knot.LinkingNumber
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RingTheory.Polynomial.Chebyshev
import Canon.Skein.MultiCurve.DehnThurston
import Mathlib.Algebra.Homology.BifunctorFlip
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Bicategory.EqToHom
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Lax
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Free.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Monoidal.Rigid.Functor
import Mathlib.CategoryTheory.Monoidal.Skeleton
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Subobject.ArtinianObject
import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Tropical.Basic
import Mathlib.AlgebraicGeometry.Birational.Birational
import Mathlib.AlgebraicGeometry.OrderOfVanishing
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Finsupp


noncomputable section

open CategoryTheory

local notation "𝕃" n:max => AddMonoidAlgebra ℚ (Fin n →₀ ℤ)

local notation "𝕩" j:max => AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)

namespace AlgebraicGeometry

instance (n : ℕ) : IsNoetherianRing (𝕃 n) :=
  have : AddMonoid.FG (Fin n →₀ ℤ) := by
    rw [← AddGroup.fg_iff_addMonoid_fg, ← Module.Finite.iff_addGroup_fg]; infer_instance
  Algebra.FiniteType.isNoetherianRing ℚ _

abbrev standardTorus (n : ℕ) : Scheme.{0} := Spec (.of (𝕃 n))

instance standardTorus.over (n : ℕ) : (standardTorus n).Over (Spec (.of ℚ)) :=
  ⟨Spec.map (CommRingCat.ofHom (algebraMap ℚ (𝕃 n)))⟩

instance (n : ℕ) : Algebra (𝕃 n) (standardTorus n).functionField :=
  instAlgebraCarrierFunctionFieldSpec (.of (𝕃 n))

/-- A positive rational function in the coordinates `ρ` of a chart: the pullback `ρ` of Laurent
polynomials along a chart sends two non-zero Laurent polynomials with coefficients `≥ 0`, sums of
characters of the torus, to `ρ a` and to an invertible `ρ b`, and `f` is their quotient
`ρ a / ρ b`.

See more: fock-goncharov-cluster-ensembles p.3
See more: fock-goncharov-moduli-local-systems p.15
See more: fock-goncharov-cluster-ensembles p.3
Convention: `K` may be any commutative ring receiving the Laurent polynomials, the denominator then being invertible, in a field non-zero; rational coefficients `≥ 0` stand for the positive integer ones, since denominators clear. -/
def IsPositiveFraction {n : ℕ} {K : Type*} [CommRing K] (ρ : 𝕃 n →+* K) (f : K) : Prop :=
  ∃ a b : 𝕃 n, a ≠ 0 ∧ b ≠ 0 ∧ (∀ m, 0 ≤ a.coeff m) ∧ (∀ m, 0 ≤ b.coeff m) ∧ IsUnit (ρ b) ∧
    f * ρ b = ρ a

def standardTorus.coordinateValue {n : ℕ} (t : Spec (.of ℝ) ⟶ standardTorus n) (j : Fin n) : ℝ :=
  ((Scheme.ΓSpecIso _).inv ≫ t.appTop ≫ (Scheme.ΓSpecIso (.of ℝ)).hom).hom (𝕩 j)

def _root_.AddMonoidAlgebra.IsHighestTerm {n : ℕ} (F : 𝕃 n) (a : Fin n →₀ ℤ) : Prop :=
  a ∈ F.coeff.support ∧ ∀ b ∈ F.coeff.support, b ≤ a

/-- The coordinates of a birational isomorphism `ψ` from the torus `𝔾ₘⁿ` to `Y`: each Laurent
polynomial `a` goes to the rational function `a ∘ ψ⁻¹` on `Y`, so the `n` coordinate characters
go to the rational coordinate functions of the chart `ψ`.

Convention: the part defined is the rational coordinate functions of a single chart, given on all Laurent polynomials in them at once; positive atlases and their equivariance (`PositiveAtlas.IsEquivariant`) are conditions on these functions, defined separately.
See more: fock-goncharov-moduli-local-systems p.16
See more: fock-goncharov-moduli-local-systems p.54
See more: fock-goncharov-moduli-local-systems p.16 -/
def Scheme.PartialIso.coordinates {n : ℕ} {Y : Scheme.{0}} [IrreducibleSpace Y]
    (ψ : (standardTorus n).PartialIso Y) : 𝕃 n →+* Y.functionField :=
  ((Scheme.ΓSpecIso _).inv ≫ ψ.symm.toRationalMap.fromFunctionField.appTop ≫
    (Scheme.ΓSpecIso Y.functionField).hom).hom

/-- A positive atlas on an irreducible scheme `X`: a non-empty family of birational isomorphisms
`ψ_α : 𝔾ₘⁿ ⇢ X`, the positive coordinate systems, each regular outside the zero locus of a
non-zero sum of characters with coefficients `≥ 0`, and with positive transition maps: every
coordinate of the chart `β` is a positive rational function in the coordinates of the chart `α`.

See more: fock-goncharov-cluster-ensembles p.3
See more: fock-goncharov-moduli-local-systems p.16
See more: fock-goncharov-moduli-local-systems p.17
See more: fock-goncharov-moduli-local-systems p.16
See more: fock-goncharov-moduli-local-systems p.16
Convention: `X` is a scheme, the setting of the source's positive schemes and positive varieties; stacks are not formalised. Split tori are `𝔾ₘⁿ`, so birational invariance fixes one `n` for all charts; coordinates suffice for all characters, positive fractions being closed under products and inverses. -/
structure PositiveAtlas (X : Scheme.{0}) [IrreducibleSpace X] (n : ℕ) where
  Index : Type
  nonempty : Nonempty Index
  chart : Index → (standardTorus n).PartialIso X
  isPositiveFraction_coordinates : ∀ α β (j : Fin n),
    IsPositiveFraction (chart α).coordinates ((chart β).coordinates (𝕩 j))
  exists_positive_basicOpen_le_domain : ∀ α, ∃ g : 𝕃 n, g ≠ 0 ∧ (∀ m, 0 ≤ g.coeff m) ∧
    (standardTorus n).basicOpen ((Scheme.ΓSpecIso _).inv.hom g) ≤ (chart α).toRationalMap.domain

namespace PositiveAtlas

variable {X : Scheme.{0}} [IrreducibleSpace X] {n : ℕ} (A : PositiveAtlas X n)

/-- A positive atlas is regular when every chart is given by an open immersion of the whole
torus `𝔾ₘⁿ` into `X`.

See more: fock-goncharov-moduli-local-systems p.17
See more: fock-goncharov-moduli-local-systems p.16
See more: fock-goncharov-moduli-local-systems p.17
Convention: as for `PositiveAtlas`, `X` is a scheme, the setting of positive schemes; stacks are not formalised. -/
def IsRegular : Prop :=
  ∀ α, ∃ φ : standardTorus n ⟶ X, IsOpenImmersion φ ∧ φ.toRationalMap = (A.chart α).toRationalMap

/-- The atlas is `Γ`-equivariant, for a group `Γ` that permutes the charts and acts on `X` by
`ρ`: for each `γ` and `α` some automorphism `e` of the lattice of characters, the same as an
isomorphism `i` of tori, makes the square `ψ_{γα} ∘ i = γ ∘ ψ_α` commute, stated on coordinates.

See more: fock-goncharov-moduli-local-systems p.16
See more: fock-goncharov-cluster-ensembles p.3
See more: fock-goncharov-moduli-local-systems p.16
Convention: `X` is a scheme, as in the sentence on positive schemes before the definition; stacks are not formalised. A birational map from a torus is determined by its coordinate functions, so the square is an equality of coordinates. -/
def IsEquivariant (Γ : Type*) [Group Γ] [MulAction Γ A.Index] (ρ : Γ →* Aut X) : Prop :=
  ∀ (γ : Γ) α, ∃ e : (Fin n →₀ ℤ) ≃+ (Fin n →₀ ℤ),
    ((A.chart α).trans (.ofIso (ρ γ))).coordinates =
      (A.chart (γ • α)).coordinates.comp (AddMonoidAlgebra.domCongr ℚ ℚ e).toRingEquiv.toRingHom

def positiveSemifield : Set X.functionField :=
  {f | ∀ α, IsPositiveFraction (A.chart α).coordinates f}

def positivePart : Set (Spec (.of ℝ) ⟶ X) :=
  {p | ∀ α, ∃ (g : X.PartialMap (standardTorus n)) (q : Spec (.of ℝ) ⟶ g.domain),
    g.toRationalMap = (A.chart α).symm.toRationalMap ∧ q ≫ g.domain.ι = p ∧
      ∀ j, 0 < standardTorus.coordinateValue (q ≫ g.hom) j}

/-- The coordinates `φ_α` on the positive part of a positive scheme: a point goes to the
logarithms of its `n` coordinates in the chart `α`.

See more: fock-goncharov-moduli-local-systems p.16
Convention: the part defined is the logarithm chart of one chart, for each of A and X taken as a positive scheme; coordinates are positive there, so no absolute value; they are read on a chosen partial map inverse to the chart and defined at the point, all such maps giving the same values. -/
def logCoordinates (α : A.Index) (p : A.positivePart) : Fin n → ℝ := fun j =>
  Real.log (standardTorus.coordinateValue ((p.2 α).choose_spec.choose ≫ (p.2 α).choose.hom) j)

/-- A point of a positive scheme with values in a semifield `P`: a map of the positive semifield
to `P` that preserves sums and products.

See more: fock-goncharov-moduli-local-systems p.54
Convention: the part defined is the points, the positive space given by a positive scheme as in Definition 4.1; such a map stands for the compatible family of its values at the coordinates of each chart; `P` may be any set with an addition and a multiplication, a semifield in the source. -/
structure Point (P : Type*) [Add P] [Mul P] where
  toFun : A.positiveSemifield → P
  map_add' : ∀ f g h : A.positiveSemifield, (h : X.functionField) = f + g →
    toFun h = toFun f + toFun g
  map_mul' : ∀ f g h : A.positiveSemifield, (h : X.functionField) = f * g →
    toFun h = toFun f * toFun g

/-- The points of a positive scheme in the tropical semifield `Rᵗ` of a linearly ordered group
`R`, with maximum as addition and `+` as multiplication. The integral, rational and real
lamination spaces are the cases `R = ℤ, ℚ, ℝ` for the positive moduli spaces of local systems.

See more: fock-goncharov-moduli-local-systems p.54
See more: fock-goncharov-moduli-local-systems p.19
Convention: the part defined is the tropical points of any positive scheme, to be applied to a moduli space with its atlas; a point is given by its values on the positive semifield, which in each chart are fixed by the values at the coordinates. -/
abbrev laminationSpace (R : Type*) [AddCommGroup R] [LinearOrder R] : Type _ :=
  A.Point (Tropical Rᵒᵈ)

def rescale (C : ℚ) (hC : 0 < C) (l : A.laminationSpace ℚ) : A.laminationSpace ℚ where
  toFun f := Tropical.trop (OrderDual.toDual (C * OrderDual.ofDual (Tropical.untrop (l.toFun f))))
  map_add' f g h e := by
    rw [l.map_add' f g h e]; apply Tropical.untrop_injective
    simp only [Tropical.untrop_add, ofDual_inf, mul_max_of_nonneg _ _ hC.le, toDual_sup,
      toDual_mul, OrderDual.toDual_ofDual, Tropical.trop_min, Tropical.untrop_trop]
  map_mul' f g h e := by
    rw [l.map_mul' f g h e]; apply Tropical.untrop_injective
    simp only [Tropical.untrop_mul, ofDual_add, mul_add, toDual_add, toDual_mul,
      OrderDual.toDual_ofDual, Tropical.trop_add, Tropical.untrop_trop]

end PositiveAtlas

structure PositiveScheme where
  toScheme : Scheme.{0}
  [irreducibleSpace : IrreducibleSpace toScheme]
  [over : toScheme.Over (Spec (.of ℚ))]
  rank : ℕ
  atlas : PositiveAtlas toScheme rank

attribute [instance] PositiveScheme.irreducibleSpace

attribute [instance] PositiveScheme.over

end AlgebraicGeometry
