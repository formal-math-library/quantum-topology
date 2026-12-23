/-
Sheaves of topological modules over supermanifolds.
-/
import Canon.Supergeometry.Supermanifold
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.UniformConvergence
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Families of topological vector spaces over a supermanifold

A family of topological vector spaces parametrised by a supermanifold `S` is a sheaf of
`ℤ/2`-graded complete locally convex topological modules over the functions on `S`.  The functions
carry the topology of uniform convergence on compact sets of all derivatives of all coefficients in
all charts.

## Main definitions

* `Supermanifold.functionsTopology S U`: the topology of the functions on an open set.
* `Supermanifold.ModuleSheaf S`: families of topological vector spaces over `S`, with their
  operators `ModuleSheaf.Operator`, their cohomomorphisms over morphisms
  `ModuleSheaf.Cohomomorphism` and their bilinear maps `ModuleSheaf.Bilinear`.
* `Supermanifold.ModuleSheaf.Cohomomorphism.IsPullback`,
  `Supermanifold.ModuleSheaf.Bilinear.IsTensor`: the universal properties of pullbacks and of
  completed projective tensor products.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

variable {S T : Supermanifold.{u}}

/-- A trivialisation of the functions of a supermanifold over a chart: an isomorphism, compatible
with restrictions and parities, with the smooth functions with values in an exterior algebra.
It is the data whose local existence defines a supermanifold.

See more: stolz-teichner-supersymmetric-field-theories p.45
See more: stolz-teichner-supersymmetric-field-theories p.48
See more: standard textbooks
Convention: smooth functions with real values, on the real supermanifolds with which the Remark on p.48 works in dimension `0|1` and `1|1`; here in every dimension `p|q`. In full: real functions, in every dimension `p|q`, as on real supermanifolds. -/
structure Trivialization (S : Supermanifold.{u}) where
  /-- The domain of the chart. -/
  domain : Opens S.space
  /-- Its image. -/
  image : Opens (EuclideanSpace ℝ (Fin S.evenDim))
  /-- The chart. -/
  chart : domain ≃ₜ image
  /-- The trivialisation. -/
  triv : ∀ V : Opens (EuclideanSpace ℝ (Fin S.evenDim)), V ≤ image →
    (S.functions (chartPreimage chart V) ≃ₐ[ℝ] grassmannFunctions S.evenDim S.oddDim V)
  triv_parity : ∀ V (h : V ≤ image) a,
    (triv V h ((S.functions _).parity a)).1 = grassmannParity (triv V h a).1
  triv_restrict : ∀ V V' (h : V ≤ V') (h' : V' ≤ image) a (x : V),
    (triv V (h.trans h') (S.restrict (chartPreimage_mono chart h) a)).1 x =
      (triv V' h' a).1 ⟨x.1, h x.2⟩

open Classical in
/-- The coefficient of a product of odd generators in a trivialised function, extended by zero. -/
def Trivialization.coefficient (t : Trivialization S) {U : Opens S.space}
    {V : Opens (EuclideanSpace ℝ (Fin S.evenDim))} (hV : V ≤ t.image)
    (hU : chartPreimage t.chart V ≤ U) (s : Finset (Fin S.oddDim)) (a : S.functions U)
    (z : EuclideanSpace ℝ (Fin S.evenDim)) : ℝ :=
  if hz : z ∈ V then (grassmannBasis S.oddDim).repr ((t.triv V hV (S.restrict hU a)).1 ⟨z, hz⟩) s
  else 0

/-- The topology of the algebra of functions on an open set: uniform convergence on compact sets
of every derivative of every coefficient in every chart.

See more: standard textbooks
Convention: the source's topological modules presuppose this usual Fréchet topology of smooth functions, which it does not spell out; the functions are real in every dimension `p|q`, as on real supermanifolds. -/
@[instance_reducible]
def functionsTopology (S : Supermanifold.{u}) (U : Opens S.space) :
    TopologicalSpace (S.functions U) :=
  ⨅ (t : Trivialization S) (V : Opens (EuclideanSpace ℝ (Fin S.evenDim))) (hV : V ≤ t.image)
    (hU : chartPreimage t.chart V ≤ U) (s : Finset (Fin S.oddDim)) (k : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin S.evenDim))) (_ : IsCompact K) (_ : K ⊆ V),
    TopologicalSpace.induced
      (fun a => UniformFun.ofFun fun z : K =>
        iteratedFDeriv ℝ k (t.coefficient hV hU s a) z.1)
      (inferInstanceAs (TopologicalSpace (UniformFun K
        (ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin S.evenDim)) ℝ))))

/-- The even part of a function. -/
def evenPart {A : SuperCommAlgebra.{u}} (a : A) : A :=
  (2⁻¹ : ℝ) • (a + A.parity a)

/-- The odd part of a function. -/
def oddComponent {A : SuperCommAlgebra.{u}} (a : A) : A :=
  (2⁻¹ : ℝ) • (a - A.parity a)

/-- The flip of a supermanifold: the identity of the space, pulling odd functions back to their
negatives. -/
def parityHom (S : Supermanifold.{u}) : Hom S S where
  toContinuousMap := ContinuousMap.id S.space
  pullback V :=
    { toAlgHom := (S.functions V).parity.toAlgHom
      map_parity := fun _ => rfl }
  pullback_restrict h a := ((S.restrict h).map_parity a).symm

/-- A family of topological vector spaces parametrised by a supermanifold `S`: a sheaf of
complete, Hausdorff, locally convex, `ℤ/2`-graded topological modules over the functions on `S`,
the grading given by the grading involution.

See more: stolz-teichner-supersymmetric-field-theories p.49
See more: stolz-teichner-supersymmetric-field-theories p.33
Convention: real vector spaces, over real supermanifolds; the sections on a union carry the topology induced from those on the pieces, as in a sheaf of topological modules. -/
structure ModuleSheaf (S : Supermanifold.{u}) : Type (u + 1) where
  /-- The sections on an open set. -/
  sections : Opens S.space → Type u
  [addCommGroup : ∀ U, AddCommGroup (sections U)]
  [module : ∀ U, Module (S.functions U) (sections U)]
  [realModule : ∀ U, Module ℝ (sections U)]
  [isScalarTower : ∀ U, IsScalarTower ℝ (S.functions U) (sections U)]
  [uniformSpace : ∀ U, UniformSpace (sections U)]
  [isUniformAddGroup : ∀ U, IsUniformAddGroup (sections U)]
  [completeSpace : ∀ U, CompleteSpace (sections U)]
  [t2Space : ∀ U, T2Space (sections U)]
  [locallyConvexSpace : ∀ U, LocallyConvexSpace ℝ (sections U)]
  [continuousRealSMul : ∀ U, ContinuousSMul ℝ (sections U)]
  continuous_smul : ∀ U,
    @Continuous _ _ (@instTopologicalSpaceProd _ _ (functionsTopology S U) inferInstance) _
      fun p : S.functions U × sections U => p.1 • p.2
  /-- The grading involution. -/
  parity : ∀ U, sections U →ₗ[ℝ] sections U
  parity_parity : ∀ U x, parity U (parity U x) = x
  parity_smul : ∀ U (a : S.functions U) x,
    parity U (a • x) = (S.functions U).parity a • parity U x
  continuous_parity : ∀ U, Continuous (parity U)
  /-- The restriction of sections. -/
  restrict : ∀ {U V : Opens S.space}, U ≤ V → sections V →ₗ[ℝ] sections U
  restrict_refl : ∀ (U : Opens S.space) x, restrict (le_refl U) x = x
  restrict_restrict : ∀ {U V W : Opens S.space} (h : U ≤ V) (h' : V ≤ W) x,
    restrict h (restrict h' x) = restrict (h.trans h') x
  restrict_smul : ∀ {U V : Opens S.space} (h : U ≤ V) (a : S.functions V) x,
    restrict h (a • x) = S.restrict h a • restrict h x
  restrict_parity : ∀ {U V : Opens S.space} (h : U ≤ V) x,
    restrict h (parity V x) = parity U (restrict h x)
  continuous_restrict : ∀ {U V : Opens S.space} (h : U ≤ V), Continuous (restrict h)
  glue : ∀ {ι : Type u} (U : ι → Opens S.space) (x : ∀ i, sections (U i)),
    (∀ i j, restrict (inf_le_left : U i ⊓ U j ≤ U i) (x i) =
      restrict (inf_le_right : U i ⊓ U j ≤ U j) (x j)) →
      ∃! y : sections (iSup U), ∀ i, restrict (le_iSup U i) y = x i
  isInducing_restrict : ∀ {ι : Type u} (U : ι → Opens S.space),
    Topology.IsInducing fun (y : sections (iSup U)) i => restrict (le_iSup U i) y

instance (V : ModuleSheaf S) (U : Opens S.space) : AddCommGroup (V.sections U) :=
  V.addCommGroup U

instance (V : ModuleSheaf S) (U : Opens S.space) : Module (S.functions U) (V.sections U) :=
  V.module U

instance (V : ModuleSheaf S) (U : Opens S.space) : Module ℝ (V.sections U) :=
  V.realModule U

instance (V : ModuleSheaf S) (U : Opens S.space) : IsScalarTower ℝ (S.functions U) (V.sections U) :=
  V.isScalarTower U

instance (V : ModuleSheaf S) (U : Opens S.space) : UniformSpace (V.sections U) :=
  V.uniformSpace U

instance (V : ModuleSheaf S) (U : Opens S.space) : IsUniformAddGroup (V.sections U) :=
  V.isUniformAddGroup U

instance (V : ModuleSheaf S) (U : Opens S.space) : CompleteSpace (V.sections U) :=
  V.completeSpace U

instance (V : ModuleSheaf S) (U : Opens S.space) : T2Space (V.sections U) :=
  V.t2Space U

instance (V : ModuleSheaf S) (U : Opens S.space) : LocallyConvexSpace ℝ (V.sections U) :=
  V.locallyConvexSpace U

instance (V : ModuleSheaf S) (U : Opens S.space) : ContinuousSMul ℝ (V.sections U) :=
  V.continuousRealSMul U

namespace ModuleSheaf

/-- A linear map of families over `S`: a continuous map of sheaves that is linear over the functions
and respects the gradings.  Such maps, between two families over the same `S`, are the objects of
the source's category of operators.  Morphisms of families over different supermanifolds are the
cohomomorphisms below; those over the identity are the operators.

See more: stolz-teichner-supersymmetric-field-theories p.33
Convention: the page asks for linear maps and compares the families with super vector spaces, whose morphisms (p.29) respect the gradings; so do operators, the linear maps for which the flip by the grading involution is natural. -/
@[ext]
structure Operator (V W : ModuleSheaf S) where
  /-- The map on sections. -/
  app : ∀ U, V.sections U →ₗ[ℝ] W.sections U
  continuous : ∀ U, Continuous (app U)
  natural : ∀ {U U' : Opens S.space} (h : U ≤ U') x,
    app U (V.restrict h x) = W.restrict h (app U' x)
  map_smul : ∀ U (a : S.functions U) x, app U (a • x) = a • app U x
  map_parity : ∀ U x, app U (V.parity U x) = W.parity U (app U x)

/-- The identity operator. -/
def Operator.id (V : ModuleSheaf S) : Operator V V where
  app _ := LinearMap.id
  continuous _ := continuous_id
  natural _ _ := rfl
  map_smul _ _ _ := rfl
  map_parity _ _ := rfl

/-- The composite of two operators. -/
def Operator.comp {U V W : ModuleSheaf S} (g : Operator V W) (f : Operator U V) :
    Operator U W where
  app O := (g.app O).comp (f.app O)
  continuous O := (g.continuous O).comp (f.continuous O)
  natural h x := by simp only [LinearMap.comp_apply, f.natural, g.natural]
  map_smul O a x := by simp only [LinearMap.comp_apply, f.map_smul, g.map_smul]
  map_parity O x := by simp only [LinearMap.comp_apply, f.map_parity, g.map_parity]

/-- An `f`-cohomomorphism (also called an `f`-map) of families over a morphism `f : T → S` of
parameter supermanifolds, from a family over `S` to one over `T`: a morphism from the family over
`S` to the direct image of the one over `T`, that is, continuous additive maps of sections, natural
in the open set, semilinear for the pullback of functions and respecting the gradings.

Original citation: Bredon, Sheaf Theory.
See more: Stacks Project, Tag 008J
See more: standard textbooks
Convention: the direction of base change, `V(U) → W(f⁻¹U)`, adjoint to a morphism from the pullback. In the opposite direction families would not form a symmetric monoidal category fibred over supermanifolds: the functions would not pull back to the functions, since over the inclusion of a point the only map from numbers to functions is zero. In full: the direction of base change, adjoint to a morphism from the pullback, in which families of modules form a category fibred over supermanifolds; morphisms of families stated in the other direction are read so. -/
@[ext]
structure Cohomomorphism (f : Supermanifold.Hom T S) (V : ModuleSheaf S) (W : ModuleSheaf T) where
  /-- The map on sections. -/
  app : ∀ U, V.sections U →+ W.sections (Opens.comap f.toContinuousMap U)
  continuous : ∀ U, Continuous (app U)
  natural : ∀ {U U' : Opens S.space} (h : U ≤ U') x,
    app U (V.restrict h x) =
      W.restrict (OrderHomClass.mono (Opens.comap f.toContinuousMap) h) (app U' x)
  app_smul : ∀ U (a : S.functions U) x, app U (a • x) = f.pullback U a • app U x
  app_parity : ∀ U x, app U (V.parity U x) = W.parity _ (app U x)

/-- An `f`-cohomomorphism exhibits its target as the pullback of its source along `f`: every other
one from the source into a family over `T` factors through it by exactly one operator.

See more: standard textbooks -/
def Cohomomorphism.IsPullback {f : Supermanifold.Hom T S} {V : ModuleSheaf S} {W : ModuleSheaf T}
    (φ : Cohomomorphism f V W) : Prop :=
  ∀ (W' : ModuleSheaf T) (ψ : Cohomomorphism f V W'),
    ∃! L : Operator W W', ∀ U x, L.app _ (φ.app U x) = ψ.app U x

/-- A continuous bilinear map of families over `S`, balanced over the functions by the sign
rule.

See more: stolz-teichner-supersymmetric-field-theories p.33 -/
@[ext]
structure Bilinear (V V' W : ModuleSheaf S) where
  /-- The map on sections. -/
  app : ∀ U, V.sections U →ₗ[ℝ] V'.sections U →ₗ[ℝ] W.sections U
  continuous : ∀ U, Continuous fun p : V.sections U × V'.sections U => app U p.1 p.2
  natural : ∀ {U U' : Opens S.space} (h : U ≤ U') x y,
    app U (V.restrict h x) (V'.restrict h y) = W.restrict h (app U' x y)
  app_smul_left : ∀ U (a : S.functions U) x y, app U (a • x) y = a • app U x y
  app_smul_right : ∀ U (a : S.functions U) x y, app U x (a • y) =
    evenPart a • app U x y + oddComponent a • app U (V.parity U x) y
  app_parity : ∀ U x y, W.parity U (app U x y) = app U (V.parity U x) (V'.parity U y)

/-- A bilinear map exhibits its target as the completed projective tensor product over the
functions: every bilinear map of the kind factors through it by exactly one operator.

See more: stolz-teichner-supersymmetric-field-theories p.33
See more: stolz-teichner-supersymmetric-field-theories p.53 -/
def Bilinear.IsTensor {V V' W : ModuleSheaf S} (m : Bilinear V V' W) : Prop :=
  ∀ (W' : ModuleSheaf S) (b : Bilinear V V' W'),
    ∃! L : Operator W W', ∀ U x y, L.app U (m.app U x y) = b.app U x y

end ModuleSheaf

end Supermanifold

end
