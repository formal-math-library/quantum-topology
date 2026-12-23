import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Data.Multiset.Fintype
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.Combinatorics.Quiver.Covering
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.Homology.BifunctorFlip
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Generator.Basic
import Mathlib.CategoryTheory.Subobject.ArtinianObject
import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Lax
import Mathlib.CategoryTheory.Bicategory.EqToHom
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Rigid.Functor
import Mathlib.CategoryTheory.ObjectProperty.ColimitsClosure
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.CategoryTheory.Monoidal.Free.Basic
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.CategoryTheory.Monoidal.Skeleton
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.NumberTheory.ModularForms.Cusps
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import Canon.Topology.FiberBundle.Principal
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.GroupTheory.Coxeter.Length
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.CategoryTheory.Action
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.CategoryTheory.Monoidal.Opposite.Mon
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Pi.Monoidal
import Mathlib.CategoryTheory.Monoidal.Comon_
import Mathlib.CategoryTheory.Monoidal.CommComon_
import Mathlib.CategoryTheory.Monoidal.Bimon_
import Mathlib.CategoryTheory.Bicategory.Adjunction.Adj
import Mathlib.CategoryTheory.Preadditive.SingleObj
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Algebra.Category.BialgCat.Basic
import Mathlib.Algebra.Category.CommHopfAlgCat
import Mathlib.Algebra.Category.HopfAlgCat.Basic
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.Lie.Classical
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.ODE.Basic
import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.AlgebraicTopology.Reedy.Basic
import Mathlib.CategoryTheory.Category.Cat.Adjunction
import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
import Mathlib.AlgebraicTopology.ModelCategory.CategoryWithCofibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.CategoryTheory.Category.Cat.Op
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Mathlib.CategoryTheory.Enriched.Opposite
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.CategoryTheory.Enriched.Limits.HasConicalLimits
import Mathlib.Geometry.Diffeology.Basic
import Mathlib.Topology.Category.DeltaGenerated
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Geometry.Manifold.Submersion
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Canon.Skein.Teichmuller.FockGoncharov.LocalSystem.GLocalSystem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Order.IntermediateValue

open Bundle MulOpposite

noncomputable section

namespace GLocalSystem.Sanity

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- The trivial `G`-local system `X × G → X`, `G` acting by right multiplication. -/
abbrev trivialBundle (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G] (X : Type)
    [TopologicalSpace X] : GLocalSystem G X :=
  letI : MulAction Gᵐᵒᵖ (TotalSpace G (Trivial X G)) :=
    { smul := fun g p ↦ ⟨p.1, (p.2 : G) * g.unop⟩
      one_smul := fun ⟨b, x⟩ ↦ by
        change (⟨b, x * MulOpposite.unop 1⟩ : TotalSpace G (Trivial X G)) = ⟨b, x⟩
        rw [MulOpposite.unop_one, mul_one]
      mul_smul := fun g h ⟨b, x⟩ ↦ by
        change (⟨b, x * (g * h).unop⟩ : TotalSpace G (Trivial X G)) = ⟨b, x * h.unop * g.unop⟩
        rw [MulOpposite.unop_mul, mul_assoc] }
  { E := TotalSpace G (Trivial X G)
    continuousSMul := ⟨by
      have hp : Continuous fun q : Gᵐᵒᵖ × TotalSpace G (Trivial X G) =>
          Trivial.homeomorphProd X G q.2 :=
        (Trivial.homeomorphProd X G).continuous.comp continuous_snd
      have hm : Continuous fun q : G × G => q.1 * q.2 := continuous_of_discreteTopology
      exact ((Trivial.homeomorphProd X G).symm.continuous.comp <|
        (continuous_fst.comp hp).prodMk (hm.comp ((continuous_snd.comp hp).prodMk
          (MulOpposite.continuous_unop.comp continuous_fst)))).congr fun _ => rfl⟩
    proj := TotalSpace.proj
    proj_smul := fun _ _ ↦ rfl
    exists_trivialization := fun b ↦
      ⟨Trivial.trivialization X G, Set.mem_univ b, fun _ _ _ ↦ rfl⟩ }

variable {X : Type} [TopologicalSpace X]

/-- Every space carries a `G`-local system, the trivial one `X × G`.
Catalogue: qt-def-local-system. -/
theorem nonempty_gLocalSystem : Nonempty (GLocalSystem G X) := ⟨trivialBundle G X⟩

/-- Flatness: as `G` is discrete, the projection of a `G`-local system is a covering map.
Catalogue: qt-def-local-system. -/
theorem isCoveringMap_proj (L : GLocalSystem G X) : IsCoveringMap L.proj :=
  IsCoveringMap.mk _ (fun _ => G) (fun b => (L.exists_trivialization b).choose)
    fun b => (L.exists_trivialization b).choose_spec.1

end GLocalSystem.Sanity

namespace GLocalSystem.Sanity

/-- A quotient covering map for a (left) action of a discrete group `G` is a principal
`G`-bundle, `G` acting on the right by `p · g = g⁻¹ • p`. -/
def ofQuotientCovering {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [MulAction G E] (f : E → B)
    (hf : IsQuotientCoveringMap f G) : PrincipalBundle.{0} G B :=
  letI : MulAction Gᵐᵒᵖ E := MulAction.compHom E (MulEquiv.inv' G).symm.toMonoidHom
  haveI := hf.toContinuousConstSMul
  { E := E
    continuousSMul := ⟨continuous_prod_of_discrete_left.2 fun g =>
      continuous_const_smul (g.unop⁻¹ : G)⟩
    proj := f
    proj_smul := fun g p => hf.map_smul (g.unop⁻¹ : G)
    exists_trivialization := fun b => by
      obtain ⟨e, rfl⟩ := hf.surjective b
      obtain ⟨U, hU, hd⟩ := hf.disjoint e
      have hd' : ∀ g : G, ((g • ·) '' interior U ∩ interior U).Nonempty → g = 1 := fun g h =>
        hd g (h.mono (Set.inter_subset_inter (Set.image_mono interior_subset) interior_subset))
      let t := hf.toIsQuotientMap.trivializationOfSMulDisjoint hf.apply_eq_iff_mem_orbit
        (interior U) isOpen_interior hd'
      have mem : ∀ p ∈ t.source, (t p).2 • p ∈ interior U := fun p hp => by
        unfold t Topology.IsQuotientMap.trivializationOfSMulDisjoint
          IsOpen.trivializationDiscrete
        have hp' : f p ∈ f '' interior U := hp
        dsimp only
        classical
        change (if he : f p ∈ f '' interior U then _ else _) • p ∈ interior U
        rw [dif_pos hp']
        generalize_proofs h1
        exact Classical.choose_spec h1
      refine ⟨t, ⟨e, mem_interior_iff_mem_nhds.2 hU, rfl⟩, fun p hp g => ?_⟩
      have hp2 : (op g • p) ∈ t.source := by
        show f (g⁻¹ • p) ∈ f '' interior U
        rw [hf.map_smul]
        exact hp
      have h1 := mem p hp
      have h2 : ((t (op g • p)).2 * g⁻¹) • p ∈ interior U := by
        rw [mul_smul]
        exact mem _ hp2
      have h3 := hd' ((t (op g • p)).2 * g⁻¹ * ((t p).2)⁻¹)
        ⟨_, ⟨(t p).2 • p, h1, by
          show (_ * _ * _) • (t p).2 • p = _
          rw [smul_smul, inv_mul_cancel_right]⟩, h2⟩
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h3
      exact h3 }

/-- `ℝ × M` with `ℤ` acting by translation twisted by a sign, `k • (t, m) = (t - s m k, m)`.
-/
def TwistSpace (M : Type) (_s : M → ℤˣ) : Type := ℝ × M

instance (M : Type) [TopologicalSpace M] (s : M → ℤˣ) : TopologicalSpace (TwistSpace M s) :=
  inferInstanceAs (TopologicalSpace (ℝ × M))

instance (M : Type) (s : M → ℤˣ) : MulAction (Multiplicative ℤ) (TwistSpace M s) where
  smul k p := ((p : ℝ × M).1 - (((s (p : ℝ × M).2 : ℤ) * k.toAdd : ℤ) : ℝ), (p : ℝ × M).2)
  one_smul p := Prod.ext (show (p : ℝ × M).1 - (((s (p : ℝ × M).2 : ℤ) *
      (1 : Multiplicative ℤ).toAdd : ℤ) : ℝ) = (p : ℝ × M).1 by simp) rfl
  mul_smul k k' p := Prod.ext (show (p : ℝ × M).1 - (((s (p : ℝ × M).2 : ℤ) * (k * k').toAdd :
      ℤ) : ℝ) = ((p : ℝ × M).1 - (((s (p : ℝ × M).2 : ℤ) * k'.toAdd : ℤ) : ℝ)) -
        (((s (p : ℝ × M).2 : ℤ) * k.toAdd : ℤ) : ℝ) by
      simp only [toAdd_mul]; push_cast; ring) rfl

/-- The circle `ℝ/ℤ`. -/
abbrev Circ : Type := AddCircle (1 : ℝ)

/-- The projection `ℝ × M → Circ × M`, `(t, m) ↦ ([t], m)`. -/
def twistProj (M : Type) (s : M → ℤˣ) : TwistSpace M s → Circ × M :=
  fun p => (((p : ℝ × M).1 : Circ), (p : ℝ × M).2)

/-- `ℝ × M → Circ × M` is the quotient covering map of the twisted `ℤ`-action. -/
theorem isQuotientCoveringMap_twist (M : Type) [TopologicalSpace M] [DiscreteTopology M]
    (s : M → ℤˣ) :
    IsQuotientCoveringMap (twistProj M s) (Multiplicative ℤ) where
  toIsQuotientMap :=
    (QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).isQuotientMap
  continuous_const_smul k := by
    show Continuous fun p : ℝ × M => (p.1 - (((s p.2 : ℤ) * k.toAdd : ℤ) : ℝ), p.2)
    exact (continuous_fst.sub ((continuous_of_discreteTopology
      (f := fun m : M => (((s m : ℤ) * k.toAdd : ℤ) : ℝ))).comp continuous_snd)).prodMk
        continuous_snd
  apply_eq_iff_mem_orbit {e₁ e₂} := by
    rw [MulAction.mem_orbit_iff]
    change ((((e₁ : ℝ × M).1 : Circ), (e₁ : ℝ × M).2) =
      (((e₂ : ℝ × M).1 : Circ), (e₂ : ℝ × M).2)) ↔ _
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨h, h2⟩
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
      rw [zsmul_eq_mul, mul_one] at hn
      refine ⟨Multiplicative.ofAdd ((s (e₂ : ℝ × M).2 : ℤ) * n), Prod.ext ?_ h2.symm⟩
      show (e₂ : ℝ × M).1 - (((s (e₂ : ℝ × M).2 : ℤ) *
        ((s (e₂ : ℝ × M).2 : ℤ) * n) : ℤ) : ℝ) = (e₁ : ℝ × M).1
      rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
      linarith
    · rintro ⟨k, hk⟩
      have hk' : ((e₂ : ℝ × M).1 - (((s (e₂ : ℝ × M).2 : ℤ) * k.toAdd : ℤ) : ℝ),
          (e₂ : ℝ × M).2) = (e₁ : ℝ × M) := hk
      have h1 := congrArg Prod.fst hk'
      have h2 := congrArg Prod.snd hk'
      simp only at h1 h2
      refine ⟨QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2
        ⟨(s (e₂ : ℝ × M).2 : ℤ) * k.toAdd, ?_⟩), h2.symm⟩
      rw [zsmul_eq_mul, mul_one, ← h1]
      ring
  disjoint e := by
    let U : Set (TwistSpace M s) :=
      {q | (q : ℝ × M).1 ∈ Set.Ioo ((e : ℝ × M).1 - 1 / 2) ((e : ℝ × M).1 + 1 / 2)}
    have hU : IsOpen U := isOpen_Ioo.preimage (continuous_fst (X := ℝ) (Y := M))
    refine ⟨U, hU.mem_nhds ⟨by linarith, by linarith⟩, ?_⟩
    rintro k ⟨_, ⟨q, hq, rfl⟩, hk⟩
    change (q : ℝ × M).1 - (((s (q : ℝ × M).2 : ℤ) * k.toAdd : ℤ) : ℝ) ∈ Set.Ioo _ _ at hk
    obtain ⟨hq1, hq2⟩ := hq
    obtain ⟨hk1, hk2⟩ := hk
    have h0 : (s (q : ℝ × M).2 : ℤ) * k.toAdd = 0 := by
      have l1 : ((((s (q : ℝ × M).2 : ℤ) * k.toAdd : ℤ)) : ℝ) < 1 := by linarith
      have l2 : (-1 : ℝ) < ((((s (q : ℝ × M).2 : ℤ) * k.toAdd : ℤ)) : ℝ) := by linarith
      have l1' : (s (q : ℝ × M).2 : ℤ) * k.toAdd < 1 := by exact_mod_cast l1
      have l2' : -1 < (s (q : ℝ × M).2 : ℤ) * k.toAdd := by exact_mod_cast l2
      omega
    have hk0 : k.toAdd = 0 := by
      have := congrArg (fun z : ℤ => (s (q : ℝ × M).2 : ℤ) * z) h0
      simpa [← mul_assoc, ← Units.val_mul, Int.units_mul_self] using this
    exact hk0

/-- The sign `+1` over `false`, `-1` over `true`. -/
def sgn (b : Bool) : ℤˣ := if b then -1 else 1

/-- The `ℤ`-local system on the circle with monodromy `sgn b`: `ℝ → ℝ/ℤ`, with `k ∈ ℤ`
acting by `t ↦ t + sgn b · k`. -/
def signSystem (b : Bool) : GLocalSystem (Multiplicative ℤ) Circ :=
  ofQuotientCovering ((Homeomorph.prodPUnit Circ) ∘ twistProj PUnit fun _ => sgn b)
    ((isQuotientCoveringMap_twist PUnit _).homeomorph_comp _)

/-- The circle `ℤ`-local system `signSystem b` admits no trivialisation over all of `ℝ/ℤ`: its total
space `ℝ` is connected, while a global trivialisation would make the discrete coordinate `ℤ`
(which has two distinct points) a continuous image of it. So not every `G`-local system is trivial.
Catalogue: qt-def-local-system. -/
theorem exists_not_trivial :
    ∃ L : GLocalSystem (Multiplicative ℤ) Circ,
      ¬ ∃ e : Bundle.Trivialization (Multiplicative ℤ) L.proj, e.baseSet = Set.univ := by
  refine ⟨signSystem true, ?_⟩
  rintro ⟨e, he⟩
  have : PreconnectedSpace (signSystem true).E :=
    inferInstanceAs (PreconnectedSpace (ℝ × PUnit))
  have hsrc : ∀ p : (signSystem true).E, p ∈ e.source := fun p => by
    rw [e.mem_source, he]; exact Set.mem_univ _
  have hc : Continuous fun p : (signSystem true).E => (e p).2 :=
    continuous_snd.comp (e.toOpenPartialHomeomorph.continuousOn.comp_continuous continuous_id hsrc)
  have hsurj : ∀ g : Multiplicative ℤ, ∃ p : (signSystem true).E, (e p).2 = g := fun g => by
    have hx : ((0 : ℝ) : Circ) ∈ e.baseSet := he ▸ Set.mem_univ _
    exact ⟨_, congrArg Prod.snd (e.apply_symm_apply' hx (x := g))⟩
  obtain ⟨p, hp⟩ := hsurj 1
  obtain ⟨q, hq⟩ := hsurj (Multiplicative.ofAdd 1)
  have := PreconnectedSpace.constant inferInstance hc (x := p) (y := q)
  rw [hp, hq] at this
  exact absurd this (by decide)

/-- `exists_not_trivial` with its base written out as the circle `AddCircle (1 : ℝ)`: some
`ℤ`-local system on the circle has no global trivialisation. Catches a `GLocalSystem` that
carries a global trivialisation (every local system trivial).
Catalogue: qt-def-local-system. -/
theorem exists_not_trivial_addCircle :
    ∃ L : GLocalSystem (Multiplicative ℤ) (AddCircle (1 : ℝ)),
      ¬ ∃ e : Bundle.Trivialization (Multiplicative ℤ) L.proj, e.baseSet = Set.univ :=
  exists_not_trivial

end GLocalSystem.Sanity

namespace GLocalSystem.Sanity

/-- Flatness in the transition functions: for two trivialisations `e`, `e'` of a `G`-local system
and a point `p` of the total space over both, the transition `(e' q).2 * ((e q).2)⁻¹` is constant
near `p`. This is the locally constant form that `[DiscreteTopology G]` gives to the print's flat
connection.
Catalogue: qt-def-local-system. -/
theorem eventually_transition_eq {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {X : Type*} [TopologicalSpace X] (L : GLocalSystem G X) (e e' : Trivialization G L.proj)
    (p : L.E) (hp : p ∈ e.source ∩ e'.source) :
    ∀ᶠ q in nhds p, (e' q).2 * ((e q).2)⁻¹ = (e' p).2 * ((e p).2)⁻¹ := by
  have hc : ContinuousAt (fun q => ((e' q).2, (e q).2)) p :=
    (continuous_snd.continuousAt.comp (e'.toOpenPartialHomeomorph.continuousAt hp.2)).prodMk
      (continuous_snd.continuousAt.comp (e.toOpenPartialHomeomorph.continuousAt hp.1))
  have hm : Continuous fun x : G × G => x.1 * x.2⁻¹ := continuous_of_discreteTopology
  exact (hm.continuousAt.comp hc) ((isOpen_discrete _).mem_nhds (Set.mem_singleton _))

end GLocalSystem.Sanity

namespace GLocalSystem.Sanity

/-! ### The action of the group: each fibre is a torsor -/

section Torsor

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] {X : Type}
  [TopologicalSpace X]

/-- The group acts freely on the total space of a `G`-local system: an element fixing a point is
the identity. This rests on the equivariance of the local trivialisations.
Catalogue: qt-def-local-system. -/
theorem eq_one_of_smul_eq (L : GLocalSystem G X) (g : G) (p : L.E) (h : op g • p = p) : g = 1 := by
  obtain ⟨e, hb, he⟩ := L.exists_trivialization (L.proj p)
  have h1 := he p (e.mem_source.2 hb) g
  rw [h] at h1
  exact left_eq_mul.1 h1

/-- The group acts simply transitively on each fibre of a `G`-local system: two points over the
same point of the base differ by exactly one element of the group.
Catalogue: qt-def-local-system. -/
theorem existsUnique_smul_eq (L : GLocalSystem G X) (p q : L.E) (h : L.proj p = L.proj q) :
    ∃! g : G, op g • p = q := by
  obtain ⟨e, hb, he⟩ := L.exists_trivialization (L.proj p)
  have hp : p ∈ e.source := e.mem_source.2 hb
  have hq : q ∈ e.source := e.mem_source.2 (h ▸ hb)
  have hs : ∀ g : G, op g • p ∈ e.source := fun g =>
    e.mem_source.2 (by rw [L.proj_smul]; exact hb)
  refine ⟨((e p).2)⁻¹ * (e q).2, ?_, fun g hg => ?_⟩
  · have key : e (op (((e p).2)⁻¹ * (e q).2) • p) = e q :=
      Prod.ext (by rw [e.coe_fst (hs _), e.coe_fst hq, L.proj_smul, h])
        (by rw [he p hp, mul_inv_cancel_left])
    exact e.injOn (hs _) hq key
  · have h1 := he p hp g
    rw [hg] at h1
    rw [h1, inv_mul_cancel_left]

/-- The trivial `G`-local system (the source's example on a disk, here on any space): every
space carries a `G`-local system with one trivialisation over the whole base that is equivariant
for right multiplication, namely `X × G`.
Catalogue: qt-def-local-system. -/
theorem exists_trivial (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G] (X : Type)
    [TopologicalSpace X] :
    ∃ (L : GLocalSystem G X) (e : Trivialization G L.proj), e.baseSet = Set.univ ∧
      ∀ (p : L.E) (g : G), (e (op g • p)).2 = (e p).2 * g :=
  ⟨trivialBundle G X, Trivial.trivialization X G, rfl, fun _ _ => rfl⟩

/-- A `G`-local system with a continuous section is trivial: the section `s` gives the
homeomorphism `(x, g) ↦ s x · g` from `X × G`, which lies over `X` and is equivariant for right
multiplication. (For a mere covering this fails; it is the action that spreads the section out.)
Catalogue: qt-def-local-system. -/
theorem exists_homeomorph_of_section (L : GLocalSystem G X) (s : X → L.E) (hs : Continuous s)
    (hsec : ∀ x, L.proj (s x) = x) :
    ∃ φ : X × G ≃ₜ L.E, (∀ x g, φ (x, g) = op g • s x) ∧ (∀ x g, L.proj (φ (x, g)) = x) ∧
      ∀ x g h, op h • φ (x, g) = φ (x, g * h) := by
  have huniq : ∀ p : L.E, ∃! g : G, op g • s (L.proj p) = p := fun p =>
    existsUnique_smul_eq L (s (L.proj p)) p (hsec _)
  choose γ hγ hγu using huniq
  have hproj : Continuous L.proj := (isCoveringMap_proj L).continuous
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun p => by
    obtain ⟨e, hb, he⟩ := L.exists_trivialization (L.proj p)
    have hmem : ∀ q ∈ e.source, s (L.proj q) ∈ e.source := fun q hq =>
      e.mem_source.2 (by rw [hsec]; exact e.mem_source.1 hq)
    have hform : ∀ q ∈ e.source, γ q = ((e (s (L.proj q))).2)⁻¹ * (e q).2 := fun q hq => by
      have h1 := he (s (L.proj q)) (hmem q hq) (γ q)
      rw [hγ q] at h1
      rw [h1, inv_mul_cancel_left]
    have hp : p ∈ e.source := e.mem_source.2 hb
    have hc1 : ContinuousAt (fun q => e (s (L.proj q))) p :=
      ContinuousAt.comp (f := fun q => s (L.proj q)) (g := e)
        (e.toOpenPartialHomeomorph.continuousAt (hmem p hp)) (hs.comp hproj).continuousAt
    have hc2 : ContinuousAt e p := e.toOpenPartialHomeomorph.continuousAt hp
    have hc : ContinuousAt (fun q => ((e (s (L.proj q))).2, (e q).2)) p :=
      (continuous_snd.continuousAt.comp hc1).prodMk (continuous_snd.continuousAt.comp hc2)
    have hm : Continuous fun x : G × G => x.1⁻¹ * x.2 := continuous_of_discreteTopology
    exact (hm.continuousAt.comp hc).congr
      (Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hp) fun q hq => (hform q hq).symm)
  refine ⟨⟨⟨fun q => op q.2 • s q.1, fun p => (L.proj p, γ p), fun q => ?_, fun p => hγ p⟩,
    (MulOpposite.continuous_op.comp continuous_snd).smul (hs.comp continuous_fst),
    hproj.prodMk hγc⟩, fun _ _ => rfl, fun x g => ?_, fun x g h => ?_⟩
  · have hq : L.proj (op q.2 • s q.1) = q.1 := by rw [L.proj_smul, hsec]
    exact Prod.ext hq (hγu _ q.2 (by rw [hq])).symm
  · show L.proj (op g • s x) = x
    rw [L.proj_smul, hsec]
  · show op h • op g • s x = op (g * h) • s x
    rw [smul_smul, ← op_mul]

end Torsor

/-! ### The two systems on the circle: the same covering, different monodromy -/

/-- The point `(t, *)` of the total space `ℝ × PUnit` of `signSystem b`. -/
def signPoint (b : Bool) (t : ℝ) : (signSystem b).E := ((t, PUnit.unit) : ℝ × PUnit)

/-- The path `t ↦ (t, *)` in the total space of `signSystem b` is continuous.
Catalogue: qt-def-local-system. -/
theorem continuous_signPoint (b : Bool) : Continuous (signPoint b) :=
  (Continuous.prodMk_left PUnit.unit : Continuous fun t : ℝ => ((t, PUnit.unit) : ℝ × PUnit))

/-- Every point of the total space of `signSystem b` is a point `(t, *)`.
Catalogue: qt-def-local-system. -/
theorem signPoint_surjective (b : Bool) : Function.Surjective (signPoint b) :=
  fun p => ⟨(p : ℝ × PUnit).1, rfl⟩

/-- The projection of `signSystem b` takes the point `(t, *)` of the line to the class of `t` on
the circle.
Catalogue: qt-def-local-system. -/
theorem signSystem_proj (b : Bool) (t : ℝ) : (signSystem b).proj (signPoint b t) = (t : Circ) :=
  rfl

/-- In `signSystem b` the integer `k` moves `(t, *)` to `(t + sgn b * k, *)`: forward along the
line over `false`, backward over `true`.
Catalogue: qt-def-local-system. -/
theorem signSystem_smul (b : Bool) (k : ℤ) (t : ℝ) :
    op (Multiplicative.ofAdd k) • signPoint b t = signPoint b (t + ((sgn b : ℤ) * k : ℤ)) := by
  show ((t - (((sgn b : ℤ) * (Multiplicative.ofAdd k)⁻¹.toAdd : ℤ) : ℝ), PUnit.unit) : ℝ × PUnit) =
    ((t + ((sgn b : ℤ) * k : ℤ), PUnit.unit) : ℝ × PUnit)
  rw [toAdd_inv, toAdd_ofAdd]
  push_cast
  ring_nf

/-- **Monodromy.**  The path `t ↦ (t, *)`, `0 ≤ t ≤ 1`, lifts the loop that goes once around the
circle; its end point is its starting point moved by the integer `sgn b`. So the monodromy of
`signSystem b` around the circle is `sgn b`: `1` over `false` and `-1` over `true`.
Catalogue: qt-def-local-system. -/
theorem signSystem_monodromy (b : Bool) :
    op (Multiplicative.ofAdd (sgn b : ℤ)) • signPoint b 0 = signPoint b 1 := by
  rw [signSystem_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, zero_add]

/-- The monodromy is determined: `sgn b` is the only integer that moves the starting point of
the lifted loop to its end point.
Catalogue: qt-def-local-system. -/
theorem signSystem_monodromy_unique (b : Bool) (k : ℤ)
    (h : op (Multiplicative.ofAdd k) • signPoint b 0 = signPoint b 1) : k = sgn b :=
  Multiplicative.ofAdd.injective ((existsUnique_smul_eq (signSystem b) (signPoint b 0)
    (signPoint b 1) (by
      rw [signSystem_proj, signSystem_proj]
      exact (QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨1, by simp⟩)))).unique h
    (signSystem_monodromy b))

/-- As coverings of the circle the two systems are the same: the identity of the line is a
homeomorphism of the total spaces that commutes with the projections.
Catalogue: qt-def-local-system. -/
theorem exists_homeomorph_signSystem :
    ∃ φ : (signSystem false).E ≃ₜ (signSystem true).E,
      ∀ p, (signSystem true).proj (φ p) = (signSystem false).proj p :=
  ⟨Homeomorph.refl (ℝ × PUnit), fun _ => rfl⟩

/-- **As local systems they are different.**  No homeomorphism of the total spaces that commutes
with the projections is equivariant: the two systems are not isomorphic, their monodromies `1`
and `-1` not being conjugate in the integers.
Catalogue: qt-def-local-system. -/
theorem not_exists_equivariant_homeomorph_signSystem :
    ¬ ∃ φ : (signSystem false).E ≃ₜ (signSystem true).E,
      (∀ p, (signSystem true).proj (φ p) = (signSystem false).proj p) ∧
        ∀ (g : (Multiplicative ℤ)ᵐᵒᵖ) (p : (signSystem false).E), φ (g • p) = g • φ p := by
  rintro ⟨φ, hproj, hequiv⟩
  let F : ℝ → ℝ := fun t => (φ (signPoint false t) : ℝ × PUnit).1
  have hF : Continuous F := continuous_fst.comp (φ.continuous.comp (continuous_signPoint false))
  have hφ : ∀ t, φ (signPoint false t) = signPoint true (F t) := fun t => rfl
  have hint : ∀ t, ∃ n : ℤ, F t - t = n := fun t => by
    have h : ((F t : ℝ) : Circ) = (t : Circ) := hproj (signPoint false t)
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
    rw [zsmul_eq_mul, mul_one] at hn
    exact ⟨-n, by push_cast; linarith⟩
  have h1 : F 1 = F 0 - 1 := by
    have h := hequiv (op (Multiplicative.ofAdd 1)) (signPoint false 0)
    rw [signSystem_smul, hφ, hφ, signSystem_smul] at h
    have h' := congrArg (fun p : ℝ × PUnit => p.1) h
    simp only [signPoint, sgn, Bool.false_eq_true, if_false, if_true, Units.val_one,
      Units.val_neg, mul_one, Int.cast_one, Int.cast_neg, zero_add] at h'
    linarith
  obtain ⟨n₀, hn₀⟩ := hint 0
  have hcont : ContinuousOn (fun t => F t - t) (Set.Icc (0 : ℝ) 1) :=
    (hF.sub continuous_id).continuousOn
  have hmem : (n₀ : ℝ) - 1 / 2 ∈ Set.Icc (F 1 - 1) (F 0 - 0) :=
    ⟨by rw [h1]; linarith, by linarith⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' zero_le_one hcont hmem
  obtain ⟨m, hm⟩ := hint t
  have h2 : (2 * m : ℝ) = 2 * n₀ - 1 := by
    have : (m : ℝ) = n₀ - 1 / 2 := hm.symm.trans ht
    linarith
  have h3 : 2 * m = 2 * n₀ - 1 := by exact_mod_cast h2
  omega

/-- Neither system on the circle has a continuous section: a section would make the connected
line `ℝ` homeomorphic to `ℝ/ℤ × ℤ`.
Catalogue: qt-def-local-system. -/
theorem not_exists_section_signSystem (b : Bool) :
    ¬ ∃ s : Circ → (signSystem b).E, Continuous s ∧ ∀ x, (signSystem b).proj (s x) = x := by
  rintro ⟨s, hs, hsec⟩
  obtain ⟨φ, -, -, -⟩ := exists_homeomorph_of_section (signSystem b) s hs hsec
  have : PreconnectedSpace (signSystem b).E := inferInstanceAs (PreconnectedSpace (ℝ × PUnit))
  have hc : Continuous fun p : (signSystem b).E => (φ.symm p).2 :=
    continuous_snd.comp φ.symm.continuous
  have h := PreconnectedSpace.constant inferInstance hc (x := φ (0, 1))
    (y := φ (0, Multiplicative.ofAdd 1))
  rw [φ.symm_apply_apply, φ.symm_apply_apply] at h
  exact absurd h (by decide)

end GLocalSystem.Sanity

namespace GLocalSystem.Sanity

/-! ### The universe of the total space -/

section Universes

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G] {X : Type u}
  [TopologicalSpace X]

/-- In every pair of universes each fibre of a `G`-local system is a copy of the group: the
fibre over any point of the base is homeomorphic to the discrete space `G`. (This is why the
total space must be allowed to be as large as the group.)
Catalogue: qt-def-local-system. -/
theorem nonempty_fiber_homeomorph (L : GLocalSystem G X) (x : X) :
    Nonempty (L.proj ⁻¹' {x} ≃ₜ G) := by
  obtain ⟨e, hb, -⟩ := L.exists_trivialization x
  exact ⟨e.preimageSingletonHomeomorph hb⟩

/-- The trivial `G`-local system exists in every pair of universes, for a group in `Type v` over
a base in `Type u`: its total space `X × G` lies in `Type (max u v)`, where the definition puts
the total space, and it has one trivialisation over the whole base that is equivariant for right
multiplication. With the group larger than the base (say over a one-point space) this would fail
for a total space held to the universe of the base.
Catalogue: qt-def-local-system. -/
theorem exists_trivial_of_universes (G : Type v) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (X : Type u) [TopologicalSpace X] :
    ∃ (L : GLocalSystem G X) (e : Trivialization G L.proj), e.baseSet = Set.univ ∧
      ∀ (p : L.E) (g : G), (e (op g • p)).2 = (e p).2 * g := by
  let : MulAction Gᵐᵒᵖ (TotalSpace G (Trivial X G)) :=
    { smul := fun g p ↦ ⟨p.1, (p.2 : G) * g.unop⟩
      one_smul := fun ⟨b, x⟩ ↦ by
        change (⟨b, x * MulOpposite.unop 1⟩ : TotalSpace G (Trivial X G)) = ⟨b, x⟩
        rw [MulOpposite.unop_one, mul_one]
      mul_smul := fun g h ⟨b, x⟩ ↦ by
        change (⟨b, x * (g * h).unop⟩ : TotalSpace G (Trivial X G)) = ⟨b, x * h.unop * g.unop⟩
        rw [MulOpposite.unop_mul, mul_assoc] }
  have hc : ContinuousSMul Gᵐᵒᵖ (TotalSpace G (Trivial X G)) := ⟨by
    have hp : Continuous fun q : Gᵐᵒᵖ × TotalSpace G (Trivial X G) =>
        Trivial.homeomorphProd X G q.2 :=
      (Trivial.homeomorphProd X G).continuous.comp continuous_snd
    have hm : Continuous fun q : G × G => q.1 * q.2 := continuous_of_discreteTopology
    exact ((Trivial.homeomorphProd X G).symm.continuous.comp <|
      (continuous_fst.comp hp).prodMk (hm.comp ((continuous_snd.comp hp).prodMk
        (MulOpposite.continuous_unop.comp continuous_fst)))).congr fun _ => rfl⟩
  exact ⟨{ E := TotalSpace G (Trivial X G)
           continuousSMul := hc
           proj := TotalSpace.proj
           proj_smul := fun _ _ ↦ rfl
           exists_trivialization := fun b ↦
             ⟨Trivial.trivialization X G, Set.mem_univ b, fun _ _ _ ↦ rfl⟩ },
    Trivial.trivialization X G, rfl, fun _ _ => rfl⟩

/-- A `G`-local system exists for a group and a base in any two universes.
Catalogue: qt-def-local-system. -/
theorem nonempty_gLocalSystem_of_universes (G : Type v) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (X : Type u) [TopologicalSpace X] : Nonempty (GLocalSystem G X) :=
  (exists_trivial_of_universes G X).elim fun L _ => ⟨L⟩

end Universes

end GLocalSystem.Sanity
