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
import Mathlib.CategoryTheory.Monad.Adjunction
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
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.NumberTheory.ModularForms.Cusps
import Mathlib.Order.Circular

noncomputable section

open Set OnePoint
open scoped MatrixGroups

namespace CircularOrder

variable {α β : Type*}

/-- The cyclic order induced on `α` by an injection `f` into a cyclic set `β`: `b` lies between
`a` and `c` iff `f b` lies between `f a` and `f c`. A subset of an oriented circle is a cyclic set
this way.
See more: fock-goncharov-moduli-local-systems, §3, unnumbered.
Catalogue: qt-def-cyclic-order-cyclic-set. -/
abbrev lift [CircularOrder β] (f : α → β) (hf : Function.Injective f) : CircularOrder α where
  btw a b c := btw (f a) (f b) (f c)
  sbtw a b c := sbtw (f a) (f b) (f c)
  btw_refl a := btw_refl (f a)
  btw_cyclic_left h := btw_cyclic_left h
  sbtw_trans_left h h' := sbtw_trans_left h h'
  sbtw_iff_btw_not_btw := sbtw_iff_btw_not_btw
  btw_antisymm h h' := by
    rcases btw_antisymm h h' with h | h | h
    exacts [.inl (hf h), .inr (.inl (hf h)), .inr (.inr (hf h))]
  btw_total a b c := btw_total (f a) (f b) (f c)

end CircularOrder

/-- A subset of a cyclic set, with the induced cyclic order.
See more: fock-goncharov-moduli-local-systems, §3, unnumbered.
Catalogue: qt-def-cyclic-order-cyclic-set. -/
instance Subtype.circularOrder {α : Type*} [CircularOrder α] (p : α → Prop) :
    CircularOrder (Subtype p) :=
  CircularOrder.lift Subtype.val Subtype.val_injective

namespace OnePoint

/-- `P¹(K) = K ∪ {∞}` cyclically ordered by closing the line `K` with `∞` after every point. For
`K = ℝ` it is the cyclic order of `∂ℍ` as the boundary of `ℍ`; for `K = ℚ` it is the order
`P¹(ℚ)` inherits from `P¹(ℝ)` (`Rat.cast` is strictly monotone).
See more: fock-goncharov-moduli-local-systems, p. 20, unnumbered (§10 Universal higher Teichmüller
spaces).
Catalogue: qt-def-cyclic-structure-on-p-q-and-its-identification-with-the-fare. -/
instance circularOrder {K : Type*} [LinearOrder K] : CircularOrder (OnePoint K) :=
  @CircularOrder.lift _ _ (LinearOrder.toCircularOrder (WithTop K)) (fun x => x.elim ⊤ (↑))
    fun x y h => by
      induction x using OnePoint.rec <;> induction y using OnePoint.rec <;>
        simp_all only [elim_infty, elim_some, WithTop.top_ne_coe, WithTop.coe_ne_top,
          WithTop.coe_inj]

/-- The vertices of the Farey triangulation, `P¹(ℚ)`, are the cusps of any arithmetic `𝒢`
(e.g. a finite-index torsion-free `Δ ≤ SL(2, ℤ)` uniformising `S′ = ℍ / Δ`): the identification
`P¹(ℚ) = F∞(S)`, `q ↦ q`. It depends on the arithmetic uniformisation `Δ` of `S′` (p. 21):
another hyperbolic structure gives another subset of `∂ℍ`, its image under an equivariant
homeomorphism of `∂ℍ`, in general not a Möbius map, so statements about `F∞(S)` read
through it carry the regime `𝒢.IsArithmetic`. It preserves and reflects `btw` and `sbtw`
(`CyclicSetSanity.btw_equivCusps_arith`, `CyclicSetSanity.sbtw_equivCusps_arith`) and commutes
with the elements of `𝒢` with rational entries (`CyclicSetSanity.equivCusps_smul`).
Not claimed here: that the vertices of `UpperHalfPlane.fareyEdges` are exactly its image.
See more: fock-goncharov-moduli-local-systems, p. 20, unnumbered (§10 Universal higher Teichmüller
spaces).
Catalogue: qt-def-cyclic-structure-on-p-q-and-its-identification-with-the-fare. -/
def equivCusps (𝒢 : Subgroup (GL (Fin 2) ℝ)) [𝒢.IsArithmetic] :
    OnePoint ℚ ≃ cuspsSubMulAction 𝒢 :=
  (Equiv.ofInjective (OnePoint.map ((↑) : ℚ → ℝ)) fun x y h => by
      induction x using OnePoint.rec <;> induction y using OnePoint.rec <;>
        simp_all only [map_infty, map_some, infty_ne_coe, coe_ne_infty, some_eq_iff,
          Rat.cast_inj]).trans
    (Equiv.subtypeEquivRight fun c =>
      isCusp_SL2Z_iff.symm.trans (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z 𝒢).symm)

end OnePoint

namespace Subgroup

variable (Γ : Subgroup (GL (Fin 2) ℝ))

/-- `G∞(S) = F∞(S) ∪ G′∞(S)` as a `Γ`-set, for `Γ` the uniformisation of `S′` (holes shrunk to
cusps): the cusps of `Γ` together with the fixed points on `∂ℍ` of its orientation-preserving
(`det > 0`) hyperbolic elements, the endpoints of the lifts of the closed non-boundary geodesics.
Orientation-reversing elements (`det < 0`, always of positive discriminant) contribute nothing.
See more: fock-goncharov-moduli-local-systems, §1.11, unnumbered.
Catalogue: qt-con-the-cyclic-1-s-set-g-s. -/
def extendedFareySet : SubMulAction Γ (OnePoint ℝ) where
  carrier := {c | IsCusp c Γ ∨
    ∃ g ∈ Γ, 0 < (g : GL (Fin 2) ℝ).det.val ∧ g.IsHyperbolic ∧ g • c = c}
  smul_mem' γ c hc := by
    rcases hc with hc | ⟨g, hg, hd, hh, hgc⟩
    · exact Or.inl (hc.smul_of_mem γ.2)
    · refine Or.inr ⟨(γ : GL (Fin 2) ℝ) * g * (γ : GL (Fin 2) ℝ)⁻¹,
        Γ.mul_mem (Γ.mul_mem γ.2 hg) (Γ.inv_mem γ.2), ?_, ?_, ?_⟩
      · rwa [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
      · have e : ((γ : GL (Fin 2) ℝ) * g * (γ : GL (Fin 2) ℝ)⁻¹).val =
            (γ : GL (Fin 2) ℝ).val * g.val * (γ : GL (Fin 2) ℝ).val⁻¹ := by
          rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv]
        show Matrix.IsHyperbolic _
        rw [e]
        exact (Matrix.isHyperbolic_conj_iff (γ : GL (Fin 2) ℝ)).2 hh
      · rw [Subgroup.smul_def, mul_smul, mul_smul, inv_smul_smul, hgc]

/-- The limit set `Λ(Γ) ⊆ ∂ℍ`: the closure of the fixed points of the parabolic and the
orientation-preserving hyperbolic elements of `Γ`. For `Γ` the uniformisation of `S` with
geodesic boundary it is `∂∞π₁(S)`, the points of the absolute in the closure of the universal
cover `D ⊆ ℍ`, a cyclic set by `Subtype.circularOrder`.
See more: fock-goncharov-moduli-local-systems, §1, unnumbered.
Catalogue: qt-con-the-boundary-at-infinity-1-s-as-a-cyclic-1-s-set. -/
def limitSet : Set (OnePoint ℝ) := _root_.closure (Γ.extendedFareySet : Set (OnePoint ℝ))

/-- `F∞(Ŝ)` for `Γ` the geodesic-boundary uniformisation of a marked surface and `M` the lifts of
its marked points (pushed to `∂ℍ` along the geodesics orthogonal to the boundary): the components
of the preimage of `∂Ŝ`, each recorded as its pair of endpoints `(a, b)`, consecutive points of
`Λ(Γ) ∪ M` in the positive direction. Cyclically ordered by the first endpoint.
Its elements are the components of that preimage, not its points. Regime: `Γ` without parabolic
elements (holes as geodesic boundary, not as cusps) and `M` `Γ`-invariant, in the gaps of
`Λ(Γ)`. Orientation: `b` follows `a` in the positive direction of `∂ℍ` (`ℍ` on the left).
Junk value: `∅` when `Λ(Γ) ∪ M` has at most one point (e.g. `Γ = ⊥` and `M` a singleton).
Not claimed here: the `Γ`-action on this set, its bijection with the components of the preimage
of `∂Ŝ`, and independence of the hyperbolic structure.
See more: fock-goncharov-moduli-local-systems, §3, unnumbered.
Catalogue: qt-con-the-farey-set-f-of-a-marked-surface. -/
def markedFareySet (M : Set (OnePoint ℝ)) : Set (OnePoint ℝ × OnePoint ℝ) :=
  {p | p.1 ∈ Γ.limitSet ∪ M ∧ p.2 ∈ Γ.limitSet ∪ M ∧ p.1 ≠ p.2 ∧
    ∀ x ∈ Γ.limitSet ∪ M, ¬sbtw p.1 x p.2}

/-- The cyclic order on `F∞(Ŝ)`: distinct gaps have distinct first endpoints.
See more: fock-goncharov-moduli-local-systems, §3, unnumbered.
Catalogue: qt-con-the-farey-set-f-of-a-marked-surface. -/
instance (M : Set (OnePoint ℝ)) : CircularOrder (Γ.markedFareySet M) :=
  CircularOrder.lift (fun p => p.1.1) fun p q h => by
    have e : p.1.1 = q.1.1 := h
    obtain ⟨-, hb, hab, hp⟩ := p.2
    obtain ⟨-, hb', hab', hq⟩ := q.2
    rw [e] at hab hp
    refine Subtype.ext (Prod.ext e ?_)
    by_contra hbb
    have h1 : btw q.1.2 p.1.2 q.1.1 := by simpa only [sbtw_iff_not_btw, not_not] using hq _ hb
    have h2 : btw p.1.2 q.1.2 q.1.1 := by simpa only [sbtw_iff_not_btw, not_not] using hp _ hb'
    rcases btw_antisymm (btw_cyclic_left (btw_cyclic_left h1)) h2 with h | h | h
    exacts [hab' h, hbb h.symm, hab h.symm]

end Subgroup
