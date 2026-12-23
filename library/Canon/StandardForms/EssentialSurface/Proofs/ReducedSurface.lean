import Canon.Manifold3.CullerShalen.Proofs.PositiveDimension
import Canon.Bridge.Proofs.Manifold3.EssentialSystem
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.Manifold3.Pi1Injective

/-!
# Reduced surfaces in irreducible manifolds with π₁-injective boundary

The surface of Culler and Shalen of a component of positive dimension of the character variety has
no component that is a sphere when the manifold is irreducible, and none that is a disc when, in
addition, the components of the boundary are π₁-injective: the rim of such a disc would be
null-homotopic in the boundary, hence bound a disc there, and the component would be parallel
into the boundary.

## Main results

* `StandardForms.EssentialSurface.isEmpty_homeomorph_closedBall`: no disc component.
* `StandardForms.EssentialSurface.exists_surface`: the surface of a component of positive
  dimension in an irreducible manifold with π₁-injective boundary components.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace StandardForms.EssentialSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]

/-- In an irreducible manifold whose boundary components are π₁-injective, no component of an
incompressible smooth two-sided surface without boundary-parallel component is a disc. -/
theorem isEmpty_homeomorph_closedBall {S : Set M} (hS : Canon.IsSmoothTwoSidedSurface S)
    (hcomp : ¬ Canon.IsCompressibleSurface S)
    (hpar : ∀ x ∈ S, ¬ Canon.IsBoundaryParallel (connectedComponentIn S x))
    (hM : Canon.IsIrreducible M)
    (hinj : ∀ b ∈ TopManifold.boundary 3 M,
      Manifold3.IsPi1Injective (connectedComponentIn (TopManifold.boundary 3 M) b))
    (x : M) : IsEmpty (connectedComponentIn S x ≃ₜ closedBall (0 : ℂ) 1) := by
  refine ⟨fun φ => ?_⟩
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hB : TopManifold.boundary 3 M = Canon.manifoldBoundary 3 M :=
    TopManifold.boundary_eq_other_of_chartedSpace
  let G : C(closedBall (0 : ℂ) 1, connectedComponentIn S x) := ⟨φ.symm, φ.symm.continuous⟩
  have hrim : ∀ u : Circle, G (Circle.toClosedBall u) ∈
      TopManifold.boundary 2 (connectedComponentIn S x) := fun u => by
    rw [← TopManifold.image_boundary φ.symm, TopManifold.boundary_complexClosedBall]
    exact ⟨_, Circle.norm_coe u, rfl⟩
  have hmem : ∀ u : Circle, (G (Circle.toClosedBall u) : M) ∈ Canon.manifoldBoundary 3 M :=
    fun u => ((hS.component x).mem_boundary_iff _).1 (TopManifold.boundary_subset_other (hrim u))
  let r : C(Circle, M) := ⟨fun u => G (Circle.toClosedBall u),
    continuous_subtype_val.comp (G.continuous.comp Circle.toClosedBall.continuous)⟩
  -- the rim lies in one component of the boundary
  have hrange : range r ⊆ connectedComponentIn (TopManifold.boundary 3 M) (r 1) :=
    (isPreconnected_range r.continuous).subset_connectedComponentIn (mem_range_self _)
      (range_subset_iff.2 fun u => hB ▸ hmem u)
  -- so it bounds a singular disc in that component
  obtain ⟨d, hd, hdB, hdrim⟩ := (hinj (r 1) (hB ▸ hmem 1)).exists_extension
    (fun z => (G z : M)) (continuous_subtype_val.comp G.continuous)
    (fun z hz => hrange ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩)
  have hdB' : ∀ z, d z ∈ Canon.manifoldBoundary 3 M := fun z =>
    hB ▸ connectedComponentIn_subset _ _ (hdB (mem_range_self z))
  let γ : C(Circle, Canon.manifoldBoundary 3 M) := ⟨fun u => ⟨r u, hmem u⟩,
    r.continuous.subtype_mk _⟩
  have hγ : Function.Injective γ := fun u v huv =>
    Subtype.ext (congrArg (fun p : closedBall (0 : ℂ) 1 => (p : ℂ))
      (φ.symm.injective (a₁ := Circle.toClosedBall u) (a₂ := Circle.toClosedBall v)
        (Subtype.ext (congrArg (fun p : Canon.manifoldBoundary 3 M => (p : M)) huv))))
  let F : ℂ → Canon.manifoldBoundary 3 M := fun z =>
    ⟨d ⟨_, Canon.Chartwise.discRetraction_mem z⟩, hdB' _⟩
  have hF : Continuous F :=
    (hd.comp (Canon.Chartwise.continuous_discRetraction.subtype_mk _)).subtype_mk _
  have hFγ : ∀ u : Circle, F u = γ u := fun u => Subtype.ext <| by
    have h : (⟨_, Canon.Chartwise.discRetraction_mem (u : ℂ)⟩ : closedBall (0 : ℂ) 1) =
        Circle.toClosedBall u :=
      Subtype.ext (Canon.Chartwise.discRetraction_of_mem
        (mem_closedBall_zero_iff.2 (Circle.norm_coe u).le))
    show d _ = _
    rw [h]
    exact hdrim _ (Circle.norm_coe u)
  have hFim : F '' sphere 0 1 = range γ := by
    ext b
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, (hFγ ⟨z, hz⟩).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, u.2, hFγ u⟩
  have hM' : TopManifold.IsTopologicalManifold 3 M := .ofOther hM.1
  have hsur : Canon.IsTopologicalManifoldWithBoundary 2 (Canon.manifoldBoundary 3 M) :=
    hB ▸ (hM'.isTopologicalManifold_boundary).toOther
  have hdisc : Canon.BoundsDiscIn univ (F '' sphere 0 1) :=
    Canon.boundsDiscIn_univ_of_injOn_sphere hsur hF.continuousOn fun z hz w hw h =>
      congrArg Subtype.val (hγ (((hFγ ⟨z, hz⟩).symm.trans h).trans (hFγ ⟨w, hw⟩)))
  have hγS : ∀ u, (γ u : M) ∈ S := fun u =>
    connectedComponentIn_subset S x (G (Circle.toClosedBall u)).2
  rw [hFim, hS.range_eq_connectedComponentIn γ hγ hγS] at hdisc
  obtain ⟨-, U, g, hU, hg, hSg, hreg⟩ := id hS
  obtain ⟨κ, ρ, τ, W, hκ, -⟩ :=
    Canon.IsSmoothTwoSidedSurface.exists_boundaryCollar hS.1 hU hg hSg hreg
  exact hS.not_boundsDiscIn_boundary hcomp hpar hM hsur hκ (hγS 1) hdisc

/-- A component of positive dimension of the character variety of a compact irreducible
3-manifold with π₁-injective boundary components gives a compact two-sided surface with
π₁-injective components, none a sphere, a disc or parallel into the boundary. -/
theorem exists_surface (hirr : Manifold3.IsIrreducible M) (x₀ : M)
    (hinj : ∀ b ∈ TopManifold.boundary 3 M,
      Manifold3.IsPi1Injective (connectedComponentIn (TopManifold.boundary 3 M) b))
    (h : ∃ Z ∈ AlgebraicSet.irreducibleComponents
        (CharacterVariety.characterCoordinateRing (FundamentalGroup M x₀)),
      1 ≤ AlgebraicSet.dim (CharacterVariety.characterCoordinateRing (FundamentalGroup M x₀)) Z) :
    ∃ S : Set M, S.Nonempty ∧ IsCompact S ∧ TopManifold.IsProperSubmanifold 3 2 S ∧
      Manifold3.IsTwoSided S ∧
      ∀ s ∈ S, Manifold3.IsPi1Injective (connectedComponentIn S s) ∧
        IsEmpty (connectedComponentIn S s ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        IsEmpty (connectedComponentIn S s ≃ₜ closedBall (0 : ℂ) 1) ∧
        ¬ Manifold3.IsBoundaryParallel (connectedComponentIn S s) := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have := Canon.fundamentalGroup_fg_of_isCompact (𝓡∂ 3) x₀
  obtain ⟨Q, hQ, y, hy, hn⟩ := Canon.CharacterVariety.exists_idealPoint_isNontrivialAction
    (CharacterVariety.exists_componentIdeal_of_one_le_dim h)
  have := hy.toIsSmoothModelPoint.isDiscreteValuationRing
  obtain ⟨S, -, hS, hne, -, hcomp, hpi, hred⟩ := Canon.BassSerreTree.exists_reduced_surface
    (Canon.CharacterVariety.tautologicalRepresentation Q) hn
    (W₀ := ∅) { toFun := fun x hx => hx.elim, map_loop := fun x hx => hx.elim,
                map_path := fun x _ hx => hx.elim }
    (Or.inl rfl)
  have hM : Canon.IsIrreducible M :=
    hirr.toOther (.ofOther Canon.isTopologicalManifoldWithBoundary_of_chartedSpace)
  refine ⟨S, hne, hS.1.isCompact, hS.isProperlyEmbeddedSurface.isProperSubmanifold,
    hS.isTwoSided.toManifold3, fun s hs => ⟨hpi.connectedComponentIn s, ⟨fun e => ?_⟩,
      isEmpty_homeomorph_closedBall hS hcomp (fun x hx => (hred x hx).2) hM hinj s,
      fun hp => (hred s hs).2 (hp.toOther_component hS)⟩⟩
  exact (hred s hs).1 ⟨e⟩ (hM.2 _ ⟨e⟩ (hS.component s).isTwoSided)

end StandardForms.EssentialSurface

end
