/-
The compact core of a hyperbolic 3-manifold of finite volume.
-/
import Canon.Bridge.Proofs.Hyperbolic.CuspData
import Canon.Bridge.Proofs.Hyperbolic.Truncation
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Hyperbolic.SimplexSign
import Canon.Manifold3.BoundaryTori
import Canon.Other.Proofs.Lemmas.Manifold.DenseInterior
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Core

/-!
# The compact core of a hyperbolic manifold of finite volume

A connected orientable complete hyperbolic 3-manifold of finite volume that is not compact is the
interior of a compact connected 3-manifold whose boundary is a non-empty union of tori. The core
is what a horoball truncation of the cusps leaves; its interior is homeomorphic to the whole
manifold by stretching the cut ends, and it is connected because its interior is dense.

## Main results

* `SpineCalculus.exists_chartedSpace_interior_homeomorph`: a horoball truncation is a compact
  connected manifold with boundary the tori and with interior homeomorphic to the orbit space.
* `SpineCalculus.exists_compactCore`: the compact core of an oriented structure of finite volume.
-/

noncomputable section

open Set Topology
open scoped Manifold MatrixGroups

universe u

namespace SpineCalculus

open Canon (IsHoroballTruncationBy)

/-- A horoball truncation, lifted to any universe, is a compact connected Hausdorff manifold with
boundary whose interior is homeomorphic to the orbit space and whose boundary consists of the
parametrised tori. -/
theorem exists_chartedSpace_interior_homeomorph {k : ℕ}
    {Γ : Subgroup (Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3)} {M : Type}
    [TopologicalSpace M] {g : Fin k → SL(2, ℂ)} {h : Fin k → ℝ} {a b : Fin k → ℂ}
    {j : M → MulAction.orbitRel.Quotient Γ Canon.UpperHalfSpace3} {e : Fin k → Canon.Torus → M}
    (H : IsHoroballTruncationBy Γ g h a b j e) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 3) (ULift.{u} M),
      T2Space (ULift.{u} M) ∧ CompactSpace (ULift.{u} M) ∧ ConnectedSpace (ULift.{u} M) ∧
        Nonempty (↥((𝓡∂ 3).interior (ULift.{u} M)) ≃ₜ
          MulAction.orbitRel.Quotient Γ Canon.UpperHalfSpace3) ∧
        Nonempty (Manifold3.BoundaryTori (ULift.{u} M) k) := by
  obtain ⟨η, E, hE⟩ := H.exists_cuspEnds
  obtain ⟨φ, hφs, hφt, -⟩ := H.exists_coreInclusion hE
  obtain ⟨hman, hint, hbd⟩ := H.isManifold_and_manifoldInterior_eq hE
  obtain ⟨Φ, -⟩ := Canon.IsHoroballTruncationBy.exists_openCore_homeomorph hE
  let hhomeo : Canon.manifoldInterior 3 M ≃ₜ
      MulAction.orbitRel.Quotient Γ Canon.UpperHalfSpace3 :=
    ((Homeomorph.setCongr (hint.trans hφs.symm)).trans
      (φ.toHomeomorphSourceTarget.trans (Homeomorph.setCongr hφt))).trans Φ
  let up : M ≃ₜ ULift.{u} M := Homeomorph.ulift.symm
  have hman' := hman.of_homeomorph up
  have := hman'.t2Space
  have := H.compactSpace
  choose c hc using hman'.exists_chart
  let C : ChartedSpace (EuclideanHalfSpace 3) (ULift.{u} M) :=
    { atlas := univ
      chartAt := c
      mem_chart_source := hc
      chart_mem_atlas := fun _ => mem_univ _ }
  -- the interior is dense and homeomorphic to the connected orbit space
  have hint' : (𝓡∂ 3).interior (ULift.{u} M) = up '' Canon.manifoldInterior 3 M := by
    rw [← TopManifold.other_manifoldInterior_eq_modelInterior, Canon.image_manifoldInterior]
  let hI : ↥((𝓡∂ 3).interior (ULift.{u} M)) ≃ₜ
      MulAction.orbitRel.Quotient Γ Canon.UpperHalfSpace3 :=
    ((Homeomorph.setCongr hint').trans (up.image _).symm).trans hhomeo
  have : ConnectedSpace (MulAction.orbitRel.Quotient Γ Canon.UpperHalfSpace3) :=
    Quot.mk_surjective.connectedSpace continuous_quot_mk
  have hcon : IsConnected ((𝓡∂ 3).interior (ULift.{u} M)) :=
    isConnected_iff_connectedSpace.2 (hI.symm.surjective.connectedSpace hI.symm.continuous)
  have hdense : closure ((𝓡∂ 3).interior (ULift.{u} M)) = univ := by
    rw [← TopManifold.other_manifoldInterior_eq_modelInterior]
    exact hman'.dense_manifoldInterior.closure_eq
  refine ⟨C, inferInstance, inferInstance,
    connectedSpace_iff_univ.2 (hdense ▸ hcon.closure), ⟨hI⟩, ⟨{
    torus := fun i z => up (e i z)
    isEmbedding := fun i => up.isEmbedding.comp (H.isEmbedding_torus.comp IsEmbedding.sigmaMk)
    disjoint := ?_
    iUnion_range := ?_ }⟩⟩
  · refine fun i i' hii' => Set.disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact hii' (congrArg Sigma.fst
      (H.isEmbedding_torus.injective (a₁ := ⟨i, z⟩) (a₂ := ⟨i', w⟩) (up.injective hw).symm))
  · rw [← Canon.manifoldBoundary_eq_boundary, ← Canon.image_manifoldBoundary up, ← hbd,
      image_iUnion]
    exact iUnion_congr fun i => (range_comp up (e i))

open Hyperbolic in
/-- A hyperbolic 3-manifold with a basis of cusps that is not compact has a cusp. -/
theorem pos_of_cuspBasis {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
    (c : S.CuspBasis k) (hX : ¬ CompactSpace X) : 0 < k := by
  refine Nat.pos_of_ne_zero fun hk => hX ?_
  subst hk
  obtain ⟨g, a, b, M₀, e, H, -⟩ := c.exists_isHoroballTruncationBy
  have := H.compactSpace
  have hsurj : Function.Surjective (S.otherHomeomorph.symm ∘ (Subtype.val : M₀ → _)) :=
    S.otherHomeomorph.symm.surjective.comp
      (range_eq_univ.1 (by rw [H.range_eq, iUnion_of_empty, compl_empty]))
  exact hsurj.compactSpace (S.otherHomeomorph.symm.continuous.comp continuous_subtype_val)

open Hyperbolic in
/-- A complete hyperbolic structure of finite volume, with group of orientation-preserving
isometries, on a space that is not compact exhibits the space as the interior of a compact
connected 3-manifold whose boundary is a non-empty union of tori. -/
theorem exists_compactCore {X : Type u} [TopologicalSpace X] (R : CompleteStructure X)
    (hR : R.IsOriented) (hvol : R.volume < ⊤) (hX : ¬ CompactSpace X) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanHalfSpace 3) N),
      T2Space N ∧ CompactSpace N ∧ ConnectedSpace N ∧
        Nonempty (↥((𝓡∂ 3).interior N) ≃ₜ X) ∧
          ∃ k, 0 < k ∧ Nonempty (Manifold3.BoundaryTori N k) := by
  obtain ⟨k, ⟨c⟩⟩ := R.exists_cuspBasis_of_le hR hvol
  obtain ⟨g, a, b, M₀, e, H, -⟩ := c.exists_isHoroballTruncationBy
  obtain ⟨C, hT2, hcpt, hconn, ⟨hI⟩, ⟨B⟩⟩ := exists_chartedSpace_interior_homeomorph.{u} H
  refine ⟨ULift.{u} M₀, inferInstance, C, hT2, hcpt, hconn,
    ⟨hI.trans R.otherHomeomorph.symm⟩, k, pos_of_cuspBasis c hX, ⟨B⟩⟩

end SpineCalculus

end
