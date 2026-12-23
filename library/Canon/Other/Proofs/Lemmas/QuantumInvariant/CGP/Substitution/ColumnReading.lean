import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.CorePush
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Substitution.ColumnComplement
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ShowsInCube

/-!
# Surgeries off a column

A triple read from space has a surgery whose new cores and point at infinity miss the graph and a
given column, and with values of the class outside the integers on every core when it has such a
value on the circle of a copy of space about an axis of the graph off the column.

## Main results

* `Canon.ColouredTriple.exists_gluing_off_column`
-/

noncomputable section

open Set Function Topology
open scoped Real Manifold ContDiff

namespace Canon

open Skein

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace ColouredTriple

variable {r : ℕ} [r.AtLeastTwo]
  (hread : ∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier → X.IsCompatible →
    ∃ (L : SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → E3)
      (ψ : SphereThree → X.manifold.carrier)
      (σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier) (G : SpaceRibbonGraph r)
      (g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ ∧ X.IsReadBy L ψ G g)

include hread in
/-- **A surgery off a column.** -/
theorem exists_gluing_off_column (X : ColouredTriple r) (hconn : ConnectedSpace X.manifold.carrier)
    (hX : X.IsCompatible) {φ : E3 → X.manifold.carrier}
    (hφ : IsPositiveEmbedding X.manifold.orientation φ) {δ : ℝ} (hδ : 0 < δ)
    (hside : ∀ x ∈ columnBox (-(1 + δ)) (1 + δ), φ x ∈ X.graph.image →
      (|x 0| < 1 ∧ |x 1| < 1 + δ ∧ |x 2| < 1) ∨ x 2 = 0)
    (hcoupon : ∀ c, Disjoint (X.graph.coupon c '' Icc 0 1)
        (φ '' columnBox (-(1 + δ)) (1 + δ)) ∨
      X.graph.coupon c '' Icc 0 1 ⊆ φ '' columnBox (-(1 + δ)) (1 + δ))
    {χ : E3 → X.manifold.carrier} (hχ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ χ) (hinj : Injective χ)
    (hχC : Disjoint (range χ) (φ '' columnBox (-(1 + δ)) (1 + δ)))
    (hχG : ∀ x, χ x ∈ X.graph.image ↔ x 0 = 0 ∧ x 1 = 0) {μ : C(Circle, ↥X.graph.imageᶜ)}
    (hμ : ∀ w : Circle, (μ w : X.manifold.carrier) = χ !₂[(w : ℂ).re, (w : ℂ).im, 0])
    (hμS : X.omega (loopHomologyClass μ) ∉ integralDegrees) :
    ∃ (L : SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → E3)
      (ψ : SphereThree → X.manifold.carrier)
      (σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier),
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ ∧
      (∀ i t, σ i (t, 0) ∉ X.graph.image ∪ φ '' columnBox (-(1 + δ)) (1 + δ)) ∧
      ψ SphereThree.northPole ∉ X.graph.image ∪ φ '' columnBox (-(1 + δ)) (1 + δ) ∧
      ∀ i (γ : C(Circle, ↥X.graph.imageᶜ)),
        (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : X.manifold.carrier) = σ i (t, 0)) →
          X.omega (loopHomologyClass γ) ∉ integralDegrees := by
  set C := φ '' columnBox (-(1 + δ)) (1 + δ)
  obtain ⟨L, τ, ψ, σ, -, -, hτ, hg, -⟩ := hread X hconn hX
  have hcore : ∀ i, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ fun t : ℝ => σ i (t, 0) := fun i t =>
    (hg.solid_localDiffeomorph i (t, 0)).contMDiffAt.comp t
      ((contDiff_id.prodMk contDiff_const).contMDiff t)
  -- out of the graph and the column
  set k : Fin L.numComponents ⊕ Unit → ℝ → X.manifold.carrier :=
    Sum.elim (fun i t => σ i (t, 0)) fun _ _ => ψ SphereThree.northPole with hk
  have hKc : IsClosed (⋃ j, range (k j)) := isClosed_iUnion_of_finite fun j => by
    rcases j with i | u
    · rw [show range (k (.inl i)) = range fun t : ℝ => σ i (t, 0) from rfl,
        ← Periodic.image_Icc (fun t => hg.solid_periodic i t 0) one_pos 0]
      exact (isCompact_Icc.image (hcore i).continuous).isClosed
    · rw [show range (k (.inr u)) = {ψ SphereThree.northPole} from range_const]
      exact isClosed_singleton
  obtain ⟨D₁, hD₁, hd₁⟩ := X.graph.exists_isotopy_off_column hφ hδ hside hcoupon (k := k)
    (fun j => by
      rcases j with i | u
      exacts [hcore i, contMDiff_const]) hKc subset_rfl
  obtain ⟨D, rfl⟩ := hD₁.exists_diffeomorph
  have hg₁ := hg.postcomp_diffeomorph D hD₁.isCompactlyIsotopicToId.isOrientationPreserving
  have hoff₁ : ∀ j t, D (k j t) ∉ X.graph.image ∪ C := fun j t =>
    disjoint_right.1 hd₁ ⟨_, mem_iUnion.2 ⟨j, t, rfl⟩, rfl⟩
  set σ₁ := fun i p => D (σ i p)
  set N := D (ψ SphereThree.northPole)
  have hN : N ∉ X.graph.image ∪ C := hoff₁ (.inr ()) 0
  -- across the axis
  set Z := X.graph.image ∪ C
  have hZc : IsClosed Z := X.graph.isCompact_image.isClosed.union
    ((isCompact_columnBox _ _).image hφ.1.continuous).isClosed
  let ι : C(↥Zᶜ, ↥X.graph.imageᶜ) :=
    ⟨fun p => ⟨p, fun h => p.2 (.inl h)⟩, continuous_subtype_val.subtype_mk _⟩
  have hμC : ∀ w, (μ w : X.manifold.carrier) ∉ Z := fun w h => h.elim (μ w).2
    (disjoint_left.1 hχC (hμ w ▸ mem_range_self _))
  let μ' : C(Circle, ↥Zᶜ) :=
    ⟨fun w => ⟨μ w, hμC w⟩, (continuous_subtype_val.comp μ.continuous).subtype_mk _⟩
  have hιμ : ι.comp μ' = μ := ContinuousMap.ext fun w => Subtype.ext rfl
  have := hconn
  obtain ⟨Φ, hΦ, hoff, hval⟩ := exists_push_curves hZc isClosed_singleton
    (X.graph.isPreconnected_compl_column hφ hδ hside hcoupon hN) hχ hinj
    (fun x => ⟨fun h => h.elim (hχG x).1 fun h' =>
      (disjoint_left.1 hχC (mem_range_self x) h').elim, fun h => .inl ((hχG x).2 h)⟩)
    (fun h => hN (h ▸ .inl ((hχG 0).2 (by simp)))) (μ := μ') hμ
    (X.omega.comp (singularHomologyMap 1 ι)) integralDegrees
    (by rwa [AddMonoidHom.comp_apply, singularHomologyMap_loopHomologyClass, hιμ])
    (c := fun i t => σ₁ i (t, 0))
    (fun i => D.contMDiff.comp (hcore i))
    (fun i t => congrArg D (hg.solid_periodic i t 0)) hg₁.core_eq_imp
    (fun i t => curveVelocity_core_ne_zero (hg₁.solid_localDiffeomorph i (t, 0)))
    fun i t h => h.elim (hoff₁ (.inl i) t) fun h => hg₁.core_notMem i t
      ⟨_, L.toLink.northPole_notMem_sphereImage, (h : _ = _).symm⟩
  have hΦN : Φ N = N := hΦ.apply_of_notMem fun h => h rfl
  obtain ⟨E, rfl⟩ := hΦ.exists_diffeomorph
  refine ⟨L, τ, _, _, hτ,
    hg₁.postcomp_diffeomorph E hΦ.isCompactlyIsotopicToId.isOrientationPreserving,
    fun i t h => hoff i t (.inl h), show E N ∉ Z by rwa [hΦN], fun i γ hγ => ?_⟩
  have hγZ : ∀ w, (γ w : X.manifold.carrier) ∉ Z := fun w h => by
    obtain ⟨u, rfl⟩ := Circle.exp_surjective w
    rw [show u = 2 * π * (u / (2 * π)) by field_simp] at h
    exact hoff i _ (.inl (hγ _ ▸ h))
  let γ' : C(Circle, ↥Zᶜ) :=
    ⟨fun w => ⟨γ w, hγZ w⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  have := hval i γ' fun t => hγ t
  rwa [AddMonoidHom.comp_apply, singularHomologyMap_loopHomologyClass,
    show ι.comp γ' = γ from ContinuousMap.ext fun w => Subtype.ext rfl] at this

end ColouredTriple

end Canon

end
