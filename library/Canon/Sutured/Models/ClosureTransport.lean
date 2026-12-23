/-
Transport of closures of sutured manifolds along diffeomorphisms.
-/
import Canon.Sutured.Closure.Sanity
import Canon.Sutured.Models.BallProduct

/-!
# Transport of closures

A diffeomorphism that preserves orientation carries a closure of a sutured manifold to a closure,
with the image surface, the composite dual map and the same genus.

## Main definitions and results

* `Sutured.SuturedManifold.Closure.transport`: the image of a closure.
* `Sutured.SuturedManifold.Closure.surface_transport`, `genus_transport`: its surface and genus.
-/

open scoped Manifold ContDiff
open Set Topology Module

noncomputable section

namespace Sutured.SuturedManifold.Closure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [T2Space Y]
  [CompactSpace Y] [BoundarylessManifold I Y] {oY : Manifold.Orientation I Y}
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H' Z] [IsManifold J ∞ Z] [T2Space Z]
  [CompactSpace Z] [BoundarylessManifold J Z] {oZ : Manifold.Orientation J Z}

/-- The corners are closed. -/
theorem isClosed_corners (γ : SuturedManifold o) : IsClosed γ.corners := by
  refine (isCompact_iUnion fun i => ?_).isClosed
  refine IsCompact.image ?_ (γ.collar i).contMDiff.continuous
  rw [show {p : Circle × ℝ | p.2 = 1 ∨ p.2 = -1} = univ ×ˢ ({1, -1} : Set ℝ) by ext; simp]
  exact isCompact_univ.prod (Set.toFinite _).isCompact

/-- The angular form of a composite at a tangent vector. -/
theorem angularForm_comp {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*}
    [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N]
    [ChartedSpace HN N] {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type*}
    [TopologicalSpace HP] {J' : ModelWithCorners ℝ EP HP} {P : Type*} [TopologicalSpace P]
    [ChartedSpace HP P] {g : N → P} {θ : P → ℂ} {x : N}
    (hθ : MDifferentiableAt J' 𝓘(ℝ, ℂ) θ (g x)) (hg : MDifferentiableAt J J' g x)
    (ν : TangentSpace J x) :
    Manifold.angularForm J (θ ∘ g) x (fun _ => ν) =
      Manifold.angularForm J' θ (g x) (fun _ => mfderiv J J' g x ν) := by
  have h := DFunLike.congr_fun (mfderiv_comp x hθ hg) ν
  rw [Test.angularForm_apply, Test.angularForm_apply]
  exact congrArg (fun z : ℂ => (2 * Real.pi)⁻¹ * ((starRingEnd ℂ (θ (g x))) * z).im) h

omit [IsManifold I ∞ Y] [T2Space Y] [CompactSpace Y] [BoundarylessManifold I Y]
  [IsManifold J ∞ Z] [T2Space Z] [CompactSpace Z] [BoundarylessManifold J Z] in
/-- A dual that is regular on `Y` is regular after a diffeomorphism. -/
theorem angularForm_ne_zero (Φ : Y ≃ₘ^∞⟮I, J⟯ Z) {θ : Y → ℂ}
    (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) {y : Y}
    (h : Manifold.angularForm I θ y ≠ 0) :
    Manifold.angularForm J (θ ∘ Φ.symm) (Φ y) ≠ 0 := by
  intro h0
  refine h ?_
  ext v
  have hv : v = fun _ => v 0 := funext fun j => by rw [Subsingleton.elim j 0]
  have e := angularForm_comp (J := I) (J' := J) (g := Φ) (θ := θ ∘ Φ.symm) (x := y)
    (((hθ.comp Φ.symm.contMDiff) _).mdifferentiableAt (by simp))
    ((Φ.contMDiff y).mdifferentiableAt (by simp)) (v 0)
  rw [show (θ ∘ Φ.symm) ∘ Φ = θ from funext fun z => congrArg θ (Φ.symm_apply_apply z), h0] at e
  rw [hv]
  exact e

/-- A closure carried along a diffeomorphism which preserves orientation. -/
abbrev transport (C : γ.Closure oY) (Φ : Y ≃ₘ^∞⟮I, J⟯ Z) (hΦ : oY.Preserves oZ Φ) :
    γ.Closure oZ where
  T := C.T
  genusT := C.genusT
  isOfType := C.isOfType
  edge := C.edge
  edge_isEmbedding := C.edge_isEmbedding
  edge_disjoint := C.edge_disjoint
  boundary_eq := C.boundary_eq
  inclM := (ContinuousMap.mk Φ Φ.continuous).comp C.inclM
  inclT := (ContinuousMap.mk Φ Φ.continuous).comp C.inclT
  glue i z t := congrArg Φ (C.glue i z t)
  cover := by
    rw [ContinuousMap.coe_comp, ContinuousMap.coe_comp, range_comp, range_comp, ← image_union,
      C.cover]
    exact image_univ_of_surjective Φ.toEquiv.surjective
  injOn_inclM_plus := fun x hx x' hx' h => C.injOn_inclM_plus hx hx' (Φ.injective h)
  injOn_inclM_minus := fun x hx x' hx' h => C.injOn_inclM_minus hx hx' (Φ.injective h)
  injOn_inclT_plus := fun x hx x' hx' h => C.injOn_inclT_plus hx hx' (Φ.injective h)
  injOn_inclT_minus := fun x hx x' hx' h => C.injOn_inclT_minus hx hx' (Φ.injective h)
  meet_plus x hx t ht y h := C.meet_plus x hx t ht y (Φ.injective h)
  meet_minus x hx t ht y h := C.meet_minus x hx t ht y (Φ.injective h)
  top_eq_bottom := by
    simp only [ContinuousMap.coe_comp, image_comp, ← image_union, C.top_eq_bottom]
  contMDiffOn_inclM := Φ.contMDiff.comp_contMDiffOn C.contMDiffOn_inclM
  positive x hx := by
    obtain ⟨b, b', hb, hb', hj⟩ := C.positive x hx
    obtain ⟨A, hA, hAo⟩ := hΦ (C.inclM x)
    refine ⟨b, b'.map A, hb, ?_, fun j => ?_⟩
    · rw [Basis.orientation_map, hb']
      exact (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo
    · have hd : MDifferentiableAt (𝓡∂ 3) I C.inclM x :=
        ((C.contMDiffOn_inclM x hx).contMDiffAt
          (IsOpen.mem_nhds (isClosed_corners γ).isOpen_compl hx)).mdifferentiableAt (by simp)
      rw [Basis.map_apply, hA, hj]
      exact (DFunLike.congr_fun (mfderiv_comp x
        ((Φ.contMDiff _).mdifferentiableAt (by simp)) hd) (b j)).symm
  dual := C.dual ∘ Φ.symm
  contMDiff_dual := C.contMDiff_dual.comp Φ.symm.contMDiff
  norm_dual y := C.norm_dual _
  dual_eq_one y := by
    obtain ⟨z, rfl⟩ := Φ.toEquiv.surjective y
    simp only [ContinuousMap.coe_comp, image_comp, ← image_union]
    show C.dual (Φ.symm (Φ z)) = 1 ↔ Φ z ∈ Φ '' _
    rw [Φ.symm_apply_apply]
    exact (C.dual_eq_one z).trans
      (Φ.injective : Function.Injective Φ).mem_set_image.symm
  dual_regular y hy := by
    obtain ⟨z, rfl⟩ := Φ.toEquiv.surjective y
    have hz : C.dual z = 1 := by simpa using hy
    exact angularForm_ne_zero Φ C.contMDiff_dual (C.dual_regular z hz)
  dual_outward x hx ν hν := by
    have hc : x ∈ γ.cornersᶜ := fun h => hx.2 <| by
      obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h
      refine mem_iUnion.2 ⟨i, q, ?_, rfl⟩
      rcases hq with h | h <;> simp [h]
    have hd : MDifferentiableAt (𝓡∂ 3) I C.inclM x :=
      ((C.contMDiffOn_inclM x hc).contMDiffAt
        (IsOpen.mem_nhds (isClosed_corners γ).isOpen_compl hc)).mdifferentiableAt (by simp)
    have h := C.dual_outward x hx ν hν
    rw [← angularForm_comp ((C.contMDiff_dual _).mdifferentiableAt (by simp)) hd ν] at h
    show 0 < Manifold.angularForm J (C.dual ∘ Φ.symm) (Φ (C.inclM x)) _
    refine lt_of_lt_of_eq ?_ (angularForm_comp (J := 𝓡∂ 3) (J' := J) (g := Φ ∘ C.inclM)
      (((C.contMDiff_dual.comp Φ.symm.contMDiff) _).mdifferentiableAt (by simp))
      (((Φ.contMDiff _).mdifferentiableAt (by simp)).comp x hd) ν)
    convert h using 4
    exact funext fun z => congrArg C.dual (Φ.symm_apply_apply _)

omit [T2Space Y] [CompactSpace Y] [BoundarylessManifold I Y] [T2Space Z] [CompactSpace Z]
  [BoundarylessManifold J Z] in
/-- The surface of the transported closure is the image of the surface. -/
theorem surface_transport (C : γ.Closure oY) (Φ : Y ≃ₘ^∞⟮I, J⟯ Z)
    (hΦ : oY.Preserves oZ Φ) : (C.transport Φ hΦ).surface = Φ '' C.surface := by
  simp only [surface, image_union, ← image_comp]
  rfl

/-- A diffeomorphism keeps the genus. -/
theorem genus_transport {Y₁ Z₁ : Type} [TopologicalSpace Y₁] [ChartedSpace H Y₁]
    [IsManifold I ∞ Y₁] [T2Space Y₁] [CompactSpace Y₁] [BoundarylessManifold I Y₁]
    [TopologicalSpace Z₁] [ChartedSpace H' Z₁] [IsManifold J ∞ Z₁] [T2Space Z₁] [CompactSpace Z₁]
    [BoundarylessManifold J Z₁] {o₁ : Manifold.Orientation I Y₁} {o₂ : Manifold.Orientation J Z₁}
    (C : γ.Closure o₁) (Φ : Y₁ ≃ₘ^∞⟮I, J⟯ Z₁) (hΦ : o₁.Preserves o₂ Φ) :
    (C.transport Φ hΦ).genus = C.genus := by
  unfold genus
  rw [AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_homeomorph_invariant
    ((Φ.toHomeomorph.image C.surface).trans
      (Homeomorph.setCongr (C.surface_transport Φ hΦ).symm))]

end Sutured.SuturedManifold.Closure
