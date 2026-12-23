/-
Tests of crosscaps added to spanning surfaces.
-/
import Canon.Published3.Knot.CrosscapAddition
import Canon.Knot.SpanningSurface.Sanity
import Canon.Lemmas.Knot.LinkSurfaceBoundary
import Canon.Lemmas.Links3.Knot.CrosscapAddition

/-!
# Tests of crosscaps added to spanning surfaces

* Every spanning surface has a crosscap added to it at every component of its link, for example the
  flat disc that spans the unknot.
* A surface does not arise from itself: the half-disc is not a Möbius band.
* The other components of the link stay as they are.
-/

namespace Published3.CrosscapAdditionSanity

open Knot Knot.GordonLitherland Knot.GordonLitherland.Crosscap Set Topology
open scoped Manifold ContDiff

variable {n : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F F' : Set (EuclideanSpace ℝ (Fin 3))} {j : Fin n}

/-- The model crosscap, put into a box at the edge of a spanning surface, adds a crosscap to the
surface. -/
theorem isCrosscapAddition_surface (hF : L.IsSpanningSurface F) (B : EdgeBox L F j) :
    IsCrosscapAddition j L F (B.arcLink kink isModelArc_kink) B.surface :=
  have ⟨φ, hφ, h1, h2, _, h3⟩ := exists_chart_edgeBox B
  ⟨hF, B.isSpanningSurface_surface hF, B.isotopicB_arcLink_kink, φ, hφ, h1, h2, h3⟩

/-- A crosscap can be added to every spanning surface at every component of the link. -/
theorem exists_isCrosscapAddition (hF : L.IsSpanningSurface F) (j : Fin n) :
    ∃ L' F', IsCrosscapAddition j L F L' F' :=
  (exists_edgeBox hF j (Or.inl rfl)).elim fun B _ => ⟨_, _, isCrosscapAddition_surface hF B⟩

/-- A crosscap can be added to the flat disc, which spans the unknot. -/
theorem exists_isCrosscapAddition_planeDisc :
    ∃ L' F', IsCrosscapAddition 0 unknot planeDisc L' F' :=
  exists_isCrosscapAddition SpanningSurfaceSanity.isSpanningSurface_planeDisc 0

/-- No surface arises from itself by adding a crosscap. -/
theorem not_isCrosscapAddition_self : ¬ IsCrosscapAddition j L F L' F := by
  rintro ⟨-, -, -, φ, -, hF, -, K, hK, -, hconv, ⟨y, hy, hy0, hy1⟩, -, ⟨e⟩⟩
  have hsource : F ∩ φ.symm '' K ⊆ φ.source := by
    rintro _ ⟨-, k, hk, rfl⟩
    exact φ.map_target (hK hk)
  have himage : φ '' (F ∩ φ.symm '' K) = K ∩ {y | y 0 = 0 ∧ 0 ≤ y 1} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hz : φ x ∈ φ.target ∩ {y | y 0 = 0 ∧ 0 ≤ y 1} := hF ▸ ⟨x, ⟨hsource hx, hx.1⟩, rfl⟩
      obtain ⟨k, hk, rfl⟩ := hx.2
      exact ⟨(φ.right_inv (hK hk)).symm ▸ hk, hz.2⟩
    · rintro ⟨hz, hz'⟩
      obtain ⟨x, ⟨hx, hxF⟩, rfl⟩ : z ∈ φ '' (φ.source ∩ F) := hF ▸ ⟨hK hz, hz'⟩
      exact ⟨x, ⟨hxF, φ x, hz, φ.left_inv hx⟩, rfl⟩
  have hhalf : Convex ℝ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} := by
    intro x hx z hz a b ha hb _
    refine ⟨?_, ?_⟩
    · show a * x 0 + b * z 0 = 0
      rw [hx.1, hz.1, mul_zero, mul_zero, add_zero]
    · exact add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hz.2)
  have := (hconv.inter hhalf).contractibleSpace ⟨y, interior_subset hy, hy0, hy1.ge⟩
  have e' := φ.homeomorphOfImageSubsetSource hsource himage
  exact not_contractibleSpace_compactMoebiusBand (e.symm.trans e').contractibleSpace

/-- Away from the edge of the half-plane the surface has no boundary. -/
theorem isSurfaceAt_of_lt
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hF : φ '' (φ.source ∩ F) = φ.target ∩ {y | y 0 = 0 ∧ 0 ≤ y 1}) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ φ.source) (h : 0 < φ x 1) : IsSurfaceAt F x := by
  have hU : IsOpen (φ.source ∩ φ ⁻¹' {y | 0 < y 1}) :=
    φ.isOpen_inter_preimage (isOpen_lt continuous_const (by fun_prop))
  refine ⟨φ.restr _, restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡 3)) hφ hU, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restr_source, hU.interior_eq]
    exact ⟨hx, hx, h⟩
  · rw [OpenPartialHomeomorph.image_source_inter_eq']
    rw [φ.image_source_inter_eq'] at hF
    ext y
    refine and_congr_right fun hy => ?_
    rw [OpenPartialHomeomorph.restr_target, hU.interior_eq] at hy
    have h1 : 0 < y 1 := φ.right_inv hy.1 ▸ hy.2.2
    have h2 := Set.ext_iff.1 hF y
    exact ⟨fun h => (h2.1 ⟨hy.1, h⟩).2.1, fun h => (h2.2 ⟨hy.1, h, h1.le⟩).2⟩

/-- The components of the link at which no crosscap is added stay where they are. -/
theorem range_subset_carrier (h : IsCrosscapAddition j L F L' F') {i : Fin n} (hi : i ≠ j) :
    range (L i) ⊆ L'.carrier := by
  obtain ⟨hF, hF', -, φ, hφ, hFφ, hLφ, K, hK, hKc, -, -, hdiff, -⟩ := h
  have hclosed : IsClosed (φ.symm '' K) :=
    (hKc.image_of_continuousOn (φ.continuousOn_symm.mono hK)).isClosed
  rintro x ⟨t, rfl⟩
  have hx : L i t ∈ L.carrier := L.apply_mem_carrier i t
  have hx' := hx
  rw [Link.carrier_eq_setOf_not_isSurfaceAt hF.2.2.1 hF.2.2.2] at hx'
  have hout : L i t ∉ φ.symm '' K := by
    rintro ⟨k, hk, hkx⟩
    have hsrc : L i t ∈ φ.source := hkx ▸ φ.map_target (hK hk)
    obtain ⟨-, h0, h1⟩ : φ (L i t) ∈ φ.target ∩ {y | y 0 = 0 ∧ 0 ≤ y 1} :=
      hFφ ▸ ⟨L i t, ⟨hsrc, hx'.1⟩, rfl⟩
    rcases h1.eq_or_lt with h1 | h1
    · obtain ⟨x, ⟨hxs, s, rfl⟩, hxe⟩ : φ (L i t) ∈ φ '' (φ.source ∩ range (L j)) :=
        hLφ ▸ ⟨φ.map_source hsrc, h0, h1.symm⟩
      exact hi (L.injective (φ.injOn hxs hsrc hxe)).1.symm
    · exact hx'.2 (isSurfaceAt_of_lt hφ hFφ hsrc h1)
  have hagree : F' ∩ (φ.symm '' K)ᶜ = F ∩ (φ.symm '' K)ᶜ := hdiff
  rw [Link.carrier_eq_setOf_not_isSurfaceAt hF'.2.2.1 hF'.2.2.2]
  exact ⟨(hagree.symm ▸ ⟨hx'.1, hout⟩ : L i t ∈ F' ∩ (φ.symm '' K)ᶜ).1, fun h =>
    hx'.2 (h.of_inter_eq hclosed.isOpen_compl hout hagree)⟩

end Published3.CrosscapAdditionSanity
