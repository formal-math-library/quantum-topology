/-
Tests for embeddings of a neighbourhood of a set.
-/
import Canon.Published2.GraphsIn.Embedding
import Canon.Lemmas.Manifold.Orientation.Circle
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Tests for `Published2.GraphsIn.EmbedsNear`

The squaring function of the line embeds a neighbourhood of the point `1`, but of neither `0`,
where its derivative vanishes, nor `-1`, where it reverses the orientation.  The sine embeds a
neighbourhood of each of the points `0` and `2π`, but none of both together.
-/

namespace Published2.GraphsIn.EmbeddingSanity

open Set RibbonGraphB
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']
  [IsManifold I'' ∞ M'']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
  {o'' : Manifold.Orientation I'' M''} {f : M → M'} {g : M' → M''} {K L : Set M}

section Line

variable (w : _root_.Orientation ℝ ℝ (Fin (Module.finrank ℝ ℝ)))

/-- An example. The function `x ↦ x²` embeds a neighbourhood of the point `1` of the line. -/
theorem embedsNear_sq_one :
    EmbedsNear (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) w) (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) w)
      (fun x : ℝ => x ^ 2) {1} := by
  refine ⟨Ioi 0, isOpen_Ioi, singleton_subset_iff.2 (mem_Ioi.2 one_pos),
    (contDiff_id.pow 2).contMDiff.contMDiffOn,
    fun x hx y hy h => (pow_left_inj₀ (le_of_lt hx) (le_of_lt hy) two_ne_zero).1 h, fun p hp => ?_⟩
  have hp' : (0 : ℝ) < p := hp
  exact Manifold.Orientation.preservesAt_real_of_deriv_pos (w := w) rfl rfl (by simpa using hp')

/-- A failure. The function `x ↦ x²` embeds no neighbourhood of the point `0`: its derivative
vanishes there. -/
theorem not_embedsNear_sq_zero :
    ¬ EmbedsNear (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) w)
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) w) (fun x : ℝ => x ^ 2) {0} := by
  rintro ⟨U, hU, hK, -, hi, -⟩
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU 0 (hK rfl)
  have h1 : ε / 2 ∈ U := hsub (by simp [abs_of_pos hε, hε])
  have h2 : -(ε / 2) ∈ U := hsub (by simp [abs_of_pos hε, hε])
  have h3 := hi h1 h2 (by simp)
  linarith

/-- A failure. The function `x ↦ x²` embeds no neighbourhood of the point `-1` as an oriented
manifold: it reverses the orientation there. -/
theorem not_embedsNear_sq_neg_one :
    ¬ EmbedsNear (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) w)
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) w) (fun x : ℝ => x ^ 2) {-1} := by
  rintro ⟨U, -, hK, -, -, ho⟩
  exact (ho (-1) (hK rfl)).not_neg
    (Manifold.Orientation.preservesAt_neg_real_of_deriv_neg (w := w) rfl rfl (by simp))

/-- A failure. The sine embeds no neighbourhood of the two points `0` and `2π`: it has the same
value at both. -/
theorem not_embedsNear_sin :
    ¬ EmbedsNear (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) w) (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) w)
      Real.sin {0, 2 * Real.pi} := by
  rintro ⟨U, -, hK, -, hi, -⟩
  have h := hi (hK (mem_insert _ _)) (hK (mem_insert_of_mem _ rfl)) (by simp)
  exact Real.two_pi_pos.ne h

end Line

/-- A failure. The reflection of space embeds no neighbourhood of a set with a point. -/
theorem not_embedsNear_spaceReflection {K : Set (ℝ × ℝ × ℝ)} (hK : K.Nonempty) :
    ¬ EmbedsNear spaceManifoldOrientation spaceManifoldOrientation spaceReflection K := by
  rintro ⟨U, -, hsub, -, -, ho⟩
  obtain ⟨p, hp⟩ := hK
  exact not_preservesAt_spaceReflection p (ho p (hsub hp))

/-- A failure. A map that sends two points of `K` to one point embeds no neighbourhood of `K`. -/
theorem EmbedsNear.injOn (h : EmbedsNear o o' f K) : InjOn f K := by
  obtain ⟨U, -, hK, -, hf, -⟩ := h
  exact hf.mono hK

/-- Value. A map embeds a neighbourhood of the whole manifold when it is smooth and injective and
preserves the orientation at every point. -/
theorem embedsNear_univ_iff : EmbedsNear o o' f univ ↔
    ContMDiff I I' ∞ f ∧ Function.Injective f ∧ o.Preserves o' f := by
  constructor
  · rintro ⟨U, -, hK, hf, hi, ho⟩
    obtain rfl := univ_subset_iff.1 hK
    exact ⟨contMDiffOn_univ.1 hf, injOn_univ.1 hi, fun p => ho p trivial⟩
  · exact fun h => ⟨univ, isOpen_univ, Subset.rfl, h.1.contMDiffOn, h.2.1.injOn, fun p _ => h.2.2 p⟩

/-- Value. A map that embeds a neighbourhood of a set embeds one of each of its subsets. -/
theorem EmbedsNear.mono (h : EmbedsNear o o' f K) (hL : L ⊆ K) : EmbedsNear o o' f L := by
  obtain ⟨U, hU, hK, hf⟩ := h
  exact ⟨U, hU, hL.trans hK, hf⟩

/-- Value. Every diffeomorphism that preserves the orientation embeds a neighbourhood of every
set. -/
theorem embedsNear_diffeomorph (ψ : M ≃ₘ^∞⟮I, I'⟯ M') (hψ : o.Preserves o' ψ) (K : Set M) :
    EmbedsNear o o' ψ K :=
  EmbedsNear.mono (embedsNear_univ_iff.2 ⟨ψ.contMDiff, ψ.injective, hψ⟩) (subset_univ K)

/-- Value. Every smooth embedding that preserves the orientation embeds a neighbourhood of every
set. -/
theorem embedsNear_of_isSmoothEmbedding (hf : Manifold.IsSmoothEmbedding I I' ∞ f)
    (ho : o.Preserves o' f) (K : Set M) : EmbedsNear o o' f K :=
  EmbedsNear.mono (embedsNear_univ_iff.2 ⟨hf.contMDiff, hf.isEmbedding.injective, ho⟩)
    (subset_univ K)

/-- Value. A map that embeds a neighbourhood of a compact set is a homeomorphism of a smaller
neighbourhood onto its image. -/
theorem exists_isEmbedding [LocallyCompactSpace M] [T2Space M'] (h : EmbedsNear o o' f K)
    (hK : IsCompact K) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ EmbedsNear o o' f U ∧ Topology.IsEmbedding (U.domRestrict f) := by
  obtain ⟨V, hV, hKV, hf, hi, ho⟩ := h
  obtain ⟨L, hL, hKL, hLV⟩ := exists_compact_between hK hV hKV
  have hLU := interior_subset (s := L)
  refine ⟨interior L, isOpen_interior, hKL, ⟨V, hV, hLU.trans hLV, hf, hi, ho⟩, ?_⟩
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL
  have h1 : Topology.IsClosedEmbedding (L.domRestrict f) :=
    (hf.continuousOn.mono hLV).domRestrict.isClosedEmbedding (hi.mono hLV).injective
  exact h1.isEmbedding.comp (Topology.IsEmbedding.inclusion hLU)

/-- Value. Embeddings of neighbourhoods are composed: if `f` embeds one of `K` and `g` one of
`f(K)`, then `g ∘ f` embeds one of `K`. -/
theorem EmbedsNear.comp (hg : EmbedsNear o' o'' g (f '' K)) (hf : EmbedsNear o o' f K) :
    EmbedsNear o o'' (g ∘ f) K := by
  obtain ⟨V, hV, hKV, hg, hgi, hgo⟩ := hg
  obtain ⟨U, hU, hK, hf, hfi, hfo⟩ := hf
  refine ⟨U ∩ f ⁻¹' V, hf.continuousOn.isOpen_inter_preimage hU hV,
    fun p hp => ⟨hK hp, hKV (mem_image_of_mem f hp)⟩, hg.comp (hf.mono inter_subset_left)
      inter_subset_right, hgi.comp (hfi.mono inter_subset_left) inter_subset_right,
    fun p hp => (hgo _ hp.2).comp (hfo p hp.1) ?_ ?_⟩
  · exact (hg.contMDiffAt (hV.mem_nhds hp.2)).mdifferentiableAt (by simp)
  · exact (hf.contMDiffAt (hU.mem_nhds hp.1)).mdifferentiableAt (by simp)

end Published2.GraphsIn.EmbeddingSanity
