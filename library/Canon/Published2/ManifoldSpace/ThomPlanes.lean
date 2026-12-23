import Canon.AlgebraicTopology.Bordism.MadsenTillmann.Stable
import Canon.Lemmas.Links2.ManifoldSpace.Planes
import Canon.Published2.ManifoldSpace.Space
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The map from the Thom space to the space of submanifolds with structure

Let `g` be a continuous map from a space `Y` to the Grassmannian of `d`-planes of a Euclidean space.
A point of the Thom space of the complements of these planes is a point `y` of `Y` with a vector `v`
orthogonal to the plane `g y`, or the point at infinity. The affine plane through `v` parallel to
`g y` is a closed submanifold, and when `v` tends to infinity it disappears. So the Thom space, a
space of the Madsen–Tillmann spectrum, is mapped to the space of closed submanifolds with structure.

## Main definition

* `Published2.ManifoldSpace.thomToPlanes n g`: the map from the Thom space to the space of closed
  submanifolds with structure, with the affine planes as its values.
-/

open CategoryTheory Opposite Set Filter
open scoped Topology

noncomputable section

namespace Published2.ManifoldSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {Y : Type} [TopologicalSpace Y]

/-- The orthogonal projections to the complements of the planes `g y`, as matrices. -/
def normalProjection (g : Y → RealGrassmannian d (EuclideanSpace ℝ ι)) (y : Y) : Matrix ι ι ℝ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (1 - (g y).1)

variable {g : Y → RealGrassmannian d (EuclideanSpace ℝ ι)}

/-- The point of `Y` and the vector of length less than `1` that represent a point of the Thom space
other than the base point. -/
def thomVector : ThomSpace (normalProjection g) → Option (Y × (ι → ℝ)) :=
  Quot.lift (Sum.elim (fun q => if ‖q.1.2‖ < 1 then some q.1 else none) fun _ => none) (by
    rintro _ _ ⟨q, rfl, rfl, hq⟩
    exact if_neg hq.not_lt)

/-- The affine plane of a point of the Thom space, given by a point `y` of `Y` and a vector `v` of
length less than `1` orthogonal to `g y`: it is parallel to `g y` and passes through
`v / (1 - ‖v‖)`. The base point gives the empty set. -/
def thomPlane (t : ThomSpace (normalProjection g)) : Set (EuclideanSpace ℝ ι × Y) :=
  (thomVector t).elim ∅ fun q =>
    affinePlane (fun y => (g y).toSubmodule) q.1 (WithLp.toLp 2 ((1 - ‖q.2‖)⁻¹ • q.2))

/-- The planes of a continuous family of points of the Thom space form a continuous family. -/
theorem isStructuredFamily_thomPlane {P : Type} [TopologicalSpace P] (hg : Continuous g) (n : ℕ∞)
    {f : P → ThomSpace (normalProjection g)} (hf : Continuous f) :
    IsStructuredFamily n d univ (fun y => (g y).toSubmodule) fun p => thomPlane (f p) := by
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · convert isStructuredFamily_empty (P := P) n d univ fun y => (g y).toSubmodule with p
    exact Set.eq_empty_of_isEmpty _
  let T := ThomSpace (normalProjection g)
  let s : T → Y × (ι → ℝ) := fun t => (thomVector t).getD (y₀, 0)
  let O : Set T := {t | (thomVector t).isSome}
  let ρ : T → ℝ := Quot.lift (Sum.elim (fun q => ‖q.1.2‖) fun _ => 1) (by
    rintro _ _ ⟨q, rfl, rfl, hq⟩
    exact hq)
  have hπ : Topology.IsQuotientMap (Quot.mk _ : ThomSpace.disc (normalProjection g) ⊕ Unit → T) :=
    isQuotientMap_quot_mk
  have hρ : Continuous ρ := hπ.continuous_iff.2 (continuous_sum_dom.2
    ⟨continuous_norm.comp (continuous_snd.comp continuous_subtype_val), continuous_const⟩)
  have hρ1 : ∀ t, ρ t ≤ 1 := Quot.ind fun a => a.rec (fun q => q.2.2) fun _ => le_rfl
  have hmem : ∀ t, t ∈ O ↔ ρ t < 1 := Quot.ind <| Sum.rec
    (fun q => show (if ‖q.1.2‖ < 1 then some q.1 else none).isSome ↔ ‖q.1.2‖ < 1 by
      split_ifs with h <;> simp [h])
    fun _ => show (none : Option (Y × (ι → ℝ))).isSome ↔ (1 : ℝ) < 1 by simp
  have hsq (q : ThomSpace.disc (normalProjection g)) (hq : ‖q.1.2‖ < 1) :
      s (Quot.mk _ (.inl q)) = q.1 := by
    change (if ‖q.1.2‖ < 1 then some q.1 else none).getD (y₀, 0) = q.1
    rw [if_pos hq]
    rfl
  have hO : IsOpen O := (Set.ext hmem : O = ρ ⁻¹' Iio 1) ▸ isOpen_Iio.preimage hρ
  have hs : ContinuousOn s O := by
    refine (hπ.continuousOn_isOpen_iff hO).2 ((continuous_subtype_val.sumElim
      (continuous_const (y := (y₀, (0 : ι → ℝ))))).continuousOn.congr ?_)
    rintro (q | u) hq
    · exact hsq q ((hmem _).1 hq)
    · rfl
  have hspec : ∀ t ∈ O, (1 - (g (s t).1).1) (WithLp.toLp 2 (s t).2) = WithLp.toLp 2 (s t).2 ∧
      ‖(s t).2‖ = ρ t := Quot.ind <| Sum.rec (fun q hq => by
    rw [hsq q ((hmem _).1 hq)]
    refine ⟨?_, rfl⟩
    have h := congrArg (WithLp.toLp 2) q.2.1
    rwa [← Matrix.toEuclideanCLM_toLp, normalProjection, StarAlgEquiv.apply_symm_apply] at h)
    fun _ hu => absurd ((hmem _).1 hu) (lt_irrefl _)
  have hv (p : P) (hp : p ∈ f ⁻¹' O) : 0 < (1 - ρ (f p))⁻¹ := inv_pos.2 (sub_pos.2 ((hmem _).1 hp))
  have h := isStructuredFamily_affinePlane hg (hO.preimage hf) (y := fun p => (s (f p)).1)
    (v := fun p => WithLp.toLp 2 ((1 - ρ (f p))⁻¹ • (s (f p)).2))
    (continuous_fst.comp_continuousOn (hs.comp hf.continuousOn fun _ hp => hp)) ?_ ?_ n
  · have key (t : T) : thomPlane t = {z | t ∈ O ∧ z ∈ affinePlane (fun y => (g y).toSubmodule)
        (s t).1 (WithLp.toLp 2 ((1 - ρ t)⁻¹ • (s t).2))} := by
      by_cases ht : t ∈ O
      · rw [← (hspec t ht).2]
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 ht
        simp [thomPlane, s, hq, ht]
      · have hq : thomVector t = none := Option.not_isSome_iff_eq_none.1 ht
        simp [thomPlane, hq, ht]
    rw [funext fun p => key (f p)]
    exact h
  · have h1 : ContinuousOn (fun p => (1 - ρ (f p))⁻¹) (f ⁻¹' O) :=
      (continuous_const.sub (hρ.comp hf)).continuousOn.inv₀ fun p hp => (inv_pos.1 (hv p hp)).ne'
    have h2 : ContinuousOn (fun p => (s (f p)).2) (f ⁻¹' O) :=
      continuous_snd.comp_continuousOn (hs.comp hf.continuousOn fun _ hp => hp)
    exact (PiLp.continuous_toLp 2 _).comp_continuousOn (h1.smul h2)
  · intro p hp
    have h1 : Tendsto (fun q => ρ (f q)) (𝓝[f ⁻¹' O] p) (𝓝 1) := by
      rw [← le_antisymm (hρ1 (f p)) (not_lt.1 fun h => hp ((hmem _).2 h))]
      exact (hρ.comp hf).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun q => (1 - ρ (f q))⁻¹ * ρ (f q)) (𝓝[f ⁻¹' O] p) atTop :=
      Tendsto.atTop_mul_pos one_pos (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
        ⟨by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1,
          eventually_mem_nhdsWithin.mono fun q hq => inv_pos.1 (hv q hq)⟩)) h1
    refine tendsto_atTop_mono' _ (eventually_mem_nhdsWithin.mono fun q hq => ?_) h2
    beta_reduce
    rw [WithLp.toLp_smul, map_smul, (hspec _ hq).1, norm_smul, Real.norm_of_nonneg (hv q hq).le]
    refine mul_le_mul_of_nonneg_left ?_ (hv q hq).le
    rw [← (hspec _ hq).2]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      PiLp.norm_apply_le (WithLp.toLp 2 (s (f q)).2) i

/-- The **map `L` from the Thom space to the space of submanifolds with structure**. The Thom space
is that of the complements of the planes `g y`, for a continuous map `g` from a space `Y` to the
Grassmannian of `d`-planes of a Euclidean space. The class of `y` and a vector `v` orthogonal to
`g y` goes to the affine plane parallel to `g y` through `v`, with the constant structure `y`, and
the base point goes to the empty manifold. As spaces of manifolds are given by their continuous
families, the map takes a continuous map to the Thom space to the continuous family of the planes of
its values.

See more: schommer-pries-invertible-tft p.25
See more: standard textbooks
Convention: the Thom space is the unit disc bundle with the sphere bundle collapsed; a vector of length `r < 1` in it stands for `1 / (1 - r)` times the vector. -/
def thomToPlanes (n : ℕ∞) (g : C(Y, RealGrassmannian d (EuclideanSpace ℝ ι))) :
    yoneda.obj (TopCat.of (ThomSpace (normalProjection g))) ⟶
      structuredFamilies n d univ fun y => (g y).toSubmodule where
  app P := ↾fun f =>
    ⟨fun p => thomPlane (f.hom p), isStructuredFamily_thomPlane g.continuous n f.hom.continuous⟩

end Published2.ManifoldSpace
