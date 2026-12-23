/-
Tests for the Seiberg-Witten monopoles on an open set.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.Model
import Canon.Published3.SeibergWitten.LocalMonopole
import Canon.Published3.SeibergWitten.ModuliSpace
import Canon.SeibergWitten.MonopoleGaugeEquivalent.Sanity

/-!
# Tests for `Published3.SeibergWitten.IsMonopoleOn`

* On all of a closed manifold these are the smooth monopoles
  `SeibergWitten.monopoleGaugeEquivalence`; on any manifold they are monopoles in the sense of
  `SeibergWitten.IsMonopole`, if they are of class `L²₁`.
* The property is local: it holds on a union of open sets exactly if it holds on each, and it
  depends only on the values there.
* On `ℝ³` with the perturbation `r ⋆dx₀` the constant spinor `2 √r` with the flat gauge field is a
  monopole; the zero spinor is one on no open set, if `r` is not zero; without perturbation, a gauge
  field that jumps at one point is none.
-/

namespace Published3.SeibergWitten.LocalMonopoleSanity

open scoped Manifold ContDiff Quaternion Topology
open Set Quaternion Manifold _root_.SeibergWitten _root_.SeibergWitten.Cylinder

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

/-- On a closed manifold the monopoles on the whole manifold are the smooth monopoles of the
library. -/
theorem isMonopoleOn_univ_iff [CompactSpace M] [T2Space M] [BoundarylessManifold I M]
    {hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M))} {hu0 : ∀ x, u x ≠ 0}
    (c : SmoothConfiguration I M) :
    IsMonopoleOn he u η univ c ↔ (monopoleGaugeEquivalence he u hu hu0 η).1 c := by
  rw [monopoleGaugeEquivalence_fst_iff_seibergWittenAt]
  exact ⟨fun h x => h.2 x (mem_univ x), fun h => ⟨c.contMDiff.contMDiffOn, fun x _ => h x⟩⟩

/-- A configuration of class `L²₁` that is a smooth monopole on the whole manifold, with its
classical derivatives as weak ones, is a monopole `SeibergWitten.IsMonopole`. -/
theorem isMonopole_of_isMonopoleOn_univ [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
    {c : M → ℍ[ℝ] × (Fin 3 → ℝ)} (h : IsMonopoleOn he u η univ c) (c' : Configuration he)
    (hc : ∀ᵐ x ∂frameVolume e, c'.1 x = (c x, fun i => frameDeriv e i c x)) :
    IsMonopole he u η c' :=
  hc.mono fun x hx => (congrArg (seibergWittenAt he u η x) hx).trans (h.2 x (mem_univ x))

/-- The monopoles with the limits of a configuration `R` on the ends of the manifold are the
monopoles on the whole manifold with these limits. -/
theorem isAsymptoticMonopole_iff [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] (R c : SmoothConfiguration I M) :
    Monopole.IsAsymptoticMonopole he u η R c ↔
      IsMonopoleOn he u η univ c ∧ MemFrameL2Sobolev he 1 fun x => c x - R x :=
  ⟨fun h => ⟨⟨c.contMDiff.contMDiffOn, fun x _ => h.1 x⟩, h.2⟩,
    fun h => ⟨fun x => h.1.2 x (mem_univ x), h.2⟩⟩

/-- **Locality**: a configuration is a monopole on a union of open sets exactly if it is one on each
of them. -/
theorem isMonopoleOn_iUnion_iff {ι : Type*} {U : ι → Set M} (hU : ∀ i, IsOpen (U i))
    {c : M → ℍ[ℝ] × (Fin 3 → ℝ)} :
    IsMonopoleOn he u η (⋃ i, U i) c ↔ ∀ i, IsMonopoleOn he u η (U i) c := by
  refine ⟨fun h i => ⟨h.1.mono (subset_iUnion U i), fun x hx => h.2 x (mem_iUnion_of_mem i hx)⟩,
    fun h => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact (((h i).1 x hi).contMDiffAt ((hU i).mem_nhds hi)).contMDiffWithinAt
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact (h i).2 x hi

/-- It depends only on the values of the configuration on the open set. -/
theorem isMonopoleOn_congr {U : Set M} (hU : IsOpen U) {c c' : M → ℍ[ℝ] × (Fin 3 → ℝ)}
    (h : EqOn c c' U) (hc : IsMonopoleOn he u η U c) : IsMonopoleOn he u η U c' := by
  refine ⟨hc.1.congr fun x hx => (h hx).symm, fun x hx => ?_⟩
  have h1 : c =ᶠ[nhds x] c' := h.eventuallyEq_of_mem (hU.mem_nhds hx)
  have h2 (i : Fin 3) : frameDeriv e i c x = frameDeriv e i c' x := by
    rw [frameDeriv, frameDeriv, h1.mfderiv_eq]
    rfl
  rw [← hc.2 x hx, h hx]
  simp only [h2]

end General

section Euclidean

variable {r : ℝ} {η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ}

/-- Example: on `ℝ³` the constant spinor `2 √r` with the flat gauge field is a monopole for the
perturbation `r ⋆dx₀`. -/
theorem isMonopoleOn_const (hr : 0 ≤ r)
    (hη : ∀ x k, η x ![stdFrame (k + 1) x, stdFrame (k + 2) x] =
      r * (Pi.single 0 1 : Fin 3 → ℝ) k) :
    IsMonopoleOn isLocalFrameOn_stdFrame (stdFrame 0) η univ
      fun _ => (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0) := by
  refine ⟨contMDiff_const.contMDiffOn, fun x _ => ?_⟩
  simp only [frameDeriv_const]
  exact seibergWittenAt_constant hr hη x

/-- Non-example: the zero spinor with the flat gauge field is a monopole for `r ⋆dx₀` on an open set
that is not empty only if `r = 0`. -/
theorem isMonopoleOn_zero_iff
    (hη : ∀ x k, η x ![stdFrame (k + 1) x, stdFrame (k + 2) x] =
      r * (Pi.single 0 1 : Fin 3 → ℝ) k)
    {U : Set (Fin 3 → ℝ)} (hU : U.Nonempty) :
    IsMonopoleOn isLocalFrameOn_stdFrame (stdFrame 0) η U (fun _ => 0) ↔ r = 0 := by
  have h (x : Fin 3 → ℝ) : seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η x
      ((0, 0), fun _ => (0, 0)) = 0 ↔ r = 0 := by
    rw [seibergWittenAt_flat_eq_zero_iff x (hη x)]
    simp [covDeriv]
  constructor
  · intro hc
    obtain ⟨x, hx⟩ := hU
    have h1 := hc.2 x hx
    simp only [frameDeriv_const] at h1
    exact (h x).1 h1
  · rintro rfl
    refine ⟨contMDiff_const.contMDiffOn, fun x _ => ?_⟩
    simp only [frameDeriv_const]
    exact (h x).2 rfl

open Classical in
/-- Non-example: a gauge field that jumps at one point is not smooth, although its derivatives count
as zero. -/
theorem not_isMonopoleOn_jump : ¬ IsMonopoleOn isLocalFrameOn_stdFrame (stdFrame 0) 0 univ
    fun x => (0, if x = 0 then Pi.single 0 1 else 0) := by
  intro h
  have : (𝓝[≠] (0 : Fin 3 → ℝ)).NeBot := Module.punctured_nhds_neBot ℝ (Fin 3 → ℝ) 0
  have h1 := ((continuousOn_univ.1 h.1.continuousOn).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  have h2 := tendsto_nhds_unique h1 (tendsto_const_nhds.congr' <|
    eventually_nhdsWithin_of_forall fun x hx => (congrArg (Prod.mk 0) (if_neg hx)).symm)
  simpa using congrFun (congrArg Prod.snd h2) 0

end Euclidean

end Published3.SeibergWitten.LocalMonopoleSanity
