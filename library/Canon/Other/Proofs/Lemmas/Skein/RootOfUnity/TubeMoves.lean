import Canon.Other.Proofs.Lemmas.Manifold.Circle.Classification
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Family
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.PushForward
import Canon.Other.Proofs.Lemmas.Skein.LensSpanning.TubeLinks
import Canon.Other.Proofs.Lemmas.Skein.MapIsotopy

/-!
# Moves supported in a tube

A family of self-maps of the cover of an open solid torus that commutes with the deck translations
and fixes every point far from the axis gives, through an embedding of the solid torus, a smooth
family of injective immersions of the manifold.
-/

noncomputable section

open Set Function Metric Module Bundle
open scoped Manifold ContDiff Topology

namespace Canon.SolidTorus

/-- A smooth family of injective immersions of the cover of the solid torus that commutes with the
deck translations and fixes every point far from the axis. -/
structure IsTubeMove (g : ℝ → ℝ × ℂ → ℝ × ℂ) : Prop where
  smooth : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℂ) => g p.1 p.2
  periodic : ∀ s (m : ℤ) q,
    g s (q + ((m * (2 * Real.pi) : ℝ), (0 : ℂ))) = g s q + ((m * (2 * Real.pi) : ℝ), (0 : ℂ))
  support : ∃ ρ : ℝ, ∀ s (q : ℝ × ℂ), ρ < ‖q.2‖ → g s q = q
  injective : ∀ s, Injective (g s)
  immersive : ∀ s q, Injective (fderiv ℝ (g s) q)

lemma cover_eq_iff {a b : ℝ × ℂ} :
    cover a = cover b ↔ ∃ m : ℤ, a = b + ((m * (2 * Real.pi) : ℝ), (0 : ℂ)) := by
  simp [cover, Prod.ext_iff, Circle.exp_eq_exp]

lemma IsTubeMove.cover_apply_eq {g : ℝ → ℝ × ℂ → ℝ × ℂ} (hg : IsTubeMove g) (s : ℝ)
    {a b : ℝ × ℂ} (h : cover a = cover b) : cover (g s a) = cover (g s b) := by
  obtain ⟨m, rfl⟩ := cover_eq_iff.1 h
  rw [hg.periodic]
  exact cover_eq_iff.2 ⟨m, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {τ : Circle × ℂ → M}
  {g : ℝ → ℝ × ℂ → ℝ × ℂ}

/-- The self-map of the manifold that is `f` in the cover of the tube and the identity off it. -/
def tubeMove (τ : Circle × ℂ → M) (f : ℝ × ℂ → ℝ × ℂ) : M → M := extendById (τ ∘ cover) f

variable (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ) (hi : Injective τ)
  (hb : ∀ p, Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ p))

omit [TopologicalSpace M] in
include hi in
/-- A move acts in the coordinates of the cover. -/
lemma tubeMove_apply (hg : IsTubeMove g) (s : ℝ) (q : ℝ × ℂ) :
    tubeMove τ (g s) (τ (cover q)) = τ (cover (g s q)) :=
  extendById_apply_of_compatible (e := τ ∘ cover)
    (fun t _ _ h => congrArg τ (hg.cover_apply_eq t (hi h))) s q

omit [TopologicalSpace M] in
/-- A move fixes the points off the tube. -/
lemma tubeMove_of_notMem_range (f : ℝ × ℂ → ℝ × ℂ) {x : M} (hx : x ∉ range τ) :
    tubeMove τ f x = x :=
  extendById_of_notMem_range (e := τ ∘ cover) (φ := fun _ => f)
    (fun h => hx (range_comp_subset_range cover τ h)) 0

omit [TopologicalSpace M] in
include hi in
/-- A move that is the identity in the cover is the identity. -/
lemma tubeMove_eq_id (hg : IsTubeMove g) {s : ℝ} (h : ∀ q, g s q = q) :
    tubeMove τ (g s) = id := by
  funext x
  by_cases hx : x ∈ range τ
  · obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := surjective_cover p
    rw [tubeMove_apply hi hg, h, id]
  · exact tubeMove_of_notMem_range _ hx

omit [TopologicalSpace M] in
include hi in
/-- The moves are injective. -/
lemma tubeMove_injective (hg : IsTubeMove g) (s : ℝ) : Injective (tubeMove τ (g s)) := by
  intro x y e
  by_cases hx : x ∈ range τ <;> by_cases hy : y ∈ range τ
  · obtain ⟨p, rfl⟩ := hx
    obtain ⟨a, rfl⟩ := surjective_cover p
    obtain ⟨p, rfl⟩ := hy
    obtain ⟨b, rfl⟩ := surjective_cover p
    rw [tubeMove_apply hi hg, tubeMove_apply hi hg] at e
    obtain ⟨m, hm⟩ := cover_eq_iff.1 (hi e)
    rw [← hg.periodic] at hm
    exact congrArg τ (cover_eq_iff.2 ⟨m, hg.injective s hm⟩)
  · obtain ⟨p, rfl⟩ := hx
    obtain ⟨a, rfl⟩ := surjective_cover p
    rw [tubeMove_apply hi hg, tubeMove_of_notMem_range _ hy] at e
    exact absurd ⟨_, e⟩ hy
  · obtain ⟨p, rfl⟩ := hy
    obtain ⟨b, rfl⟩ := surjective_cover p
    rw [tubeMove_apply hi hg, tubeMove_of_notMem_range _ hx] at e
    exact absurd ⟨_, e.symm⟩ hx
  · rwa [tubeMove_of_notMem_range _ hx, tubeMove_of_notMem_range _ hy] at e

variable [T2Space M] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
include hτ hi hb in
/-- The moves form a smooth family. -/
lemma contMDiff_tubeMove (hg : IsTubeMove g) :
    ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => tubeMove τ (g p.1) p.2 := by
  obtain ⟨ρ, hρ⟩ := hg.support
  have hd : ∀ q, Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) I (τ ∘ cover) q) := fun q => by
    rw [mfderiv_comp q (hτ.mdifferentiableAt (by simp))
      (contMDiff_cover.mdifferentiableAt (by simp))]
    exact (hb _).comp (bijective_differential_cover q)
  have hK : IsCompact ((τ ∘ cover) '' (univ ×ˢ closedBall (0 : ℂ) ρ)) := by
    rw [image_comp, show cover = Prod.map Circle.exp id from rfl, prodMap_image_prod, image_id,
      image_univ, Circle.exp_surjective.range_eq]
    exact (isCompact_univ.prod (isCompact_closedBall _ _)).image hτ.continuous
  exact contMDiff_extendById_of_compatible
    (isLocalDiffeomorph_of_bijective_mfderiv (hτ.comp contMDiff_cover) hd) hK hg.smooth
    (fun t _ _ h => congrArg τ (hg.cover_apply_eq t (hi h)))
    fun t q hq => hρ t q (not_le.1 fun h => hq ⟨mem_univ _, mem_closedBall_zero_iff.2 h⟩)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
include hτ hi hb in
/-- Each move is smooth. -/
lemma contMDiff_tubeMove_member (hg : IsTubeMove g) (s : ℝ) :
    ContMDiff I I ∞ (tubeMove τ (g s)) :=
  (contMDiff_tubeMove hτ hi hb hg).comp (contMDiff_const.prodMk contMDiff_id)

omit [T2Space M] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
include hτ in
/-- A framed point of the tube given in the cover. -/
lemma tangentMap_coverPoint (q w : ℝ × ℂ) :
    tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ (coverPoint q w) =
      tangentMap 𝓘(ℝ, ℝ × ℂ) I (τ ∘ cover) ⟨q, w⟩ :=
  (congrFun (tangentMap_comp (hτ.mdifferentiable (by simp))
    (contMDiff_cover.mdifferentiable (by simp))) ⟨q, w⟩).symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
include hτ hi hb in
/-- The differential of a move in the coordinates of the cover. -/
lemma tangentMap_tubeMove (hg : IsTubeMove g) (s : ℝ) (q w : ℝ × ℂ) :
    tangentMap I I (tubeMove τ (g s)) (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ (coverPoint q w)) =
      tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ (coverPoint (g s q) (fderiv ℝ (g s) q w)) := by
  have hP := (hτ.comp contMDiff_cover).mdifferentiable (n := ∞) (by simp)
  have hs : MDifferentiable 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (g s) :=
    (hg.smooth.comp (contDiff_const.prodMk contDiff_id)).contMDiff.mdifferentiable (by simp)
  rw [tangentMap_coverPoint hτ, tangentMap_coverPoint hτ]
  refine ((congrFun (tangentMap_comp ((contMDiff_tubeMove_member hτ hi hb hg s).mdifferentiable
    (by simp)) hP) ⟨q, w⟩).symm.trans ?_)
  rw [show tubeMove τ (g s) ∘ τ ∘ cover = (τ ∘ cover) ∘ g s from
    funext (tubeMove_apply hi hg s), tangentMap_comp hP hs, comp_apply]
  simp [tangentMap, mfderiv_eq_fderiv]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
include hτ hi hb in
/-- Each move is an immersion. -/
lemma injective_mfderiv_tubeMove (hg : IsTubeMove g) (s : ℝ) (x : M) :
    Injective (mfderiv I I (tubeMove τ (g s)) x) := by
  by_cases hx : x ∈ range τ
  · obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := surjective_cover p
    have hd : Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) I (τ ∘ cover) q) := by
      rw [mfderiv_comp q (hτ.mdifferentiableAt (by simp))
        (contMDiff_cover.mdifferentiableAt (by simp))]
      exact (hb _).comp (bijective_differential_cover q)
    intro a b hab
    obtain ⟨a, rfl⟩ := hd.2 a
    obtain ⟨b, rfl⟩ := hd.2 b
    have e : tangentMap I I (tubeMove τ (g s)) (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ
        (coverPoint q a)) = tangentMap I I (tubeMove τ (g s))
          (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ (coverPoint q b)) := by
      erw [tangentMap_coverPoint hτ, tangentMap_coverPoint hτ]
      exact TotalSpace.ext rfl (heq_of_eq hab)
    erw [tangentMap_tubeMove hτ hi hb hg, tangentMap_tubeMove hτ hi hb hg] at e
    rw [tangentMap_coverPoint hτ, tangentMap_coverPoint hτ] at e
    have hd' : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) I (τ ∘ cover) (g s q)) := by
      rw [mfderiv_comp (g s q) (hτ.mdifferentiableAt (by simp))
        (contMDiff_cover.mdifferentiableAt (by simp))]
      exact (hb _).injective.comp (bijective_differential_cover _).injective
    rw [hg.immersive s q (hd' (eq_of_heq (TotalSpace.mk.inj e).2))]
  · obtain ⟨ρ, hρ⟩ := hg.support
    have hK : IsClosed (τ '' (univ ×ˢ closedBall (0 : ℂ) ρ)) :=
      ((isCompact_univ.prod (isCompact_closedBall _ _)).image hτ.continuous).isClosed
    have he : tubeMove τ (g s) =ᶠ[𝓝 x] id := by
      filter_upwards [hK.isOpen_compl.mem_nhds fun h => hx (image_subset_range _ _ h)] with y hy
      by_cases hy' : y ∈ range τ
      · obtain ⟨p, rfl⟩ := hy'
        obtain ⟨q, rfl⟩ := surjective_cover p
        rw [tubeMove_apply hi hg, hρ s q (not_le.1 fun h => hy
          ⟨cover q, ⟨mem_univ _, mem_closedBall_zero_iff.2 h⟩, rfl⟩), id]
      · exact tubeMove_of_notMem_range _ hy'
    rw [he.mfderiv_eq, mfderiv_id]
    exact injective_id

include hτ hi hb in
/-- The end of a family of moves that starts at the identity preserves every orientation. -/
lemma isOrientationPreserving_tubeMove (hg : IsTubeMove g)
    (h0 : ∀ q, g 0 q = q) (o : ManifoldOrientation I M) :
    IsOrientationPreserving o o (tubeMove τ (g 1)) := fun x => by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  refine preservesOrientation_family (f := fun p : ℝ × M => tubeMove τ (g p.1) p.2)
    (fun t => ((contMDiff_tubeMove hτ hi hb hg).of_le (by simp)).contMDiffAt)
    (fun t => ⟨injective_mfderiv_tubeMove hτ hi hb hg t x,
      (LinearMap.injective_iff_surjective
        (f := (differential I I (tubeMove τ (g t)) x).toLinearMap)).1
        (injective_mfderiv_tubeMove hτ hi hb hg t x)⟩) _ o ?_
  rw [show (fun z => tubeMove τ (g 0) z) = id from tubeMove_eq_id hi hg h0,
    tubeMove_eq_id hi hg h0]
  exact isOrientationPreserving_id o x

include hτ hi hb in
/-- The end of a family of moves that starts at the identity moves a link to an isotopic one. -/
lemma isIsotopic_map_tubeMove (hg : IsTubeMove g) (h0 : ∀ q, g 0 q = q) (L : FramedLink I M) :
    L.IsIsotopic (L.map (contMDiff_tubeMove_member hτ hi hb hg 1) (tubeMove_injective hi hg 1)
      (injective_mfderiv_tubeMove hτ hi hb hg 1)) :=
  .trans _ (L.map (contMDiff_tubeMove_member hτ hi hb hg 0) (tubeMove_injective hi hg 0)
      (injective_mfderiv_tubeMove hτ hi hb hg 0)) _
    (FramedLink.isIsotopic_of_support_eq (by
      rw [FramedLink.support_map, tubeMove_eq_id hi hg h0, tangentMap_id, image_id]))
    (.rel _ _ (L.isotopyStep_map_family (contMDiff_tubeMove hτ hi hb hg) (tubeMove_injective hi hg)
      (injective_mfderiv_tubeMove hτ hi hb hg) rfl rfl _ _ _ _ _ _))

end Canon.SolidTorus

end
