import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutAndCap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.GroupIso.DualBand
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PairSides
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HoleSideGenus

/-!
# The bounding pair across a hole

The two curves across any hole of the standard surface are a bounding pair for either of the two
sides of the vertical plane through the hole.

## Main results

* `Canon.StandardSurface.isPairSide_holeSide`, `Canon.StandardSurface.isBoundingPair_holeSide`
* `Canon.StandardSurface.exists_isBoundingPair_one`: the example of genus one in genus three.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff unitInterval

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g k : ℕ}

/-- A loop and its reverse have opposite cycle classes. -/
lemma loopCycleClass_symm {X : Type} [TopologicalSpace X] {x : X} (p : Path x x) :
    loopCycleClass p.symm = -loopCycleClass p := by
  refine EulerChain.homologyClassHom_injective ?_
  rw [map_neg, homologyClassHom_loopCycleClass, homologyClassHom_loopCycleClass,
    Hurewicz.pathClass_symm]

/-- A band across a hole, turned half round. -/
def turnedBand (g k : ℕ) (s : Bool) (q : ℝ × ℝ) : Surface g := sideBand g k s s (-q)

theorem isAnnularBand_turnedBand (hk : k < g) (s : Bool) :
    IsAnnularBand (𝓡 2) (turnedBand g k s) :=
  (isAnnularBand_sideBand hk s s).reverse.flip

lemma range_turnedBand (s : Bool) : range (turnedBand g k s) = range (sideBand g k s s) :=
  (Equiv.neg (ℝ × ℝ)).surjective.range_comp (sideBand g k s s)

lemma core_turnedBand (s : Bool) :
    Band.core (turnedBand g k s) = range fun θ : ℝ => arcBand g k s (θ, 0) := by
  refine Set.ext fun x => ⟨?_, ?_⟩ <;> rintro ⟨θ, rfl⟩ <;> refine ⟨-θ, ?_⟩ <;>
    simp [turnedBand, sideBand]

lemma turnedBand_mem_iff (hk : k < g) (τ : Bool) (q : ℝ × ℝ) :
    (turnedBand g k (!τ) q ∈ holeSide g k τ ↔ 0 ≤ q.2) ∧
      (turnedBand g k τ q ∈ holeSide g k τ ↔ q.2 ≤ 0) := by
  refine ⟨?_, ?_⟩
  · rw [show turnedBand g k (!τ) q = sideBand g k τ (!τ) (-q.1, q.2) by
      cases τ <;> simp [turnedBand, sideBand, sign], sideBand_mem_iff hk τ (!τ)]
  · rw [turnedBand, sideBand_mem_iff hk τ τ]
    simp

/-- A side of a hole is a pair side of the two turned bands, of genus the number of its holes. -/
theorem isPairSide_holeSide (hk : k < g) (τ : Bool) :
    IsPairSide (if τ then g - 1 - k else k) (turnedBand g k (!τ)) (turnedBand g k τ)
      (holeSide g k τ) where
  isSurfaceOfType := isSurfaceOfType_holeSide hk τ
  boundary_eq := by
    have : SecondCountableTopology (Surface g) :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (Surface g)
    rw [(bandDomain_holeSide hk τ).image_manifoldBoundary]
    simp only [core_turnedBand, range_sideBand_zero]
    exact Set.ext fun x => by cases τ <;> simp [or_comm]
  mem_left q := (turnedBand_mem_iff hk τ q).1
  mem_right q := (turnedBand_mem_iff hk τ q).2

/-- The two turned bands across a hole, if positive, are a bounding pair of genus the number of
holes on the side on the left of the first. -/
theorem isBoundingPair_holeSide (hk : k < g) (τ : Bool) {o : ManifoldOrientation (𝓡 2) (Surface g)}
    (ha : ∀ s, IsOrientationPreserving Skein.Torus.planeManifoldOrientation o (turnedBand g k s)) :
    IsBoundingPair o (∅ : Set (Surface g)) (if τ then g - 1 - k else k)
      (turnedBand g k (!τ)) (turnedBand g k τ) := by
  have hW := isPairSide_holeSide hk τ
  have hb := isAnnularBand_turnedBand (g := g) (k := k) hk
  refine
    { isBand_left := hb (!τ)
      isBand_right := hb τ
      isPositive_left := ha (!τ)
      isPositive_right := ha τ
      disjoint := ?_
      disjoint_left_marked := disjoint_empty _
      disjoint_right_marked := disjoint_empty _
      nonseparating_left := ?_
      nonseparating_right := ?_
      homologous := ?_
      bounds := ⟨_, hW.isSurfaceOfType, hW.boundary_eq, hW.mem_left, hW.mem_right⟩ }
  · have h : ∀ s, range (sideBand g k s s) ⊆ range (arcBand g k s) := fun s =>
      range_comp_subset_range (fun q : ℝ × ℝ => (q.1, sign s * q.2)) _
    rw [range_turnedBand, range_turnedBand]
    cases τ
    exacts [(disjoint_range_arcBand hk).mono (h true) (h false),
      ((disjoint_range_arcBand hk).mono (h true) (h false)).symm]
  · simp only [core_turnedBand]
    exact (isConnected_compl_arcCore hk (!τ)).isPreconnected
  · simp only [core_turnedBand]
    exact (isConnected_compl_arcCore hk τ).isPreconnected
  · let fwd : ∀ s, Path (sideBand g k s s (0, 0)) (sideBand g k s s (0, 0)) := fun s =>
      { toFun := fun t => sideBand g k s s ((t : ℝ), 0)
        continuous_toFun :=
          (isAnnularBand_sideBand hk s s).contMDiff.continuous.comp (by fun_prop)
        source' := by simp
        target' := by simpa using (isAnnularBand_sideBand hk s s).periodic 0 0 }
    let loop : ∀ s, Path (turnedBand g k s (0, 0)) (turnedBand g k s (0, 0)) := fun s =>
      { toFun := fun t => turnedBand g k s ((t : ℝ), 0)
        continuous_toFun := (hb s).contMDiff.continuous.comp (by fun_prop)
        source' := by simp
        target' := by simpa using (hb s).periodic 0 0 }
    have hl : ∀ s, loopCycleClass (loop s) = -loopCycleClass (fwd s) := fun s => by
      have key : ∀ {y : Surface g} (q : Path y y), (∀ t, loop s t = q t) →
          loopCycleClass (loop s) = loopCycleClass q := fun {y} q hq => by
        obtain rfl : y = turnedBand g k s (0, 0) := by
          rw [← q.source, ← hq 0, (loop s).source]
        rw [Path.ext (funext hq)]
      rw [← loopCycleClass_symm]
      refine key _ fun t => ?_
      show sideBand g k s s (-((t : ℝ), (0 : ℝ))) = sideBand g k s s ((1 - t : ℝ), 0)
      have h := (isAnnularBand_sideBand hk s s).periodic (-(t : ℝ)) 0
      simpa [← sub_eq_neg_add] using h.symm
    have he : loopCycleClass (loop (!τ)) = loopCycleClass (loop τ) := by
      rw [hl, hl, (loopCycleClass_arcBand hk (!τ) (fwd (!τ)) fun t => by
          show sideBand g k (!τ) (!τ) _ = _; simp [sideBand]).trans
        (loopCycleClass_arcBand hk τ (fwd τ) fun t => by
          show sideBand g k τ τ _ = _; simp [sideBand]).symm]
    let j : C(Surface g, ↥(∅ : Set (Surface g))ᶜ) :=
      ⟨fun x => ⟨x, notMem_empty x⟩, by fun_prop⟩
    have h := congrArg (singularHomologyMap 1 j) he
    rw [singularHomologyMap_loopCycleClass, singularHomologyMap_loopCycleClass] at h
    exact h

/-- The two curves across the middle hole of the closed surface of genus three are a bounding pair
of genus one. -/
theorem exists_isBoundingPair_one :
    IsSurfaceOfType 3 0 (Surface 3) ∧
      ∃ (o : ManifoldOrientation (𝓡 2) (Surface 3)) (a b : ℝ × ℝ → Surface 3),
        IsBoundingPair o (∅ : Set (Surface 3)) 1 a b := by
  refine ⟨isSurfaceOfType 3, ?_⟩
  obtain ⟨o, hoa, hob⟩ := exists_orientation_arcBand (k := 1) (show 1 < 3 by norm_num)
    (StandardCollar.orientation 3)
  refine ⟨o, _, _, isBoundingPair_holeSide (k := 1) (by norm_num) true fun s => ?_⟩
  let N : ℝ × ℝ →L[ℝ] ℝ × ℝ := -ContinuousLinearMap.id ℝ (ℝ × ℝ)
  have hN : IsOrientationPreserving Skein.Torus.planeManifoldOrientation
      Skein.Torus.planeManifoldOrientation N := fun q => by
    show PreservesOrientation _ Skein.Torus.planeOrientation Skein.Torus.planeOrientation
    rw [preservesOrientation_self_iff_det_pos, differential, mfderiv_eq_fderiv, N.fderiv]
    show 0 < LinearMap.det (-LinearMap.id : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)
    rw [← neg_one_smul ℝ (LinearMap.id : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ), LinearMap.det_smul, LinearMap.det_id]
    simp
  have hs : IsOrientationPreserving Skein.Torus.planeManifoldOrientation o (sideBand 3 1 s s) := by
    cases s
    exacts [hob, hoa]
  exact hs.comp hN ((isAnnularBand_sideBand (by norm_num) s s).contMDiff.mdifferentiable (by simp))
    ((N.contDiff (n := ∞)).contMDiff.mdifferentiable (by simp))

end Canon.StandardSurface

end
