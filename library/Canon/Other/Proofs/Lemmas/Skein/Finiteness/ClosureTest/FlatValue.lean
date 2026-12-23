import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.SplitFamily
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.CrossinglessValue
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Lemmas.Skein.LinkComponents

/-!
# Flat links

A link in a positively embedded space that is vertically framed in the horizontal plane is seen
from a point below the plane in injective directions, so it is a product of trivial circles, one
for each of its connected pieces.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Encircling

open LineKink (Space framed)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : ManifoldOrientation I M}
  {R : Type*} [CommRing R] {A : Rˣ} {φ : Space → M}

/-- A flat vertically framed link in embedded space has the value `-(A² + A⁻²)` to the number of
its components. -/
theorem mk_eq_pow_smul_empty_of_flat (hφ : IsPositiveEmbedding o φ) (L : FramedLink I M)
    (hL : L.support ⊆ framed I φ '' planarLift univ) :
    SkeinModule.mk o R A L = (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) ^ L.numComponents •
      SkeinModule.mk o R A (FramedLink.emptyLink I M) := by
  classical
  have hmem : ∀ i t, ∃ q : Space, q 2 = 0 ∧ framed I φ (q, vertical) = L.band i t := fun i t => by
    obtain ⟨⟨q, v⟩, ⟨-, hq, hv⟩, e⟩ := hL (mem_iUnion.2 ⟨i, t, rfl⟩)
    obtain rfl : v = vertical := hv
    exact ⟨q, hq, e⟩
  choose p hp hband using hmem
  have hinv : ∀ i t, invFun φ (L.curve i t) = p i t := fun i t => by
    rw [FramedLink.curve, ← hband i t]
    exact leftInverse_invFun hφ.1.injective _
  have hsm : ∀ i, ContDiff ℝ ∞ (p i) := fun i => contMDiff_iff_contDiff.1 fun t => by
    have h := contMDiffAt_invFun hφ.2.1 hφ.1 (hφ.bijective_mfderiv (p i t))
    have e : φ (p i t) = L.curve i t := by rw [FramedLink.curve, ← hband i t]; rfl
    rw [e] at h
    exact (h.comp t ((L.isFramedLinkBand.contMDiff_proj i) t)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => (hinv i s).symm)
  have hper : ∀ i, Periodic (p i) 1 := fun i t => by
    rw [← hinv, ← hinv, FramedLink.curve, L.isFramedLinkBand.periodic i t]
    rfl
  obtain ⟨b, hb⟩ := (isCompact_iUnion fun i =>
    Periodic.compact_of_continuous (hper i) one_ne_zero (hsm i).continuous).isBounded.subset_ball
      (!₂[0, 0, -1] : Space)
  refine mk_eq_pow_smul_empty_of_radial (ι := Unit) (φ := fun _ => φ) (fun _ => hφ)
    (c := fun _ => (!₂[0, 0, -1] : Space)) (r := fun _ => b)
    (fun v w h => absurd rfl h) L (fun _ => ()) (p := p) (u := fun _ _ => vertical) hsm
    (fun _ => contDiff_const) (fun i t => (hband i t).symm)
    (fun i t => hb (mem_iUnion.2 ⟨i, t, rfl⟩))
    (fun i t e => by simpa [hp i t] using congrArg (fun v : Space => v 2) e)
    (fun i j _ s t l _ e => ?_) (fun i t s hs => ?_)
  · have e2 := congrArg (fun v : Space => v 2) e
    simp [hp] at e2
    rw [← e2, one_smul] at e
    refine L.isFramedLinkBand.injective i j s t ?_
    rw [← hband i s, ← hband j t, sub_left_injective e]
  · have hd : deriv (p i) t 2 = 0 := by
      have h2 := (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
        ((hsm i).differentiable (by simp) t).hasDerivAt
      exact h2.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u => hp i u))
    have hv : deriv (p i) t ≠ 0 := by
      intro h0
      have h := L.isFramedLinkBand.independent i t
      have hloc : (fun u => (L.band i u).proj) = φ ∘ p i := funext fun u => by
        rw [← hband i u]; rfl
      refine h.ne_zero 0 ?_
      show curveVelocity I (fun u => (L.band i u).proj) t = 0
      rw [hloc, curveVelocity, mfderiv_comp t (hφ.2.1.mdifferentiableAt (by simp))
        ((hsm i).differentiable (by simp) t).mdifferentiableAt]
      show mfderiv (𝓡 3) I φ (p i t) (mfderiv 𝓘(ℝ) (𝓡 3) (p i) t (1 : ℝ)) = 0
      refine (congrArg (mfderiv (𝓡 3) I φ (p i t)) (?_ : _ = (0 : Space))).trans (map_zero _)
      rw [mfderiv_eq_fderiv]
      exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := p i) (x := t)).trans h0
    rw [LinearIndependent.pair_iff]
    intro x y hxy
    have e2 := congrArg (fun v : Space => v 2) hxy
    simp [hd, hp, vertical] at e2
    have hy : y = 0 := by linarith
    refine ⟨?_, hy⟩
    rw [hy, zero_smul, add_zero] at hxy
    exact (smul_eq_zero.1 hxy).resolve_right hv

omit [FiniteDimensional ℝ E] in
/-- A flat link through the points of a tangle without ends has one component for each circle. -/
theorem numComponents_eq_of_isPlanarTangle [T2Space M] (hφ : Continuous φ) (hinj : Injective φ)
    {x y : Fin 0 → ℝ} {a b : ℝ} {T : Set (ℝ × ℝ)} {D : PlanarMatching 0 0} {c : ℕ}
    (hT : IsPlanarTangle x y a b T D c) (L : FramedLink I M)
    (hL : L.image = (fun p : ℝ × ℝ => φ !₂[p.1, p.2, 0]) '' T) : L.numComponents = c := by
  obtain ⟨K, O, hKO, -, hO, -, -, hOO⟩ := hT.exists_pieces
  have hf : Continuous fun p : ℝ × ℝ => φ !₂[p.1, p.2, 0] := hφ.comp (by fun_prop)
  have hfi : Injective fun p : ℝ × ℝ => φ !₂[p.1, p.2, 0] := fun p q e => Prod.ext
    (by simpa using congrArg (fun v : Space => v 0) (hinj e))
    (by simpa using congrArg (fun v : Space => v 1) (hinj e))
  rw [L.numComponents_eq_card (Z := fun i => (fun p : ℝ × ℝ => φ !₂[p.1, p.2, 0]) '' O i)
    (fun i => ((hO i).1.image hf).isClosed)
    (fun i => ((hO i).2.1.image _ hf.continuousOn).isPreconnected)
    (fun i => (hO i).2.1.nonempty.image _) (fun i j h => (disjoint_image_iff hfi).2 (hOO h)) ?_,
    Nat.card_fin]
  rw [hL, hKO, image_union, image_iUnion, image_iUnion]
  simp

end Canon.Skein.Encircling
