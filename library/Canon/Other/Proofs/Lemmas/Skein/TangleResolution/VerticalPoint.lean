import Canon.Other.Proofs.Skein.Stated.Tangle
import Canon.Other.Proofs.Lemmas.Skein.Stated.EndTime
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Vertically framed points over a surface

A point of the thickening with a vertical vector is given by a point of the surface, a height and
a length. A curve of such points is smooth when these three are, and its vector is nowhere
tangent as soon as its shadow on the surface is immersed.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The point over `x` at height `h` with the vertical vector of length `c`. -/
def vertPoint (x : F) (h c : ℝ) : FramedPoint F := ⟨(x, h), ((0 : EuclideanSpace ℝ (Fin 2)), c)⟩

@[simp] lemma proj_vertPoint (x : F) (h c : ℝ) : (vertPoint x h c).proj = (x, h) := rfl

@[simp] lemma height_vertPoint (x : F) (h c : ℝ) : (vertPoint x h c).height = h := rfl

@[simp] lemma vector_vertPoint (x : F) (h c : ℝ) : (vertPoint x h c).vector = (0, c) := rfl

/-- A framed point with vertical vector is the vertical point at its place. -/
lemma eq_vertPoint {z : FramedPoint F} {c : ℝ} (h : z.vector = (0, c)) :
    z = vertPoint z.proj.1 z.height c :=
  Bundle.TotalSpace.ext rfl (heq_of_eq h)

variable [IsManifold (𝓡∂ 2) ∞ F]

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
  {x : P → F} {h c : P → ℝ} {s : Set P} {t : P}

/-- A family of vertical points is smooth when the points, heights and lengths are. -/
lemma contMDiffWithinAt_vertPoint (hx : ContMDiffWithinAt I (𝓡∂ 2) ∞ x s t)
    (hh : ContMDiffWithinAt I 𝓘(ℝ) ∞ h s t) (hc : ContMDiffWithinAt I 𝓘(ℝ) ∞ c s t) :
    ContMDiffWithinAt I thickeningModel.tangent ∞ (fun u => vertPoint (x u) (h u) (c u)) s t := by
  have h1 : ContMDiffWithinAt I (𝓡∂ 2).tangent ∞
      (fun u => (⟨x u, (0 : EuclideanSpace ℝ (Fin 2))⟩ : TangentBundle (𝓡∂ 2) F)) s t := by
    exact (Bundle.contMDiff_zeroSection ℝ
      (TangentSpace (𝓡∂ 2) : F → Type _)).contMDiffAt.comp_contMDiffWithinAt t hx
  have h2 : ContMDiffWithinAt I 𝓘(ℝ, ℝ).tangent ∞
      (fun u => (⟨h u, c u⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) s t :=
    Bundle.contMDiffWithinAt_totalSpace.2 ⟨hh, by simpa using hc⟩
  exact (contMDiff_equivTangentBundleProd_symm (n := ∞) (I := 𝓡∂ 2) (M := F)
    (I' := 𝓘(ℝ, ℝ)) (M' := ℝ)).contMDiffAt.comp_contMDiffWithinAt t (h1.prodMk h2)

/-- A family of vertical points is smooth on a set when the points, heights and lengths are. -/
lemma contMDiffOn_vertPoint (hx : ContMDiffOn I (𝓡∂ 2) ∞ x s) (hh : ContMDiffOn I 𝓘(ℝ) ∞ h s)
    (hc : ContMDiffOn I 𝓘(ℝ) ∞ c s) :
    ContMDiffOn I thickeningModel.tangent ∞ (fun u => vertPoint (x u) (h u) (c u)) s :=
  fun u hu => contMDiffWithinAt_vertPoint (hx u hu) (hh u hu) (hc u hu)

/-- A family of vertical points is smooth when the points, heights and lengths are. -/
lemma contMDiff_vertPoint (hx : ContMDiff I (𝓡∂ 2) ∞ x) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hc : ContMDiff I 𝓘(ℝ) ∞ c) :
    ContMDiff I thickeningModel.tangent ∞ (fun u => vertPoint (x u) (h u) (c u)) :=
  fun u => contMDiffWithinAt_vertPoint (hx u) (hh u) (hc u)

end Smooth

/-- The velocity of the shadow of an arc, taken within the unit interval. -/
def shadowVelocity (x : ℝ → F) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mfderivWithin 𝓘(ℝ) (𝓡∂ 2) x (Icc 0 1) t (1 : ℝ)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The horizontal part of the velocity of an arc is that of its shadow. -/
lemma arcVelocity_prodMk_fst {x : ℝ → F} {h : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) x (Icc 0 1) t)
    (hh : MDifferentiableWithinAt 𝓘(ℝ) 𝓘(ℝ) h (Icc 0 1) t) :
    (arcVelocity (fun u => (x u, h u)) t).1 = shadowVelocity x t := by
  rw [arcVelocity, mfderivWithin_prodMk hx hh
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one t ht))]
  rfl

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The horizontal part of the velocity of a curve in the thickening is that of its shadow. -/
lemma curveVelocity_prodMk_fst {x : ℝ → F} {h : ℝ → ℝ} {t : ℝ}
    (hx : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) x t) (hh : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) h t) :
    (curveVelocity thickeningModel (fun u => (x u, h u)) t : EuclideanSpace ℝ (Fin 2) × ℝ).1 =
      curveVelocity (𝓡∂ 2) x t := by
  rw [curveVelocity, mfderiv_prodMk hx hh]
  rfl

/-- A vertical vector is independent of a velocity with non-zero horizontal part. -/
lemma linearIndependent_vertical {v : EuclideanSpace ℝ (Fin 2) × ℝ} {c : ℝ} (hv : v.1 ≠ 0)
    (hc : c ≠ 0) : LinearIndependent ℝ ![v, ((0 : EuclideanSpace ℝ (Fin 2)), c)] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have h1 := congrArg Prod.fst hab
  have h2 := congrArg Prod.snd hab
  simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, Prod.fst_zero,
    smul_eq_zero, hv, or_false] at h1
  refine ⟨h1, ?_⟩
  simp [h1] at h2
  exact h2.resolve_right hc

/-- A velocity independent of a vertical vector has non-zero horizontal part. -/
lemma fst_ne_zero_of_linearIndependent {v : EuclideanSpace ℝ (Fin 2) × ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : LinearIndependent ℝ ![v, ((0 : EuclideanSpace ℝ (Fin 2)), c)]) : v.1 ≠ 0 := fun hv => by
  obtain ⟨h1, -⟩ := LinearIndependent.pair_iff.1 h c (-v.2)
    (Prod.ext (by simp [hv]) (by simp [mul_comm]))
  exact hc h1

end Canon.Skein

end
