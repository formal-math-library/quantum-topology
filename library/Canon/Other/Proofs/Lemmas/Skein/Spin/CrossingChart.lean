import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.Smoothing
import Canon.Other.Proofs.Lemmas.Skein.Spin.GraphSign
import Canon.Other.Proofs.Lemmas.Skein.Torus.Squash

/-!
# Crossings in a cube over a chart of the surface

A sign of framed links that flips at Kauffman triples flips at the A-smoothing of a crossing in any
embedded cube, positive or not, as the mirror exchanges the two smoothings and both flip it. Over
a chart of the surface a cube with horizontal vertical vector sits in the product with the circle.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Function Module

namespace Canon.Skein

section Mirror

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : ManifoldOrientation I M}
  {φ : EuclideanSpace ℝ (Fin 3) → M}

lemma mirror_zero : mirror (0 : EuclideanSpace ℝ (Fin 3)) = 0 := map_zero mirror

lemma preservesOrientationAt_mirror :
    PreservesOrientationAt (standardOrientation 3) (-standardOrientation 3) mirror 0 := by
  have e : differential (𝓡 3) (𝓡 3) mirror 0 =
      (mirror : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    (Closure.differential_eq_fderiv _ _).trans mirror.fderiv
  have hb : Bijective (differential (𝓡 3) (𝓡 3) mirror 0) := by rw [e]; exact mirror.bijective
  refine (preservesOrientationAt_or_neg hb).resolve_left fun h => ?_
  have := (preservesOrientation_self_iff_det_pos _ _).1 h
  rw [e, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three] at this
  simp [LinearMap.toMatrix_apply, mirror_apply_o] at this
  linarith

/-- A smooth injective immersion of space is a positive embedding, or becomes one after the
mirror. -/
lemma isPositiveEmbedding_or_mirror (hE : finrank ℝ E = 3) (hsm : ContMDiff (𝓡 3) I ∞ φ)
    (hinj : Injective φ) (himm : ∀ p, Injective (mfderiv (𝓡 3) I φ p)) :
    IsPositiveEmbedding o φ ∨ IsPositiveEmbedding o (φ ∘ mirror) := by
  have hb : ∀ p, Bijective (differential (𝓡 3) I φ p) := fun p => ⟨himm p,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (differential (𝓡 3) I φ p).toLinearMap) (by simp [hE])).1 (himm p)⟩
  have hms : ContMDiff (𝓡 3) (𝓡 3) ∞ mirror := mirror.contDiff.contMDiff
  have key : ∀ {χ : EuclideanSpace ℝ (Fin 3) → M}, ContMDiff (𝓡 3) I ∞ χ → Injective χ →
      (∀ p, Bijective (differential (𝓡 3) I χ p)) →
      PreservesOrientationAt (standardOrientation 3) o χ 0 → IsPositiveEmbedding o χ :=
    fun {χ} hs hi hd h => isPositiveEmbedding_of_isOrientationPreserving hs hi fun p =>
      PreservesOrientationAt.of_isPreconnected isPreconnected_univ
        (fun y _ => (hs y).of_le (by simp)) (fun y _ => hd y) (mem_univ 0) h (mem_univ p)
  rcases preservesOrientationAt_or_neg (o := standardOrientation 3) (o' := o) (hb 0) with h | h
  · exact .inl (key hsm hinj hb h)
  · refine .inr (key (hsm.comp hms) (hinj.comp mirror.injective) (fun p => ?_) ?_)
    · rw [differential_comp (hsm.mdifferentiableAt (by simp)) (hms.mdifferentiableAt (by simp)),
        show differential (𝓡 3) (𝓡 3) mirror p =
          (mirror : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) from
          (Closure.differential_eq_fderiv _ _).trans mirror.fderiv]
      exact (hb _).comp mirror.bijective
    · exact PreservesOrientationAt.comp
        (by rw [mirror_zero]; exact preservesOrientationAt_neg_left_iff.2 h)
        preservesOrientationAt_mirror (hsm.mdifferentiableAt (by simp))
        (hms.mdifferentiableAt (by simp))

lemma mirror_image_smoothingModelB : mirror '' smoothingModelB = smoothingModelA := by
  have h2 : ∀ p : EuclideanSpace ℝ (Fin 3), mirror (mirror p) = p := fun p => by
    ext i
    fin_cases i <;> simp [mirror_apply_o]
  refine Subset.antisymm ?_ fun p hp => ⟨mirror p, ?_, h2 p⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [← mirror_preimage_smoothingModelB, mem_preimage, h2]
    exact hp
  · rwa [← mirror_preimage_smoothingModelB] at hp

/-- A sign that flips at Kauffman triples flips at the A-smoothing of a crossing in any embedded
cube. -/
theorem exists_smoothing_flip [T2Space M] {ε : FramedLink I M → ℤˣ}
    (hflip : ∀ {L LA LB : FramedLink I M}, IsKauffmanTriple o L LA LB → ε LA = -ε L ∧ ε LB = -ε L)
    (hE : finrank ℝ E = 3) (hsm : ContMDiff (𝓡 3) I ∞ φ) (hinj : Injective φ)
    (himm : ∀ p, Injective (mfderiv (𝓡 3) I φ p)) {K : Set (TangentBundle I M)}
    {L : FramedLink I M} (hL : AgreesWith φ K crossingModel L) :
    ∃ LA : FramedLink I M, AgreesWith φ K smoothingModelA LA ∧ ε LA = -ε L := by
  rcases isPositiveEmbedding_or_mirror (o := o) hE hsm hinj himm with hp | hp
  · obtain ⟨LA, LB, hA, hB⟩ := exists_kauffmanTriple hp hL
    exact ⟨LA, hA, (hflip ⟨φ, K, hp, hL, hA, hB⟩).1⟩
  have hv : mirror vertical = vertical := by ext i; fin_cases i <;> simp [vertical]
  have himg : (φ ∘ mirror) '' modelBox = φ '' modelBox := by
    conv_lhs => rw [image_comp, ← mirror_preimage_modelBox, image_preimage_eq _ mirror.surjective]
  have hcross : mirror '' crossingModel = crossingModel := by
    conv_lhs => rw [← mirror_preimage_crossingModel]
    exact image_preimage_eq _ mirror.surjective
  have hL' : AgreesWith (φ ∘ mirror) K crossingModel L := ⟨himg ▸ hL.1, by
    rw [localPiece_comp hsm mirror hv mirror_preimage_modelBox, hcross]; exact hL.2⟩
  obtain ⟨LA, LB, hA, hB⟩ := exists_kauffmanTriple hp hL'
  refine ⟨LB, ⟨himg ▸ hB.1, ?_⟩, (hflip ⟨_, K, hp, hL', hA, hB⟩).2⟩
  rw [hB.2, localPiece_comp hsm mirror hv mirror_preimage_modelBox, mirror_image_smoothingModelB]

end Mirror

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F]

/-- The vector of the second axis at a point of a chart. -/
def chartVector (I : ModelWithCorners ℝ E H) [IsManifold I ∞ F] (ψ : ℝ × ℝ → F) (q : ℝ × ℝ) :
    TangentBundle I F :=
  tangentMap 𝓘(ℝ, ℝ × ℝ) I ψ ⟨q, ((0 : ℝ), (1 : ℝ))⟩

lemma proj_chartVector (ψ : ℝ × ℝ → F) (q : ℝ × ℝ) :
    (chartVector I ψ q).proj = ψ q := rfl

/-- The cube over a chart: the first axis is the time, the two others go to the chart. -/
def graphCrossingChart (ψ : ℝ × ℝ → F) (δ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : F × Circle :=
  (ψ (δ * p 1, p 2), turnExp (δ * Torus.squash (p 0)))

variable {ψ : ℝ × ℝ → F} {δ : ℝ}

omit [IsManifold I ∞ F] in
lemma contMDiff_graphCrossingChart (hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ ψ) :
    ContMDiff (𝓡 3) (I.prod (𝓡 1)) ∞ (graphCrossingChart ψ δ) :=
  (hψ.comp (show ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => (δ * p 1, p 2) by
    fun_prop).contMDiff).prodMk (contMDiff_turnExp.comp
      (contDiff_const.mul (Torus.contDiff_squash.comp
        (show ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 by fun_prop))).contMDiff)

omit [IsManifold I ∞ F] in
lemma mfderiv_graphCrossingChart (hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ ψ)
    (p v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (I.prod (𝓡 1)) (graphCrossingChart ψ δ) p v =
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) I ψ (δ * p 1, p 2) (δ * v 1, v 2),
        mfderiv 𝓘(ℝ) (𝓡 1) turnExp (δ * Torus.squash (p 0))
          (δ * deriv Torus.squash (p 0) * v 0)) : E × EuclideanSpace ℝ (Fin 1)) := by
  have hl : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => ((δ * q 1, q 2) : ℝ × ℝ))
      ((δ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).prod
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) p :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.const_mul δ).prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have hg : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => δ * Torus.squash (q 0))
      ((δ * deriv Torus.squash (p 0)) • EuclideanSpace.proj (0 : Fin 3)) p :=
    ((Torus.contDiff_squash.differentiable (by simp) (p 0)).hasDerivAt.const_mul δ
      ).comp_hasFDerivAt (f := fun q : EuclideanSpace ℝ (Fin 3) => q 0) p
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
  have hψd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I ψ (δ * p 1, p 2) :=
    hψ.mdifferentiableAt (by simp)
  have htd : MDifferentiableAt 𝓘(ℝ) (𝓡 1) turnExp (δ * Torus.squash (p 0)) :=
    contMDiff_turnExp.mdifferentiableAt (by simp)
  show mfderiv (𝓡 3) (I.prod (𝓡 1)) (fun q => ((ψ ∘ fun q : EuclideanSpace ℝ (Fin 3) =>
    (δ * q 1, q 2)) q, (turnExp ∘ fun q : EuclideanSpace ℝ (Fin 3) =>
      δ * Torus.squash (q 0)) q)) p v = _
  rw [mfderiv_prodMk (hψd.comp p hl.differentiableAt.mdifferentiableAt)
      (htd.comp p hg.differentiableAt.mdifferentiableAt),
    mfderiv_comp p hψd hl.differentiableAt.mdifferentiableAt,
    mfderiv_comp p htd hg.differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv, mfderiv_eq_fderiv, hl.fderiv, hg.fderiv]
  rfl

/-- The vertical vectors of the cube are horizontal. -/
lemma tangentMap_graphCrossingChart (hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ ψ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    tangentMap (𝓡 3) (I.prod (𝓡 1)) (graphCrossingChart ψ δ) ⟨p, vertical⟩ =
      horizontalBand (fun _ => chartVector I ψ (δ * p 1, p 2))
        (fun _ => δ * Torus.squash (p 0)) 0 := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  refine (mfderiv_graphCrossingChart hψ p vertical).trans (Prod.ext ?_ ?_)
  · show mfderiv 𝓘(ℝ, ℝ × ℝ) I ψ (δ * p 1, p 2) (δ * vertical 1, vertical 2) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I ψ (δ * p 1, p 2) ((0 : ℝ), (1 : ℝ))
    congr 1
    exact Prod.ext (by simp [vertical]) (by simp [vertical])
  · show mfderiv 𝓘(ℝ) (𝓡 1) turnExp (δ * Torus.squash (p 0))
      (δ * deriv Torus.squash (p 0) * vertical 0) = 0
    rw [show δ * deriv Torus.squash (p 0) * vertical 0 = (0 : ℝ) by simp [vertical]]
    exact map_zero _

omit [TopologicalSpace F] in
lemma injective_graphCrossingChart (hψ : Injective ψ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16) :
    Injective (graphCrossingChart ψ δ) := fun p q h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain ⟨k, hk⟩ := turnExp_eq_turnExp.1 h2
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hψ h1)
  obtain ⟨a1, a2⟩ := abs_lt.1 (Torus.squash_abs_lt (p 0))
  obtain ⟨b1, b2⟩ := abs_lt.1 (Torus.squash_abs_lt (q 0))
  have hk0 : k = 0 := by
    have l1 : -1 < (k : ℝ) := by nlinarith
    have l2 : (k : ℝ) < 1 := by nlinarith
    have l1' : -1 < k := by exact_mod_cast l1
    have l2' : k < 1 := by exact_mod_cast l2
    omega
  rw [hk0, Int.cast_zero, add_zero] at hk
  ext i
  fin_cases i
  exacts [Torus.squash_injective (mul_left_cancel₀ hδ.ne' hk), mul_left_cancel₀ hδ.ne' e1, e2]

omit [IsManifold I ∞ F] in
lemma injective_mfderiv_graphCrossingChart (hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ ψ)
    (himm : ∀ q, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I ψ q)) (hδ : 0 < δ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    Injective (mfderiv (𝓡 3) (I.prod (𝓡 1)) (graphCrossingChart ψ δ) p) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  let w : EuclideanSpace ℝ (Fin 3) := v
  have e := (mfderiv_graphCrossingChart hψ p w).symm.trans hv
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  obtain ⟨a1, a2⟩ := Prod.ext_iff.1 ((himm _) (e1.trans (map_zero _).symm))
  have a0 : δ * deriv Torus.squash (p 0) * w 0 = 0 :=
    mfderiv_turnExp_injective _ (e2.trans (map_zero _).symm)
  show w = 0
  ext i
  fin_cases i
  exacts [(mul_eq_zero.1 a0).resolve_left (mul_pos hδ (Torus.deriv_squash_pos _)).ne',
    (mul_eq_zero.1 a1).resolve_left hδ.ne', a2]

end Canon.Skein

end
