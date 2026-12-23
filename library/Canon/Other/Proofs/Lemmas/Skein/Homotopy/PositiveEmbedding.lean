import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Skein.Grading
import Canon.Other.Proofs.Lemmas.Skein.SpaceWindow
import Canon.Other.Proofs.Lemmas.Skein.Torus.Squash
import Canon.Other.Proofs.Skein.SkeinModule.Map

/-!
# Positive embeddings from maps defined near the origin

An open embedding of space is positive when it preserves orientations, and one point suffices. A
map with bijective differential near the origin gives positive embeddings by bringing space into
a small window, after reversing the third coordinate if need be.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : ManifoldOrientation I M}
  {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- A positive embedding preserves orientations. -/
lemma IsPositiveEmbedding.isOrientationPreserving (hφ : IsPositiveEmbedding o φ) :
    IsOrientationPreserving (standardOrientation 3) o φ := fun p => by
  have hb : Bijective (differential (𝓡 3) I φ p) := hφ.bijective_mfderiv p
  refine (preservesOrientationAt_or_neg hb).resolve_right fun hneg => ?_
  obtain ⟨-, -, h, hpos⟩ := hφ
  obtain ⟨h', hiff⟩ := hneg
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  refine (hpos p).not_neg ((?_ : IsPositiveFrame _ _ ↔ _).1 ((hiff fun i =>
    EuclideanSpace.single (Fin.cast h3 i) (1 : ℝ)).1 ?_))
  · exact Iff.of_eq (congrArg _ (funext fun i => by simp [frameMap]))
  · have := Closure.isPositiveFrame_id h3 p
    simp only [Closure.differential_eq_fderiv, fderiv_id, ContinuousLinearMap.id_apply] at this
    exact this

/-- An orientation preserving smooth injective map of space is a positive embedding. -/
lemma isPositiveEmbedding_of_isOrientationPreserving (hsm : ContMDiff (𝓡 3) I ∞ φ)
    (hinj : Injective φ) (ho : IsOrientationPreserving (standardOrientation 3) o φ) :
    IsPositiveEmbedding o φ := by
  have h := IsPositiveEmbedding.comp (o := standardOrientation 3) (φ := id)
    ⟨Topology.IsOpenEmbedding.id, contDiff_id.contMDiff, finrank_euclideanSpace_fin,
      Closure.isPositiveFrame_id _⟩ hsm hinj ho
  exact h

/-- The window of half width about `3 δ` horizontally and `3 |μ|` vertically, which is linear on
the model cube. -/
def boxMap (δ μ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[δ * Torus.squash (p 0), δ * Torus.squash (p 1), μ * Torus.squash (p 2)]

lemma boxMap_of_mem {δ μ : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ modelBox) :
    boxMap δ μ p = !₂[δ * p 0, δ * p 1, μ * p 2] := by
  simp [boxMap, Torus.squash_eq_self (hp _).le]

lemma abs_boxMap_lt {δ μ : ℝ} (hδ : δ ≠ 0) (hμ : μ ≠ 0) (p : EuclideanSpace ℝ (Fin 3)) :
    |boxMap δ μ p 0| < 3 * |δ| ∧ |boxMap δ μ p 1| < 3 * |δ| ∧ |boxMap δ μ p 2| < 3 * |μ| := by
  have h : ∀ {c : ℝ}, c ≠ 0 → ∀ x, |c * Torus.squash x| < 3 * |c| := fun hc x => by
    rw [abs_mul, mul_comm (3 : ℝ)]
    exact mul_lt_mul_of_pos_left (Torus.squash_abs_lt x) (abs_pos.2 hc)
  exact ⟨h hδ _, h hδ _, h hμ _⟩

lemma injective_boxMap {δ μ : ℝ} (hδ : δ ≠ 0) (hμ : μ ≠ 0) : Injective (boxMap δ μ) := by
  intro p q h
  have e : ∀ i, boxMap δ μ p i = boxMap δ μ q i := fun i => by rw [h]
  ext i
  fin_cases i
  · exact Torus.squash_injective (mul_left_cancel₀ hδ (by simpa [boxMap] using e 0))
  · exact Torus.squash_injective (mul_left_cancel₀ hδ (by simpa [boxMap] using e 1))
  · exact Torus.squash_injective (mul_left_cancel₀ hμ (by simpa [boxMap] using e 2))

lemma contDiff_boxMap (δ μ : ℝ) : ContDiff ℝ ∞ (boxMap δ μ) := by
  have h : ∀ (c : ℝ) (i : Fin 3), ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
      c * Torus.squash (p i) := fun c i =>
    contDiff_const.mul (Torus.contDiff_squash.comp (by fun_prop))
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  exacts [h δ 0, h δ 1, h μ 2]

lemma fderiv_boxMap_apply (δ μ : ℝ) (p v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (boxMap δ μ) p v = !₂[δ * deriv Torus.squash (p 0) * v 0,
      δ * deriv Torus.squash (p 1) * v 1, μ * deriv Torus.squash (p 2) * v 2] := by
  have hd := ((contDiff_boxMap δ μ).differentiable (by simp) p).hasFDerivAt
  ext i
  have hi : HasFDerivAt (fun q => boxMap δ μ q i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (boxMap δ μ) p)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p hd
  have key : ∀ (c : ℝ) (j : Fin 3), HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) =>
      c * Torus.squash (q j)) ((c * deriv Torus.squash (p j)) • EuclideanSpace.proj (𝕜 := ℝ)
        j) p := by
    intro c j
    have := ((Torus.contDiff_squash.differentiable (by simp) (p j)).hasDerivAt.const_mul c)
    exact this.comp_hasFDerivAt (f := fun q : EuclideanSpace ℝ (Fin 3) => q j) p
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  fin_cases i
  · exact DFunLike.congr_fun (hi.unique (by simpa [boxMap] using key δ 0)) v
  · exact DFunLike.congr_fun (hi.unique (by simpa [boxMap] using key δ 1)) v
  · exact DFunLike.congr_fun (hi.unique (by simpa [boxMap] using key μ 2)) v

lemma bijective_fderiv_boxMap {δ μ : ℝ} (hδ : δ ≠ 0) (hμ : μ ≠ 0) (p : EuclideanSpace ℝ (Fin 3)) :
    Bijective (fderiv ℝ (boxMap δ μ) p) := by
  have hinj : Injective (fderiv ℝ (boxMap δ μ) p) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [fderiv_boxMap_apply] at hv
    ext i
    have e : ∀ j, (!₂[δ * deriv Torus.squash (p 0) * v 0, δ * deriv Torus.squash (p 1) * v 1,
        μ * deriv Torus.squash (p 2) * v 2] : EuclideanSpace ℝ (Fin 3)) j = 0 := fun j => by
      rw [hv]; rfl
    fin_cases i
    · simpa [hδ, (Torus.deriv_squash_pos _).ne'] using e 0
    · simpa [hδ, (Torus.deriv_squash_pos _).ne'] using e 1
    · simpa [hμ, (Torus.deriv_squash_pos _).ne'] using e 2
  exact ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ (boxMap δ μ) p).toLinearMap) hinj⟩

lemma preservesOrientationAt_boxMap {δ μ : ℝ} (hδ : δ ≠ 0) (hμ : 0 < μ) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) (boxMap δ μ) 0 := by
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, Closure.differential_eq_fderiv, fderiv_boxMap_apply, b,
    Torus.deriv_squash_eq_one]
  nlinarith [mul_pos (mul_self_pos.2 hδ) hμ]

lemma preservesOrientationAt_boxMap_neg {δ μ : ℝ} (hδ : δ ≠ 0) (hμ : μ < 0) :
    PreservesOrientationAt (standardOrientation 3) (-standardOrientation 3) (boxMap δ μ) 0 := by
  have hb : Bijective (differential (𝓡 3) (𝓡 3) (boxMap δ μ) 0) := by
    rw [show differential (𝓡 3) (𝓡 3) (boxMap δ μ) 0 = fderiv ℝ (boxMap δ μ) 0 from
      Closure.differential_eq_fderiv _ _]
    exact bijective_fderiv_boxMap hδ hμ.ne 0
  refine (preservesOrientationAt_or_neg hb).resolve_left fun h => ?_
  have := (preservesOrientation_self_iff_det_pos _ _).1 h
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three] at this
  simp [LinearMap.toMatrix_apply, Closure.differential_eq_fderiv, fderiv_boxMap_apply, b,
    Torus.deriv_squash_eq_one] at this
  nlinarith [mul_self_pos.2 hδ]

variable (o) in
/-- A map which is smooth and injective with bijective differential on a window around the
origin gives positive embeddings by smaller windows, for one sign of the vertical scale. -/
theorem exists_sign_isPositiveEmbedding {F : EuclideanSpace ℝ (Fin 3) → M} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : ContMDiffOn (𝓡 3) I ∞ F {p | ∀ i, |p i| < ρ}) (hinj : InjOn F {p | ∀ i, |p i| < ρ})
    (hbij : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 3) | ∀ i, |p i| < ρ},
      Bijective (mfderiv (𝓡 3) I F p)) :
    ∃ ν : ℝ, (ν = 1 ∨ ν = -1) ∧ ∀ δ μ : ℝ, 0 < δ → 0 < μ → 3 * δ ≤ ρ → 3 * μ ≤ ρ →
      IsPositiveEmbedding o (F ∘ boxMap δ (ν * μ)) := by
  set U := {p : EuclideanSpace ℝ (Fin 3) | ∀ i, |p i| < ρ} with hU_def
  have hUo : IsOpen U := by
    simp only [hU_def, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ U := fun i => by simpa using hρ
  have hFat : ∀ p ∈ U, ContMDiffAt (𝓡 3) I ∞ F p := fun p hp => hF.contMDiffAt (hUo.mem_nhds hp)
  obtain ⟨ν, hν, hsign⟩ : ∃ ν : ℝ, (ν = 1 ∨ ν = -1) ∧ ∀ δ μ, 0 < δ → 0 < μ →
      PreservesOrientationAt (standardOrientation 3) o (F ∘ boxMap δ (ν * μ)) 0 := by
    have hz : ∀ δ μ, boxMap δ μ 0 = 0 := fun δ μ => by
      rw [boxMap_of_mem (by simp [modelBox])]; ext i; fin_cases i <;> simp
    have hdB : ∀ δ μ, MDifferentiableAt (𝓡 3) (𝓡 3) (boxMap δ μ) 0 := fun δ μ =>
      (contDiff_boxMap δ μ).contMDiff.mdifferentiable (by simp) 0
    rcases preservesOrientationAt_or_neg (o := standardOrientation 3) (o' := o) (hbij 0 h0)
      with hp | hp
    · refine ⟨1, .inl rfl, fun δ μ hδ hμ => ?_⟩
      refine PreservesOrientationAt.comp (by rw [hz]; exact hp)
        (preservesOrientationAt_boxMap hδ.ne' (by linarith)) ?_ (hdB _ _)
      rw [hz]; exact (hFat 0 h0).mdifferentiableAt (by simp)
    · refine ⟨-1, .inr rfl, fun δ μ hδ hμ => ?_⟩
      refine PreservesOrientationAt.comp (o' := -standardOrientation 3)
        (by rw [hz]; exact preservesOrientationAt_neg_left_iff.2 hp)
        (preservesOrientationAt_boxMap_neg hδ.ne' (by linarith)) ?_ (hdB _ _)
      rw [hz]; exact (hFat 0 h0).mdifferentiableAt (by simp)
  refine ⟨ν, hν, fun δ μ hδ hμ hδρ hμρ => ?_⟩
  have hν0 : ν * μ ≠ 0 := by rcases hν with rfl | rfl <;> simp [hμ.ne']
  have habs : |ν * μ| = μ := by rcases hν with rfl | rfl <;> simp [abs_of_pos hμ]
  have hmem : ∀ p, boxMap δ (ν * μ) p ∈ U := fun p => by
    obtain ⟨a, b, c⟩ := abs_boxMap_lt hδ.ne' hν0 p
    rw [abs_of_pos hδ] at a b
    rw [habs] at c
    intro i; fin_cases i
    exacts [a.trans_le hδρ, b.trans_le hδρ, c.trans_le hμρ]
  have hsm : ContMDiff (𝓡 3) I ∞ (F ∘ boxMap δ (ν * μ)) := fun p =>
    (hFat _ (hmem p)).comp p (contDiff_boxMap _ _).contMDiff.contMDiffAt
  have hb : ∀ p, Bijective (differential (𝓡 3) I (F ∘ boxMap δ (ν * μ)) p) := fun p => by
    rw [differential_comp ((hFat _ (hmem p)).mdifferentiableAt (by simp))
      ((contDiff_boxMap _ _).contMDiff.mdifferentiable (by simp) p)]
    refine (hbij _ (hmem p)).comp ?_
    rw [show differential (𝓡 3) (𝓡 3) (boxMap δ (ν * μ)) p = fderiv ℝ (boxMap δ (ν * μ)) p from
      Closure.differential_eq_fderiv _ _]
    exact bijective_fderiv_boxMap hδ.ne' hν0 p
  refine isPositiveEmbedding_of_isOrientationPreserving hsm
    (fun p q h => injective_boxMap hδ.ne' hν0 (hinj (hmem p) (hmem q) h)) fun p => ?_
  exact PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun y _ => (hsm y).of_le (by simp)) (fun y _ => hb y) (mem_univ 0) (hsign δ μ hδ hμ)
    (mem_univ p)

end Canon.Skein
