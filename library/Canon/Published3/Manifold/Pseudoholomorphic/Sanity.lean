/-
Tests for holomorphic maps between almost complex manifolds.
-/
import Canon.Published3.Manifold.Pseudoholomorphic
import Canon.Geometry.Manifold.Symplectic.HolomorphicDisc
import Canon.Lemmas.HeegaardFloer.ModuliTransport
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal

/-!
# Holomorphic maps between almost complex manifolds, tested

The identity is holomorphic, and so are composites and inverses of holomorphic maps.  A
diffeomorphism carries an almost complex structure to exactly one other.  On the plane with the
multiplication by `i` the holomorphic maps are the complex differentiable ones; the conjugation is
holomorphic from `i` to `-i` and not from `i` to `i`.  Maps from the plane are holomorphic exactly
when they are `J`-holomorphic on the plane.
-/

namespace Published3.PseudoholomorphicSanity

open scoped Manifold ContDiff

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X X' X'' : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [TopologicalSpace X'] [ChartedSpace H X'] [TopologicalSpace X''] [ChartedSpace H X'']
  {J : ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x}
  {J' : ∀ x : X', TangentSpace I x →L[ℝ] TangentSpace I x}
  {J'' : ∀ x : X'', TangentSpace I x →L[ℝ] TangentSpace I x}

/-- The identity is holomorphic. -/
theorem isPseudoholomorphic_id : IsPseudoholomorphic J J id :=
  ⟨contMDiff_id, fun x v => by rw [mfderiv_id]; rfl⟩

/-- The composite of two holomorphic maps is holomorphic. -/
theorem isPseudoholomorphic_comp {u : X → X'} {w : X' → X''} (hw : IsPseudoholomorphic J' J'' w)
    (hu : IsPseudoholomorphic J J' u) : IsPseudoholomorphic J J'' (w ∘ u) := by
  refine ⟨hw.1.comp hu.1, fun x v => ?_⟩
  rw [mfderiv_comp x (hw.1.mdifferentiableAt (by simp)) (hu.1.mdifferentiableAt (by simp))]
  exact (congrArg _ (hu.2 x v)).trans (hw.2 (u x) _)

/-- A family of almost complex structures is carried to another by a diffeomorphism exactly when the
diffeomorphism is holomorphic for every parameter. -/
theorem intertwines_iff {Φ : X ≃ₘ^∞⟮I, I⟯ X'}
    {K : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
    {K' : ℝ → ∀ p : X', TangentSpace I p →L[ℝ] TangentSpace I p} :
    HeegaardFloer.ModuliTransport.Intertwines Φ K K' ↔
      ∀ s, IsPseudoholomorphic (K s) (K' s) Φ :=
  forall_congr' fun _ => (and_iff_right Φ.contMDiff).symm

/-- The inverse of a holomorphic diffeomorphism is holomorphic. -/
theorem isPseudoholomorphic_symm {Φ : X ≃ₘ^∞⟮I, I⟯ X'} (h : IsPseudoholomorphic J J' Φ) :
    IsPseudoholomorphic J' J Φ.symm :=
  intertwines_iff.1 (HeegaardFloer.ModuliTransport.Intertwines.symm
    (intertwines_iff.2 fun _ : ℝ => h)) 0

/-- A diffeomorphism carries an almost complex structure to exactly one other. -/
theorem eq_of_isPseudoholomorphic {Φ : X ≃ₘ^∞⟮I, I⟯ X'}
    {J₁ J₂ : ∀ x : X', TangentSpace I x →L[ℝ] TangentSpace I x}
    (h₁ : IsPseudoholomorphic J J₁ Φ) (h₂ : IsPseudoholomorphic J J₂ Φ) : J₁ = J₂ := by
  funext y
  obtain ⟨x, rfl⟩ := Φ.surjective y
  ext w
  obtain ⟨v, rfl⟩ := HeegaardFloer.ModuliTransport.mfderiv_surjective Φ x w
  exact (h₁.2 x v).symm.trans (h₂.2 x v)

/-- A map from the plane is holomorphic exactly when it is `J`-holomorphic on the whole plane. -/
theorem isPseudoholomorphic_iff_isHolomorphicOn {u : ℂ → X} :
    IsPseudoholomorphic (I := 𝓘(ℝ, ℂ)) (fun _ : ℂ => Complex.I • ContinuousLinearMap.id ℝ ℂ) J u ↔
      JHolomorphic.IsHolomorphicOn J u Set.univ := by
  simp only [JHolomorphic.IsHolomorphicOn, contMDiffOn_univ, mfderivWithin_univ, Set.mem_univ,
    true_imp_iff, uniqueDiffOn_univ, and_true]
  rfl

end Manifold

section Plane

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- A map from the plane to a complex vector space is holomorphic for the multiplications by `i`
exactly when it is complex differentiable. -/
theorem isPseudoholomorphic_iff_differentiable {u : ℂ → F} :
    IsPseudoholomorphic (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, F))
      (fun _ : ℂ => Complex.I • ContinuousLinearMap.id ℝ ℂ)
      (fun _ : F => Complex.I • ContinuousLinearMap.id ℝ F) u ↔ Differentiable ℂ u := by
  refine ⟨fun h z => differentiableAt_complex_iff_differentiableAt_real.2
    ⟨(contMDiff_iff_contDiff.1 h.1).differentiable (by simp) z, ?_⟩, fun h =>
    ⟨((h.contDiff (n := ∞)).restrict_scalars ℝ).contMDiff, fun z v => ?_⟩⟩
  · have h1 := h.2 z (1 : ℂ)
    rw [mfderiv_eq_fderiv] at h1
    have h2 : fderiv ℝ u z (Complex.I • (1 : ℂ)) = Complex.I • fderiv ℝ u z 1 := h1
    rwa [smul_eq_mul, mul_one] at h2
  · rw [mfderiv_eq_fderiv, (h z).fderiv_restrictScalars ℝ]
    exact (fderiv ℂ u z).map_smul Complex.I (v : ℂ)

/-- The complex conjugation carries the multiplication by `i` to the multiplication by `-i`, so it
is not holomorphic for the multiplication by `i` on both sides. -/
theorem isPseudoholomorphic_conj :
    IsPseudoholomorphic (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))
        (fun _ : ℂ => Complex.I • ContinuousLinearMap.id ℝ ℂ)
        (fun _ : ℂ => (-Complex.I) • ContinuousLinearMap.id ℝ ℂ) (starRingEnd ℂ) ∧
      ¬ IsPseudoholomorphic (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))
        (fun _ : ℂ => Complex.I • ContinuousLinearMap.id ℝ ℂ)
        (fun _ : ℂ => Complex.I • ContinuousLinearMap.id ℝ ℂ) (starRingEnd ℂ) := by
  have hd : ∀ z v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (starRingEnd ℂ) z v = starRingEnd ℂ v := by
    intro z v
    rw [mfderiv_eq_fderiv]
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) Complex.conjCLE.toContinuousLinearMap.fderiv
  refine ⟨⟨Complex.conjCLE.contDiff.contMDiff, fun z (v : ℂ) => ?_⟩, fun h => ?_⟩
  · refine (hd z (Complex.I • v)).trans (Eq.trans ?_
      (congrArg (fun w : ℂ => (-Complex.I) • w) (hd z v)).symm)
    change starRingEnd ℂ (Complex.I * v) = -Complex.I * starRingEnd ℂ v
    rw [map_mul, Complex.conj_I]
  · have h1 := (hd 0 (Complex.I • (1 : ℂ))).symm.trans ((h.2 0 (1 : ℂ)).trans
      (congrArg (fun w : ℂ => Complex.I • w) (hd 0 1)))
    have h2 := congrArg Complex.im h1
    norm_num at h2

end Plane

end Published3.PseudoholomorphicSanity
