import Canon.Skein.MultiCurve.DehnThurston.Oriented

namespace DehnThurston.OrientedSanity

open Set Topology
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {B : Finset S}

/-- No annulus chart of an oriented decomposition of `(S, o)` is the mirror `(z, h) ↦ (z⁻¹, h)` of
an annulus chart of another: at `(1, 0)` the two derivatives send `(∂θ, ∂h)` to bases of
opposite signs for `o`. Vacuous until an oriented model with `d + s > 0` exists. -/
theorem not_mirror_annulus (o : ManifoldOrientation I S)
    (P P' : OrientedParametrizedPantsDecomposition I S B o) (i : Fin (P.d + P.s))
    (i' : Fin (P'.d + P'.s)) : ¬ ∀ z h, P'.annulus i' (z, h) = P.annulus i (z⁻¹, h) := by
  intro hm
  set f : ℝ × ℝ → S := fun p ↦ P.annulus i (Circle.exp p.1, p.2) with hf
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (-(ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
  have hg : (fun p : ℝ × ℝ ↦ P'.annulus i' (Circle.exp p.1, p.2)) = f ∘ L := by
    funext p
    simp [hm, hf, hL, Circle.exp_neg]
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  obtain ⟨hE, hP⟩ := P.annulus_preserving i 0 0 h0
  obtain ⟨hE', hP'⟩ := P'.annulus_preserving i' 0 0 h0
  have hy : P'.annulus i' (Circle.exp 0, 0) = P.annulus i (Circle.exp 0, 0) := by
    rw [hm]; simp
  have : Nonempty (Fin (Module.finrank ℝ E)) := ⟨Fin.cast hE.symm 0⟩
  let b := (o.toFun (P.annulus i (Circle.exp 0, 0))).someBasis (by simp)
  have hbo : b.orientation = o.toFun (P.annulus i (Circle.exp 0, 0)) :=
    Orientation.someBasis_orientation _ _
  let D : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I f (0, 0)
  let u : Fin (Module.finrank ℝ E) → ℝ × ℝ := fun k ↦ ![(1, 0), (0, 1)] (Fin.cast hE k)
  let c : Fin (Module.finrank ℝ E) → ℝ := fun k ↦ ![-1, 1] (Fin.cast hE k)
  have h1 : 0 < b.det fun k ↦ D (u k) := hP b hbo
  have h2 : 0 < b.det fun k ↦ mfderiv 𝓘(ℝ, ℝ × ℝ) I (f ∘ L) (0, 0) (u k) := by
    have h := hP' b (by rw [hy]; exact hbo)
    rw [hg] at h
    exact h
  have hdf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I f (0, 0) := by
    by_contra hnd
    have hD : D = 0 := mfderiv_zero_of_not_mdifferentiableAt hnd
    have hz : (fun k ↦ D (u k)) = 0 := by
      funext k
      rw [hD]
      rfl
    rw [hz, AlternatingMap.map_zero] at h1
    exact lt_irrefl _ h1
  have hL0 : L (0, 0) = (0, 0) := by simp [hL]
  have hdL : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) L (0, 0) :=
    mdifferentiableAt_iff_differentiableAt.2 L.differentiableAt
  have hkey : mfderiv 𝓘(ℝ, ℝ × ℝ) I (f ∘ L) (0, 0) = D.comp L := by
    rw [mfderiv_comp_of_eq (hL0 ▸ hdf) hdL hL0, mfderiv_eq_fderiv, L.fderiv, hL0]
    rfl
  have hu : ∀ k, L (u k) = c k • u k := by
    intro k
    simp only [u, c]
    generalize Fin.cast hE k = j
    fin_cases j <;> simp [hL]
  have hfam : (fun k ↦ mfderiv 𝓘(ℝ, ℝ × ℝ) I (f ∘ L) (0, 0) (u k)) = fun k ↦ c k • D (u k) := by
    funext k
    rw [hkey]
    show D (L (u k)) = c k • D (u k)
    rw [hu, map_smul]
  rw [hfam, AlternatingMap.map_smul_univ] at h2
  have hprod : ∏ k, c k = -1 := by
    show ∏ k, ![(-1 : ℝ), 1] (Fin.cast hE k) = -1
    rw [Fintype.prod_equiv (finCongr hE) (fun k ↦ ![(-1 : ℝ), 1] (Fin.cast hE k))
      (fun j ↦ ![(-1 : ℝ), 1] j) (fun _ ↦ rfl)]
    simp [Fin.prod_univ_two]
  rw [hprod, neg_smul, one_smul] at h2
  linarith

end DehnThurston.OrientedSanity
