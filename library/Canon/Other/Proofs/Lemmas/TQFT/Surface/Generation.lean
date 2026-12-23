import Canon.Other.Proofs.Lemmas.TQFT.Surface.CutMorphism
import Canon.Other.Proofs.Lemmas.TQFT.Surface.LevelProduct
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Straighten

/-!
# Generation of the bordism category of one-manifolds

A property of morphisms of `Bord 1` that holds for bordisms with at most one critical point and
is inherited by composites through powers of the circle holds for all morphisms.
-/

open Set Filter Function Topology CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon.TQFT

variable {X Y : ClosedOrientedManifold 1} {W : Bordism X Y} {f : W.carrier → ℝ}

/-- If a standard Morse function has two critical points, some regular value separates one of
least value from all the others. -/
theorem exists_separating_value (hf : IsStandardMorse W f)
    (h : ¬{z | IsCriticalPoint (collarModel 1) f z}.Subsingleton) :
    ∃ t ∈ Ioo (0 : ℝ) 1, (∀ z, IsCriticalPoint (collarModel 1) f z → f z ≠ t) ∧
      (∃ z, IsCriticalPoint (collarModel 1) f z ∧ f z < t) ∧
      ∃ z, IsCriticalPoint (collarModel 1) f z ∧ t < f z := by
  set S := {z | IsCriticalPoint (collarModel 1) f z} with hS
  have hfin : S.Finite := hf.adapted.finite_criticalPoints
  obtain ⟨u, hu, v, hv, huv⟩ := not_subsingleton_iff.1 h
  obtain ⟨z₀, hz₀, hmin⟩ := hfin.exists_minimalFor f S ⟨u, hu⟩
  replace hmin : ∀ z ∈ S, f z₀ ≤ f z := fun z hz ↦ by
    rcases le_total (f z₀) (f z) with hle | hle
    exacts [hle, hmin hz hle]
  have hne : (S \ {z₀}).Nonempty := by
    rcases eq_or_ne u z₀ with rfl | hu'
    exacts [⟨v, hv, huv.symm⟩, ⟨u, hu, hu'⟩]
  obtain ⟨z₁, hz₁, hmin₁⟩ := (hfin.subset sdiff_subset).exists_minimalFor f _ hne
  have hlt : f z₀ < f z₁ := (hmin z₁ hz₁.1).lt_of_ne fun e ↦
    hz₁.2 (hf.adapted.injOn_criticalPoints hz₀ hz₁.1 e).symm
  have h₀ := hf.adapted.criticalValue_mem_Ioo hz₀
  have h₁ := hf.adapted.criticalValue_mem_Ioo hz₁.1
  refine ⟨(f z₀ + f z₁) / 2, ⟨by linarith [h₀.1, h₁.1], by linarith [h₀.2, h₁.2]⟩,
    fun z hz e ↦ ?_, ⟨z₀, hz₀, by linarith⟩, z₁, hz₁.1, by linarith⟩
  rcases eq_or_ne z z₀ with rfl | hz'
  · linarith
  · rcases le_total (f z₁) (f z) with hle | hle
    · linarith
    · linarith [hmin₁ ⟨hz, hz'⟩ hle]

/-- A standard Morse function with at least two critical points cuts its bordism, at a level
which is a power of the circle, into two bordisms with fewer critical points each. -/
theorem exists_cut_ncard_lt (hf : IsStandardMorse W f)
    (h : ¬{z | IsCriticalPoint (collarModel 1) f z}.Subsingleton) :
    ∃ (n : ℕ) (W₁ : Bordism X (circlePower n).manifold) (W₂ : Bordism (circlePower n).manifold Y)
      (g₁ : W₁.carrier → ℝ) (g₂ : W₂.carrier → ℝ),
      Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) W = Bord.homMk W₁ ≫ Bord.homMk W₂ ∧
      IsStandardMorse W₁ g₁ ∧ IsStandardMorse W₂ g₂ ∧
      {z | IsCriticalPoint (collarModel 1) g₁ z}.ncard <
        {z | IsCriticalPoint (collarModel 1) f z}.ncard ∧
      {z | IsCriticalPoint (collarModel 1) g₂ z}.ncard <
        {z | IsCriticalPoint (collarModel 1) f z}.ncard := by
  obtain ⟨t, ht, hr, ⟨z₀, hz₀, hz₀t⟩, z₁, hz₁, hz₁t⟩ := exists_separating_value hf h
  obtain ⟨n, a, b, ha, hb, ⟨L⟩⟩ := exists_levelProduct hf.adapted ht hr
  obtain ⟨P, Q, g, g', he, -, -, hg, hg', hgc, hgc'⟩ := exists_cut hf L ⟨ha, hb⟩ ht hr
  refine ⟨n, P.toBordism, Q.toBordism, g, g', he, hg, hg', ?_, ?_⟩
  · refine (ncard_image_of_injective _ P.val_injective).symm.trans_lt ?_
    refine (congrArg ncard hgc).trans_lt ?_
    exact ncard_lt_ncard ⟨fun z hz ↦ hz.1, fun hsub ↦ (hsub hz₁).2.not_gt hz₁t⟩
      hf.adapted.finite_criticalPoints
  · refine (ncard_image_of_injective _ Q.val_injective).symm.trans_lt ?_
    refine (congrArg ncard hgc').trans_lt ?_
    exact ncard_lt_ncard ⟨fun z hz ↦ hz.1, fun hsub ↦ (hsub hz₀).2.not_gt hz₀t⟩
      hf.adapted.finite_criticalPoints

/-- A property of morphisms of `Bord 1` that holds for bordisms with a standard Morse function of
at most one critical point and passes to composites through powers of the circle holds for all
morphisms. -/
theorem hom_induction {motive : ∀ {X Y : Bord 1}, (X ⟶ Y) → Prop}
    (elementary : ∀ {X Y : Bord 1} (W : Bordism X.manifold Y.manifold) (f : W.carrier → ℝ),
      IsStandardMorse W f → {z | IsCriticalPoint (collarModel 1) f z}.Subsingleton →
        motive (Bord.homMk W))
    (comp : ∀ {X Y : Bord 1} {n : ℕ} (φ : X ⟶ circlePower n) (ψ : circlePower n ⟶ Y),
      motive φ → motive ψ → motive (φ ≫ ψ))
    {X Y : Bord 1} (φ : X ⟶ Y) : motive φ := by
  obtain ⟨W, rfl⟩ := Bord.homMk_surjective φ
  suffices ∀ (N : ℕ) {X Y : Bord 1} (W : Bordism X.manifold Y.manifold) (f : W.carrier → ℝ),
      IsStandardMorse W f → {z | IsCriticalPoint (collarModel 1) f z}.ncard = N →
        motive (Bord.homMk W) by
    obtain ⟨f, hf⟩ := W.exists_isStandardMorse
    exact this _ W f hf rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro X Y W f hf hN
    by_cases hs : {z | IsCriticalPoint (collarModel 1) f z}.Subsingleton
    · exact elementary W f hf hs
    obtain ⟨n, W₁, W₂, g₁, g₂, he, hg₁, hg₂, h₁, h₂⟩ := exists_cut_ncard_lt hf hs
    rw [he]
    exact comp _ _ (ih _ (hN ▸ h₁) W₁ g₁ hg₁ rfl) (ih _ (hN ▸ h₂) W₂ g₂ hg₂ rfl)

end Canon.TQFT
