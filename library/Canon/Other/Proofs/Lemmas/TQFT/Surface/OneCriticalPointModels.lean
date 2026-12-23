import Canon.Other.Proofs.Lemmas.TQFT.Surface.ModelShape
import Canon.Other.Proofs.Lemmas.TQFT.Surface.StandardModels

/-!
# A bordism with one critical point is a model beside cylinders

Two bordisms with standard functions with one critical point, with the same signs and the same
numbers of circles at the ends, differ by diffeomorphisms of the ends. So every one is one of the
four models beside cylinders, as soon as the circles at the ends are counted.

## Main results

* `componentCount_pos_of_saddle`: at a saddle both ends have a circle;
* `isModelHom_of_comparison`: the model.
-/

open Set Filter Function Metric CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.TQFT

variable {X Y : ClosedOrientedManifold 1} {W : Bordism X Y} {f : W.carrier → ℝ} {z : W.carrier}

/-- A closed one-manifold with a point has a component. -/
theorem componentCount_pos (x : X.carrier) : 0 < componentCount X.carrier := by
  obtain ⟨n, φ, -⟩ := exists_circlePower_diffeomorph X
  have h : componentCount X.carrier = n := by
    rw [← componentCount_circlePower n]
    exact (Nat.card_congr (Labelling.componentsEquiv φ.toHomeomorph)).symm
  have : Nonempty (ConnectedComponents X.carrier) := ⟨ConnectedComponents.mk x⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) (φ.symm x)
  · omega

/-- Next to a saddle both ends have a circle. -/
theorem componentCount_pos_of_saddle (hf : IsStandardMorse W f)
    (hcrit : {w | IsCriticalPoint (collarModel 1) f w} = {z}) (hk : HasSignSum W f z 0) :
    0 < componentCount X.carrier ∧ 0 < componentCount Y.carrier := by
  have hfz : ∀ w, IsCriticalPoint (collarModel 1) f w → f w = f z := fun w hw => by
    rw [show w = z from hcrit.le hw]
  have hz : IsCriticalPoint (collarModel 1) f z := hcrit.ge rfl
  obtain ⟨r, φ, σ, τ, hr, hσ, hτ, h0, -, hd, -, heq⟩ := hf.quadratic hz
  have hst : σ + τ = 0 := hk r φ σ τ hr hσ hτ h0 hd heq
  have hI := hf.adapted.criticalValue_mem_Ioo hz
  set e := min (r / 2) (min (f z) (1 - f z) / 2) with he_def
  have he : 0 < e := lt_min (by linarith) (by linarith [lt_min hI.1 (sub_pos.2 hI.2)])
  have he1 : e ≤ 1 / 2 := (min_le_right _ _).trans (by
    linarith [min_le_left (f z) (1 - f z), min_le_right (f z) (1 - f z)])
  have he2 : e ^ 2 < f z ∧ f z + e ^ 2 < 1 := by
    have h1 : e ^ 2 ≤ e := by nlinarith
    have h2 := min_le_right (r / 2) (min (f z) (1 - f z) / 2)
    constructor <;>
      linarith [min_le_left (f z) (1 - f z), min_le_right (f z) (1 - f z), hI.1, hI.2]
  have hmem : ∀ q : ℝ × ℝ, ‖q‖ ≤ e → q ∈ ball (0 : ℝ × ℝ) r := fun q hq => by
    rw [mem_ball_zero_iff]
    linarith [min_le_left (r / 2) (min (f z) (1 - f z) / 2)]
  obtain ⟨⟨qu, hqu, hup⟩, ql, hql, hlow⟩ :
      (∃ q, q ∈ ball (0 : ℝ × ℝ) r ∧ f (φ q) = f z + e ^ 2) ∧
        ∃ q, q ∈ ball (0 : ℝ × ℝ) r ∧ f (φ q) = f z - e ^ 2 := by
    have h1 := hmem (e, 0) (by simp [abs_of_pos he, he.le])
    have h2 := hmem (0, e) (by simp [abs_of_pos he, he.le])
    rcases hσ with rfl | rfl
    · have : τ = -1 := by linarith
      exact ⟨⟨_, h1, by rw [heq _ h1]; simp⟩, _, h2, by rw [heq _ h2, this]; simp; ring⟩
    · have : τ = 1 := by linarith
      exact ⟨⟨_, h2, by rw [heq _ h2, this]; simp⟩, _, h1, by rw [heq _ h1]; simp; ring⟩
  obtain ⟨b, hb, hb'⟩ := exists_between (show f z < f z + e ^ 2 by nlinarith)
  obtain ⟨c, hc, hc'⟩ := exists_between (show f z - e ^ 2 < f z by nlinarith)
  obtain ⟨Pu, -⟩ := exists_levelProduct_outCollar hf (b := b)
    ⟨by linarith [hI.1], by linarith [he2.2]⟩ fun w hw => by rw [hfz w hw]; exact hb
  obtain ⟨Pl, -⟩ := exists_levelProduct_inCollar hf (b := c)
    ⟨by linarith [he2.1], by linarith [hI.2]⟩ fun w hw => by rw [hfz w hw]; exact hc'
  obtain ⟨py, -, -⟩ := Pu.bijOn.surjOn
    (show φ qu ∈ f ⁻¹' Ioo b 1 by rw [mem_preimage, hup]; exact ⟨hb', he2.2⟩)
  obtain ⟨px, -, -⟩ := Pl.bijOn.surjOn
    (show φ ql ∈ f ⁻¹' Ioo 0 c by rw [mem_preimage, hlow]; exact ⟨by linarith [he2.1], hc⟩)
  exact ⟨componentCount_pos px.1, componentCount_pos py.1⟩

/-- A bordism with one critical point is a model beside cylinders, given that the numbers of
circles change by one in the direction of the signs and that signs and numbers of circles
determine the bordism up to diffeomorphisms of the ends. -/
theorem isModelHom_of_comparison
    (hcount : ∀ {X Y : ClosedOrientedManifold 1} {W : Bordism X Y} {f : W.carrier → ℝ}
      {z : W.carrier} {k : ℝ}, IsStandardMorse W f →
        {w | IsCriticalPoint (collarModel 1) f w} = {z} → HasSignSum W f z k →
        (k = 2 → componentCount Y.carrier = componentCount X.carrier + 1) ∧
        (k = -2 → componentCount X.carrier = componentCount Y.carrier + 1) ∧
        (k = 0 → componentCount Y.carrier = componentCount X.carrier + 1 ∨
          componentCount X.carrier = componentCount Y.carrier + 1))
    (hcompare : ∀ {X Y X' Y' : ClosedOrientedManifold 1} {W : Bordism X Y} {W' : Bordism X' Y'}
      {f : W.carrier → ℝ} {f' : W'.carrier → ℝ} {z : W.carrier} {z' : W'.carrier} {k : ℝ},
        IsStandardMorse W f → {w | IsCriticalPoint (collarModel 1) f w} = {z} →
        IsStandardMorse W' f' → {w | IsCriticalPoint (collarModel 1) f' w} = {z'} →
        HasSignSum W f z k → HasSignSum W' f' z' k →
        componentCount X.carrier = componentCount X'.carrier →
        componentCount Y.carrier = componentCount Y'.carrier →
        ∃ (σ₀ : X.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ X'.carrier) (hσ₀ : IsOrientationPreserving
            X.orientation X'.orientation σ₀) (σ₁ : Y'.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.carrier)
          (hσ₁ : IsOrientationPreserving Y'.orientation Y.orientation σ₁),
          Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) W =
            Bord.ofDiffeomorph (X := ⟨X⟩) (Y := ⟨X'⟩) σ₀ hσ₀ ≫
              Bord.homMk (X := ⟨X'⟩) (Y := ⟨Y'⟩) W' ≫
                Bord.ofDiffeomorph (X := ⟨Y'⟩) (Y := ⟨Y⟩) σ₁ hσ₁)
    (hf : IsStandardMorse W f) (hcrit : {w | IsCriticalPoint (collarModel 1) f w} = {z}) :
    IsModelHom (Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) W) := by
  have hfz : IsCriticalPoint (collarModel 1) f z := hcrit.ge rfl
  obtain ⟨r, φ, σ, τ, hr, hσ, hτ, h0, -, hd, -, heq⟩ := hf.quadratic hfz
  have hz := (hf.adapted.isMorse.2 z hfz).1
  obtain ⟨T, hTs, hT⟩ := exists_chartHessian_quadratic hf.adapted.isMorse.1 hz hfz hr h0 hd heq
  have hsum : HasSignSum W f z (σ + τ) := by
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
    · rw [show (1 : ℝ) + 1 = 2 by norm_num]
      exact hasSignSum_two hf.adapted.isMorse.1 hz hfz fun u => by
        obtain ⟨v, rfl⟩ := hTs u
        rw [hT]; positivity
    · rw [show (1 : ℝ) + -1 = 0 by norm_num]
      exact hasSignSum_zero hf.adapted.isMorse.1 hz hfz ⟨T (0, 1), by rw [hT]; norm_num⟩
        ⟨T (1, 0), by rw [hT]; norm_num⟩
    · rw [show (-1 : ℝ) + 1 = 0 by norm_num]
      exact hasSignSum_zero hf.adapted.isMorse.1 hz hfz ⟨T (1, 0), by rw [hT]; norm_num⟩
        ⟨T (0, 1), by rw [hT]; norm_num⟩
    · rw [show (-1 : ℝ) + -1 = -2 by norm_num]
      exact hasSignSum_neg_two hf.adapted.isMorse.1 hz hfz fun u => by
        obtain ⟨v, rfl⟩ := hTs u
        rw [hT]; nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  have finish : ∀ {M N : ClosedOrientedManifold 1} {K : Bordism M N}, IsModelBordism K → ∀ s k,
      HasSignSum W f z k →
      (∃ g w, IsStandardMorse ((Bordism.cylinder (Diffeomorph.refl (𝓡 1)
          (circlePower s).manifold.carrier ∞)
          (isOrientationPreserving_id (circlePower s).manifold.orientation)).sum K) g ∧
        {p | IsCriticalPoint (collarModel 1) g p} = {w} ∧
        HasSignSum ((Bordism.cylinder (Diffeomorph.refl (𝓡 1)
          (circlePower s).manifold.carrier ∞)
          (isOrientationPreserving_id (circlePower s).manifold.orientation)).sum K) g w k) →
      componentCount X.carrier = s + componentCount M.carrier →
      componentCount Y.carrier = s + componentCount N.carrier →
      IsModelHom (Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) W) := by
    rintro M N K hK s k hk ⟨g, w, hg, hgc, hgk⟩ hX hY
    obtain ⟨σ₀, hσ₀, σ₁, hσ₁, he⟩ := hcompare hf hcrit hg hgc hk hgk
      (hX.trans ((Labelling.componentCount_sum _ _).trans (by
        rw [componentCount_circlePower])).symm)
      (hY.trans ((Labelling.componentCount_sum _ _).trans (by
        rw [componentCount_circlePower])).symm)
    exact ⟨M, N, K, hK, s, σ₀, hσ₀, σ₁, hσ₁, he⟩
  obtain ⟨h2, hm2, h00⟩ := hcount hf hcrit hsum
  have hc1 := componentCount_circle
  have hc2 := componentCount_circle_disjointUnion_circle
  have hc0 := componentCount_empty
  have hsaddle : σ + τ = 0 → IsModelHom (Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) W) := fun hk => by
    obtain ⟨hx, hy⟩ := componentCount_pos_of_saddle hf hcrit (hk ▸ hsum)
    rcases h00 hk with h | h
    · exact finish .pantsComul (componentCount X.carrier - 1) _ (hk ▸ hsum)
        (exists_standard_pantsComul _) (by omega) (by omega)
    · exact finish .pantsMul (componentCount Y.carrier - 1) _ (hk ▸ hsum)
        (exists_standard_pantsMul _) (by omega) (by omega)
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
  · have hk : (1 : ℝ) + 1 = 2 := by norm_num
    have := h2 hk
    exact finish .discFrom (componentCount X.carrier) _ (hk ▸ hsum)
      (exists_standard_discFrom _) (by omega) (by omega)
  · exact hsaddle (by norm_num)
  · exact hsaddle (by norm_num)
  · have hk : (-1 : ℝ) + -1 = -2 := by norm_num
    have := hm2 hk
    exact finish .discTo (componentCount Y.carrier) _ (hk ▸ hsum)
      (exists_standard_discTo _) (by omega) (by omega)

end Canon.TQFT
