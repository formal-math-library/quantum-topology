import Canon.Other.Proofs.Lemmas.TQFT.Surface.ExtremumComparison
import Canon.Other.Proofs.Lemmas.TQFT.Surface.OneCriticalPointModels
import Canon.Other.Proofs.Lemmas.TQFT.Surface.SaddleFrame
import Canon.Other.Proofs.Lemmas.TQFT.Surface.SaddleMatching

/-!
# Bordisms with a single saddle

Two saddles whose frames give the same answer to "do the two arcs lie on one circle?", over
one-manifolds with as many circles, differ by diffeomorphisms of the ends. With at least two
circles the pants and the reversed pants beside cylinders have different numbers of outgoing
circles, so they answer differently, and every saddle agrees with exactly one of them. Hence the
numbers of circles at the ends differ by one and determine the saddle.

## Main results

* `exists_saddleFrame_of_hasSignSum`: every small square at a saddle has frames;
* `componentCount_of_saddle`: the numbers of circles differ by one;
* `exists_comparison_of_saddle`: they determine the bordism.
-/

open Set Filter Function Metric CategoryTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.TQFT

open Canon.Manifold

variable {X Y X' Y' : ClosedOrientedManifold 1} {W : Bordism X Y} {W' : Bordism X' Y'}
  {f : W.carrier → ℝ} {f' : W'.carrier → ℝ} {z : W.carrier} {z' : W'.carrier} {r η η' : ℝ}

/-- The two arcs of a frame lie on one circle. -/
def SaddleFrame.SameCircle {B : CriticalBox W f r 1 (-1)} (F : SaddleFrame B X η) : Prop :=
  ConnectedComponents.mk (F.arc 1 0) = ConnectedComponents.mk (F.arc (-1) 0)

/-- The quarter turn of the plane exchanging the two signs. -/
def quarterTurn : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- The quarter turn in coordinates. -/
theorem quarterTurn_apply (q : ℝ × ℝ) : quarterTurn q = (q.2, -q.1) := rfl

/-- The quarter turn preserves squares centred at the origin. -/
theorem quarterTurn_mem_ball {q : ℝ × ℝ} (hq : q ∈ ball (0 : ℝ × ℝ) r) :
    quarterTurn q ∈ ball (0 : ℝ × ℝ) r := by
  rw [mem_square_iff] at hq ⊢
  simpa [quarterTurn_apply, and_comm] using hq

/-- The quarter turn is a positive diffeomorphism of the plane. -/
theorem isLocalDiffeomorphAt_quarterTurn (q : ℝ × ℝ) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ quarterTurn q ∧
      PreservesOrientationAt planeOrientation planeOrientation quarterTurn q := by
  refine ⟨?_, ?_⟩
  · exact ((Diffeomorph.prodComm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞).trans
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr
        (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph)).isLocalDiffeomorph q
  · unfold PreservesOrientationAt
    have hd : differential (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) quarterTurn q =
        fderiv ℝ quarterTurn q := by
      rw [differential, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
    rw [hd, quarterTurn.fderiv]
    show PreservesOrientation quarterTurn.toLinearMap (planeOrientation.orient q)
      (planeOrientation.orient q)
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, quarterTurn_apply]

/-- A box with the signs `-1, 1`, turned, is one with the signs `1, -1`. -/
theorem CriticalBox.exists_turn (B : CriticalBox W f r (-1) 1) :
    Nonempty (CriticalBox W f r 1 (-1)) := by
  refine ⟨{ centre := B.centre, chart := B.chart ∘ quarterTurn, pos := B.pos
            sign₁ := .inl rfl, sign₂ := .inr rfl
            chart_zero := by simp [B.chart_zero]
            injOn := B.injOn.comp (fun a _ b _ h => ?_) fun q hq => quarterTurn_mem_ball hq
            isLocalDiffeomorphOn := fun q => (isLocalDiffeomorphAt_quarterTurn q.1).1.comp _ _
              (B.isLocalDiffeomorphAt (quarterTurn_mem_ball q.2))
            preserves := fun q hq => PreservesOrientationAt.comp
              (o' := planeOrientation) (B.preserves _ (quarterTurn_mem_ball hq))
              (isLocalDiffeomorphAt_quarterTurn q).2
              ((B.isLocalDiffeomorphAt (quarterTurn_mem_ball hq)).mdifferentiableAt (by simp))
              ((isLocalDiffeomorphAt_quarterTurn q).1.mdifferentiableAt (by simp))
            apply_chart := fun q hq => ?_
            critical_iff := B.critical_iff, standard := B.standard, margin := B.margin }⟩
  · simp only [quarterTurn_apply, Prod.ext_iff, neg_inj] at h
    exact Prod.ext h.2 h.1
  · rw [Function.comp_apply, B.apply_chart _ (quarterTurn_mem_ball hq)]
    simp only [signedSquares, quarterTurn_apply]
    ring

/-- Every small square at a saddle has frames over the incoming end. -/
theorem exists_saddleFrame_of_hasSignSum (hf : IsStandardMorse W f)
    (hcrit : {w | IsCriticalPoint (collarModel 1) f w} = {z}) (hk : HasSignSum W f z 0) :
    ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀, ∃ (B : CriticalBox W f r 1 (-1)) (η : ℝ),
      Nonempty (SaddleFrame B X η) := by
  obtain ⟨σ, τ, r₀, hσ, hτ, hr₀, hB⟩ := exists_criticalBox hf (z := z)
    fun w => Set.ext_iff.1 hcrit w
  have h := (hB r₀ ⟨hr₀, le_rfl⟩).some.sign_add_eq hcrit hk
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  obtain ⟨B⟩ : Nonempty (CriticalBox W f r 1 (-1)) := by
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> norm_num at h
    · exact hB r hr
    · exact (hB r hr).some.exists_turn
  exact ⟨B, B.exists_saddleFrame⟩

/-- With one circle both arcs lie on it. -/
theorem SaddleFrame.sameCircle_of_componentCount {B : CriticalBox W f r 1 (-1)}
    (F : SaddleFrame B X η) (h : componentCount X.carrier = 1) : F.SameCircle := by
  have : Subsingleton (ConnectedComponents X.carrier) :=
    (Nat.card_eq_one_iff_unique.1 h).1
  exact Subsingleton.elim _ _

/-- Saddles with as many incoming circles and the same answer differ by diffeomorphisms of the
ends. -/
theorem exists_comparison_of_sameCircle {B : CriticalBox W f r 1 (-1)}
    {B' : CriticalBox W' f' r 1 (-1)} (F : SaddleFrame B X η) (F' : SaddleFrame B' X' η')
    (hX : componentCount X.carrier = componentCount X'.carrier)
    (hsame : F.SameCircle ↔ F'.SameCircle) :
    ∃ (σ₀ : X.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ X'.carrier) (hσ₀ : IsOrientationPreserving
        X.orientation X'.orientation σ₀) (σ₁ : Y'.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.carrier)
      (hσ₁ : IsOrientationPreserving Y'.orientation Y.orientation σ₁),
      Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) W =
        Bord.ofDiffeomorph (X := ⟨X⟩) (Y := ⟨X'⟩) σ₀ hσ₀ ≫
          Bord.homMk (X := ⟨X'⟩) (Y := ⟨Y'⟩) W' ≫
            Bord.ofDiffeomorph (X := ⟨Y'⟩) (Y := ⟨Y⟩) σ₁ hσ₁ := by
  have h0 := lt_min F.thin.1 F'.thin.1
  obtain ⟨s, hs⟩ := (F.restrict h0 (min_le_left η η')).exists_matches
    (F'.restrict h0 (min_le_right η η')) hX hsame
  exact hs.exists_comparison h0

/-- At a saddle the numbers of circles differ by one, and they determine the bordism. -/
theorem componentCount_and_comparison_of_saddle (hf : IsStandardMorse W f)
    (hcrit : {w | IsCriticalPoint (collarModel 1) f w} = {z}) (hk : HasSignSum W f z 0)
    (hf' : IsStandardMorse W' f')
    (hcrit' : {w | IsCriticalPoint (collarModel 1) f' w} = {z'}) (hk' : HasSignSum W' f' z' 0) :
    (componentCount Y.carrier = componentCount X.carrier + 1 ∨
        componentCount X.carrier = componentCount Y.carrier + 1) ∧
      (componentCount X.carrier = componentCount X'.carrier →
        componentCount Y.carrier = componentCount Y'.carrier →
        ∃ (σ₀ : X.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ X'.carrier) (hσ₀ : IsOrientationPreserving
            X.orientation X'.orientation σ₀) (σ₁ : Y'.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.carrier)
          (hσ₁ : IsOrientationPreserving Y'.orientation Y.orientation σ₁),
          Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) W =
            Bord.ofDiffeomorph (X := ⟨X⟩) (Y := ⟨X'⟩) σ₀ hσ₀ ≫
              Bord.homMk (X := ⟨X'⟩) (Y := ⟨Y'⟩) W' ≫
                Bord.ofDiffeomorph (X := ⟨Y'⟩) (Y := ⟨Y⟩) σ₁ hσ₁) := by
  obtain ⟨n, hn⟩ : ∃ n, componentCount X.carrier = n + 1 :=
    ⟨_, (Nat.succ_pred (componentCount_pos_of_saddle hf hcrit hk).1.ne').symm⟩
  have hone := componentCount_circle
  have htwo := componentCount_circle_disjointUnion_circle
  obtain ⟨g, w, hg, hgc, hgk⟩ := exists_standard_pantsComul (circlePower n).manifold
  obtain ⟨r₁, hr₁, h₁⟩ := exists_saddleFrame_of_hasSignSum hf hcrit hk
  obtain ⟨r₂, hr₂, h₂⟩ := exists_saddleFrame_of_hasSignSum hf' hcrit' hk'
  obtain ⟨r₃, hr₃, h₃⟩ := exists_saddleFrame_of_hasSignSum hg hgc hgk
  have hcX : componentCount X.carrier = componentCount
      (ClosedOrientedManifold.disjointUnion (circlePower n).manifold circle).carrier := by
    refine hn.trans (Eq.symm ((Labelling.componentCount_sum _ _).trans ?_))
    rw [componentCount_circlePower, hone]
  have hcY : componentCount (ClosedOrientedManifold.disjointUnion (circlePower n).manifold
      (ClosedOrientedManifold.disjointUnion circle circle)).carrier = n + 2 := by
    refine (Labelling.componentCount_sum _ _).trans ?_
    rw [componentCount_circlePower, htwo]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · set r := min r₁ (min r₂ r₃)
    have hr : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
    obtain ⟨B, η, ⟨F⟩⟩ := h₁ r ⟨hr, min_le_left _ _⟩
    obtain ⟨B', η', ⟨F'⟩⟩ := h₂ r ⟨hr, (min_le_right _ _).trans (min_le_left _ _)⟩
    obtain ⟨C, θ, ⟨G⟩⟩ := h₃ r ⟨hr, (min_le_right _ _).trans (min_le_right _ _)⟩
    have hF := F.sameCircle_of_componentCount hn
    refine ⟨.inl ?_, fun hX _ => exists_comparison_of_sameCircle F F' hX
      (iff_of_true hF (F'.sameCircle_of_componentCount (hX.symm.trans hn)))⟩
    obtain ⟨-, -, σ₁, -, -⟩ := exists_comparison_of_sameCircle F G hcX
      (iff_of_true hF (G.sameCircle_of_componentCount (hcX.symm.trans hn)))
    rw [← Labelling.componentCount_eq σ₁.toHomeomorph, hn]
    exact hcY
  · obtain ⟨g', w', hg', hgc', hgk'⟩ := exists_standard_pantsMul (circlePower (n - 1)).manifold
    obtain ⟨r₄, hr₄, h₄⟩ := exists_saddleFrame_of_hasSignSum hg' hgc' hgk'
    have hmX : componentCount X.carrier = componentCount (ClosedOrientedManifold.disjointUnion
        (circlePower (n - 1)).manifold
        (ClosedOrientedManifold.disjointUnion circle circle)).carrier := by
      refine hn.trans (Eq.symm ((Labelling.componentCount_sum _ _).trans ?_))
      rw [componentCount_circlePower, htwo]
      omega
    have hmY : componentCount (ClosedOrientedManifold.disjointUnion
        (circlePower (n - 1)).manifold circle).carrier = n := by
      refine (Labelling.componentCount_sum _ _).trans ?_
      rw [componentCount_circlePower, hone]
      omega
    set r := min (min r₁ r₂) (min r₃ r₄)
    have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄)
    obtain ⟨B, η, ⟨F⟩⟩ := h₁ r ⟨hr, (min_le_left _ _).trans (min_le_left _ _)⟩
    obtain ⟨B', η', ⟨F'⟩⟩ := h₂ r ⟨hr, (min_le_left _ _).trans (min_le_right _ _)⟩
    obtain ⟨C, θ, ⟨G⟩⟩ := h₃ r ⟨hr, (min_le_right _ _).trans (min_le_left _ _)⟩
    obtain ⟨C', θ', ⟨G'⟩⟩ := h₄ r ⟨hr, (min_le_right _ _).trans (min_le_right _ _)⟩
    have hne : ¬(G.SameCircle ↔ G'.SameCircle) := fun h => by
      obtain ⟨-, -, σ₁, -, -⟩ :=
        exists_comparison_of_sameCircle G G' (hcX.symm.trans hmX) h
      have := Labelling.componentCount_eq σ₁.toHomeomorph
      rw [hcY, hmY] at this
      omega
    have hcount : ∀ {U V : ClosedOrientedManifold 1} {K : Bordism U V} {k : K.carrier → ℝ}
        {D : CriticalBox K k r 1 (-1)} {ζ : ℝ} (H : SaddleFrame D U ζ),
        componentCount U.carrier = n + 1 →
        ((H.SameCircle ↔ G.SameCircle) ∧ componentCount V.carrier = n + 2) ∨
          ((H.SameCircle ↔ G'.SameCircle) ∧ componentCount V.carrier = n) := by
      intro U V K k D ζ H hU
      by_cases h : H.SameCircle ↔ G.SameCircle
      · obtain ⟨-, -, σ₁, -, -⟩ := exists_comparison_of_sameCircle H G
          ((hU.trans hn.symm).trans hcX) h
        exact .inl ⟨h, (Labelling.componentCount_eq σ₁.toHomeomorph).symm.trans hcY⟩
      · have h' : H.SameCircle ↔ G'.SameCircle := by tauto
        obtain ⟨-, -, σ₁, -, -⟩ := exists_comparison_of_sameCircle H G'
          ((hU.trans hn.symm).trans hmX) h'
        exact .inr ⟨h', (Labelling.componentCount_eq σ₁.toHomeomorph).symm.trans hmY⟩
    refine ⟨?_, fun hX hY => exists_comparison_of_sameCircle F F' hX ?_⟩
    · rcases hcount F hn with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
    · rcases hcount F hn with ⟨e, h⟩ | ⟨e, h⟩ <;>
        rcases hcount F' (hX.symm.trans hn) with ⟨e', h'⟩ | ⟨e', h'⟩
      · exact e.trans e'.symm
      · omega
      · omega
      · exact e.trans e'.symm

/-- At a saddle the numbers of circles at the ends differ by one. -/
theorem componentCount_of_saddle (hf : IsStandardMorse W f)
    (hcrit : {w | IsCriticalPoint (collarModel 1) f w} = {z}) (hk : HasSignSum W f z 0) :
    componentCount Y.carrier = componentCount X.carrier + 1 ∨
      componentCount X.carrier = componentCount Y.carrier + 1 :=
  (componentCount_and_comparison_of_saddle hf hcrit hk hf hcrit hk).1

/-- Saddles with as many circles at both ends differ by diffeomorphisms of the ends. -/
theorem exists_comparison_of_saddle (hf : IsStandardMorse W f)
    (hcrit : {w | IsCriticalPoint (collarModel 1) f w} = {z}) (hk : HasSignSum W f z 0)
    (hf' : IsStandardMorse W' f')
    (hcrit' : {w | IsCriticalPoint (collarModel 1) f' w} = {z'}) (hk' : HasSignSum W' f' z' 0)
    (hX : componentCount X.carrier = componentCount X'.carrier)
    (hY : componentCount Y.carrier = componentCount Y'.carrier) :
    ∃ (σ₀ : X.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ X'.carrier) (hσ₀ : IsOrientationPreserving
        X.orientation X'.orientation σ₀) (σ₁ : Y'.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.carrier)
      (hσ₁ : IsOrientationPreserving Y'.orientation Y.orientation σ₁),
      Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) W =
        Bord.ofDiffeomorph (X := ⟨X⟩) (Y := ⟨X'⟩) σ₀ hσ₀ ≫
          Bord.homMk (X := ⟨X'⟩) (Y := ⟨Y'⟩) W' ≫
            Bord.ofDiffeomorph (X := ⟨Y'⟩) (Y := ⟨Y⟩) σ₁ hσ₁ :=
  (componentCount_and_comparison_of_saddle hf hcrit hk hf' hcrit' hk').2 hX hY

end Canon.TQFT
