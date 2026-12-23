import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CubeChain

/-!
# The fundamental chain of a cube and sub-boxes

Modulo the chains that miss the centres of finitely many sub-boxes of the unit cube, no centre in
another of the boxes, the fundamental chain of the cube is the sum of those of the boxes.
-/

noncomputable section

open Set

namespace Canon

variable {N : ℕ}

/-- The increasing affine map from the unit cube onto a box. -/
def boxEmbedding (l u : Fin N → ℝ) : C(Fin N → ℝ, Fin N → ℝ) :=
  ⟨fun y i => l i + (u i - l i) * y i,
    continuous_pi fun i => continuous_const.add (continuous_const.mul (continuous_apply i))⟩

theorem boxEmbedding_apply (l u : Fin N → ℝ) (y : Fin N → ℝ) (i : Fin N) :
    boxEmbedding l u y i = l i + (u i - l i) * y i :=
  rfl

/-- The homotopy shrinking the unit cube onto a box. -/
def boxHomotopy (l u : Fin N → ℝ) : C((Fin N → ℝ) × ℝ, Fin N → ℝ) :=
  ⟨fun z i => z.2 * l i + ((1 - z.2) + z.2 * (u i - l i)) * z.1 i, continuous_pi fun i => by
    fun_prop⟩

/-- Shrinking the unit cube onto a sub-box keeps the boundary away from the points inside
the box. -/
theorem isNullAway_cubeChain_sub_boxEmbedding_of_subset {l u : Fin N → ℝ} (hl : ∀ i, 0 ≤ l i)
    (hu : ∀ i, u i ≤ 1) {A : Set (Fin N → ℝ)} (hA : ∀ a ∈ A, ∀ i, l i < a i ∧ a i < u i) :
    IsNullAway A
      (cubeChain N - pushChain (boxEmbedding l u) N (cubeChain N)) := by
  cases N with
  | zero =>
    rw [show boxEmbedding l u = ContinuousMap.id _ from
      ContinuousMap.ext fun y => Subsingleton.elim _ _, pushChain_id, sub_self]
    exact isNullAway_of_mem (zero_mem _)
  | succ M =>
    set H := boxHomotopy l u
    have h0 : H.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (0 : ℝ))) =
        ContinuousMap.id _ := ContinuousMap.ext fun y => funext fun i => by
      simp [H, boxHomotopy]
    have h1 : H.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (1 : ℝ))) =
        boxEmbedding l u := ContinuousMap.ext fun y => funext fun i => by
      simp [H, boxHomotopy, boxEmbedding]
    have hb := congrArg (pushChain H (M + 1))
      (singularBoundary_prismChain 1 (cubeChain (M + 1)))
    rw [pushChain_singularBoundary, map_sub, map_sub, ← pushChain_comp, ← pushChain_comp, h0, h1,
      pushChain_id] at hb
    refine ⟨-pushChain H (M + 1 + 1) (prismChain _ 1 (M + 1) (cubeChain (M + 1))), ?_⟩
    rw [map_neg, hb, show ∀ a b c : singularChains (Fin (M + 1) → ℝ) (M + 1),
      a - b - -(b - a - c) = -c from fun a b c => by abel, neg_mem_iff]
    refine pushChain_mem_chainsWithin H
      (A := {y | ∃ i, y i = 0 ∨ y i = 1} ×ˢ Icc (0 : ℝ) 1) ?_
      (prismChain_one_mem_chainsWithin ?_)
    · rintro ⟨y, s⟩ ⟨⟨i, hi⟩, hs0, hs1⟩ (e : _ ∈ A)
      obtain ⟨h, h'⟩ := hA _ e i
      simp only [H, boxHomotopy, ContinuousMap.coe_mk] at h h'
      dsimp only at hi hs0 hs1
      rcases hi with hi | hi <;> rw [hi] at h h'
      · nlinarith [hl i]
      · nlinarith [hu i]
    · rw [singularBoundary_cubeChain]
      refine sum_mem fun i _ => zsmul_mem (sub_mem ?_ ?_) _
      · exact pushChain_mem (facetMap M i 1)
          (fun x => Set.mem_ofPred_eq ▸ ⟨i, .inr (facetMap_apply_same M i 1 x)⟩) (cubeChain M)
      · exact pushChain_mem (facetMap M i 0)
          (fun x => Set.mem_ofPred_eq ▸ ⟨i, .inl (facetMap_apply_same M i 0 x)⟩) (cubeChain M)

/-- Shrinking the unit cube onto a sub-box keeps the boundary away from the centre of the box. -/
theorem isNullAway_cubeChain_sub_boxEmbedding {l u : Fin N → ℝ} (hl : ∀ i, 0 ≤ l i)
    (hlu : ∀ i, l i < u i) (hu : ∀ i, u i ≤ 1) :
    IsNullAway {boxEmbedding l u (cubeCenter N)}
      (cubeChain N - pushChain (boxEmbedding l u) N (cubeChain N)) :=
  isNullAway_cubeChain_sub_boxEmbedding_of_subset hl hu fun a (ha : a = _) i => by
    subst ha
    have := hlu i
    constructor <;> simp only [boxEmbedding_apply, cubeCenter] <;> linarith

/-- Away from the centres of finitely many sub-boxes, no centre in another box, the fundamental
chain is the sum of the chains of the boxes. -/
theorem isNullAway_cubeChain_sub_sum {ι : Type} [Fintype ι] {l u : ι → Fin N → ℝ}
    (hl : ∀ a i, 0 ≤ l a i) (hlu : ∀ a i, l a i < u a i) (hu : ∀ a i, u a i ≤ 1)
    (hsep : ∀ a b, a ≠ b → ∀ y ∈ Icc (0 : Fin N → ℝ) 1,
      boxEmbedding (l b) (u b) y ≠ boxEmbedding (l a) (u a) (cubeCenter N)) :
    IsNullAway (range fun a => boxEmbedding (l a) (u a) (cubeCenter N))
      (cubeChain N - ∑ a, pushChain (boxEmbedding (l a) (u a)) N (cubeChain N)) := by
  classical
  refine IsNullAway.of_finite (finite_range _) ?_
  rintro _ ⟨a, rfl⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← sub_sub]
  refine (isNullAway_cubeChain_sub_boxEmbedding (hl a) (hlu a) (hu a)).sub
    (isNullAway_of_mem (sum_mem fun b hb => ?_))
  exact pushChain_mem_chainsWithin (boxEmbedding (l b) (u b)) (A := Icc 0 1)
    (B := {boxEmbedding (l a) (u a) (cubeCenter N)}ᶜ)
    (fun y hy e => hsep a b (Finset.ne_of_mem_erase hb).symm y hy e)
    (cubeChain_mem_chainsWithin N)

end Canon

end
