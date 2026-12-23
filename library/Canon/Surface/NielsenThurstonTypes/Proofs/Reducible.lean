/-
Invariant subgraphs of representatives.
-/
import Canon.Lemmas.Surface.FatGraph.InvariantSubgraph
import Canon.Surface.NielsenThurstonTypes.Proofs.Reducible.Subgraph

/-!
# Invariant subgraphs

* `Surface.FatGraph.Represents.isReducibleClass_or_isCollapsible`: a proper invariant subgraph of
  a representative makes the class reducible or is collapsible.
* `Surface.FatGraph.Represents.isReducibleClass_or_collapse`: if it is maximal, every edge outside
  it moreover keeps an edge outside it in its image.
-/

noncomputable section

open Set Function Topology
open scoped Manifold

namespace Surface

namespace FatGraph

variable {G : FatGraph}

/-- In a graph without unmarked ends no dart of the blown up graph is alone at its vertex. -/
theorem blowUp_σ_ne_self (h : ∀ d ∉ G.marked, G.σ d ≠ d) : ∀ x, G.blowUp.σ x ≠ x := by
  rintro (d | ⟨d, b⟩)
  · by_cases hd : d ∈ G.marked
    · rw [G.blowUp_σ_inl hd]
      exact fun e => Sum.inr_ne_inl e
    · have e : G.blowUp.σ (.inl d) = .inl (G.σ d) := dif_neg hd
      rw [e]
      exact fun he => h d hd (Sum.inl.inj he)
  · cases b
    · exact fun e => Sum.inl_ne_inr e
    · exact fun e => Bool.noConfusion (congrArg Prod.snd (Sum.inr.inj e) : false = true)

/-- The loop of the image of a closed path is freely homotopic to the image of its loop. -/
theorem loopHomotopic_walkLoop_wordImage {Z : Type*} [TopologicalSpace Z] {X Y : FatGraph}
    {gb : WalkMap X Y} {F : C(X.Space, Y.Space)} (hF : gb.IsSpaceMap F) {Θ : C(Y.Space, Z)}
    {P : C(X.Space, Z)} (h : (Θ.comp F).Homotopic P) {u : X.Dart} {l : List X.Dart}
    (hl : X.IsWalk u l u) :
    LoopHomotopic (fun t => P (X.pathPoint u l (l.length * Int.fract t)))
      (fun t => Θ (Y.pathPoint (gb.base u) (gb.wordImage l)
        ((gb.wordImage l).length * Int.fract t))) := by
  obtain ⟨K⟩ := h
  obtain ⟨ρ, hρc, -, hρ0, hρend, hρ⟩ := WalkMap.exists_speed hF hl
  set W := gb.wordImage l with hW
  have hWw := gb.isWalk_wordImage hl
  let c : ℝ → unitInterval := projIcc 0 1 zero_le_one
  refine LoopHomotopic.trans
    (γ' := fun t => Θ (F (X.pathPoint u l (l.length * Int.fract t))))
    ⟨fun q => K (c (1 - q.1), X.pathPoint u l (l.length * Int.fract q.2)), ?_, fun t => ?_,
      fun t => ?_, fun s t => by simp [Int.fract_add_one]⟩
    ⟨fun q => Θ (Y.pathPoint (gb.base u) W
      ((1 - q.1) * ρ (l.length * Int.fract q.2) + q.1 * (W.length * Int.fract q.2))), ?_,
      fun t => ?_, fun t => by simp, fun s t => by simp [Int.fract_add_one]⟩
  · refine ContinuousOn.comp_fract' (f := fun s t : ℝ => K (c (1 - s),
      X.pathPoint u l (l.length * t))) (K.continuous.comp
        ((continuous_projIcc.comp (continuous_const.sub continuous_fst)).prodMk
          ((continuous_pathPoint hl).comp (continuous_const.mul continuous_snd)))).continuousOn
      fun s => ?_
    simp only [mul_zero, mul_one, hl.pathPoint_of_le le_rfl, hl.pathPoint_of_ge le_rfl]
  · simp [c, Set.projIcc_right]
  · simp [c, Set.projIcc_left]
  · refine ContinuousOn.comp_fract' (f := fun s t : ℝ => Θ (Y.pathPoint (gb.base u) W
      ((1 - s) * ρ (l.length * t) + s * (W.length * t)))) ?_ fun s => ?_
    · exact (Θ.continuous.comp ((continuous_pathPoint hWw).comp
        (((continuous_const.sub continuous_fst).mul (hρc.comp
          (continuous_const.mul continuous_snd))).add (continuous_fst.mul
            (continuous_const.mul continuous_snd))))).continuousOn
    · simp only [mul_zero, mul_one, hρ0, hρend, add_zero]
      rw [← add_mul, sub_add_cancel, one_mul, hWw.pathPoint_of_le le_rfl,
        hWw.pathPoint_of_ge le_rfl]
  · simp only [sub_zero, one_mul, zero_mul, add_zero]
    rw [hρ _ (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg t))]

variable {S Sbar : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] [TopologicalSpace Sbar] {ι : S → Sbar} {γ n : ℕ}
  {o : Manifold.Orientation (𝓡 2) S} {f : HomeoMod o (∅ : Set S)} {g : FatMap G G}
  {A : Set G.Dart}

/-- **Invariant subgraphs.**  A proper invariant subgraph of a representative of a mapping class
makes the class reducible or is collapsible. -/
theorem Represents.isReducibleClass_or_isCollapsible (hS : IsPuncturedSurface ι γ n)
    (hg : Represents g f) (hleaf : ∀ d ∉ G.marked, G.σ d ≠ d) (hA : G.IsSubgraph A)
    (hinv : g.IsInvariant A) (hA' : A ≠ univ) :
    IsReducibleClass f ∨ G.IsCollapsible A := by
  obtain ⟨θ, φ, gb, F, rfl, hw, -, hF, hh⟩ := hg
  refine (isReducibleClass_or_forall_isCircleDart hS θ (blowUp_σ_ne_self hleaf)
    (isSubgraph_subBlowUp hA) (fun e => hA' (eq_univ_of_forall fun d => ?_)) φ
    fun u l hl hlA => ?_).imp id (isCollapsible_of_circles hA hleaf)
  · exact (e.symm ▸ mem_univ _ : (.inl d : G.blowUp.Dart) ∈ G.subBlowUp A)
  refine ⟨gb.base u, gb.wordImage l, gb.isWalk_wordImage hl, fun z hz => ?_, ?_⟩
  · obtain ⟨x, hx, hz⟩ := List.mem_flatMap.1 hz
    exact g.mem_subBlowUp_of_mem_blowUpWord hA hinv (hlA x hx) (hw ▸ hz)
  · exact loopHomotopic_walkLoop_wordImage hF hh hl

/-- **Maximal invariant subgraphs.**  A maximal proper invariant subgraph of a representative
makes the class reducible, or is collapsible and every edge outside it keeps such an edge in its
image. -/
theorem Represents.isReducibleClass_or_collapse (hS : IsPuncturedSurface ι γ n)
    (hg : Represents g f) (hG : G.IsNormal) (hA : G.IsSubgraph A) (hinv : g.IsInvariant A)
    (hA' : A ≠ univ)
    (hmax : ∀ B, G.IsSubgraph B → g.IsInvariant B → A ⊆ B → B = A ∨ B = univ) :
    IsReducibleClass f ∨ (G.IsCollapsible A ∧ ∀ d ∉ A, ∃ e ∈ g.word d, e ∉ A) := by
  have hleaf : ∀ d ∉ G.marked, G.σ d ≠ d := fun d hd e => hG d hd (by rw [e, e])
  refine (hg.isReducibleClass_or_isCollapsible hS hleaf hA hinv hA').imp id
    fun hc => ⟨hc, ?_⟩
  set B : Set G.Dart := {d | ∀ e ∈ g.word d, e ∈ A} with hB
  have hAB : A ⊆ B := fun d hd => hinv d hd
  have hBsub : G.IsSubgraph B := fun d hd e he => by
    rw [g.word_τ, revWalk] at he
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
    exact hA y (hd y (List.mem_reverse.1 hy))
  rcases hmax B hBsub (fun d hd e he => hAB (hd e he)) hAB with h | h
  · intro d hd
    by_contra hcon
    push Not at hcon
    exact hd (h ▸ (hcon : d ∈ B))
  · obtain ⟨d, e, he, heA⟩ := hg.exists_notMem_word (blowUp_σ_ne_self hleaf) hA hA'
    exact absurd ((h.symm ▸ mem_univ d : d ∈ B) e he) heA

end FatGraph

end Surface

end
