import Canon.AlgebraicTopology.IntersectionHomology.Basic
import Canon.AlgebraicTopology.IntersectionHomology.Basic.Sanity

open scoped Manifold ContDiff

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.IntersectionHomology.Basic

/-- The filtration `X_0 = {0} ⊆ X_1 = ℝ¹` of the line. -/
def markedLineSkeleton : ℕ → Set (EuclideanSpace ℝ (Fin 1)) :=
  fun i => if i < 1 then {0} else Set.univ

theorem filtrationStratum_markedLineSkeleton (k : ℕ) :
    Set.filtrationStratum markedLineSkeleton k =
      if k = 1 then Set.univ \ {0} else if k = 0 then {0} else ∅ := by
  rcases k with _ | _ | k
  · simp [Set.filtrationStratum, markedLineSkeleton]
  · simp [Set.filtrationStratum, markedLineSkeleton]
  · simp [Set.filtrationStratum, markedLineSkeleton]

/-- Charts on the strata of the marked line: the open-subset charts on `ℝ¹ ∖ {0}`, the point chart
on `{0}`, the empty atlas in the other dimensions. -/
def markedLineAtlas (k : ℕ) :
    Σ' c : ChartedSpace (EuclideanSpace ℝ (Fin k)) (Set.filtrationStratum markedLineSkeleton k),
      (letI := c; IsManifold (𝓡 k) ∞ (Set.filtrationStratum markedLineSkeleton k)) :=
  Pseudomanifold.Sanity.stratumAtlas (n := 1) _ k
    (fun h => by
      subst h
      rw [filtrationStratum_markedLineSkeleton, if_pos rfl]
      exact isOpen_univ.sdiff isClosed_singleton)
    (fun h h0 => by
      subst h0
      rw [filtrationStratum_markedLineSkeleton, if_neg h, if_pos rfl]
      exact Set.subsingleton_singleton)
    (fun h h0 => by rw [filtrationStratum_markedLineSkeleton, if_neg h, if_neg h0])

/-- The line `ℝ¹` with a marked point, `X_0 = {0} ⊆ X_1 = ℝ¹`, as a `1`-dimensional
stratified space: the `0`-stratum is the point `{0}` and the `1`-stratum is `ℝ¹ ∖ {0}`, each with
its smooth structure (the stratified `1`-manifolds with marked points of Schommer-Pries §1.4). -/
def markedLine : StratifiedSpace (EuclideanSpace ℝ (Fin 1)) 1 where
  skeleton := markedLineSkeleton
  isClosed_skeleton i := by
    unfold markedLineSkeleton
    split_ifs
    · exact isClosed_singleton
    · exact isClosed_univ
  monotone_skeleton i j hij := by
    unfold markedLineSkeleton
    split_ifs <;> first | omega | simp
  skeleton_dim := by simp [markedLineSkeleton]
  chartedSpace k := (markedLineAtlas k).1
  isManifold k := (markedLineAtlas k).2

/-- The marked line has both strata nonempty: `0` lies in the `0`-stratum, `1` in the top one. -/
theorem markedLine_strata_nonempty :
    (Set.filtrationStratum markedLine.skeleton 0).Nonempty ∧
      (Set.filtrationStratum markedLine.skeleton 1).Nonempty := by
  refine ⟨⟨0, ?_⟩, ⟨EuclideanSpace.single 0 1, ?_⟩⟩
  · show (0 : EuclideanSpace ℝ (Fin 1)) ∈ Set.filtrationStratum markedLineSkeleton 0
    rw [filtrationStratum_markedLineSkeleton]
    simp
  · show _ ∈ Set.filtrationStratum markedLineSkeleton 1
    rw [filtrationStratum_markedLineSkeleton, if_pos rfl]
    refine ⟨trivial, fun h => ?_⟩
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) (Set.mem_singleton_iff.1 h)
    simp at this

/-- `ℝ⁴` with the origin as its point stratum (`X_0 = ⋯ = X_3 = {0}`, `X_4 = ℝ⁴`), a
`4`-pseudomanifold; the link of the origin is the sphere `S³` with its one-stratum filtration,
the open unit ball being the open cone `c°(S³)` (Goresky–MacPherson §1.1). -/
def conePseudomanifold : Pseudomanifold (EuclideanSpace ℝ (Fin 4)) 4 :=
  Pseudomanifold.Sanity.cone 2

/-- The singular stratum of `conePseudomanifold` is the origin. -/
theorem conePseudomanifold_skeleton_of_lt (i : ℕ) (h : i < 4) :
    conePseudomanifold.skeleton i = {0} :=
  Pseudomanifold.Sanity.cone_skeleton_of_lt 2 i h

/-- The lower middle perversity `m(k) = ⌊(k - 2)/2⌋` in dimension `n`. -/
def lowerMiddlePerversityOf (n : ℕ) : Perversity n where
  toFun k := (k.1 - 2) / 2
  map_two _ := by simp
  map_succ i h _ := by
    show (i + 1 - 2) / 2 = (i - 2) / 2 ∨ (i + 1 - 2) / 2 = (i - 2) / 2 + 1
    omega

/-- The Goresky–MacPherson lower middle perversity `m(k) = ⌊(k - 2)/2⌋` in dimension `4`:
`m(2) = m(3) = 0`, `m(4) = 1`. -/
def lowerMiddlePerversity : Perversity 4 := lowerMiddlePerversityOf 4

theorem lowerMiddlePerversity_four : lowerMiddlePerversity ⟨4, by norm_num, le_rfl⟩ = 1 := by
  show ((4 : ℕ) - 2) / 2 = 1
  norm_num

/-- The lower middle perversity in dimension `4` is neither the zero nor the top perversity. -/
theorem lowerMiddlePerversity_ne :
    lowerMiddlePerversity ≠ Pseudomanifold.Sanity.zeroPerversity 4 ∧
      lowerMiddlePerversity ≠ Pseudomanifold.Sanity.topPerversity 4 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := congrArg (fun p : Perversity 4 => p.toFun ⟨4, by norm_num, le_rfl⟩) h
    have h1 : ((4 : ℕ) - 2) / 2 = 0 := h'
    norm_num at h1
  · have h' := congrArg (fun p : Perversity 4 => p.toFun ⟨4, by norm_num, le_rfl⟩) h
    have h1 : ((4 : ℕ) - 2) / 2 = 4 - 2 := h'
    norm_num at h1

end QT.Witnesses.AlgebraicTopology.IntersectionHomology.Basic

