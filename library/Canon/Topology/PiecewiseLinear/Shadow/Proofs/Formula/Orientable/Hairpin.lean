/-
A graph in the cube with a short piece bent into a loop over everything.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.GraphSpike
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.CubeMotion

/-!
# Hairpins

The short edge at the top of a spiked graph is bent, corner by corner, into a loop that rises over
everything else.  Each bend sweeps the triangle of the first foot and two corners of the loop, which
meets the rest of the graph in the ends of the bent edge only.

## Main results

* `HandleCalculus.Shadow.exists_looped_graph`: the loop.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex
open Canon (IsPiecewiseAffineOn)

namespace HandleCalculus.Shadow

/-- The points of a triangle in barycentric form. -/
theorem exists_eq_of_mem_convexHull_triple {x y c z : Fin 3 → ℝ}
    (hz : z ∈ convexHull ℝ {x, y, c}) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ 1 ∧ z = x + α • (y - x) + β • (c - x) := by
  refine convexHull_min (t := {z | ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ 1 ∧
    z = x + α • (y - x) + β • (c - x)}) ?_ ?_ hz
  · rintro w (rfl | rfl | rfl)
    · exact ⟨0, 0, le_rfl, le_rfl, by norm_num, by module⟩
    · exact ⟨1, 0, zero_le_one, le_rfl, by norm_num, by module⟩
    · exact ⟨0, 1, le_rfl, zero_le_one, by norm_num, by module⟩
  · rintro w ⟨α, β, hα, hβ, hαβ, rfl⟩ w' ⟨α', β', hα', hβ', hαβ', rfl⟩ r r' hr hr' hrr
    obtain rfl : r = 1 - r' := by linarith
    exact ⟨(1 - r') * α + r' * α', (1 - r') * β + r' * β', by positivity, by positivity,
      by nlinarith, by module⟩

/-- The loop lies in the open cube. -/
theorem norm_loopVertex_lt_one (i : Fin 7) : ‖loopVertex i‖ < 1 :=
  norm_lt_one_iff.2 fun j => by
    fin_cases i <;> fin_cases j <;> simp [loopVertex, abs_lt] <;> norm_num

/-- Two neighbouring corners span a triangle with the first foot. -/
theorem linearIndependent_loopVertex {i : Fin 6} (hi : i ≠ 0) :
    LinearIndependent ℝ
      ![loopVertex i.succ - loopVertex 0, loopVertex i.castSucc - loopVertex 0] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  have e2 := congrFun e 2
  fin_cases i
  · exact absurd rfl hi
  all_goals
    simp [loopVertex] at e0 e1 e2
    constructor <;> linarith

/-- The triangle of the first foot and two neighbouring corners meets a later piece of the loop in
its last corner only. -/
theorem segment_inter_triangle_subset {i j : Fin 6} (hi : i ≠ 0) (hij : i < j) :
    segment ℝ (loopVertex j.castSucc) (loopVertex j.succ) ∩
      convexHull ℝ {loopVertex 0, loopVertex i.succ, loopVertex i.castSucc} ⊆
      {loopVertex i.succ} := by
  rintro z ⟨hz, hz'⟩
  obtain ⟨α, β, hα, hβ, hαβ, e⟩ := exists_eq_of_mem_convexHull_triple hz'
  rw [segment_eq_image'] at hz
  obtain ⟨r, ⟨hr, hr1⟩, rfl⟩ := hz
  dsimp only at e ⊢
  suffices α = 1 ∧ β = 0 by
    rw [mem_singleton_iff, e, this.1, this.2]
    module
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  have e2 := congrFun e 2
  fin_cases i <;> fin_cases j <;> simp at hi hij
  all_goals
    simp [loopVertex] at e0 e1 e2
    constructor <;> linarith

/-- The triangle of the first foot and two neighbouring corners is at least as high as the feet,
and reaches the second foot only if that is its last corner. -/
theorem le_and_eq_of_mem_triangle {i : Fin 6} (hi : i ≠ 0) {z : Fin 3 → ℝ}
    (hz : z ∈ convexHull ℝ {loopVertex 0, loopVertex i.succ, loopVertex i.castSucc}) :
    1 / 10 ≤ z 2 ∧ (z = loopVertex 6 → loopVertex i.succ = z) := by
  obtain ⟨α, β, hα, hβ, -, rfl⟩ := exists_eq_of_mem_convexHull_triple hz
  refine ⟨?_, fun e => ?_⟩
  · fin_cases i <;> simp at hi <;> simp [loopVertex] <;> linarith
  · have e0 := congrFun e 0
    have e2 := congrFun e 2
    fin_cases i <;> simp at hi
    all_goals first
      | exact e.symm
      | (exfalso; simp [loopVertex] at e0 e2; linarith)

/-- The graph `T`, moved by `H`, has the edge from the first foot to the corner `k` and the loop
after it along the arc `a`; its other edges are below the loop. -/
structure IsPartLoop (Γ : Set (Fin 3 → ℝ)) (a : Set (Fin 3 → ℝ) × ((Fin 3 → ℝ) → ℝ))
    (H : (Fin 3 → ℝ) ≃ (Fin 3 → ℝ)) (T : SimplicialComplex ℝ (Fin 3 → ℝ)) (k : Fin 7) :
    Prop where
  /-- The graph is moved in the cube. -/
  isMovedGraph : IsMovedGraph Γ H T
  /-- There is an edge from the first foot to the corner. -/
  mem_faces : {loopVertex 0, loopVertex k} ∈ T.faces
  /-- It runs along the arc. -/
  isArcEdge : IsArcEdge a H (loopVertex 0) (loopVertex k)
  /-- So does the loop after the corner. -/
  edge : ∀ j : Fin 6, k ≤ j.castSucc → {loopVertex j.castSucc, loopVertex j.succ} ∈ T.faces ∧
    IsArcEdge a H (loopVertex j.castSucc) (loopVertex j.succ)
  /-- The other edges are below the loop. -/
  eq_or_isBelowLoop : ∀ s ∈ T.faces, s.card = 2 → s = {loopVertex 0, loopVertex k} ∨
    (∃ j : Fin 6, k ≤ j.castSucc ∧ s = {loopVertex j.castSucc, loopVertex j.succ}) ∨ IsBelowLoop s

variable {Γ : Set (Fin 3 → ℝ)} {a : Set (Fin 3 → ℝ) × ((Fin 3 → ℝ) → ℝ)}
  {H : (Fin 3 → ℝ) ≃ (Fin 3 → ℝ)} {T : SimplicialComplex ℝ (Fin 3 → ℝ)}

/-- An edge below the loop meets the height of the feet at the feet only. -/
theorem eq_or_eq_of_isBelowLoop {s : Finset (Fin 3 → ℝ)} (hs2 : s.card = 2) (hb : IsBelowLoop s)
    {z : Fin 3 → ℝ} (hz : z ∈ convexHull ℝ (s : Set (Fin 3 → ℝ))) (hz2 : 1 / 10 ≤ z 2) :
    z = loopVertex 0 ∨ z = loopVertex 6 := by
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 hs2
  obtain ⟨hne, hv⟩ := hb
  have h0 : loopVertex 0 2 = 1 / 10 := by simp [loopVertex]
  have h6 : loopVertex 6 2 = 1 / 10 := by simp [loopVertex]
  have hle : ∀ v ∈ ({p, q} : Finset (Fin 3 → ℝ)), v 2 ≤ 1 / 10 := fun v hv' => by
    rcases (hv v hv').2.2 with h | rfl | rfl <;> linarith
  have hlow : p 2 < 1 / 10 ∨ q 2 < 1 / 10 := by
    rcases (hv p (by simp)).2.2 with h | rfl | rfl
    · exact Or.inl h
    all_goals
      rcases (hv q (by simp)).2.2 with h | rfl | rfl
      · exact Or.inr h
    exacts [absurd rfl hpq, absurd rfl hne, absurd (Finset.pair_comm _ _) hne, absurd rfl hpq]
  rw [Finset.coe_pair, convexHull_pair, segment_eq_image'] at hz
  obtain ⟨r, ⟨hr, hr1⟩, rfl⟩ := hz
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hz2 ⊢
  have hp := hle p (by simp)
  have hq := hle q (by simp)
  rcases hlow with h | h
  · obtain rfl : r = 1 := by nlinarith
    rw [one_smul, add_sub_cancel]
    exact (hv q (by simp)).2.2.resolve_left (by linarith)
  · obtain rfl : r = 0 := by nlinarith
    rw [zero_smul, add_zero]
    exact (hv p (by simp)).2.2.resolve_left (by linarith)

/-- The edge to a corner is bent at the corner before it. -/
theorem IsPartLoop.exists_castSucc {i : Fin 6} (h : IsPartLoop Γ a H T i.succ) (hi : i ≠ 0)
    (hcont : ContinuousOn a.2 a.1) (hinj : InjOn a.2 a.1) :
    ∃ H' T', IsPartLoop Γ a H' T' i.castSucc := by
  classical
  have hne : ∀ j : Fin 6, i < j →
      ({loopVertex j.castSucc, loopVertex j.succ} : Finset (Fin 3 → ℝ)) ≠
        {loopVertex 0, loopVertex i.succ} := fun j hj e => by
    have := e.symm.subset (Finset.mem_insert_self _ _)
    simp only [Finset.mem_insert, Finset.mem_singleton, loopVertex_injective.eq_iff] at this
    rcases this with this | this
    · exact absurd hj (by simp [Fin.castSucc_eq_zero_iff.1 this.symm])
    · exact absurd this.symm (Fin.succ_ne_zero j)
  have hlt : ∀ j : Fin 6, i.succ ≤ j.castSucc ↔ i < j := fun j => by
    rw [Fin.le_def, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
    omega
  have hmeet : ∀ s ∈ T.faces, s.card = 2 → s ≠ {loopVertex 0, loopVertex i.succ} →
      convexHull ℝ (s : Set (Fin 3 → ℝ)) ∩
        convexHull ℝ {loopVertex 0, loopVertex i.succ, loopVertex i.castSucc} ⊆
        {loopVertex 0, loopVertex i.succ} := by
    rintro s hs hs2 hne' z ⟨hzs, hz⟩
    rcases h.eq_or_isBelowLoop s hs hs2 with e | ⟨j, hj, rfl⟩ | hb
    · exact absurd e hne'
    · rw [Finset.coe_pair, convexHull_pair] at hzs
      exact Or.inr (segment_inter_triangle_subset hi ((hlt j).1 hj) ⟨hzs, hz⟩)
    · rcases eq_or_eq_of_isBelowLoop hs2 hb hzs (le_and_eq_of_mem_triangle hi hz).1 with e | e
      · exact Or.inl e
      · exact Or.inr ((le_and_eq_of_mem_triangle hi hz).2 e).symm
  obtain ⟨H', T', hT', hf, hd₁, hd₂, hkeep⟩ := h.isMovedGraph.bend hcont hinj h.mem_faces
    h.isArcEdge (linearIndependent_loopVertex hi) (norm_loopVertex_lt_one _)
    (norm_loopVertex_lt_one _) (norm_loopVertex_lt_one _) hmeet
  have hcard : ∀ j k : Fin 7, j ≠ k →
      ({loopVertex j, loopVertex k} : Finset (Fin 3 → ℝ)).card = 2 := fun j k hjk =>
    Finset.card_pair (loopVertex_injective.ne hjk)
  refine ⟨H', T', hT', (hf _ (hcard _ _ ?_)).2 (Or.inr (Or.inl rfl)), hd₁, fun j hj => ?_,
    fun s hs hs2 => ?_⟩
  · exact fun e => hi (Fin.castSucc_eq_zero_iff.1 e.symm)
  · rcases (Fin.castSucc_le_castSucc_iff.1 hj).eq_or_lt with rfl | hij
    · exact ⟨(hf _ (hcard _ _ (Fin.castSucc_lt_succ (i := i)).ne)).2 (Or.inr (Or.inr rfl)), hd₂⟩
    · obtain ⟨he, hd⟩ := h.edge j ((hlt j).2 hij)
      exact ⟨(hf _ (hcard _ _ (Fin.castSucc_lt_succ (i := j)).ne)).2 (Or.inl ⟨he, hne j hij⟩),
        hkeep _ _ he (loopVertex_injective.ne (Fin.castSucc_lt_succ (i := j)).ne) (hne j hij) hd⟩
  · rcases (hf s hs2).1 hs with ⟨hs, hne'⟩ | rfl | rfl
    · rcases h.eq_or_isBelowLoop s hs hs2 with e | ⟨j, hj, e⟩ | hb
      · exact absurd e hne'
      · exact Or.inr (Or.inl ⟨j, Fin.castSucc_le_castSucc_iff.2 ((hlt j).1 hj).le, e⟩)
      · exact Or.inr (Or.inr hb)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨i, le_rfl, rfl⟩)

/-- A graph in the open cube, cut into directed arcs, is moved by a homeomorphism of the cube so
that a piece of one arc runs along the loop and the rest lies over a small square. -/
theorem exists_looped_graph {T : SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hT : T.faces.Finite) (hne : T.space.Nonempty) (hdim : ∀ s ∈ T.faces, s.card ≤ 2)
    (hval : ∀ x, {x} ∈ T.faces → 2 ≤ {s ∈ T.faces | s.card = 2 ∧ x ∈ s}.ncard ∧
      {s ∈ T.faces | s.card = 2 ∧ x ∈ s}.ncard ≤ 3)
    (hcube : ∀ x ∈ T.space, ∀ i, |x i| < 1)
    {𝒜 : Finset (Set (Fin 3 → ℝ) × ((Fin 3 → ℝ) → ℝ))} (h𝒜 : IsFlow T.space ∅ 0 𝒜) :
    ∃ (H : (Fin 3 → ℝ) ≃ (Fin 3 → ℝ)) (T' : SimplicialComplex ℝ (Fin 3 → ℝ)) (a : _),
      a ∈ 𝒜 ∧ IsPiecewiseAffineOn H univ ∧ IsPiecewiseAffineOn H.symm univ ∧
      (∀ x, H x ∈ Icc (-1 : Fin 3 → ℝ) 1 ↔ x ∈ Icc (-1 : Fin 3 → ℝ) 1) ∧
      (∀ x, (∀ i, |H x i| < 1) ↔ ∀ i, |x i| < 1) ∧
      T'.faces.Finite ∧ T'.space = H '' T.space ∧ (∀ s ∈ T'.faces, s.card ≤ 2) ∧
      (∀ x, {x} ∈ T'.faces → 2 ≤ {s ∈ T'.faces | s.card = 2 ∧ x ∈ s}.ncard ∧
        {s ∈ T'.faces | s.card = 2 ∧ x ∈ s}.ncard ≤ 3) ∧
      (∀ k : Fin 6, ({loopVertex k.castSucc, loopVertex k.succ} : Finset _) ∈ T'.faces ∧
        segment ℝ (loopVertex k.castSucc) (loopVertex k.succ) ⊆ H '' a.1 ∧
        a.2 (H.symm (loopVertex k.castSucc)) < a.2 (H.symm (loopVertex k.succ))) ∧
      ∀ s ∈ T'.faces, s.card = 2 →
        (∃ k : Fin 6, s = {loopVertex k.castSucc, loopVertex k.succ}) ∨
          ∀ v ∈ s, |v 0| < 1 / 20 ∧ |v 1| < 1 / 20 := by
  classical
  obtain ⟨H₆, T₆, a, ha, hT₆, he₆, hd₆, hb₆⟩ :=
    exists_spiked_graph ⟨hT, hdim, hval⟩ hne hcube h𝒜
  have hcont := h𝒜.continuous a ha
  have hinj := h𝒜.injective a ha
  have h₆ : IsPartLoop T.space a H₆ T₆ (5 : Fin 6).succ :=
    ⟨hT₆, he₆, hd₆,
      fun j hj => absurd (lt_of_lt_of_le (Fin.castSucc_lt_last j) hj) (lt_irrefl _),
      fun s hs hs2 => (em (s = {loopVertex 0, loopVertex 6})).imp id
        fun hne => Or.inr (hb₆ s hs hs2 hne)⟩
  obtain ⟨H₅, T₅, h₅⟩ := h₆.exists_castSucc (by decide) hcont hinj
  obtain ⟨H₄, T₄, h₄⟩ :=
    IsPartLoop.exists_castSucc (i := 4) h₅ (by decide) hcont hinj
  obtain ⟨H₃, T₃, h₃⟩ :=
    IsPartLoop.exists_castSucc (i := 3) h₄ (by decide) hcont hinj
  obtain ⟨H₂, T₂, h₂⟩ :=
    IsPartLoop.exists_castSucc (i := 2) h₃ (by decide) hcont hinj
  obtain ⟨H, T', h⟩ :=
    IsPartLoop.exists_castSucc (i := 1) h₂ (by decide) hcont hinj
  have hloop : ∀ k : Fin 6, {loopVertex k.castSucc, loopVertex k.succ} ∈ T'.faces ∧
      IsArcEdge a H (loopVertex k.castSucc) (loopVertex k.succ) := fun k => by
    rcases eq_or_ne k 0 with rfl | hk
    · exact ⟨h.mem_faces, h.isArcEdge⟩
    · exact h.edge k (Fin.castSucc_le_castSucc_iff.2 (Fin.one_le_of_ne_zero hk))
  refine ⟨H, T', a, ha, h.isMovedGraph.isPiecewiseAffineOn,
    h.isMovedGraph.isPiecewiseAffineOn_symm, fun x => ?_, fun x => ?_,
    h.isMovedGraph.graph.finite, h.isMovedGraph.space_eq, h.isMovedGraph.graph.card_le,
    h.isMovedGraph.graph.valence, hloop, fun s hs hs2 => ?_⟩
  · simpa [pi_norm_le_iff_of_nonneg, abs_le, Pi.le_def, forall_and, mem_Icc]
      using h.isMovedGraph.norm_le x
  · simpa only [norm_lt_one_iff] using h.isMovedGraph.norm_lt x
  · rcases h.eq_or_isBelowLoop s hs hs2 with e | ⟨j, -, e⟩ | hb
    · exact Or.inl ⟨0, e⟩
    · exact Or.inl ⟨j, e⟩
    · exact Or.inr fun v hv => ⟨(hb.2 v hv).1, (hb.2 v hv).2.1⟩

end HandleCalculus.Shadow
