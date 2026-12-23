import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.ChainBend
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.ChainPicture
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.EmbeddedSquare

/-!
# Removing a chain of two vertices from a straight strand

Two graphs agree outside a segment that is straight in a chart of the surface; on the segment one
has a chain of two vertices and the other a single edge. Bent off the segment by two moves of the
surface they are presented by the picture of a chain and by that of a turn in one disc, so they
have one class in the string-net space when these pictures have one value.
-/

open CategoryTheory MonoidalCategory Set Function Filter Topology

noncomputable section

namespace Canon.StringNet

universe w s v u

variable {ε δ : ℝ} {f : ℝ → ℝ}

variable {S : Type s} [TopologicalSpace S] {o : SurfaceOrientation S} {U : Set S}
  {R : OpenPartialHomeomorph ℂ S} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {B : BoundaryValue S C}

/-- The edge `e` runs straight over `[l, r]` of the frame, towards `r` if `fwd`. -/
def IsStraightPiece (G : GraphData B) (R : OpenPartialHomeomorph ℂ S) (e : Fin G.numEdges)
    (fwd : Bool)
    (l r : ℝ) : Prop :=
  ∃ p : ℝ → ℝ, ContinuousOn p (Icc l r) ∧
    cond fwd (StrictMonoOn p (Icc l r)) (StrictAntiOn p (Icc l r)) ∧
    MapsTo p (Icc l r) (Icc 0 1) ∧
    ∀ x ∈ Icc l r, G.edge e (p x) = R x

/-- The graph has a chain of two vertices on the segment. -/
structure IsChain (G : ColouredGraph o U B) (R : OpenPartialHomeomorph ℂ S)
    (α β : TangleEnd C) (φ : 𝟙_ C ⟶ endsObject id [α, β])
    (ψ : 𝟙_ C ⟶ endsObject id [β.flip, α.flip]) (P Q : Fin G.numVertices)
    (e₁ e₂ e₃ : Fin G.numEdges) : Prop where
  /-- The half-edges of the first vertex. -/
  halfEdges_left : G.halfEdges P = [(e₁, α.2), (e₂, β.2)]
  /-- The half-edges of the second vertex. -/
  halfEdges_right : G.halfEdges Q = [(e₂, !β.2), (e₃, !α.2)]
  /-- The colour of the first edge. -/
  colour₁ : G.colour e₁ = α.1
  /-- The colour of the middle edge. -/
  colour₂ : G.colour e₂ = β.1
  /-- The colour of the last edge. -/
  colour₃ : G.colour e₃ = α.1
  /-- The colour of the first vertex. -/
  colour_left : ∃ he : G.ends P = [α, β],
    G.vertexColour P ≫ eqToHom (congrArg (endsObject id) he) = φ
  /-- The colour of the second vertex. -/
  colour_right : ∃ he : G.ends Q = [β.flip, α.flip],
    G.vertexColour Q ≫ eqToHom (congrArg (endsObject id) he) = ψ
  /-- The first vertex is at `-1/9`. -/
  vertex_left : G.vertex P = R ((-(1 / 9) : ℝ) : ℂ)
  /-- The second vertex is at `7/120`. -/
  vertex_right : G.vertex Q = R ((7 / 120 : ℝ) : ℂ)
  /-- The first edge is straight up to the first vertex. -/
  piece₁ : IsStraightPiece G.toGraphData R e₁ (!α.2) (-(1 / 6)) (-(1 / 9))
  /-- The middle edge is straight. -/
  piece₂ : IsStraightPiece G.toGraphData R e₂ β.2 (-(1 / 9)) (7 / 120)
  /-- The last edge is straight from the second vertex. -/
  piece₃ : IsStraightPiece G.toGraphData R e₃ (!α.2) (7 / 120) (1 / 6)
  /-- No other vertex is on the segment. -/
  vertex_mem : ∀ v, ∀ x ∈ Icc (-(1 / 6) : ℝ) (1 / 6), G.vertex v = R x → v = P ∨ v = Q

/-- In a box around the segment the graph stays on the line. -/
def StaysOnLine (G : GraphData B) (R : OpenPartialHomeomorph ℂ S) (δ : ℝ) : Prop :=
  (∀ e, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, |w.re| ≤ 1 / 5 → |w.im| ≤ δ →
    G.edge e t = R w → w.im = 0) ∧
  ∀ v, ∀ w : ℂ, |w.re| ≤ 1 / 5 → |w.im| ≤ δ → G.vertex v = R w → w.im = 0

variable [T2Space S] {G : ColouredGraph o U B}

/-- An increasing piece at a vertex begins the edge there, a decreasing one ends it. -/
theorem IsStraightPiece.end_left {e : Fin G.numEdges} {fwd : Bool} {l r : ℝ} (hlr : l < r)
    {p : ℝ → ℝ} (hm : cond fwd (StrictMonoOn p (Icc l r)) (StrictAntiOn p (Icc l r)))
    (hp : MapsTo p (Icc l r) (Icc 0 1)) {v : Fin G.numVertices}
    (hv : G.edge e (p l) = G.vertex v) : cond fwd (p l = 0) (p l = 1) := by
  have hl := left_mem_Icc.2 hlr.le
  have hr := right_mem_Icc.2 hlr.le
  have hend : p l = 0 ∨ p l = 1 := by
    by_contra h
    rw [not_or] at h
    exact (G.edge_mem e _ ⟨lt_of_le_of_ne (hp hl).1 (Ne.symm h.1),
      lt_of_le_of_ne (hp hl).2 h.2⟩).2 (Or.inl ⟨v, hv.symm⟩)
  cases fwd
  · have h2 : p r < p l := hm hl hr hlr
    exact hend.resolve_left fun h => by linarith [(hp hr).1]
  · have h2 : p l < p r := hm hl hr hlr
    exact hend.resolve_right fun h => by linarith [(hp hr).2]

/-- An increasing piece at a vertex ends the edge there, a decreasing one begins it. -/
theorem IsStraightPiece.end_right {e : Fin G.numEdges} {fwd : Bool} {l r : ℝ} (hlr : l < r)
    {p : ℝ → ℝ} (hm : cond fwd (StrictMonoOn p (Icc l r)) (StrictAntiOn p (Icc l r)))
    (hp : MapsTo p (Icc l r) (Icc 0 1)) {v : Fin G.numVertices}
    (hv : G.edge e (p r) = G.vertex v) : cond fwd (p r = 1) (p r = 0) := by
  have hl := left_mem_Icc.2 hlr.le
  have hr := right_mem_Icc.2 hlr.le
  have hend : p r = 0 ∨ p r = 1 := by
    by_contra h
    rw [not_or] at h
    exact (G.edge_mem e _ ⟨lt_of_le_of_ne (hp hr).1 (Ne.symm h.1),
      lt_of_le_of_ne (hp hr).2 h.2⟩).2 (Or.inl ⟨v, hv.symm⟩)
  cases fwd
  · have h2 : p r < p l := hm hl hr hlr
    exact hend.resolve_right fun h => by linarith [(hp hl).2]
  · have h2 : p l < p r := hm hl hr hlr
    exact hend.resolve_left fun h => by linarith [(hp hl).1]

/-- The coordinate of a node of the picture is that of the square in the chart. -/
theorem IsChainChart.bend_node {V : Set S} (hR : IsChainChart o V R δ) {z : ℂ}
    (hz : |chainCoord z| ≤ 1 / 6) (hf : f (chainCoord z) = z.im) :
    bendMove R ε f (R (chainCoord z : ℂ)) = R (chainSquare ε z) := by
  rw [hR.bendMove_ofReal hz, hf, chainSquare, max_eq_left (by linarith), add_zero]

/-- A segment of a picture over a straight piece runs along the bent edge. -/
theorem runsAlong_bend (hR : IsChainChart o (U \ range B.point) R δ) (hf : IsMove o U
    (range B.point) (bendMove R ε f))
    {e : Fin G.numEdges} {fwd : Bool} {l r : ℝ}
    {p : ℝ → ℝ} (hpc : ContinuousOn p (Icc l r))
    (hpm : cond fwd (StrictMonoOn p (Icc l r)) (StrictAntiOn p (Icc l r)))
    (hp : MapsTo p (Icc l r) (Icc 0 1))
    (hpe : ∀ x ∈ Icc l r, G.edge e (p x) = R x)
    (hlr : Icc l r ⊆ Icc (-(1 / 6)) (1 / 6)) {q q' : ℂ}
    (hq : StrictMonoOn (fun t => chainCoord (between q q' t)) (Icc 0 1))
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, chainCoord (between q q' t) ∈ Icc l r)
    (hfq : ∀ t ∈ Icc (0 : ℝ) 1, f (chainCoord (between q q' t)) = (between q q' t).im)
    (s : SlicedNet.Segment C) (hc : s.colour = G.colour e)
    (hs : cond fwd (s.start = q ∧ s.finish = q') (s.start = q' ∧ s.finish = q)) :
    (G.mapMove hf).RunsAlong (R ∘ chainSquare ε) s e
      fun t => p (chainCoord (s.path t)) := by
  have hpath : ∀ t, s.path t = between q q' (cond fwd t (1 - t)) := fun t => by
    cases fwd <;> obtain ⟨h1, h2⟩ := hs <;>
      simp [SlicedNet.Segment.path, between, h1, h2, add_comm]
  have hτ : ∀ t ∈ Icc (0 : ℝ) 1, (cond fwd t (1 - t)) ∈ Icc (0 : ℝ) 1 := fun t ht => by
    cases fwd
    · exact ⟨show 0 ≤ 1 - t by linarith [ht.2], show 1 - t ≤ 1 by linarith [ht.1]⟩
    · exact ht
  refine ⟨hc, fun x hx y hy hxy => ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · simp only [hpath]
    cases fwd
    · exact hpm (hmem _ (hτ y hy)) (hmem _ (hτ x hx))
        (hq (hτ y hy) (hτ x hx) (by simpa using hxy))
    · exact hpm (hmem _ (hτ x hx)) (hmem _ (hτ y hy)) (hq (hτ x hx) (hτ y hy) hxy)
  · refine hpc.comp ?_ fun t ht => hpath t ▸ hmem _ (hτ t ht)
    refine continuous_chainCoord.comp_continuousOn ?_
    unfold SlicedNet.Segment.path
    fun_prop
  · exact hp (hpath t ▸ hmem _ (hτ t ht))
  · show bendMove R ε f (G.edge e (p (chainCoord (s.path t)))) = _
    rw [hpath, hpe _ (hmem _ (hτ t ht)), Function.comp_apply,
      hR.bend_node (abs_le.2 (hlr (hmem _ (hτ t ht)))) (hfq _ (hτ t ht))]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A graph point in the box is moved only if it is on the segment. -/
theorem bendMove_eq_self (hR : IsChainChart o (U \ range B.point) R δ) (hε : 0 < ε)
    (hδ : 3 * ε ≤ δ) (hf0 : ∀ x, 1 / 6 ≤ |x| → f x = 0) {z : S}
    (hline : ∀ w : ℂ, |w.re| ≤ 1 / 5 → |w.im| ≤ δ → z = R w → w.im = 0)
    (hz : z ∉ (fun x : ℝ => R x) '' Icc (-(1 / 6)) (1 / 6)) :
    bendMove R ε f z = z := by
  by_cases hb : z ∈ R '' chainBox δ
  · obtain ⟨w, hw, rfl⟩ := hb
    obtain ⟨hr, hi⟩ := mem_chainBox.1 hw
    have him := hline w hr hi rfl
    have hx : 1 / 6 ≤ |w.re| := le_of_lt (not_le.1 fun h => hz
      ⟨w.re, abs_le.1 h, congrArg R (Complex.ext rfl (by simp [him]))⟩)
    rw [bendMove_apply (hR.subset_source hw), bend_eq_self hε hf0 (.inl hx)]
  · exact bendMove_of_notMem hε (by linarith) hf0 hb

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A point of the bent graph is in the disc only over the segment. -/
theorem exists_of_mem_square (hR : IsChainChart o (U \ range B.point) R δ) (hε : 0 < ε)
    (hδ : 3 * ε ≤ δ) (hf0 : ∀ x, 1 / 6 ≤ |x| → f x = 0) {z : S}
    (hline : ∀ w : ℂ, |w.re| ≤ 1 / 5 → |w.im| ≤ δ → z = R w → w.im = 0)
    (hm : bendMove R ε f z ∈ (R ∘ chainSquare ε) '' unitSquare) :
    ∃ x ∈ Icc (-(1 / 6) : ℝ) (1 / 6), z = R x := by
  by_contra h
  rw [bendMove_eq_self hR hε hδ hf0 hline
    (fun ⟨x, hx, e⟩ => h ⟨x, hx, e.symm⟩)] at hm
  obtain ⟨w, hw, rfl⟩ := hm
  obtain ⟨hr, hi⟩ := chainSquare_mem hε hw
  have him := hline _ hr (by rw [abs_of_nonneg hi.1]; linarith [hi.2]) rfl
  exact h ⟨_, abs_le.1 (abs_chainCoord_le_of_im_eq_zero hε hw him).2,
    congrArg R (Complex.ext rfl (by simpa using him))⟩

/-- The coordinate increases with the number of the node. -/
theorem chainCoord_chainNode_mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ 10) :
    chainCoord (chainNode i) ≤ chainCoord (chainNode j) := by
  induction j with
  | zero => rw [Nat.le_zero.1 h]
  | succ j ih =>
    rcases eq_or_lt_of_le h with rfl | h'
    · rfl
    · refine (ih (Nat.lt_succ_iff.1 h') (Nat.le_of_succ_le hj)).trans ?_
      simpa [between] using ((strictMonoOn_chainCoord_chainNode hj)
        (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one).le

/-- The bent chain is presented by the picture of a chain. -/
theorem presents_chain [PivotalCategory C] (hR : IsChainChart o (U \ range B.point) R δ)
    (hε : 0 < ε) (hδ : 3 * ε ≤ δ)
    {α β : TangleEnd C} {φ : 𝟙_ C ⟶ endsObject id [α, β]}
    {ψ : 𝟙_ C ⟶ endsObject id [β.flip, α.flip]} {P Q : Fin G.numVertices}
    {e₁ e₂ e₃ : Fin G.numEdges} (hG : IsChain G R α β φ ψ P Q e₁ e₂ e₃)
    (hf0 : ∀ x, 1 / 6 ≤ |x| → f x = 0) (hA : IsMove o U (range B.point) (bendMove R ε f))
    (hl : StaysOnLine G.toGraphData R δ)
    (hfN : ∀ i < 10, ∀ t ∈ Icc (0 : ℝ) 1, f (chainCoord (between (chainNode i)
      (chainNode (i + 1)) t)) = (between (chainNode i) (chainNode (i + 1)) t).im)
    (hcov : ∀ x ∈ Icc (-(1 / 6) : ℝ) (1 / 6), ∃ i < 10, ∃ t ∈ Icc (0 : ℝ) 1,
      chainCoord (between (chainNode i) (chainNode (i + 1)) t) = x) :
    (G.mapMove hA).Presents (R ∘ chainSquare ε)
      (SlicedNet.chainPicture α β φ ψ) := by
  obtain ⟨c0, c3, c8, c10⟩ := chainCoord_nodes
  obtain ⟨p₁, hp₁c, hp₁m, hp₁, hp₁e⟩ := hG.piece₁
  obtain ⟨p₂, hp₂c, hp₂m, hp₂, hp₂e⟩ := hG.piece₂
  obtain ⟨p₃, hp₃c, hp₃m, hp₃, hp₃e⟩ := hG.piece₃
  have hrange : ∀ {i lo hi : ℕ}, lo ≤ i → i < hi → hi ≤ 10 → ∀ t ∈ Icc (0 : ℝ) 1,
      chainCoord (between (chainNode i) (chainNode (i + 1)) t) ∈
        Icc (chainCoord (chainNode lo)) (chainCoord (chainNode hi)) := by
    intro i lo hi h1 h2 h3 t ht
    have hm := (strictMonoOn_chainCoord_chainNode (h2.trans_le h3)).monotoneOn
    have l0 := hm (left_mem_Icc.2 zero_le_one) ht ht.1
    have l1 := hm ht (right_mem_Icc.2 zero_le_one) ht.2
    simp only [show ∀ p q : ℂ, between p q 0 = p from fun p q => by simp [between],
      show ∀ p q : ℂ, between p q 1 = q from fun p q => by simp [between]] at l0 l1
    exact ⟨(chainCoord_chainNode_mono h1 (by omega)).trans l0,
      l1.trans (chainCoord_chainNode_mono h2 h3)⟩
  have hI : ∀ {l r : ℝ}, -(1 / 6) ≤ l → r ≤ 1 / 6 → Icc l r ⊆ Icc (-(1 / 6)) (1 / 6) :=
    fun h1 h2 => Icc_subset_Icc h1 h2
  have run₁ : ∀ i < 3, (G.mapMove hA).RunsAlong (R ∘ chainSquare ε)
      (SlicedNet.endSegment (chainNode (i + 1)) (chainNode i) α) e₁
      fun t => p₁ (chainCoord
        ((SlicedNet.endSegment (chainNode (i + 1)) (chainNode i) α).path t)) :=
    fun i hi => runsAlong_bend hR hA hp₁c hp₁m hp₁ hp₁e (hI le_rfl (by norm_num))
      (strictMonoOn_chainCoord_chainNode (i := i) (by omega))
      (fun t ht => c0 ▸ c3 ▸ hrange (Nat.zero_le i) hi (by norm_num) t ht)
      (hfN i (by omega)) _ (by cases h : α.2 <;> simp [SlicedNet.endSegment, h, hG.colour₁])
      (by cases h : α.2 <;> simp [SlicedNet.endSegment, h])
  have run₂ : ∀ i, 3 ≤ i → i < 8 → ∀ s : SlicedNet.Segment C, s.colour = β.1 →
      cond β.2 (s.start = chainNode i ∧ s.finish = chainNode (i + 1))
        (s.start = chainNode (i + 1) ∧ s.finish = chainNode i) →
      (G.mapMove hA).RunsAlong (R ∘ chainSquare ε) s e₂
        fun t => p₂ (chainCoord (s.path t)) :=
    fun i hi hi' s hc hs => runsAlong_bend hR hA hp₂c hp₂m hp₂ hp₂e
      (hI (by norm_num) (by norm_num)) (strictMonoOn_chainCoord_chainNode (i := i) (by omega))
      (fun t ht => c3 ▸ c8 ▸ hrange hi hi' (by norm_num) t ht)
      (hfN i (by omega)) s (hc.trans hG.colour₂.symm) hs
  have run₃ : ∀ i, 8 ≤ i → i < 10 → (G.mapMove hA).RunsAlong (R ∘ chainSquare ε)
      (SlicedNet.endSegment (chainNode i) (chainNode (i + 1)) α.flip) e₃
      fun t => p₃ (chainCoord
        ((SlicedNet.endSegment (chainNode i) (chainNode (i + 1)) α.flip).path t)) :=
    fun i hi hi' => runsAlong_bend hR hA hp₃c hp₃m hp₃ hp₃e (hI (by norm_num) le_rfl)
      (strictMonoOn_chainCoord_chainNode (i := i) (by omega))
      (fun t ht => c8 ▸ c10 ▸ hrange hi hi' le_rfl t ht)
      (hfN i (by omega)) _
      (by cases h : α.2 <;> simp [SlicedNet.endSegment, TangleEnd.flip, h, hG.colour₃])
      (by cases h : α.2 <;> simp [SlicedNet.endSegment, TangleEnd.flip, h])
  refine ⟨fun s hs => ?_, fun e t ht hm => ?_, fun w hw => ?_, fun v hv => ?_⟩
  · rw [SlicedNet.segments_chainPicture] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, _, run₁ 2 (by norm_num)⟩
    · exact ⟨_, _, run₂ 3 le_rfl (by norm_num) _
        (by cases h : β.2 <;> simp [SlicedNet.endSegment, h])
        (by cases h : β.2 <;> simp [SlicedNet.endSegment, chainNode, h])⟩
    · exact ⟨_, _, run₁ 1 (by norm_num)⟩
    · exact ⟨_, _, run₂ 4 (by norm_num) (by norm_num) _
        (by cases h : β.2 <;> simp [SlicedNet.endSegment, h])
        (by cases h : β.2 <;> simp [SlicedNet.endSegment, chainNode, h])⟩
    · exact ⟨_, _, run₂ 7 (by norm_num) (by norm_num) _
        (by cases h : β.2 <;> simp [SlicedNet.endSegment, TangleEnd.flip, h])
        (by cases h : β.2 <;> simp [SlicedNet.endSegment, TangleEnd.flip, chainNode, h])⟩
    · exact ⟨_, _, run₃ 8 le_rfl (by norm_num)⟩
    · exact ⟨_, _, run₁ 0 (by norm_num)⟩
    · exact ⟨_, _, run₃ 9 (by norm_num) (by norm_num)⟩
    · exact ⟨_, _, run₂ 5 (by norm_num) (by norm_num) _
        (by cases h : β.2 <;> simp [SlicedNet.endSegment, h])
        (by cases h : β.2 <;> simp [SlicedNet.endSegment, chainNode, h])⟩
    · exact ⟨_, _, run₂ 6 (by norm_num) (by norm_num) _
        (by cases h : β.2 <;> simp [SlicedNet.endSegment, TangleEnd.flip, h])
        (by cases h : β.2 <;> simp [SlicedNet.endSegment, TangleEnd.flip, chainNode, h])⟩
  · obtain ⟨x, hx, hze⟩ := exists_of_mem_square hR hε hδ hf0
      (fun w hw hw' => hl.1 e t ht w hw hw') hm
    obtain ⟨i, hi, τ, hτ, rfl⟩ := hcov x hx
    have hpt : (G.mapMove hA).edge e t =
        R (chainSquare ε (between (chainNode i) (chainNode (i + 1)) τ)) :=
      (congrArg (bendMove R ε f) hze).trans (hR.bend_node (abs_le.2 hx) (hfN i hi τ hτ))
    obtain ⟨s, hs, hor⟩ : ∃ s ∈ (SlicedNet.chainPicture α β φ ψ).segments,
        (s.start = chainNode i ∧ s.finish = chainNode (i + 1)) ∨
          (s.start = chainNode (i + 1) ∧ s.finish = chainNode i) := by
      rw [SlicedNet.segments_chainPicture]
      interval_cases i <;>
        cases hα : α.2 <;> cases hβ : β.2 <;>
        simp [chainNode, SlicedNet.endSegment, TangleEnd.flip, hα, hβ]
    refine ⟨s, hs, ?_⟩
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨τ, hτ, by rw [hpt]; simp [SlicedNet.Segment.path, between, h1, h2]⟩
    · exact ⟨1 - τ, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩, by
        rw [hpt]; simp [SlicedNet.Segment.path, between, h1, h2, add_comm]⟩
  · rw [SlicedNet.vertices_chainPicture] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · obtain ⟨he, hc⟩ := hG.colour_left
      refine ⟨P, ?_, he, hc, fun i => ?_⟩
      · show bendMove R ε f (G.vertex P) = _
        have h := hfN 2 (by norm_num) 1 (right_mem_Icc.2 zero_le_one)
        simp only [between, sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one,
          one_mul] at h
        rw [hG.vertex_left, ← c3, hR.bend_node (by rw [c3]; norm_num) h]
        simp [chainNode, SlicedNet.PictureVertex.squeeze, SlicedNet.squeeze, SlicedNet.eventPoint]
        norm_num
      · fin_cases i
        · refine ⟨(e₁, α.2), fun t => p₁ (chainCoord
            ((SlicedNet.endSegment (chainNode 3) (chainNode 2) α).path t)),
            congrArg (fun l => l[0]?) hG.halfEdges_left,
            ?_, ?_⟩
          · convert run₁ 2 (by norm_num) using 2 <;>
              simp [SlicedNet.PictureVertex.squeeze, SlicedNet.outgoing,
                SlicedNet.endSegment, SlicedNet.Segment.squeeze, SlicedNet.squeeze, chainNode,
                SlicedNet.eventPoint, SlicedNet.bottomPoint, SlicedNet.abscissa] <;>
              cases α.2 <;> norm_num
          · have h := IsStraightPiece.end_right (G := G) (by norm_num) hp₁m hp₁
              (v := P) (by rw [hp₁e _ (right_mem_Icc.2 (by norm_num)), hG.vertex_left])
            cases hα : α.2 <;> simp [hα] at h ⊢ <;>
              simp [SlicedNet.Segment.path, SlicedNet.endSegment, hα, c3, h]
        · refine ⟨(e₂, β.2), _, congrArg (fun l => l[1]?) hG.halfEdges_left,
            run₂ 3 le_rfl (by norm_num) _ ?_ ?_, ?_⟩
          · cases h : β.2 <;> simp [SlicedNet.PictureVertex.squeeze, SlicedNet.outgoing,
                SlicedNet.endSegment, SlicedNet.Segment.squeeze, h]
          · cases h : β.2 <;> simp [SlicedNet.PictureVertex.squeeze, SlicedNet.outgoing,
                SlicedNet.endSegment, SlicedNet.Segment.squeeze, SlicedNet.squeeze, chainNode,
                SlicedNet.eventPoint, SlicedNet.bottomPoint, SlicedNet.abscissa, h] <;> norm_num
          · have h := IsStraightPiece.end_left (G := G) (by norm_num) hp₂m hp₂
              (v := P) (by rw [hp₂e _ (left_mem_Icc.2 (by norm_num)), hG.vertex_left])
            have hpt : (SlicedNet.squeeze (SlicedNet.squeeze (SlicedNet.eventPoint 0 0 0 2))) =
                chainNode 3 := by
              simp [chainNode, SlicedNet.squeeze, SlicedNet.eventPoint]; norm_num
            cases hβ : β.2 <;> simp [hβ] at h ⊢ <;>
              simp [SlicedNet.Segment.path, SlicedNet.PictureVertex.squeeze, SlicedNet.outgoing,
                SlicedNet.Segment.squeeze, SlicedNet.endSegment, hβ, hpt, c3, h]
    · obtain ⟨he, hc⟩ := hG.colour_right
      refine ⟨Q, ?_, he, hc, fun i => ?_⟩
      · show bendMove R ε f (G.vertex Q) = _
        have h := hfN 7 (by norm_num) 1 (right_mem_Icc.2 zero_le_one)
        simp only [between, sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one,
          one_mul] at h
        rw [hG.vertex_right, ← c8, hR.bend_node (by rw [c8]; norm_num) h]
        simp [chainNode, SlicedNet.PictureVertex.squeeze, SlicedNet.squeeze, SlicedNet.eventPoint]
        norm_num
      · have hpt : (SlicedNet.squeeze (SlicedNet.eventPoint 2 0 0 2)) = chainNode 8 := by
          simp [chainNode, SlicedNet.squeeze, SlicedNet.eventPoint]; norm_num
        fin_cases i
        · refine ⟨(e₂, !β.2), _, congrArg (fun l => l[0]?) hG.halfEdges_right,
            run₂ 7 (by norm_num) (by norm_num) _ ?_ ?_, ?_⟩
          · cases h : β.2 <;> simp [SlicedNet.PictureVertex.squeeze, SlicedNet.outgoing,
                SlicedNet.endSegment, SlicedNet.Segment.squeeze, TangleEnd.flip, h]
          · cases h : β.2 <;> simp [SlicedNet.PictureVertex.squeeze, SlicedNet.outgoing,
                SlicedNet.endSegment, SlicedNet.Segment.squeeze, SlicedNet.squeeze, chainNode,
                SlicedNet.eventPoint, SlicedNet.bottomPoint, SlicedNet.abscissa, TangleEnd.flip,
                h] <;> norm_num
          · have h := IsStraightPiece.end_right (G := G) (by norm_num) hp₂m hp₂
              (v := Q) (by rw [hp₂e _ (right_mem_Icc.2 (by norm_num)), hG.vertex_right])
            cases hβ : β.2 <;> simp [hβ] at h ⊢ <;>
              simp [SlicedNet.Segment.path, SlicedNet.PictureVertex.squeeze, SlicedNet.outgoing,
                SlicedNet.Segment.squeeze, SlicedNet.endSegment, TangleEnd.flip, hβ, hpt, c8, h]
        · refine ⟨(e₃, !α.2), fun t => p₃ (chainCoord
            ((SlicedNet.endSegment (chainNode 8) (chainNode 9) α.flip).path t)),
            congrArg (fun l => l[1]?) hG.halfEdges_right, ?_, ?_⟩
          · convert run₃ 8 le_rfl (by norm_num) using 2 <;>
              simp [SlicedNet.PictureVertex.squeeze, SlicedNet.outgoing, TangleEnd.flip,
                SlicedNet.endSegment, SlicedNet.Segment.squeeze, SlicedNet.squeeze, chainNode,
                SlicedNet.eventPoint, SlicedNet.bottomPoint, SlicedNet.abscissa] <;>
              cases α.2 <;> norm_num
          · have h := IsStraightPiece.end_left (G := G) (by norm_num) hp₃m hp₃
              (v := Q) (by rw [hp₃e _ (left_mem_Icc.2 (by norm_num)), hG.vertex_right])
            cases hα : α.2 <;> simp [hα] at h ⊢ <;>
              simp [SlicedNet.Segment.path, SlicedNet.endSegment, TangleEnd.flip, hα, c8, h]
  · obtain ⟨x, hx, hze⟩ := exists_of_mem_square hR hε hδ hf0
      (fun w hw hw' => hl.2 v w hw hw') hv
    rw [SlicedNet.vertices_chainPicture]
    rcases hG.vertex_mem v x hx hze with rfl | rfl
    · have h := hfN 2 (by norm_num) 1 (right_mem_Icc.2 zero_le_one)
      simp only [between, sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one,
        one_mul] at h
      refine ⟨_, List.mem_cons_self, ?_⟩
      show bendMove R ε f _ = _
      rw [hG.vertex_left, ← c3, hR.bend_node (by rw [c3]; norm_num) h]
      simp [chainNode, SlicedNet.PictureVertex.squeeze, SlicedNet.squeeze, SlicedNet.eventPoint]
      norm_num
    · have h := hfN 7 (by norm_num) 1 (right_mem_Icc.2 zero_le_one)
      simp only [between, sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one,
        one_mul] at h
      refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      show bendMove R ε f _ = _
      rw [hG.vertex_right, ← c8, hR.bend_node (by rw [c8]; norm_num) h]
      simp [chainNode, SlicedNet.PictureVertex.squeeze, SlicedNet.squeeze, SlicedNet.eventPoint]
      norm_num

/-- The bent single edge is presented by the picture of a turn. -/
theorem presents_turn [PivotalCategory C] (hR : IsChainChart o (U \ range B.point) R δ)
    (hε : 0 < ε) (hδ : 3 * ε ≤ δ)
    {α : TangleEnd C} {e : Fin G.numEdges} (he : G.colour e = α.1)
    (hpiece : IsStraightPiece G.toGraphData R e (!α.2) (-(1 / 6)) (1 / 6))
    (hnv : ∀ v, ∀ x ∈ Icc (-(1 / 6) : ℝ) (1 / 6), G.vertex v ≠ R x)
    (hf0 : ∀ x, 1 / 6 ≤ |x| → f x = 0) (hA : IsMove o U (range B.point) (bendMove R ε f))
    (hl : StaysOnLine G.toGraphData R δ)
    (hfN : ∀ i < 2, ∀ t ∈ Icc (0 : ℝ) 1, f (chainCoord (between (turnNode i)
      (turnNode (i + 1)) t)) = (between (turnNode i) (turnNode (i + 1)) t).im)
    (hcov : ∀ x ∈ Icc (-(1 / 6) : ℝ) (1 / 6), ∃ i < 2, ∃ t ∈ Icc (0 : ℝ) 1,
      chainCoord (between (turnNode i) (turnNode (i + 1)) t) = x) :
    (G.mapMove hA).Presents (R ∘ chainSquare ε) (SlicedNet.turnPicture α) := by
  obtain ⟨c0, -, -, c10⟩ := chainCoord_nodes
  obtain ⟨p, hpc, hpm, hp, hpe⟩ := hpiece
  have hmem : ∀ i < 2, ∀ t ∈ Icc (0 : ℝ) 1,
      chainCoord (between (turnNode i) (turnNode (i + 1)) t) ∈ Icc (-(1 / 6) : ℝ) (1 / 6) := by
    intro i hi t ht
    have hm : ∀ j, j < 2 → ∀ s ∈ Icc (0 : ℝ) 1,
        chainCoord (turnNode j) ≤ chainCoord (between (turnNode j) (turnNode (j + 1)) s) ∧
          chainCoord (between (turnNode j) (turnNode (j + 1)) s) ≤
            chainCoord (turnNode (j + 1)) := fun j hj s hs => by
      have h := (strictMonoOn_chainCoord_turnNode hj).monotoneOn
      have h1 := h (left_mem_Icc.2 zero_le_one) hs hs.1
      have h2 := h hs (right_mem_Icc.2 zero_le_one) hs.2
      simp [between] at h1 h2 ⊢
      exact ⟨h1, h2⟩
    have a1 := (hm 0 two_pos 1 (right_mem_Icc.2 zero_le_one)).1
    have a2 := (hm 1 one_lt_two 0 (left_mem_Icc.2 zero_le_one)).2
    simp [between, turnNode, chainNode] at a1 a2 c0 c10
    obtain ⟨b1, b2⟩ := hm i hi t ht
    interval_cases i <;> simp [turnNode] at b1 b2 ⊢ <;> constructor <;> linarith
  refine ⟨fun s hs => ?_, fun e' t ht hm => ?_, fun w hw => by
    simp [SlicedNet.turnPicture, SlicedNet.vertices] at hw, fun v hv => ?_⟩
  · rw [SlicedNet.segments_turnPicture] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨e, _, runsAlong_bend hR hA hpc hpm hp hpe subset_rfl
        (strictMonoOn_chainCoord_turnNode (i := 0) two_pos) (hmem 0 two_pos) (hfN 0 two_pos) _
        (by cases h : α.2 <;> simp [SlicedNet.endSegment, h, he])
        (by cases h : α.2 <;> simp [SlicedNet.endSegment, turnNode, h])⟩
    · exact ⟨e, _, runsAlong_bend hR hA hpc hpm hp hpe subset_rfl
        (strictMonoOn_chainCoord_turnNode (i := 1) one_lt_two) (hmem 1 one_lt_two)
        (hfN 1 one_lt_two) _
        (by cases h : α.2 <;> simp [SlicedNet.endSegment, TangleEnd.flip, h, he])
        (by cases h : α.2 <;> simp [SlicedNet.endSegment, TangleEnd.flip, turnNode, h])⟩
  · obtain ⟨x, hx, hze⟩ := exists_of_mem_square hR hε hδ hf0
      (fun w hw hw' => hl.1 e' t ht w hw hw') hm
    obtain ⟨i, hi, τ, hτ, rfl⟩ := hcov x hx
    have hpt : (G.mapMove hA).edge e' t =
        R (chainSquare ε (between (turnNode i) (turnNode (i + 1)) τ)) :=
      (congrArg (bendMove R ε f) hze).trans (hR.bend_node (abs_le.2 hx) (hfN i hi τ hτ))
    obtain ⟨s, hs, hor⟩ : ∃ s ∈ (SlicedNet.turnPicture α).segments,
        (s.start = turnNode i ∧ s.finish = turnNode (i + 1)) ∨
          (s.start = turnNode (i + 1) ∧ s.finish = turnNode i) := by
      rw [SlicedNet.segments_turnPicture]
      interval_cases i <;> cases hα : α.2 <;>
        simp [turnNode, SlicedNet.endSegment, TangleEnd.flip, hα]
    refine ⟨s, hs, ?_⟩
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨τ, hτ, by rw [hpt]; simp [SlicedNet.Segment.path, between, h1, h2]⟩
    · exact ⟨1 - τ, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩, by
        rw [hpt]; simp [SlicedNet.Segment.path, between, h1, h2, add_comm]⟩
  · obtain ⟨x, hx, hze⟩ := exists_of_mem_square hR hε hδ hf0
      (fun w hw hw' => hl.2 v w hw hw') hv
    exact absurd hze (hnv v x hx)

/-- What occurs outside the segment occurs, after bending both graphs, outside the disc. -/
theorem occursOutside_bend (hR : IsChainChart o (U \ range B.point) R δ)
    (hε : 0 < ε) (hδ : 3 * ε ≤ δ)
    {G₁ G₂ : ColouredGraph o U B} {f₁ f₂ : ℝ → ℝ}
    (h₁ : IsMove o U (range B.point) (bendMove R ε f₁))
    (h₂ : IsMove o U (range B.point) (bendMove R ε f₂))
    (hf₁ : ∀ x, 1 / 6 ≤ |x| → f₁ x = 0) (hf₂ : ∀ x, 1 / 6 ≤ |x| → f₂ x = 0)
    (hl₁ : StaysOnLine G₁.toGraphData R δ)
    (hK : ∀ x ∈ Icc (-(1 / 6) : ℝ) (1 / 6),
      bendMove R ε f₁ (R x) ∈ (R ∘ chainSquare ε) '' unitSquare)
    (hag : G₁.OccursOutside G₂.toGraphData
      ((fun x : ℝ => R x) '' Icc (-(1 / 6)) (1 / 6))) :
    (G₁.mapMove h₁).OccursOutside (G₂.mapMove h₂).toGraphData
      ((R ∘ chainSquare ε) '' unitSquare) := by
  have hout : ∀ z, bendMove R ε f₁ z ∉ (R ∘ chainSquare ε) '' unitSquare →
      z ∉ (fun x : ℝ => R x) '' Icc (-(1 / 6)) (1 / 6) := by
    rintro z hz ⟨x, hx, rfl⟩
    exact hz (hK x hx)
  have hfix : ∀ z, z ∉ (fun x : ℝ => R x) '' Icc (-(1 / 6)) (1 / 6) →
      (∀ w : ℂ, |w.re| ≤ 1 / 5 → |w.im| ≤ δ → z = R w → w.im = 0) →
      bendMove R ε f₂ z = bendMove R ε f₁ z := fun z hz hl => by
    rw [bendMove_eq_self hR hε hδ hf₁ hl hz, bendMove_eq_self hR hε hδ hf₂ hl hz]
  refine ⟨fun e x hx y hy hxy hav => ?_, fun v hv => ?_⟩
  · obtain ⟨e', ψ, hc, hψ1, hψ2, hψ3, hψ4⟩ :=
      hag.1 e x hx y hy hxy fun t ht => hout _ (hav t ht)
    refine ⟨e', ψ, hc, hψ1, hψ2, hψ3, fun t ht => ?_⟩
    show bendMove R ε f₂ (G₂.edge e' (ψ t)) = bendMove R ε f₁ (G₁.edge e t)
    rw [hψ4 t ht]
    exact hfix _ (hout _ (hav t ht))
      (hl₁.1 e t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩)
  · have hv' := hout _ hv
    obtain ⟨v', hv1, he, hc, hgerm⟩ := hag.2 v hv'
    refine ⟨v', ?_, he, hc, fun i (b : TangleEnd (Fin G₁.numEdges))
      (hb : (G₁.halfEdges v)[i]? = some b) => ?_⟩
    · show bendMove R ε f₂ (G₂.vertex v') = bendMove R ε f₁ (G₁.vertex v)
      rw [hv1]
      exact hfix _ hv' (hl₁.2 v)
    obtain ⟨b', hb', ε₀, hε₀, ψ, hψ0, hψ1, hψ2, hψ3, hψ4⟩ := hgerm i b hb
    have hmap : MapsTo (fun t : ℝ => cond b.2 t (1 - t)) (Icc 0 1) (Icc 0 1) := fun t ht => by
      dsimp only
      rcases b.2
      · exact ⟨show (0 : ℝ) ≤ 1 - t by linarith [ht.2], show 1 - t ≤ (1 : ℝ) by linarith [ht.1]⟩
      · exact ht
    have hcont : ContinuousOn (G₁.germ b) (Icc 0 1) :=
      (G₁.continuousOn_edge b.1).comp (by rcases b.2 <;> simp <;> fun_prop) hmap
    have h0 : G₁.germ b 0 = G₁.vertex v := by
      have hb2 := (G₁.mem_halfEdges v b).1 (List.mem_of_getElem? hb)
      rcases b with ⟨e, _ | _⟩
      · show G₁.edge e (1 - 0) = _
        rw [sub_zero, G₁.edge_one, show G₁.target e = Sum.inl v from hb2]
        rfl
      · show G₁.edge e 0 = _
        rw [G₁.edge_zero, show G₁.source e = v from hb2]
    have hev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 0,
        G₁.germ b t ∉ (fun x : ℝ => R x) '' Icc (-(1 / 6)) (1 / 6) := by
      refine (hcont 0 (left_mem_Icc.2 zero_le_one)).eventually
        ((IsCompact.isClosed (isCompact_Icc.image_of_continuousOn (f := fun x : ℝ => R (x : ℂ))
          (R.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x hx =>
            hR.subset_source (ofReal_mem_chainBox hR.pos.le (abs_le.2 hx))))).isOpen_compl
          |>.eventually_mem ?_)
      rw [mem_compl_iff, h0]
      exact hv'
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨r, hr, hev⟩ := hev
    have hle : Icc (0 : ℝ) (min ε₀ (r / 2)) ⊆ Icc 0 ε₀ :=
      Icc_subset_Icc le_rfl (min_le_left _ _)
    refine ⟨b', hb', min ε₀ (r / 2), ⟨lt_min hε₀.1 (by linarith),
      (min_le_left _ _).trans hε₀.2⟩, ψ, hψ0, hψ1.mono hle, hψ2.mono hle, hψ3.mono_left hle,
      fun t ht => ?_⟩
    have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, (ht.2.trans (min_le_left _ _)).trans hε₀.2⟩
    show bendMove R ε f₂ (G₂.germ b' (ψ t)) = bendMove R ε f₁ (G₁.germ b t)
    rw [hψ4 t (hle ht)]
    refine hfix _ (hev (y := t) ?_ ht1) fun w hw hw' e => hl₁.1 b.1 _ (hmap ht1) w hw hw' e
    rw [Real.dist_0_eq_abs, abs_of_nonneg ht.1]
    linarith [ht.2.trans (min_le_right _ _)]

omit [TopologicalSpace S] in
/-- Everything of a graph occurs in it. -/
theorem occursOutside_refl (H : GraphData B) (K : Set S) : H.OccursOutside H K := by
  refine ⟨fun e x hx y hy _ _ => ⟨e, id, rfl, strictMonoOn_id, continuousOn_id,
    fun t ht => ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩, fun _ _ => rfl⟩, fun v _ => ?_⟩
  exact ⟨v, rfl, rfl, by simp, fun i b hb => ⟨b, hb, 1, by simp, id, rfl, strictMonoOn_id,
    continuousOn_id, fun t ht => ht, fun _ _ => rfl⟩⟩

variable [PivotalCategory C] (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- A graph with a chain on a segment has the class of the graph with a single edge there, if the
picture of the chain has the value of a turn. -/
theorem toSpace_eq_of_chain {G G' : ColouredGraph o U B}
    (hR : IsChainChart o (U \ range B.point) R δ)
    {α β : TangleEnd C} {φ : 𝟙_ C ⟶ endsObject id [α, β]}
    {ψ : 𝟙_ C ⟶ endsObject id [β.flip, α.flip]} {P Q : Fin G.numVertices}
    {e₁ e₂ e₃ : Fin G.numEdges} (hG : IsChain G R α β φ ψ P Q e₁ e₂ e₃) {e : Fin G'.numEdges}
    (he : G'.colour e = α.1)
    (hpiece : IsStraightPiece G'.toGraphData R e (!α.2) (-(1 / 6)) (1 / 6))
    (hnv : ∀ v, ∀ x ∈ Icc (-(1 / 6) : ℝ) (1 / 6), G'.vertex v ≠ R x)
    (hl : StaysOnLine G.toGraphData R δ) (hl' : StaysOnLine G'.toGraphData R δ)
    (hag : G.AgreeOutside G'.toGraphData
      ((fun x : ℝ => R x) '' Icc (-(1 / 6)) (1 / 6)))
    (hval : (SlicedNet.chainPicture α β φ ψ).value = (SlicedNet.turnPicture α).value) :
    toSpace k o U B G = toSpace k o U B G' := by
  obtain ⟨c0, c3, c8, c10⟩ := chainCoord_nodes
  obtain ⟨f, hf, hf1, hf0, hfN, hfcov⟩ := exists_profile chainNode 10 (by simp [chainNode])
    (by simp [chainNode]) c0 c10
    (fun i hi => by interval_cases i <;> simp [chainNode] <;> norm_num)
    fun i hi => strictMonoOn_chainCoord_chainNode hi
  obtain ⟨g, hg, hg1, hg0, hgN, hgcov⟩ := exists_profile turnNode 2 (by simp [turnNode])
    (by simp [turnNode]) (by simpa [turnNode, chainNode] using c0)
    (by simpa [turnNode, chainNode] using c10)
    (fun i hi => by interval_cases i <;> simp [turnNode] <;> norm_num)
    fun i hi => strictMonoOn_chainCoord_turnNode hi
  have hεpos : 0 < δ / 3 := by linarith [hR.pos]
  have h3 : 3 * (δ / 3) ≤ δ := by linarith
  have h2 : 2 * (δ / 3) ≤ δ := by linarith
  have hA := hR.isMove_bend hεpos h2 hf hf1 hf0
  have hB := hR.isMove_bend hεpos h2 hg hg1 hg0
  have iso : ∀ (H : ColouredGraph o U B) {q : ℝ → ℝ}, Continuous q →
      (∀ x, q x ∈ Icc (0 : ℝ) 1) → (∀ x, 1 / 6 ≤ |x| → q x = 0) →
      ∀ hq : IsMove o U (range B.point) (bendMove R (δ / 3) q),
        toSpace k o U B H = toSpace k o U B (H.mapMove hq) := fun H q h1 h1' h0 hq => by
    rw [(H.isIsotopic_mapMove (hR.isMoveFamily_bend hεpos h2 h1 h1' h0)).toSpace_eq k]
    simp
  rw [iso G hf hf1 hf0 hA, iso G' hg hg1 hg0 hB]
  have hKc : ∀ (N : ℕ → ℂ) (n : ℕ) (q : ℝ → ℝ), (∀ i ≤ n, N i ∈ unitSquare) →
      (∀ i < n, ∀ t ∈ Icc (0 : ℝ) 1, q (chainCoord (between (N i) (N (i + 1)) t)) =
        (between (N i) (N (i + 1)) t).im) →
      (∀ x ∈ Icc (-(1 / 6) : ℝ) (1 / 6), ∃ i < n, ∃ t ∈ Icc (0 : ℝ) 1,
        chainCoord (between (N i) (N (i + 1)) t) = x) →
      ∀ x ∈ Icc (-(1 / 6) : ℝ) (1 / 6), bendMove R (δ / 3) q (R x) ∈
        (R ∘ chainSquare (δ / 3)) '' unitSquare := by
    intro N n q hN hq hcov x hx
    obtain ⟨i, hi, t, ht, rfl⟩ := hcov x hx
    exact ⟨_, path_mem_unitSquare (s := (⟨N i, N (i + 1), α.1⟩ : SlicedNet.Segment C))
      (hN i hi.le) (hN (i + 1) hi) ht,
      (hR.bend_node (abs_le.2 hx) (hq i hi t ht)).symm⟩
  have hKA := hKc chainNode 10 f (fun i hi => by
    interval_cases i <;> exact ⟨by norm_num [chainNode], by norm_num [chainNode]⟩) hfN hfcov
  have hKB := hKc turnNode 2 g (fun i hi => by
    interval_cases i <;> exact ⟨by norm_num [turnNode], by norm_num [turnNode]⟩) hgN hgcov
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inl
    ⟨2, ![1, -1], ![G.mapMove hA, G'.mapMove hB], [α, α.flip],
      fun _ => R ∘ chainSquare (δ / 3),
      ![SlicedNet.chainPicture α β φ ψ, SlicedNet.turnPicture α], fun i => ?_,
      fun i j => ⟨eqOn_refl _ _, rfl, ?_⟩, ?_, ?_⟩))
  · have hsq : IsEmbeddedSquare o (U \ range B.point) (R ∘ chainSquare (δ / 3)) := by
      have hbox : MapsTo (chainSquare (δ / 3)) unitSquare (chainBox δ) := fun z hz => by
        obtain ⟨h1, h2⟩ := chainSquare_mem hεpos hz
        exact mem_chainBox.2 ⟨h1, by rw [abs_of_nonneg h2.1]; linarith [h2.2]⟩
      have hsrc := hbox.mono_right hR.subset_source
      exact ⟨isEmbedding_domRestrict
          (R.continuousOn.comp (continuous_chainSquare _).continuousOn hsrc)
          fun z hz w hw e => chainSquare_injective hεpos (R.injOn (hsrc hz) (hsrc hw) e),
        hR.mapsTo.comp hbox, fun z hz => by
          have hs := hsrc (openUnitSquare_subset_unitSquare hz)
          exact (hR.positive _ hs).comp (isPlaneOrientationPreservingAt_chainSquare hεpos z)
            (continuous_chainSquare _).continuousAt (R.open_source.mem_nhds hs) R.continuousOn
            R.injOn⟩
    refine ⟨hsq, ?_⟩
    fin_cases i
    · exact presents_chain hR hεpos h3 hG hf0 hA hl hfN hfcov
    · exact presents_turn hR hεpos h3 he hpiece hnv hg0 hB hl' hgN hgcov
  · fin_cases i <;> fin_cases j
    · exact ⟨occursOutside_bend hR hεpos h3 hA hA hf0 hf0 hl hKA (occursOutside_refl _ _),
        occursOutside_bend hR hεpos h3 hA hA hf0 hf0 hl hKA (occursOutside_refl _ _)⟩
    · exact ⟨occursOutside_bend hR hεpos h3 hA hB hf0 hg0 hl hKA hag.1,
        occursOutside_bend hR hεpos h3 hB hA hg0 hf0 hl' hKB hag.2⟩
    · exact ⟨occursOutside_bend hR hεpos h3 hB hA hg0 hf0 hl' hKB hag.2,
        occursOutside_bend hR hεpos h3 hA hB hf0 hg0 hl hKA hag.1⟩
    · exact ⟨occursOutside_bend hR hεpos h3 hB hB hg0 hg0 hl' hKB (occursOutside_refl _ _),
        occursOutside_bend hR hεpos h3 hB hB hg0 hg0 hl' hKB (occursOutside_refl _ _)⟩
  · rw [Fin.sum_univ_two]
    show (1 : k) • (SlicedNet.chainPicture α β φ ψ).value +
      (-1 : k) • (SlicedNet.turnPicture α).value = 0
    rw [hval]
    exact (add_smul _ _ _).symm.trans (by rw [add_neg_cancel, zero_smul])
  · simp [sub_eq_add_neg]

end Canon.StringNet
