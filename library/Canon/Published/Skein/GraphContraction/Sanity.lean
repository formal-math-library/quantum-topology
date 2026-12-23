import Canon.Published.Skein.GraphContraction
import Canon.Skein.Graph.TensorEvaluation.Sanity
import Canon.Skein.SLnWeb.Trace

/-!
# Tests for the contraction of graphs

* The contractions depend on the graph up to isomorphism only. For the matrices of a representation
  they are the functions `θ` and `Θ` of labelled graphs, and the trace functions of webs.
* If all matrices are the identity, the contractions are state sums over colourings of the edges.
* Values: circles give traces, a single edge gives its matrix, two edges from a source to a sink
  give a difference of traces, and three edges in a zigzag give the negative of the adjugate.
-/

namespace Published.Skein

open _root_.Skein

open scoped MatrixGroups

variable {n : ℕ} {R : Type*} [CommRing R]

/-! ### Graphs of sources and sinks -/

/-- The value of a graph whose edges and circles are labelled by a group, for a representation. -/
theorem graphScalar_labelled {G : Type*} [Group G] (ρ : G →* SL(n, R)) (D : LabelledGraphRep G n) :
    graphScalar D.graph (fun e => (ρ (D.label.edge e) : Matrix (Fin n) (Fin n) R))
      (fun l => (ρ (D.label.loop l).exists_rep.choose : Matrix (Fin n) (Fin n) R)) =
        D.tensorEval ρ :=
  rfl

/-- The trace function of a web in a space. There the beginning of an edge gives the row, so the
matrices are transposed. -/
theorem graphScalar_webTrace {X : Type*} [TopologicalSpace X] {x₀ : X} (D : GraphRep X n)
    (α : D.BasePaths x₀) (ρ : FundamentalGroup.Concat X x₀ →* SL(n, R)) :
    graphScalar D.graph (fun e => (ρ (D.edgeClass α e) : Matrix (Fin n) (Fin n) R).transpose)
      (fun l => ρ (D.circleClass α l)) = D.webTrace α ρ :=
  rfl

/-- The indices at the ends of the edges of isomorphic graphs. -/
def endsEquiv {D D' : SikoraGraph} (φ : SikoraGraph.Iso D D') :
    (D.E × Bool → Fin n) ≃ (D'.E × Bool → Fin n) where
  toFun f h := f (φ.E.symm h.1, h.2)
  invFun f h := f (φ.E h.1, h.2)
  left_inv f := by simp
  right_inv f := by simp

/-- Isomorphic graphs with the same matrices have the same value. -/
theorem graphScalar_iso {D D' : SikoraGraph} (φ : SikoraGraph.Iso D D')
    (A : D'.E → Matrix (Fin n) (Fin n) R) (B : D'.L → Matrix (Fin n) (Fin n) R) :
    graphScalar D (A ∘ φ.E) (B ∘ φ.L) = graphScalar D' A B := by
  unfold graphScalar
  congr 1
  · exact finprod_comp_equiv (f := fun l => (B l).trace) φ.L
  · refine (finsum_congr fun f => ?_).trans (finsum_comp_equiv (endsEquiv φ))
    congr 1
    · refine (finprod_congr fun e => ?_).trans (finprod_comp_equiv φ.E)
      simp [endsEquiv]
    · refine (finprod_congr fun v => ?_).trans (finprod_comp_equiv φ.V)
      exact (vertexTensor_congr φ v f).symm

/-- The value of a circle is the trace of its matrix. -/
theorem graphScalar_circle (A : SikoraGraph.circle.E → Matrix (Fin n) (Fin n) R)
    (B : SikoraGraph.circle.L → Matrix (Fin n) (Fin n) R) :
    graphScalar SikoraGraph.circle A B = (B ()).trace := by
  have : IsEmpty SikoraGraph.circle.V := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty SikoraGraph.circle.E := inferInstanceAs (IsEmpty Empty)
  have : Unique SikoraGraph.circle.L := inferInstanceAs (Unique Unit)
  simp only [graphScalar, finprod_of_isEmpty, finprod_unique, finsum_unique, mul_one]
  rfl

/-- The sign of the indices at the vertices of the graph with two edges from a source to a sink. -/
theorem vertexTensor_theta (v : Bool) (f : Fin 2 × Bool → Fin 2) :
    thetaGraph.vertexTensor R 2 v f =
      if f (0, v) = f (1, v) then 0 else if f (0, v) = 0 then 1 else -1 := by
  cases v <;>
    simp [SikoraGraph.vertexTensor, thetaGraph, SikoraGraph.vertexOf, Fin.exists_fin_two,
      Fin.forall_fin_two, permSum_two]

/-- The indices at the four ends of two edges. -/
def fourEnds : Fin 2 × Fin 2 × Fin 2 × Fin 2 ≃ (Fin 2 × Bool → Fin 2) where
  toFun q h := bif h.2 then ![q.2.2.1, q.2.2.2] h.1 else ![q.1, q.2.1] h.1
  invFun f := (f (0, false), f (1, false), f (0, true), f (1, true))
  left_inv q := rfl
  right_inv f := by
    funext ⟨k, b⟩
    fin_cases k <;> cases b <;> rfl

/-- The value of two edges from a source to a sink: by the skein relation, the value of two circles
minus that of one circle. -/
theorem graphScalar_theta (A : thetaGraph.E → Matrix (Fin 2) (Fin 2) R)
    (B : thetaGraph.L → Matrix (Fin 2) (Fin 2) R) :
    graphScalar thetaGraph A B =
      (A (0 : Fin 2)).trace * (A (1 : Fin 2)).trace - (A (0 : Fin 2) * A (1 : Fin 2)).trace := by
  have : IsEmpty thetaGraph.L := inferInstanceAs (IsEmpty Empty)
  rw [graphScalar, finprod_of_isEmpty, one_mul]
  change ∑ᶠ f : Fin 2 × Bool → Fin 2, (∏ᶠ e : Fin 2, A e (f (e, true)) (f (e, false))) *
    ∏ᶠ v : Bool, thetaGraph.vertexTensor R 2 v f = _
  rw [← finsum_comp_equiv fourEnds, finsum_eq_sum_of_fintype]
  have e : ∀ q, fourEnds q (0, false) = q.1 ∧ fourEnds q (1, false) = q.2.1 ∧
      fourEnds q (0, true) = q.2.2.1 ∧ fourEnds q (1, true) = q.2.2.2 :=
    fun _ => ⟨rfl, rfl, rfl, rfl⟩
  simp only [finprod_eq_prod_of_fintype, vertexTensor_theta, Fin.prod_univ_two, Fintype.prod_bool,
    fun q => (e q).1, fun q => (e q).2.1, fun q => (e q).2.2.1, fun q => (e q).2.2.2]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.mul_apply]
  ring

/-- If all matrices are the identity, only the colourings of the edges count, that is the indices
which agree at the two ends of every edge. -/
theorem finsum_prod_one_mul (D : SikoraGraph) (w : (D.E × Bool → Fin n) → R) :
    ∑ᶠ f : D.E × Bool → Fin n,
        (∏ᶠ e, (1 : D.E → Matrix (Fin n) (Fin n) R) e (f (e, true)) (f (e, false))) * w f =
      ∑ᶠ c : D.E → Fin n, w fun h => c h.1 := by
  classical
  have := Fintype.ofFinite D.E
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine (Finset.sum_of_injOn (fun c h => c h.1) (fun c _ c' _ h => ?_) (fun _ _ => by simp)
    (fun f _ hf => ?_) fun c _ => ?_).symm
  · exact funext fun e => congrFun h (e, true)
  · obtain ⟨e, he⟩ : ∃ e, f (e, true) ≠ f (e, false) := by
      by_contra H
      push Not at H
      refine hf ⟨fun e => f (e, false), by simp, funext fun ⟨e, b⟩ => ?_⟩
      cases b
      exacts [rfl, (H e).symm]
    rw [finprod_eq_prod_of_fintype, Finset.prod_eq_zero (Finset.mem_univ e), zero_mul]
    exact Matrix.one_apply_ne he
  · simp [finprod_eq_prod_of_fintype]

/-- The product of the traces of identity matrices. -/
theorem finprod_trace_one (D : SikoraGraph) :
    ∏ᶠ l, ((1 : D.L → Matrix (Fin n) (Fin n) R) l).trace = (n : R) ^ Nat.card D.L := by
  have := Fintype.ofFinite D.L
  simp [finprod_eq_prod_of_fintype]

/-- If all matrices are the identity, the value is the sum over all colourings of the edges of the
products of the signs at the vertices, times `n` for every circle. -/
theorem graphScalar_one (D : SikoraGraph) :
    graphScalar D (1 : D.E → Matrix (Fin n) (Fin n) R) 1 =
      n ^ Nat.card D.L * ∑ᶠ c : D.E → Fin n, ∏ᶠ v, D.vertexTensor R n v fun h => c h.1 :=
  congrArg₂ (· * ·) (finprod_trace_one D)
    (finsum_prod_one_mul D fun f => ∏ᶠ v, D.vertexTensor R n v f)

/-! ### Relative graphs -/

/-- A product over the vertices, with the factors of two vertices split off. -/
theorem prod_vertices (D : SikoraGraph) {s t : D.V} (h : t ≠ s) (g : D.V → R) :
    ∏ᶠ v, g v = g s * g t * ∏ᶠ v : {v : D.V // v ≠ s ∧ v ≠ t}, g v := by
  classical
  have := Fintype.ofFinite D.V
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
    ← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ s),
    ← Finset.mul_prod_erase _ g (Finset.mem_erase.2 ⟨h, Finset.mem_univ t⟩), ← mul_assoc]
  exact congrArg _ (Finset.prod_subtype _ (by simp [and_comm]) g)

/-- The value of a relative graph whose edges and circles are labelled by a group, for a
representation. -/
theorem graphMatrix_labelled {G : Type*} [Group G] (ρ : G →* SL(n, R))
    (D : LabelledRelGraphRep G n) :
    graphMatrix D.graph D.s D.t (fun e => (ρ (D.label.edge e) : Matrix (Fin n) (Fin n) R))
      (fun l => (ρ (D.label.loop l).exists_rep.choose : Matrix (Fin n) (Fin n) R)) =
        D.tensorEval ρ := by
  have hts : D.t ≠ D.s := fun h => by
    obtain ⟨e, he⟩ := Set.ncard_eq_one.1 D.isGnPrime.sink.1
    exact D.isGnPrime.source.2 e ((Set.ext_iff.1 he e).2 rfl |>.trans h)
  ext i j
  refine congrArg _ (finsum_congr fun f => ?_)
  rw [prod_vertices D.graph hts]
  beta_reduce
  by_cases h1 : ∀ e, D.graph.src e = D.s → f (e, false) = j
  · by_cases h2 : ∀ e, D.graph.tgt e = D.t → f (e, true) = i
    · rw [if_pos ⟨h1, h2⟩, if_pos rfl, if_pos h1, if_neg hts, if_pos rfl, if_pos h2, one_mul,
        one_mul]
      refine congrArg _ (finprod_congr fun v => ?_)
      rw [if_neg v.2.1, if_neg v.2.2]
    · rw [if_neg fun h => h2 h.2, if_neg hts, if_pos rfl, if_neg h2]
      simp
  · rw [if_neg fun h => h1 h.1, if_pos rfl, if_neg h1]
    simp

open Classical in
/-- If all matrices are the identity, the entries are state sums: sums over the colourings of the
edges with `j` on the edge at the source and `i` on the edge at the sink. -/
theorem graphMatrix_one (D : SikoraGraph) (s t : D.V) (i j : Fin n) :
    graphMatrix D s t (1 : D.E → Matrix (Fin n) (Fin n) R) 1 i j =
      n ^ Nat.card D.L * ∑ᶠ c : D.E → Fin n,
        if (∀ e, D.src e = s → c e = j) ∧ ∀ e, D.tgt e = t → c e = i then
          ∏ᶠ v : {v : D.V // v ≠ s ∧ v ≠ t}, D.vertexTensor R n v fun h => c h.1
        else 0 := by
  rw [graphMatrix, Matrix.of_apply, finprod_trace_one, ← finsum_prod_one_mul D fun f =>
    if (∀ e, D.src e = s → f (e, false) = j) ∧ ∀ e, D.tgt e = t → f (e, true) = i then
      ∏ᶠ v : {v : D.V // v ≠ s ∧ v ≠ t}, D.vertexTensor R n v f else 0]
  simp only [mul_ite, mul_zero]

/-- A single edge from the source to the sink, beside some circles. -/
theorem graphMatrix_of_unique (D : SikoraGraph) [Unique D.E] (A : D.E → Matrix (Fin n) (Fin n) R)
    (B : D.L → Matrix (Fin n) (Fin n) R)
    (h : ∀ v, v = D.src default ∨ v = D.tgt default) :
    graphMatrix D (D.src default) (D.tgt default) A B = (∏ᶠ l, (B l).trace) • A default := by
  have : IsEmpty {v : D.V // v ≠ D.src default ∧ v ≠ D.tgt default} :=
    ⟨fun v => (h v.1).elim v.2.1 v.2.2⟩
  ext i j
  rw [graphMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  refine congrArg _ ?_
  rw [finsum_eq_single _ (fun h : D.E × Bool => bif h.2 then i else j)]
  · simp [finprod_unique, finprod_of_isEmpty]
  · intro f hf
    refine if_neg fun H => hf (funext fun ⟨e, b⟩ => ?_)
    obtain rfl := Subsingleton.elim e default
    cases b
    exacts [H.1 _ rfl, H.2 _ rfl]

/-- The value of a single edge is its matrix. -/
theorem graphMatrix_interval (A : SikoraGraph.interval.E → Matrix (Fin n) (Fin n) R)
    (B : SikoraGraph.interval.L → Matrix (Fin n) (Fin n) R) :
    graphMatrix SikoraGraph.interval false true A B = A () := by
  have : Unique SikoraGraph.interval.E := inferInstanceAs (Unique Unit)
  have : IsEmpty SikoraGraph.interval.L := inferInstanceAs (IsEmpty Empty)
  refine (graphMatrix_of_unique SikoraGraph.interval A B fun v => ?_).trans ?_
  · cases v
    exacts [.inl rfl, .inr rfl]
  · rw [finprod_of_isEmpty, one_smul]
    rfl

/-- A circle beside a single edge multiplies its matrix by the trace. -/
theorem graphMatrix_intervalCircle (A : SikoraGraph.intervalCircle.E → Matrix (Fin n) (Fin n) R)
    (B : SikoraGraph.intervalCircle.L → Matrix (Fin n) (Fin n) R) :
    graphMatrix SikoraGraph.intervalCircle false true A B = (B ()).trace • A () := by
  have : Unique SikoraGraph.intervalCircle.E := inferInstanceAs (Unique Unit)
  have : Unique SikoraGraph.intervalCircle.L := inferInstanceAs (Unique Unit)
  refine (graphMatrix_of_unique SikoraGraph.intervalCircle A B fun v => ?_).trans ?_
  · cases v
    exacts [.inl rfl, .inr rfl]
  · rw [finprod_unique]
    rfl

/-- Three edges in a zigzag, for `n = 2`: from the source `0` to the sink `1`, from the source `2`
to the sink `1`, and from the source `2` to the sink `3`. -/
def zigzag : SikoraGraph where
  V := Fin 4
  E := Fin 3
  L := Empty
  src := ![0, 2, 2]
  tgt := ![1, 1, 3]
  incidenceIndex h := bif h.2 then ![1, 2, 1] h.1 else ![1, 1, 2] h.1
  incidenceIndex_bijOn v := by
    have hc : {h : Fin 3 × Bool | (bif h.2 then ![1, 1, 3] h.1 else ![0, 2, 2] h.1) = v}.ncard =
        ![1, 2, 2, 1] v := by
      rw [Set.ncard_eq_toFinset_card']
      revert v
      decide
    rw [hc]
    clear hc
    refine ⟨fun h hh => ?_, fun h hh h' hh' he => ?_, fun k hk => ?_⟩
    · simp only [Set.mem_Icc, Set.mem_ofPred_eq] at hh ⊢
      revert h v
      decide
    · simp only [Set.mem_ofPred_eq] at hh hh' he
      revert h h' v
      decide
    · simp only [Set.mem_Icc] at hk
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      have h2 : ∀ v : Fin 4, ![1, 2, 2, 1] v ≤ 2 := by decide
      obtain rfl | rfl : k = 1 ∨ k = 2 := by
        have := h2 v
        omega
      all_goals
        revert v
        decide

theorem vertexTensor_zigzag_one (f : Fin 3 × Bool → Fin 2) :
    zigzag.vertexTensor R 2 (1 : Fin 4) f =
      if f (0, true) = f (1, true) then 0 else if f (0, true) = 0 then 1 else -1 := by
  simp [SikoraGraph.vertexTensor, zigzag, SikoraGraph.vertexOf, Fin.exists_iff_succ,
    Fin.forall_fin_succ, permSum_two]

theorem vertexTensor_zigzag_two (f : Fin 3 × Bool → Fin 2) :
    zigzag.vertexTensor R 2 (2 : Fin 4) f =
      if f (1, false) = f (2, false) then 0 else if f (1, false) = 0 then 1 else -1 := by
  simp [SikoraGraph.vertexTensor, zigzag, SikoraGraph.vertexOf, Fin.exists_iff_succ,
    Fin.forall_fin_succ, permSum_two]

/-- The value of a zigzag: the middle edge is passed backwards, and gives the adjugate with a
sign. -/
theorem graphMatrix_zigzag (A : zigzag.E → Matrix (Fin 2) (Fin 2) R)
    (B : zigzag.L → Matrix (Fin 2) (Fin 2) R) :
    graphMatrix zigzag (0 : Fin 4) (3 : Fin 4) A B =
      -(A (2 : Fin 3) * (A (1 : Fin 3)).adjugate * A (0 : Fin 3)) := by
  have : IsEmpty zigzag.L := inferInstanceAs (IsEmpty Empty)
  have hV : (Finset.univ : Finset {v : Fin 4 // v ≠ 0 ∧ v ≠ 3}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  ext i j
  unfold graphMatrix
  rw [Matrix.of_apply, finprod_of_isEmpty, one_mul]
  refine (finsum_congr (g := fun f : Fin 3 × Bool → Fin 2 =>
    if f (0, false) = j ∧ f (2, true) = i then
      A (0 : Fin 3) (f (0, true)) (f (0, false)) * A (1 : Fin 3) (f (1, true)) (f (1, false)) *
        A (2 : Fin 3) (f (2, true)) (f (2, false)) *
        ((if f (0, true) = f (1, true) then 0 else if f (0, true) = 0 then 1 else -1) *
          if f (1, false) = f (2, false) then 0 else if f (1, false) = 0 then 1 else -1)
    else 0) fun f => ?_).trans ?_
  · have h1 : (∏ᶠ e : Fin 3, A e (f (e, true)) (f (e, false))) =
        A (0 : Fin 3) (f (0, true)) (f (0, false)) * A (1 : Fin 3) (f (1, true)) (f (1, false)) *
          A (2 : Fin 3) (f (2, true)) (f (2, false)) := by
      rw [finprod_eq_prod_of_fintype, Fin.prod_univ_three]
    have h2 : (∏ᶠ v : {v : Fin 4 // v ≠ 0 ∧ v ≠ 3}, zigzag.vertexTensor R 2 v.1 f) =
        (if f (0, true) = f (1, true) then 0 else if f (0, true) = 0 then 1 else -1) *
          if f (1, false) = f (2, false) then 0 else if f (1, false) = 0 then 1 else -1 := by
      rw [finprod_eq_prod_of_fintype, hV, Finset.prod_pair (by decide), vertexTensor_zigzag_one,
        vertexTensor_zigzag_two]
    have h3 : ((∀ e : Fin 3, zigzag.src e = (0 : Fin 4) → f (e, false) = j) ∧
        ∀ e : Fin 3, zigzag.tgt e = (3 : Fin 4) → f (e, true) = i) ↔
          f (0, false) = j ∧ f (2, true) = i := by
      simp [zigzag, Fin.forall_fin_succ]
    rw [← h1, ← h2]
    by_cases h : f (0, false) = j ∧ f (2, true) = i
    · exact (if_pos (h3.2 h)).trans (if_pos h).symm
    · exact (if_neg (mt h3.1 h)).trans (if_neg h).symm
  · rw [← finsum_comp_equiv sixIdxEquiv.symm, finsum_eq_sum_of_fintype]
    have e : ∀ q : Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2,
        sixIdxEquiv.symm q (0, false) = q.1 ∧ sixIdxEquiv.symm q (0, true) = q.2.1 ∧
        sixIdxEquiv.symm q (1, false) = q.2.2.1 ∧ sixIdxEquiv.symm q (1, true) = q.2.2.2.1 ∧
        sixIdxEquiv.symm q (2, false) = q.2.2.2.2.1 ∧ sixIdxEquiv.symm q (2, true) = q.2.2.2.2.2 :=
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [fun q => (e q).1, fun q => (e q).2.1, fun q => (e q).2.2.1, fun q => (e q).2.2.2.1,
      fun q => (e q).2.2.2.2.1, fun q => (e q).2.2.2.2.2]
    fin_cases i <;> fin_cases j <;>
    · simp [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mul_apply, Matrix.adjugate_fin_two]
      ring

end Published.Skein
