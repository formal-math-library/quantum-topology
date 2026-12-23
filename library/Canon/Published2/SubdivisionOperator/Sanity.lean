/-
Tests of the subdivision operator.
-/
import Canon.Lemmas.Triangulation.CellBarycentre
import Canon.Lemmas.Triangulation.SubdividedEdge
import Canon.Published2.SubdivisionOperator

/-!
# Tests

For the trivial subdivision the identity is the only subdivision operator, and the subdivision
operators of successive subdivisions compose.  When an interval is cut into two, the subdivision
operator takes it to the sum of the two parts.
-/

namespace Published2.SubdivisionOperator.Tests

universe u

open CategoryTheory TriangulationB

section

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {F : Type u} [Field F] {k : ℕ}
  {T T' T'' : TriangulationB X} {ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F}
  {γ : ∀ x, Path.Homotopic.Quotient x₀ x}

/-- For the trivial subdivision the identity is the subdivision operator. -/
theorem isSubdivisionOperator_id : IsSubdivisionOperator (𝟙 (T.twistedChainComplex ρ γ)) where
  carried n s s' h := by
    have h' : (Pi.single s 1 : T.Simplex n × Fin k → F) s' ≠ 0 := h
    rw [show s' = s from by_contra fun hne => h' (Pi.single_eq_of_ne hne _)]
  vertex v := ⟨v, rfl, fun _ => rfl⟩

/-- The boundary of the image of a chain. -/
private theorem mulVec_map (f : T.twistedChainComplex ρ γ ⟶ T'.twistedChainComplex ρ γ) (n : ℕ)
    (c : T.Simplex (n + 1) × Fin k → F) :
    (T'.twistedBoundary ρ γ n).mulVec (f.f (n + 1) c : T'.Simplex (n + 1) × Fin k → F) =
      (f.f n ((T.twistedBoundary ρ γ n).mulVec c) : T'.Simplex n × Fin k → F) := by
  have h := congrArg (fun g => g.hom c) (f.comm (n + 1) n)
  simp only [TriangulationB.twistedChainComplex, ChainComplex.of_d] at h
  exact h

/-- A chain map that fixes the basis is the identity. -/
private theorem eq_id_of_single (f : T.twistedChainComplex ρ γ ⟶ T.twistedChainComplex ρ γ)
    (h : ∀ n (s : T.Simplex n × Fin k),
      (f.f n (Pi.single s 1) : T.Simplex n × Fin k → F) = Pi.single s 1) : f = 𝟙 _ := by
  ext n : 2
  refine LinearMap.pi_ext' (R := F) (φ := fun _ : T.Simplex n × Fin k => F) fun s => ?_
  ext
  exact h n s

/-- For the trivial subdivision nothing else is a subdivision operator. -/
theorem eq_id (f : T.twistedChainComplex ρ γ ⟶ T.twistedChainComplex ρ γ)
    (h : IsSubdivisionOperator f) : f = 𝟙 _ := by
  refine eq_id_of_single f fun n => ?_
  induction n with
  | zero =>
    rintro ⟨v, i⟩
    obtain ⟨v', hv, hf⟩ := h.vertex v
    rw [hf i, Subtype.ext (T.eq_of_simplex_eq v'.2.1 v.2.1 hv)]
  | succ n ih =>
    rintro ⟨s, i⟩
    set c : T.Simplex (n + 1) × Fin k → F := f.f (n + 1) (Pi.single (s, i) 1) with hc
    have hsupp (s' : T.Simplex (n + 1)) (j : Fin k) (hs : s' ≠ s) : c (s', j) = 0 := by
      by_contra hne
      have hsub := T.subset_of_simplex_subset s'.2.1 (h.carried (n + 1) (s, i) (s', j) hne)
      exact hs (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [s.2.2, s'.2.2])))
    have hfid (b : T.Simplex n × Fin k → F) : (f.f n b : T.Simplex n × Fin k → F) = b := by
      have : (f.f n).hom = LinearMap.id := by
        refine LinearMap.pi_ext' (R := F) (φ := fun _ : T.Simplex n × Fin k => F) fun s => ?_
        ext
        exact ih s
      exact congrArg (fun g => g b) this
    have hbd := mulVec_map f n (Pi.single (s, i) 1)
    rw [hfid, ← hc] at hbd
    let v := s.vertex (Fin.last _)
    have hv : v ∈ s.1 := s.vertex_mem _
    let t := s.eraseVertex v hv
    have ht : t.vertex 0 = s.vertex 0 := by
      apply le_antisymm
      · refine t.vertex_zero_le (Finset.mem_erase.2 ⟨?_, s.vertex_mem 0⟩)
        exact fun h0 => (Fin.last_pos).ne (s.vertex.injective h0)
      · exact s.vertex_zero_le (Finset.mem_of_mem_erase (t.vertex_mem 0))
    have key (b : T.Simplex (n + 1) × Fin k → F) (hb : ∀ s' j, s' ≠ s → b (s', j) = 0)
        (j : Fin k) : (T.twistedBoundary ρ γ n).mulVec b (t, j) =
          (-1) ^ (s.1.filter (· < v)).card * b (s, j) := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single s]
      · simp only [T.twistedBoundary_apply_of_erase_eq ρ γ n (t, j) (s, _) hv rfl, ht,
          T.edgeLoop_self, map_one, Units.val_one, Matrix.one_apply]
        simp
      · intro s' _ hs
        exact Finset.sum_eq_zero fun j' _ => by rw [hb s' j' hs, mul_zero]
      · exact fun h => absurd (Finset.mem_univ s) h
    funext ⟨s', j⟩
    by_cases hs : s' = s
    · subst hs
      have hj := congrFun hbd (t, j)
      rw [key c hsupp,
        key _ fun s'' j hs => Pi.single_eq_of_ne (fun h => hs (congrArg Prod.fst h)) _] at hj
      exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hj
    · rw [hsupp s' j hs, Pi.single_eq_of_ne (fun h => hs (congrArg Prod.fst h))]

/-- The subdivision operators of two successive subdivisions compose to the one of both. -/
theorem isSubdivisionOperator_comp (f : T.twistedChainComplex ρ γ ⟶ T'.twistedChainComplex ρ γ)
    (g : T'.twistedChainComplex ρ γ ⟶ T''.twistedChainComplex ρ γ) (hf : IsSubdivisionOperator f)
    (hg : IsSubdivisionOperator g) : IsSubdivisionOperator (f ≫ g) where
  carried n s s'' h := by
    let c : T'.Simplex n × Fin k → F := f.f n (Pi.single s 1)
    have hc : (g.f n c : T''.Simplex n × Fin k → F) s'' =
        ∑ s', c s' * (g.f n (Pi.single s' 1) : T''.Simplex n × Fin k → F) s'' := by
      let φ : (T'.Simplex n × Fin k → F) →ₗ[F] (T''.Simplex n × Fin k → F) := (g.f n).hom
      change φ c s'' = ∑ s', c s' * φ (Pi.single s' 1) s''
      conv_lhs => rw [pi_eq_sum_univ' c]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
    have h' : (g.f n c : T''.Simplex n × Fin k → F) s'' ≠ 0 := h
    rw [hc] at h'
    obtain ⟨s', -, hs'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
    exact (hg.carried n s' s'' (right_ne_zero_of_mul hs')).trans
      (hf.carried n s s' (left_ne_zero_of_mul hs'))
  vertex v := by
    obtain ⟨v', hv', hf'⟩ := hf.vertex v
    obtain ⟨v'', hv'', hg'⟩ := hg.vertex v'
    exact ⟨v'', hv''.trans hv', fun i => (congrArg (g.f 0) (hf' i)).trans (hg' i)⟩

end

/-! ### The unit interval -/

/-- The unit interval with one edge. -/
private noncomputable def one : TriangulationB unitInterval := ofHomeomorph ⊤ edgeHomeomorph

/-- The unit interval with two edges. -/
private noncomputable def two : TriangulationB unitInterval :=
  ofHomeomorph twoEdges twoEdgesHomeomorph

variable {F : Type u} [Field F] {k : ℕ}

section

variable {X : Type*} [TopologicalSpace X] {x₀ : X} (T : TriangulationB X)
  (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (q : T.Simplex 1) {a b : Fin T.numVertices}
  (hab : a < b) (hq : q.1 = {a, b}) (v : T.Simplex 0) (c : T.Simplex 1 × Fin k → F) (j : Fin k)

include hab hq in
private theorem sum_source (hv : v.1 = {a}) :
    ∑ i, T.twistedBoundary 1 γ 0 (v, j) (q, i) * c (q, i) = -c (q, j) := by
  simp [T.twistedBoundary_edge_source 1 γ hab (v, j) (q, _) hq hv]

include hab hq in
private theorem sum_target (hv : v.1 = {b}) :
    ∑ i, T.twistedBoundary 1 γ 0 (v, j) (q, i) * c (q, i) = c (q, j) := by
  simp [T.twistedBoundary_edge_target 1 γ hab (v, j) (q, _) hq hv, Matrix.one_apply]

private theorem sum_of_not_subset (hv : ¬ v.1 ⊆ q.1) :
    ∑ i, T.twistedBoundary 1 γ 0 (v, j) (q, i) * c (q, i) = 0 := by
  simp [T.twistedBoundary_apply_of_not_subset 1 γ 0 (v, j) (q, _) hv]

end

/-- The edge of the interval with one edge. -/
private noncomputable def e : one.Simplex 1 := ⟨Finset.univ, ⟨0, Finset.mem_univ _⟩, rfl⟩

private theorem eq_e (s : one.Simplex 1) : s = e :=
  Subtype.ext (Finset.eq_univ_of_card _ s.2.2)

/-- The first half of the interval with two edges. -/
private noncomputable def e₁ : two.Simplex 1 :=
  ⟨({0, 1} : Finset (Fin 3)), ⟨⟨0, by simp⟩, Or.inl subset_rfl⟩, rfl⟩

/-- The second half of the interval with two edges. -/
private noncomputable def e₂ : two.Simplex 1 :=
  ⟨({1, 2} : Finset (Fin 3)), ⟨⟨1, by simp⟩, Or.inr subset_rfl⟩, rfl⟩

private theorem eq_e₁_or_e₂ (s : two.Simplex 1) : s = e₁ ∨ s = e₂ :=
  s.2.1.2.imp (fun h => Subtype.ext (Finset.eq_of_subset_of_card_le h s.2.2.ge))
    fun h => Subtype.ext (Finset.eq_of_subset_of_card_le h s.2.2.ge)

/-- The vertices of the interval with one edge. -/
private noncomputable def a (i : Fin 2) : one.Simplex 0 := ⟨{i}, one.singleton_mem i, rfl⟩

private theorem boundary_one (γ : ∀ x, Path.Homotopic.Quotient (0 : unitInterval) x)
    (c : one.Simplex 1 × Fin k → F) (j : Fin k) :
    (one.twistedBoundary 1 γ 0).mulVec c (a 0, j) = -c (e, j) ∧
      (one.twistedBoundary 1 γ 0).mulVec c (a 1, j) = c (e, j) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  constructor <;> rw [Fintype.sum_eq_single e fun s hs => absurd (eq_e s) hs]
  · exact sum_source one γ e (a := (0 : Fin 2)) (b := (1 : Fin 2)) Fin.zero_lt_one rfl _ c j rfl
  · exact sum_target one γ e (a := (0 : Fin 2)) (b := (1 : Fin 2)) Fin.zero_lt_one rfl _ c j rfl

/-- The vertices of the interval with two edges. -/
private noncomputable def b (i : Fin 3) : two.Simplex 0 := ⟨{i}, two.singleton_mem i, rfl⟩

private theorem exists_eq_b (v : two.Simplex 0) : ∃ i, v = b i := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 v.2.2
  exact ⟨i, Subtype.ext hi⟩

private theorem boundary_two (γ : ∀ x, Path.Homotopic.Quotient (0 : unitInterval) x)
    (c : two.Simplex 1 × Fin k → F) (j : Fin k) :
    (two.twistedBoundary 1 γ 0).mulVec c (b 0, j) = -c (e₁, j) ∧
      (two.twistedBoundary 1 γ 0).mulVec c (b 1, j) = c (e₁, j) - c (e₂, j) ∧
      (two.twistedBoundary 1 γ 0).mulVec c (b 2, j) = c (e₂, j) := by
  have hne : e₁ ≠ e₂ := fun h =>
    absurd (congrArg Subtype.val h : ({0, 1} : Finset (Fin 3)) = {1, 2}) (by decide)
  have hsum (v : two.Simplex 0) : (two.twistedBoundary 1 γ 0).mulVec c (v, j) =
      ∑ i, two.twistedBoundary 1 γ 0 (v, j) (e₁, i) * c (e₁, i) +
        ∑ i, two.twistedBoundary 1 γ 0 (v, j) (e₂, i) * c (e₂, i) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    exact Fintype.sum_eq_add e₁ e₂ hne fun s hs => absurd (eq_e₁_or_e₂ s) (not_or.2 hs)
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum, sum_source two γ e₁ (a := (0 : Fin 3)) (b := (1 : Fin 3)) (by decide) rfl _ c j rfl,
      sum_of_not_subset two γ e₂ _ c j (by decide), add_zero]
  · rw [hsum, sum_target two γ e₁ (a := (0 : Fin 3)) (b := (1 : Fin 3)) (by decide) rfl _ c j rfl,
      sum_source two γ e₂ (a := (1 : Fin 3)) (b := (2 : Fin 3)) (by decide) rfl _ c j rfl,
      sub_eq_add_neg]
  · rw [hsum, sum_target two γ e₂ (a := (1 : Fin 3)) (b := (2 : Fin 3)) (by decide) rfl _ c j rfl,
      sum_of_not_subset two γ e₁ _ c j (by decide), zero_add]

/-- The chain map that cuts the edge in two. -/
private noncomputable def cut (γ : ∀ x, Path.Homotopic.Quotient (0 : unitInterval) x) :
    one.twistedChainComplex (F := F) (k := k) 1 γ ⟶
      two.twistedChainComplex (F := F) (k := k) 1 γ where
  f
  | 0 => ModuleCat.ofHom
    { toFun c p := if p.1 = b 0 then c (a 0, p.2) else if p.1 = b 2 then c (a 1, p.2) else 0
      map_add' c d := by funext p; dsimp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' r c := by
        funext p; dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  | 1 => ModuleCat.ofHom
    { toFun c p := c (e, p.2)
      map_add' c d := rfl
      map_smul' r c := rfl }
  | n + 2 => 0
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    simp only [twistedChainComplex, ChainComplex.of_d]
    rcases j with _ | j
    · refine ModuleCat.hom_ext (LinearMap.ext fun c => funext fun ⟨v, j⟩ => ?_)
      change (two.twistedBoundary 1 γ 0).mulVec (fun p => c (e, p.2)) (v, j) =
        if v = b 0 then (one.twistedBoundary 1 γ 0).mulVec c (a 0, j) else
          if v = b 2 then (one.twistedBoundary 1 γ 0).mulVec c (a 1, j) else 0
      rw [(boundary_one γ c j).1, (boundary_one γ c j).2]
      have h := boundary_two γ (fun p => c (e, p.2)) j
      have hb {i i' : Fin 3} (h : i ≠ i') : b i ≠ b i' := fun h' =>
        h (Finset.singleton_injective (congrArg Subtype.val h'))
      obtain ⟨i, rfl⟩ := exists_eq_b v
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      · rw [if_pos rfl]
        exact h.1
      · rw [if_neg (hb (by decide)), if_neg (hb (by decide))]
        exact h.2.1.trans (sub_self _)
      · rw [if_neg (hb (by decide)), if_pos rfl]
        exact h.2.2
    · have : IsEmpty (one.Simplex (j + 2)) :=
        one.isEmpty_simplex_of_numVertices_le (Nat.le_add_left 2 j)
      refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
      rw [show c = 0 from Subsingleton.elim _ _, map_zero, map_zero]

private theorem simplex_singleton {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    (v : Fin T.numVertices) : T.simplex {v} = {T.vertex v} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 ⟨T.complex.vertex v, ?_, rfl⟩)
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : (x : Fin T.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace {v} := hx
    refine congrArg T.toHomeomorph (Subtype.ext (funext fun i => ?_))
    rw [AbstractSimplicialComplex.vertex_apply]
    split_ifs with hi
    · rw [hi, ← hx'.1.2]
      exact (Finset.sum_eq_single v (fun j _ hj => hx'.2 j (by simpa using hj))
        fun h => absurd (Finset.mem_univ v) h).symm
    · exact hx'.2 i (by simpa using hi)
  · change (T.complex.vertex v : Fin T.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace {v}
    rw [AbstractSimplicialComplex.coe_vertex]
    exact AbstractSimplicialComplex.single_mem_closedFace (Finset.mem_singleton_self v)

private theorem simplex_ends :
    two.simplex (b 0).1 = one.simplex (a 0).1 ∧ two.simplex (b 2).1 = one.simplex (a 1).1 := by
  have h₁ (i : Fin 2) : (one.vertex i : ℝ) = i := by
    refine (coe_edgeHomeomorph _).trans ((AbstractSimplicialComplex.vertex_apply _ i 1).trans ?_)
    fin_cases i <;> simp
  have h₂ (i : Fin 3) : (two.vertex i : ℝ) = i / 2 := by
    refine (coe_twoEdgesHomeomorph _).trans ((congrArg₂ (fun x y : ℝ => x / 2 + y)
      (AbstractSimplicialComplex.vertex_apply _ i 1)
      (AbstractSimplicialComplex.vertex_apply _ i 2)).trans ?_)
    fin_cases i <;> simp
  constructor
  · refine (simplex_singleton two (0 : Fin 3)).trans
      (Eq.trans ?_ (simplex_singleton one (0 : Fin 2)).symm)
    rw [Set.singleton_eq_singleton_iff]
    exact Subtype.ext ((h₂ 0).trans (Eq.trans (by simp) (h₁ 0).symm))
  · refine (simplex_singleton two (2 : Fin 3)).trans
      (Eq.trans ?_ (simplex_singleton one (1 : Fin 2)).symm)
    rw [Set.singleton_eq_singleton_iff]
    exact Subtype.ext ((h₂ 2).trans (Eq.trans (by simp) (h₁ 1).symm))

/-- The interval with one edge is subdivided at its midpoint.  The subdivision operator takes the
edge to the sum of the two edges. -/
theorem isSubdivisionOperator_cut (γ : ∀ x, Path.Homotopic.Quotient (0 : unitInterval) x) :
    IsSubdivisionOperator (cut (F := F) (k := k) γ) where
  carried n := by
    rintro ⟨s, i⟩ ⟨s', j⟩ h
    rcases n with _ | _ | n
    · change (if s' = b 0 then (Pi.single (s, i) 1 : one.Simplex 0 × Fin k → F) (a 0, j) else
        if s' = b 2 then (Pi.single (s, i) 1 : one.Simplex 0 × Fin k → F) (a 1, j) else 0) ≠ 0 at h
      have hs {v : one.Simplex 0}
          (h : (Pi.single (s, i) 1 : one.Simplex 0 × Fin k → F) (v, j) ≠ 0) : s = v := by
        by_contra hne
        exact h (Pi.single_eq_of_ne (fun h => hne (congrArg Prod.fst h).symm) _)
      split_ifs at h with h₁ h₂
      · rw [h₁, hs h]
        exact simplex_ends.1.subset
      · rw [h₂, hs h]
        exact simplex_ends.2.subset
      · exact absurd rfl h
    · rw [eq_e s]
      exact fun x _ => ⟨one.toHomeomorph.symm x,
        ⟨one.complex.realization_subset_stdSimplex (one.toHomeomorph.symm x).2,
          fun i hi => absurd (Finset.mem_univ i) hi⟩, one.toHomeomorph.apply_symm_apply x⟩
    · exact absurd rfl h
  vertex v := by
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 v.2.2
    obtain rfl : v = a i := Subtype.ext hi
    have ha : a 0 ≠ a 1 := fun h' =>
      absurd (Finset.singleton_injective (congrArg Subtype.val h')) (by decide)
    have hb : b 0 ≠ b 2 := fun h' =>
      absurd (Finset.singleton_injective (congrArg Subtype.val h')) (by decide)
    obtain rfl | rfl : i = (0 : Fin 2) ∨ i = (1 : Fin 2) :=
      (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i
    · refine ⟨b 0, simplex_ends.1, fun i => funext fun ⟨v', j⟩ => ?_⟩
      change (if v' = b 0 then (Pi.single (a 0, i) 1 : one.Simplex 0 × Fin k → F) (a 0, j) else
        if v' = b 2 then (Pi.single (a 0, i) 1 : one.Simplex 0 × Fin k → F) (a 1, j) else 0) =
          (Pi.single (b 0, i) 1 : two.Simplex 0 × Fin k → F) (v', j)
      split_ifs with h₁ h₂ <;> simp [Pi.single_apply, *, ha.symm, hb.symm]
    · refine ⟨b 2, simplex_ends.2, fun i => funext fun ⟨v', j⟩ => ?_⟩
      change (if v' = b 0 then (Pi.single (a 1, i) 1 : one.Simplex 0 × Fin k → F) (a 0, j) else
        if v' = b 2 then (Pi.single (a 1, i) 1 : one.Simplex 0 × Fin k → F) (a 1, j) else 0) =
          (Pi.single (b 2, i) 1 : two.Simplex 0 × Fin k → F) (v', j)
      split_ifs with h₁ h₂ <;> simp [Pi.single_apply, *]

end Published2.SubdivisionOperator.Tests
