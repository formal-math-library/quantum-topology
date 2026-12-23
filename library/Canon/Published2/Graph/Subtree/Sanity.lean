import Canon.Lemmas.Links2.Graph.Axis
import Canon.Lemmas.Links2.Graph.Line
import Canon.Published2.Graph.Action.Sanity
import Canon.Published2.Graph.Subtree

/-!
# Tests for cocompact subtrees

* A cocompact subtree contains the reduced path between any two of its vertices.
* It contains the axes of all elements of the group.
* The translations act cocompactly on the line, and the trivial group does not.
* Two edges that do not meet are no subtree.
-/

namespace Published2.Graph.SubtreeSanity

variable {V L G : Type*} [Group G] [MulAction G V] [MulAction G L] {Γ : LinkGraph V L} {S : Set L}

/-- An edge path can be reduced by taking some of its edges away. -/
theorem exists_isReduced_sublist {x y : V} {p : List L} (h : IsEdgePath Γ x p y) :
    ∃ q, IsEdgePath Γ x q y ∧ IsReduced Γ q ∧ q.Sublist p := by
  induction p generalizing x with
  | nil => exact ⟨[], h, .nil, .refl _⟩
  | cons e p ih =>
    obtain ⟨he, h⟩ := h
    obtain ⟨q, hq, hr, hl⟩ := ih h
    cases q with
    | nil => exact ⟨[e], ⟨he, hq⟩, .singleton e, hl.cons_cons e⟩
    | cons f q =>
      by_cases hf : f = Γ.reverse e
      · refine ⟨q, ?_, hr.tail, ((List.sublist_cons_self f q).trans hl).cons e⟩
        have h1 := hq.2
        rwa [hf, target_reverse, he] at h1
      · exact ⟨e :: f :: q, ⟨he, hq⟩, List.isChain_cons_cons.2 ⟨hf, hr⟩, hl.cons_cons e⟩

/-- A cocompact subtree contains the reduced path between any two of its vertices. -/
theorem mem_of_isReduced (h : IsCocompactSubtree G Γ S) {k l : L} (hk : k ∈ S) (hl : l ∈ S)
    {p : List L} (hp : IsEdgePath Γ (Γ.target k) p (Γ.target l)) (hr : IsReduced Γ p) :
    ∀ f ∈ p, f ∈ S := by
  obtain ⟨q, hq, hqS⟩ := h.exists_path k hk l hl
  obtain ⟨r, h1, h2, h3⟩ := exists_isReduced_sublist hq
  rw [eq_of_isReduced (fun _ _ => h.eq_nil) hp h1 hr h2]
  exact fun f hf => hqS f (h3.subset hf)

/-- A cocompact subtree contains the axes of all elements of the group. -/
theorem mem_of_isAxis (h : IsCocompactSubtree G Γ S) {g : G} {m : ℕ} {a : ℤ → L}
    (ha : IsAxis Γ g m a) (n : ℤ) : a n ∈ S := by
  have hG := h.toIsAction
  have hm : (0 : ℤ) < m := Nat.cast_pos.2 ha.length_pos
  obtain ⟨k, hk⟩ := h.nonempty_edges
  obtain ⟨i, q, r, hq, hr, hrr, hl⟩ := ha.exists_reduced (Γ.target k)
  have hs : g • Γ.source (a i) = Γ.source (a (i + m)) := by rw [← hG.source_smul, ha.smul_eq]
  obtain ⟨r', h1, h2, h3⟩ := exists_isReduced_sublist ((isEdgePath_append Γ).2 ⟨_, hq,
    (isEdgePath_append Γ).2 ⟨_, ha.isEdgePath_axisPath i m, hs ▸ hq.inverse.smul hG g⟩⟩)
  obtain rfl := eq_of_isReduced (fun _ _ => h.eq_nil) hr h1 hrr h2
  have h4 := h3.eq_of_length (by simp [hl, length_axisPath, inverse]; ring)
  have h5 := mem_of_isReduced h hk (h.smul_mem g k hk) (hG.target_smul g k ▸ hr) hrr
  have h6 : a (i + ((n - i) % m).toNat) ∈ S := by
    refine h5 _ (h4 ▸ List.mem_append_right _ (List.mem_append_left _ ?_))
    refine List.mem_of_getElem? (getElem?_axisPath i ((Int.toNat_lt' ha.length_pos).2 ?_))
    exact Int.emod_lt_of_pos _ hm
  have h7 := h.smul_mem (g ^ ((n - i) / m)) _ h6
  rw [ha.zpow_smul, Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne')] at h7
  convert h7 using 2
  have := Int.emod_add_mul_ediv (n - i) m
  linarith [mul_comm ((n - i) / m) (m : ℤ)]

/-- For the trivial group a cocompact subtree has finitely many edges. -/
theorem finite_of_subsingleton [Subsingleton G] (h : IsCocompactSubtree G Γ S) : S.Finite := by
  refine h.finite.of_finite_image fun k _ l _ hkl => ?_
  obtain ⟨g, rfl⟩ := Quotient.exact hkl
  exact (congrArg (· • l) (Subsingleton.elim g 1)).trans (one_smul G l)

/-- The translations of the line act on it cocompactly. -/
theorem isCocompactSubtree_line : IsCocompactSubtree (Multiplicative ℤ) line Set.univ where
  toIsTree := isTree_line
  toIsAction := ActionSanity.isEdgeFreeTree_line.toIsAction
  nonempty_edges := ⟨.inl 0, trivial⟩
  isSubgraph _ _ := trivial
  exists_path e _ f _ := by
    obtain ⟨p, hp⟩ := isTree_line.exists_isEdgePath (line.target e) (line.target f)
    exact ⟨p, hp, fun _ _ => trivial⟩
  smul_mem _ _ _ := trivial
  finite := by
    refine (Set.toFinite {Quotient.mk'' (.inl 0), Quotient.mk'' (.inr 0)}).subset ?_
    rintro _ ⟨n | n, -, rfl⟩
    · exact Or.inl (Quotient.sound ⟨.ofAdd n, congrArg Sum.inl (add_zero n)⟩)
    · exact Or.inr (Quotient.sound ⟨.ofAdd n, congrArg Sum.inr (add_zero n)⟩)

/-- The trivial group does not act cocompactly on the line. -/
theorem not_isCocompactSubtree_line :
    ¬ IsCocompactSubtree (⊥ : Subgroup (Multiplicative ℤ)) line Set.univ := fun h =>
  Set.infinite_univ (finite_of_subsingleton h)

/-- A cocompact subtree has an edge. -/
theorem not_isCocompactSubtree_empty : ¬ IsCocompactSubtree (Multiplicative ℤ) line ∅ := fun h =>
  Set.not_nonempty_empty h.nonempty_edges

/-- One orientation of an edge of the line is no subtree. -/
theorem not_isCocompactSubtree_half :
    ¬ IsCocompactSubtree (⊥ : Subgroup (Multiplicative ℤ)) line {.inl 0} := fun h => by
  simpa [line] using h.isSubgraph (.inl 0) rfl

/-- Two edges of the line that do not meet do not form a subtree. -/
theorem not_isCocompactSubtree_pair : ¬ IsCocompactSubtree (⊥ : Subgroup (Multiplicative ℤ)) line
    {.inl 0, .inr 0, .inl 2, .inr 2} := fun h => by
  have h1 : IsReduced line [.inl 1, .inl 2] :=
    List.isChain_cons_cons.2 ⟨by simp [line], .singleton _⟩
  have h2 := mem_of_isReduced h (k := .inl 0) (l := .inl 2) (p := [.inl 1, .inl 2])
    (by simp) (by simp) ⟨rfl, rfl, rfl⟩ h1 (.inl 1) (by simp)
  simp at h2

end Published2.Graph.SubtreeSanity
