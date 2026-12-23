/-
Tests for the ordered chains of a simplicial complex.
-/
import Canon.Published3.SimplicialComplex.OrderedChains
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Tests for ordered chains

* The boundary of a triangle, an edge, a vertex; the boundary of a boundary vanishes, and boundaries
  of chains of a complex are chains of this complex.
* The bracket operator contracts the complex: `∂(w, c) = c - (w, ∂c)`.
* Chain maps respect the boundary and the composition of maps, and simplicial maps carry chains to
  chains.
* An ordered simplex may repeat a vertex, but its vertices must lie in one simplex.
* A complex is acyclic up to degree `-1` exactly when it has a vertex. A full simplex is acyclic in
  all degrees. Two points are not acyclic up to degree `0`, and the boundary of a triangle is
  acyclic up to degree `0` but not up to degree `1`.
-/

namespace Published3.OrderedChain.Sanity

open Finset

variable {V W X : Type*}

/-! ### The boundary -/

/-- The boundary of an ordered simplex. -/
theorem boundary_single (l : List V) : boundary V (Finsupp.single l 1) =
    ∑ i ∈ range l.length, (-1 : ℤ) ^ i • Finsupp.single (l.eraseIdx i) 1 := by
  rw [boundary, Finsupp.linearCombination_single, one_smul]

/-- The boundary of a triangle. -/
theorem boundary_triangle (a b c : V) : boundary V (Finsupp.single [a, b, c] 1) =
    Finsupp.single [b, c] 1 - Finsupp.single [a, c] 1 + Finsupp.single [a, b] 1 := by
  simp [boundary_single, sum_range_succ, sub_eq_add_neg]

/-- The boundary of an edge. -/
theorem boundary_edge (a b : V) : boundary V (Finsupp.single [a, b] 1) =
    Finsupp.single [b] 1 - Finsupp.single [a] 1 := by
  simp [boundary_single, sum_range_succ, sub_eq_add_neg]

/-- The boundary of a vertex is its augmentation. -/
theorem boundary_vertex (a : V) : boundary V (Finsupp.single [a] 1) = Finsupp.single [] 1 := by
  simp [boundary_single]

/-- **The bracket operator contracts the complex.** -/
theorem boundary_cone (w : V) (c : List V →₀ ℤ) :
    boundary V (cone w c) = c - cone w (boundary V c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]; abel
  | single l r =>
    rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul, map_smul,
      ← smul_sub]
    congr 1
    rw [cone, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, boundary_single, boundary_single,
      List.length_cons, sum_range_succ', map_sum, add_comm, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · simp
    · refine sum_congr rfl fun i _ => ?_
      rw [List.eraseIdx_cons_succ, map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        pow_succ, mul_neg_one, neg_smul]

/-- **The boundary of a boundary vanishes.** -/
theorem boundary_boundary (c : List V →₀ ℤ) : boundary V (boundary V c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | single l r =>
    rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul]
    refine smul_eq_zero_of_right r ?_
    induction l with
    | nil => simp [boundary_single]
    | cons a l ih =>
      have h : Finsupp.single (a :: l) (1 : ℤ) = cone a (Finsupp.single l 1) := by
        rw [cone, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rw [h, boundary_cone, map_sub, boundary_cone, ih, map_zero, sub_zero, sub_self]

/-! ### Chains of a complex -/

/-- An ordered simplex is a chain of the complex exactly when its vertices lie in one simplex. -/
theorem single_mem_chains_iff {K : PreAbstractSimplicialComplex V} {l : List V} (hl : l ≠ []) :
    Finsupp.single l 1 ∈ chains K l.length ↔ ∃ s ∈ K, ∀ v ∈ l, v ∈ s := by
  rw [chains, Finsupp.mem_supported, Finsupp.support_single _ one_ne_zero]
  simp [hl]

/-- A vertex may be repeated. -/
theorem single_pair_mem_chains {K : PreAbstractSimplicialComplex V} {v : V} (hv : {v} ∈ K) :
    Finsupp.single [v, v] 1 ∈ chains K 2 :=
  (single_mem_chains_iff (l := [v, v]) (List.cons_ne_nil _ _)).2 ⟨{v}, hv, by simp⟩

/-- Without vertices there are the multiples of the empty list. -/
theorem single_nil_mem_chains (K : PreAbstractSimplicialComplex V) (n : ℤ) :
    Finsupp.single [] n ∈ chains K 0 := by
  refine (Finsupp.mem_supported _ _).2 ((coe_subset.2 Finsupp.support_single_subset).trans ?_)
  simp

/-- The boundary of a chain of a complex is a chain of the complex. -/
theorem boundary_mem_chains {K : PreAbstractSimplicialComplex V} {k : ℕ} {c : List V →₀ ℤ}
    (hc : c ∈ chains K (k + 1)) : boundary V c ∈ chains K k := by
  rw [boundary, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ ((Finsupp.mem_supported _ _).2
      ((coe_subset.2 Finsupp.support_single_subset).trans ?_)))
  obtain ⟨h1, h2⟩ := (Finsupp.mem_supported _ _).1 hc hl
  rw [coe_singleton, Set.singleton_subset_iff]
  have h3 : l.eraseIdx i ∈ {l : List V | l.length = k} := by
    have := List.length_eraseIdx_add_one (mem_range.1 hi)
    simp only [Set.mem_ofPred_eq]
    omega
  refine ⟨h3, Or.inr ?_⟩
  obtain rfl | ⟨s, hs, hv⟩ := h2
  · simp at h1
  · exact ⟨s, hs, fun v hvl => hv v (List.mem_of_mem_eraseIdx hvl)⟩

/-! ### Chain maps -/

/-- A map of vertices gives a chain map. -/
theorem boundary_map (f : V → W) (c : List V →₀ ℤ) :
    boundary W (map f c) = map f (boundary V c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, map_add, map_add, hc, hd]
  | single l r =>
    rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [boundary_single, map_sum, map, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      boundary_single, List.length_map]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, List.eraseIdx_map]

/-- The chain map of a composition. -/
theorem map_comp (g : W → X) (f : V → W) (c : List V →₀ ℤ) : map (g ∘ f) c = map g (map f c) := by
  simp only [map, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  congr 1
  funext l
  simp

/-- The chain map of the identity. -/
theorem map_id (c : List V →₀ ℤ) : map id c = c := by
  simp [map]

/-- The chain map on an ordered simplex. -/
theorem map_single (f : V → W) (a b : V) :
    map f (Finsupp.single [a, b] 1) = Finsupp.single [f a, f b] 1 := by
  simp [map]

/-- A simplicial map carries chains to chains. -/
theorem map_mem_chains [DecidableEq W] {K : PreAbstractSimplicialComplex V}
    {L : PreAbstractSimplicialComplex W} {f : V → W} (hf : ∀ s ∈ K, s.image f ∈ L) {k : ℕ}
    {c : List V →₀ ℤ} (hc : c ∈ chains K k) : map f c ∈ chains L k := by
  rw [map, Finsupp.lmapDomain_apply, chains, Finsupp.mem_supported]
  refine (coe_subset.2 Finsupp.mapDomain_support).trans ?_
  rw [coe_image]
  rintro - ⟨l, hl, rfl⟩
  obtain ⟨h1, h2⟩ := (Finsupp.mem_supported _ _).1 hc hl
  refine ⟨by rw [List.length_map, h1], ?_⟩
  obtain rfl | ⟨s, hs, hv⟩ := h2
  · exact Or.inl rfl
  · refine Or.inr ⟨_, hf s hs, fun v hvl => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hvl
    exact mem_image_of_mem f (hv u hu)

/-! ### Acyclic complexes -/

/-- Putting a vertex `w` in front gives a chain of the complex when every simplex in question spans
a simplex with `w`. -/
theorem cone_mem_chains [DecidableEq V] {K : PreAbstractSimplicialComplex V} {w : V}
    (hw : {w} ∈ K) {k : ℕ} (h : ∀ s ∈ K, s.card ≤ k → insert w s ∈ K) {c : List V →₀ ℤ}
    (hc : c ∈ chains K k) : cone w c ∈ chains K (k + 1) := by
  rw [cone, Finsupp.lmapDomain_apply, chains, Finsupp.mem_supported]
  refine (coe_subset.2 Finsupp.mapDomain_support).trans ?_
  rw [coe_image]
  rintro - ⟨l, hl, rfl⟩
  obtain ⟨h1, h2⟩ := (Finsupp.mem_supported _ _).1 hc hl
  refine ⟨by rw [List.length_cons, h1], Or.inr ?_⟩
  obtain rfl | ⟨s, hs, hv⟩ := h2
  · exact ⟨{w}, hw, by simp⟩
  · by_cases hl0 : l = []
    · exact ⟨{w}, hw, by simp [hl0]⟩
    have hsub : l.toFinset ⊆ s := fun v hvl => hv v (List.mem_toFinset.1 hvl)
    refine ⟨insert w l.toFinset, h _ ((K.isRelLowerSet_faces hs).2 hsub
      (List.toFinset_nonempty_iff l |>.2 hl0)) (h1 ▸ List.toFinset_card_le l), fun v hvl => ?_⟩
    rw [mem_insert, List.mem_toFinset]
    exact List.mem_cons.1 hvl

/-- **A cone is acyclic in all degrees.** -/
theorem isAcyclic_of_insert_mem [DecidableEq V] {K : PreAbstractSimplicialComplex V} {w : V}
    (hw : {w} ∈ K) (h : ∀ s ∈ K, insert w s ∈ K) (n : ℤ) : IsAcyclic K n := fun _ _ z hz hz0 =>
  ⟨cone w z, cone_mem_chains hw (fun s hs _ => h s hs) hz, by
    rw [boundary_cone, hz0, map_zero, sub_zero]⟩

/-- A full simplex is acyclic in all degrees. -/
theorem isAcyclic_top [Nonempty V] (n : ℤ) : IsAcyclic (⊤ : PreAbstractSimplicialComplex V) n := by
  classical
  obtain ⟨w⟩ := ‹Nonempty V›
  exact isAcyclic_of_insert_mem (w := w) (singleton_nonempty w) (fun s _ => insert_nonempty w s) n

/-- Below degree `-1` nothing is asked. -/
theorem isAcyclic_neg_two (K : PreAbstractSimplicialComplex V) : IsAcyclic K (-2) := fun k hk => by
  omega

/-- A complex is acyclic up to degree `-1` exactly when it has a vertex. -/
theorem isAcyclic_neg_one_iff {K : PreAbstractSimplicialComplex V} :
    IsAcyclic K (-1) ↔ ∃ v, {v} ∈ K := by
  classical
  constructor
  · intro h
    obtain ⟨c, hc, h1⟩ := h 0 (by norm_num) _ (single_nil_mem_chains K 1) (by simp [boundary_single])
    by_contra h2
    have h3 : c = 0 := by
      rw [← Finsupp.support_eq_empty, eq_empty_iff_forall_notMem]
      intro l hl
      obtain ⟨h4, h5⟩ := (Finsupp.mem_supported _ _).1 hc hl
      obtain rfl | ⟨s, hs, hv⟩ := h5
      · simp at h4
      · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 h4
        exact h2 ⟨v, (K.isRelLowerSet_faces hs).2
          (singleton_subset_iff.2 (hv v (List.mem_singleton_self v))) (singleton_nonempty v)⟩
    rw [h3, map_zero] at h1
    exact one_ne_zero (Finsupp.single_eq_zero.1 h1.symm)
  · rintro ⟨v, hv⟩ k hk z hz hz0
    obtain rfl : k = 0 := by omega
    refine ⟨cone v z, cone_mem_chains hv (fun s hs hs0 => ?_) hz, by
      rw [boundary_cone, hz0, map_zero, sub_zero]⟩
    exact absurd (card_eq_zero.1 (Nat.le_zero.1 hs0)) (K.isRelLowerSet_faces hs).1.ne_empty

/-- The complex with two vertices and no edge. -/
def twoPoints : PreAbstractSimplicialComplex (Fin 2) where
  faces := {s | s.card = 1}
  isRelLowerSet_faces := fun _ hs => ⟨card_pos.1 (hs ▸ one_pos), fun _ hts ht =>
    le_antisymm (hs ▸ card_le_card hts) ht.card_pos⟩

/-- Two points are not acyclic up to degree `0`: they are not connected. -/
theorem not_isAcyclic_twoPoints : ¬ IsAcyclic twoPoints 0 := by
  intro h
  have hmem : ∀ v : Fin 2, Finsupp.single [v] (1 : ℤ) ∈ chains twoPoints 1 := fun v =>
    (single_mem_chains_iff (l := [v]) (List.cons_ne_nil _ _)).2 ⟨{v}, card_singleton v, by simp⟩
  obtain ⟨c, hc, h1⟩ := h 1 (by norm_num) (Finsupp.single [1] 1 - Finsupp.single [0] 1)
    (Submodule.sub_mem _ (hmem 1) (hmem 0)) (by rw [map_sub, boundary_vertex, boundary_vertex, sub_self])
  have h2 : boundary (Fin 2) c = 0 := by
    rw [chains, Finsupp.supported_eq_span_single] at hc
    refine Submodule.span_induction (p := fun c _ => boundary (Fin 2) c = 0) ?_ (map_zero _)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun r x _ hx => by rw [map_smul, hx, smul_zero]) hc
    rintro - ⟨l, ⟨hl1, hl2⟩, rfl⟩
    obtain rfl | ⟨s, hs, hv⟩ := hl2
    · simp at hl1
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hl1
    obtain ⟨u, rfl⟩ := card_eq_one.1 hs
    have ha := mem_singleton.1 (hv a (by simp))
    have hb := mem_singleton.1 (hv b (by simp))
    rw [ha, hb, boundary_edge, sub_self]
  rw [h2] at h1
  have h3 := DFunLike.congr_fun h1 [1]
  simp at h3

/-- The boundary of a triangle: all non-empty proper subsets of its three vertices. -/
def hollowTriangle : PreAbstractSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty ∧ s ≠ univ}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, fun h => hs.2 (univ_subset_iff.1 (h ▸ hts))⟩⟩

/-- The boundary of a triangle is acyclic up to degree `0`: it is connected. -/
theorem isAcyclic_hollowTriangle : IsAcyclic hollowTriangle 0 := by
  intro k hk z hz hz0
  refine ⟨cone 0 z, cone_mem_chains (K := hollowTriangle) ⟨singleton_nonempty 0, by decide⟩
    (fun s _ hsk => ⟨insert_nonempty _ _, fun h => ?_⟩) hz, by
      rw [boundary_cone, hz0, map_zero, sub_zero]⟩
  have h1 := card_insert_le 0 s
  rw [h, card_univ, Fintype.card_fin] at h1
  omega

/-- How often an ordered edge of the triangle runs from `0` to `1`. -/
def crossing : List (Fin 3) → ℤ
  | [a, b] => if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0
  | _ => 0

/-- The boundary of a triangle is not acyclic up to degree `1`: its three edges form a cycle that
bounds nothing. -/
theorem not_isAcyclic_hollowTriangle : ¬ IsAcyclic hollowTriangle 1 := by
  intro h
  have hmem : ∀ a b : Fin 3, Finsupp.single [a, b] (1 : ℤ) ∈ chains hollowTriangle 2 := fun a b =>
    (single_mem_chains_iff (l := [a, b]) (List.cons_ne_nil _ _)).2
      ⟨{a, b}, ⟨insert_nonempty _ _, by revert a b; decide⟩, by simp⟩
  obtain ⟨c, hc, h1⟩ := h 2 (by norm_num)
    (Finsupp.single [0, 1] 1 + Finsupp.single [1, 2] 1 + Finsupp.single [2, 0] 1)
    (Submodule.add_mem _ (Submodule.add_mem _ (hmem 0 1) (hmem 1 2)) (hmem 2 0))
    (by rw [map_add, map_add, boundary_edge, boundary_edge, boundary_edge]; abel)
  have h2 : Finsupp.linearCombination ℤ crossing (boundary (Fin 3) c) = 0 := by
    rw [chains, Finsupp.supported_eq_span_single] at hc
    refine Submodule.span_induction
      (p := fun c _ => Finsupp.linearCombination ℤ crossing (boundary (Fin 3) c) = 0) ?_
      (by rw [map_zero, map_zero]) (fun x y _ _ hx hy => by rw [map_add, map_add, hx, hy, add_zero])
      (fun r x _ hx => by rw [map_smul, map_smul, hx, smul_zero]) hc
    rintro - ⟨l, ⟨hl1, hl2⟩, rfl⟩
    obtain rfl | ⟨s, hs, hv⟩ := hl2
    · simp at hl1
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hl1
    have h3 : ({a, b, c} : Finset (Fin 3)) ≠ univ := fun h4 => hs.2 (univ_subset_iff.1 (h4 ▸ by
      intro v hvs
      exact hv v (by simpa using hvs)))
    rw [boundary_triangle, map_add, map_sub, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    clear hl1 hv
    revert a b c
    decide
  rw [h1, map_add, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single] at h2
  revert h2
  decide

end Published3.OrderedChain.Sanity
