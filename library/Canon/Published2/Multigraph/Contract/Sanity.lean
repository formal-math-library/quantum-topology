import Canon.Lemmas.Graph.TutteDeletionContraction
import Canon.Published2.Multigraph.Contract
import Mathlib.Combinatorics.Graph.Simple

/-!
# Tests for the contraction of an edge

* Values: contracting an edge of a triangle gives two parallel edges; contracting one of two
  parallel edges gives a loop; contracting the only edge between two vertices leaves one vertex,
  whereas deleting it leaves two.
* The edges of `G / e` and their ends; two vertices of `G` become equal in `G / e` only when they
  are the ends of `e`; a finite graph loses exactly one vertex if `e` is not a loop.
* For a loop, and for something that is not an edge, contraction is deletion.
* Contraction commutes with the deletion and with the contraction of another edge.
* The Tutte polynomial of a finite multigraph is the sum of those of `G` without `e` and of `G / e`
  if `e` is neither a loop nor a bridge.
-/

namespace Published2.Multigraph.ContractSanity

open Graph

variable {α β : Type*} {G : Graph α β} {e f : β} {x y : α}

/-- Two vertices of `G` become the same vertex of `G / e` exactly when they are equal or are the
two ends of `e`. -/
theorem mk_eq_mk_iff :
    Quot.mk (G.IsLink e) x = Quot.mk (G.IsLink e) y ↔ x = y ∨ G.IsLink e x y := by
  refine ⟨fun h => ?_, fun h => h.elim (fun h => h ▸ rfl) fun h => Quot.sound h⟩
  replace h := Quot.eqvGen_exact h
  induction h with
  | rel _ _ h => exact .inr h
  | refl => exact .inl rfl
  | symm _ _ _ ih => exact ih.imp Eq.symm IsLink.symm
  | trans _ _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | h₁
    · exact ih₂
    · rcases ih₂ with rfl | h₂
      · exact .inr h₁
      · exact .inl (h₁.symm.right_unique h₂)

/-- The vertices of `G / e` are the classes of the vertices of `G`. -/
theorem vertexSet_contract : V(contract G e) = Quot.mk (G.IsLink e) '' V(G) :=
  rfl

/-- The edges of `G / e` are the edges of `G` other than `e`. -/
theorem edgeSet_contract : E(contract G e) = E(G) \ {e} :=
  rfl

/-- An edge other than `e` that joins `x` and `y` in `G` joins their classes in `G / e`, and these
are all the links of `G / e`. -/
theorem isLink_contract {X Y : Quot (G.IsLink e)} :
    (contract G e).IsLink f X Y ↔
      f ≠ e ∧ ∃ x y, G.IsLink f x y ∧ Quot.mk _ x = X ∧ Quot.mk _ y = Y := by
  simp [contract, Relation.Map, and_comm]

/-- A finite graph loses exactly one vertex when an edge with two different ends is contracted. -/
theorem ncard_vertexSet_contract (hG : V(G).Finite) (h : G.IsLink e x y) (hxy : x ≠ y) :
    V(contract G e).ncard + 1 = V(G).ncard := by
  have h₁ : V(contract G e) = Quot.mk (G.IsLink e) '' (V(G) \ {y}) := by
    ext X
    constructor
    · rintro ⟨z, hz, rfl⟩
      by_cases hzy : z = y
      · exact ⟨x, ⟨h.left_mem, hxy⟩, hzy ▸ Quot.sound h⟩
      · exact ⟨z, ⟨hz, hzy⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz.1, rfl⟩
  have h₂ : Set.InjOn (Quot.mk (G.IsLink e)) (V(G) \ {y}) := by
    rintro a ⟨-, ha⟩ b ⟨-, hb⟩ hab
    refine (mk_eq_mk_iff.mp hab).resolve_right fun h' => ?_
    rcases h'.eq_and_eq_or_eq_and_eq h with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · exact hb rfl
    · exact ha rfl
  rw [h₁, h₂.ncard_image, Set.ncard_sdiff_singleton_add_one h.right_mem hG]

/-- For a loop `e`, contraction is deletion: different vertices stay different, and `G / e` is the
graph `G` without `e`. -/
theorem contract_of_isLoopAt (h : G.IsLoopAt e x) :
    Function.Injective (Quot.mk (G.IsLink e)) ∧
      contract G e = (G.deleteEdges {e}).map (Quot.mk (G.IsLink e)) := by
  refine ⟨fun a b hab => (mk_eq_mk_iff.mp hab).elim id fun h' => ?_, ?_⟩
  · rw [← h.eq_of_inc h'.inc_left, ← h.eq_of_inc h'.inc_right]
  · refine Graph.ext rfl fun f X Y => ?_
    simp only [isLink_contract, map_isLink, Relation.Map, deleteEdges_isLink,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨hf, a, b, hab, ha, hb⟩ => ⟨a, b, ⟨hab, hf⟩, ha, hb⟩,
      fun ⟨a, b, ⟨hab, hf⟩, ha, hb⟩ => ⟨hf, a, b, hab, ha, hb⟩⟩

/-- If `e` is not an edge of `G`, nothing changes: different vertices stay different and all edges
keep their ends. -/
theorem contract_of_notMem (h : e ∉ E(G)) :
    Function.Injective (Quot.mk (G.IsLink e)) ∧ contract G e = G.map (Quot.mk (G.IsLink e)) := by
  refine ⟨fun a b hab => (mk_eq_mk_iff.mp hab).elim id fun h' => (h h'.edge_mem).elim, ?_⟩
  refine Graph.ext rfl fun f X Y => ?_
  simp only [isLink_contract, map_isLink, Relation.Map, and_iff_right_iff_imp]
  rintro ⟨a, b, hab, -, -⟩ rfl
  exact h hab.edge_mem

/-- Contracting one of two parallel edges turns the other into a loop. -/
theorem contract_parallel :
    contract (banana (0 : ℕ) 1 ({0, 1} : Set ℕ)) 0 = bouquet (Quot.mk _ 0) {1} := by
  have h : (Quot.mk _ 1 : Quot ((banana (0 : ℕ) 1 ({0, 1} : Set ℕ)).IsLink 0)) = Quot.mk _ 0 :=
    Quot.sound (by simp)
  refine Graph.ext ?_ fun f X Y => ?_
  · rw [vertexSet_contract, vertexSet_banana, Set.image_pair, h, vertexSet_banana]
  · simp only [isLink_contract, banana_isLink]
    constructor
    · rintro ⟨hf, a, b, ⟨h₁, h₂⟩, rfl, rfl⟩
      refine ⟨by simpa [hf] using h₁, ?_⟩
      rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h]
    · rintro ⟨rfl, h₂⟩
      exact ⟨by simp, 0, 1, by simp, by simpa using (by tauto : Quot.mk _ 0 = X), by rw [h]; tauto⟩

/-- Contracting one edge of a triangle gives two parallel edges between two different vertices. -/
theorem contract_triangle :
    contract (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))) s(0, 1) =
        banana (Quot.mk _ 0) (Quot.mk _ 2) {s(0, 2), s(1, 2)} ∧
      (Quot.mk _ 0 : Quot ((ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).IsLink s(0, 1))) ≠
        Quot.mk _ 2 := by
  have h : (Quot.mk _ 1 : Quot ((ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).IsLink s(0, 1))) =
      Quot.mk _ 0 := Quot.sound (by simp [ofSimpleGraph])
  refine ⟨Graph.ext ?_ fun f X Y => ?_, fun h' => ?_⟩
  · refine Set.ext fun X => ⟨?_, ?_⟩
    · rintro ⟨x, -, rfl⟩
      fin_cases x
      exacts [.inl rfl, .inl h, .inr rfl]
    · rintro (rfl | rfl)
      exacts [⟨0, trivial, rfl⟩, ⟨2, trivial, rfl⟩]
  · rw [isLink_contract, banana_isLink]
    constructor
    · rintro ⟨hf, a, b, ⟨rfl, hab⟩, rfl, rfl⟩
      fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
    · rintro ⟨rfl | rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨by decide, 0, 2, by simp [ofSimpleGraph], rfl, rfl⟩
      · exact ⟨by decide, 2, 0, by simp [ofSimpleGraph, Sym2.eq_swap], rfl, rfl⟩
      · exact ⟨by decide, 1, 2, by simp [ofSimpleGraph], h, rfl⟩
      · exact ⟨by decide, 2, 1, by simp [ofSimpleGraph, Sym2.eq_swap], rfl, h⟩
  · rw [mk_eq_mk_iff] at h'
    simp [ofSimpleGraph] at h'

/-- Contraction is not deletion: two vertices joined by one edge become one vertex when the edge is
contracted, and stay two vertices when it is deleted. -/
theorem ncard_contract_bridge :
    V(contract (banana (0 : ℕ) 1 ({0} : Set ℕ)) 0).ncard = 1 ∧
      V((banana (0 : ℕ) 1 ({0} : Set ℕ)).deleteEdges {0}).ncard = 2 := by
  have h : V(banana (0 : ℕ) 1 ({0} : Set ℕ)).ncard = 2 := Set.ncard_pair zero_ne_one
  refine ⟨?_, h⟩
  have := ncard_vertexSet_contract (G := banana (0 : ℕ) 1 ({0} : Set ℕ)) (e := 0) (x := 0) (y := 1)
    (Set.toFinite {0, 1}) (by simp) zero_ne_one
  omega

/-- Contracting `e` and then `f` gives the same graph as contracting `f` and then `e`, up to the
names of the vertices. -/
theorem contract_contract (G : Graph α β) (e f : β) :
    ∃ φ : Quot ((contract G e).IsLink f) ≃ Quot ((contract G f).IsLink e),
      (∀ x : α, φ (Quot.mk _ (Quot.mk _ x)) = Quot.mk _ (Quot.mk _ x)) ∧
        (contract (contract G e) f).map φ = contract (contract G f) e := by
  have key (e f : β) : ∃ φ : Quot ((contract G e).IsLink f) → Quot ((contract G f).IsLink e),
      ∀ x : α, φ (Quot.mk _ (Quot.mk _ x)) = Quot.mk _ (Quot.mk _ x) := by
    refine ⟨Quot.lift (Quot.lift (fun x => Quot.mk _ (Quot.mk _ x)) fun a b h => ?_) ?_,
      fun _ => rfl⟩
    · by_cases hef : e = f
      · subst hef
        exact congrArg _ (Quot.sound h)
      · exact Quot.sound (isLink_contract.mpr ⟨hef, a, b, h, rfl, rfl⟩)
    · intro A B h
      obtain ⟨-, a, b, h', rfl, rfl⟩ := isLink_contract.mp h
      exact congrArg (Quot.mk _) (Quot.sound h')
  obtain ⟨φ, hφ⟩ := key e f
  obtain ⟨ψ, hψ⟩ := key f e
  refine ⟨⟨φ, ψ, ?_, ?_⟩, hφ, Graph.ext ?_ fun g X Y => ?_⟩
  · rintro ⟨⟨x⟩⟩
    exact (congrArg ψ (hφ x)).trans (hψ x)
  · rintro ⟨⟨x⟩⟩
    exact (congrArg φ (hψ x)).trans (hφ x)
  · simp only [vertexSet_map, vertexSet_contract, Set.image_image]
    exact Set.image_congr fun x _ => hφ x
  · simp only [map_isLink, Relation.Map, isLink_contract]
    constructor
    · rintro ⟨_, _, ⟨hf, _, _, ⟨he, a, b, h, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩
      exact ⟨he, _, _, ⟨hf, a, b, h, rfl, rfl⟩, (hφ a).symm, (hφ b).symm⟩
    · rintro ⟨he, _, _, ⟨hf, a, b, h, rfl, rfl⟩, rfl, rfl⟩
      exact ⟨_, _, ⟨hf, _, _, ⟨he, a, b, h, rfl, rfl⟩, rfl, rfl⟩, hφ a, hφ b⟩

/-- For two different edges, deleting one and contracting the other can be done in either order. -/
theorem contract_deleteEdges (G : Graph α β) (hef : e ≠ f) :
    ∃ φ : Quot ((G.deleteEdges {f}).IsLink e) ≃ Quot (G.IsLink e),
      (∀ x : α, φ (Quot.mk _ x) = Quot.mk _ x) ∧
        (contract (G.deleteEdges {f}) e).map φ = (contract G e).deleteEdges {f} := by
  have h (a b : α) : (G.deleteEdges {f}).IsLink e a b ↔ G.IsLink e a b := by simp [hef]
  refine ⟨Quot.congrRight h, fun _ => rfl, Graph.ext ?_ fun g X Y => ?_⟩
  · simp only [vertexSet_map, vertexSet_contract, vertexSet_deleteEdges, Set.image_image]
    rfl
  · simp only [map_isLink, Relation.Map, isLink_contract, deleteEdges_isLink,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, ⟨he, a, b, ⟨h, hf⟩, rfl, rfl⟩, rfl, rfl⟩
      exact ⟨⟨he, a, b, h, rfl, rfl⟩, hf⟩
    · rintro ⟨⟨he, a, b, h, rfl, rfl⟩, hf⟩
      exact ⟨_, _, ⟨he, a, b, ⟨h, hf⟩, rfl, rfl⟩, rfl, rfl⟩

/-- Deletion and contraction for the Tutte polynomial: if `e` has two different ends and deleting
it does not raise the number of components, then `T(G) = T(G without e) + T(G / e)`. -/
theorem tuttePolynomial_eq_add_contract (hV : V(G).Finite) (hE : E(G).Finite)
    (h : G.IsLink e x y) (hxy : x ≠ y)
    (hb : (G.deleteEdges {e}).numComponentsB = G.numComponentsB) :
    G.tuttePolynomialB = (G.deleteEdges {e}).tuttePolynomialB + (contract G e).tuttePolynomialB := by
  refine tuttePolynomial_eq_deleteEdges_add_contract hV hE h hxy (fun a _ b _ => ?_) hb
  rw [mk_eq_mk_iff, h.isLink_iff]
  tauto

end Published2.Multigraph.ContractSanity
