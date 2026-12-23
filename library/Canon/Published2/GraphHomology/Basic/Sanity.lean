import Canon.Lemmas.Links2.GraphHomology.Examples
import Canon.Published2.GraphHomology.Basic

/-!
# Tests of the chains and cycles of a graph
-/

namespace Published2.GraphHomology.BasicSanity

open Published2.Graph

variable {V L : Type*} {R : Type*} [CommRing R] {Γ : LinkGraph V L}

/-- The chain of the edge of a segment is one on the edge and minus one on its reverse. -/
theorem pathChain_segment : (pathChain ℚ Graph.segment [true] : Bool → ℚ) true = 1 ∧
    (pathChain ℚ Graph.segment [true] : Bool → ℚ) false = -1 := by
  rw [pathChain_apply, pathChain_apply]
  simp [Graph.segment]

/-- The chain of a path that is run to and fro is zero. -/
theorem pathChain_append_inverse (p : List L) : pathChain R Γ (p ++ inverse Γ p) = 0 := by
  classical
  have h : ∀ e, (inverse Γ p).count e = p.count (Γ.reverse e) := fun e => by
    rw [inverse, List.count_reverse]
    conv_lhs => rw [← Γ.reverse_reverse e]
    exact List.count_map_of_injective _ _ (Function.LeftInverse.injective Γ.reverse_reverse) _
  refine Subtype.ext (funext fun e => ?_)
  rw [pathChain_apply, List.count_append, List.count_append, h, h, Γ.reverse_reverse, add_comm,
    sub_self]
  rfl

/-- The boundary of the edge of a segment is its end minus its start. -/
theorem boundary_segment : boundary ℚ Graph.segment (pathChain ℚ Graph.segment [true]) true = 1 ∧
    boundary ℚ Graph.segment (pathChain ℚ Graph.segment [true]) false = -1 := by
  rw [boundary_pathChain (Γ := Graph.segment) (x := false) (y := true) (p := [true]) ⟨rfl, rfl⟩]
  simp

/-- A path is a cycle if it is closed. -/
theorem pathChain_mem_cycles {x : V} {p : List L} (h : IsEdgePath Γ x p x) :
    (pathChain R Γ p : L → R) ∈ cycles R Γ := by
  classical
  exact ⟨_, (boundary_pathChain h).trans (sub_self _), rfl⟩

/-- A segment has no cycles but zero. -/
theorem cycles_segment : cycles ℚ Graph.segment = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun c hc => ?_
  obtain ⟨⟨-, h⟩, h'⟩ := mem_cycles.1 hc
  have h1 := h' true
  rw [finsum_congr fun e => finsum_eq_if, finsum_eq_sum_of_fintype] at h1
  have h2 : c true = 0 := by simpa [Graph.segment] using h1
  have h3 : c false = -c true := h true
  funext b
  cases b <;> simp [h2, h3]

/-- The cycles of the triangle are the multiples of the path once around. -/
theorem mem_cycles_triangle {c : Fin 3 × Bool → ℚ} :
    c ∈ cycles ℚ triangle ↔ ∃ t, ∀ i, c (i, true) = t ∧ c (i, false) = -t := by
  have h : ∀ x : Fin 3, ∑ᶠ (e) (_ : triangle.target e = x), c e =
      ∑ i, ((if i + 1 = x then c (i, true) else 0) + if i = x then c (i, false) else 0) := fun x => by
    rw [finsum_congr fun e => finsum_eq_if, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Fintype.sum_bool _
  rw [mem_cycles]
  simp only [h]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    have h3 : ∀ i, c (i, false) = -c (i, true) := fun i => h1 (i, true)
    have h4 := h2 0
    have h5 := h2 1
    simp [Fin.sum_univ_three, h3] at h4 h5
    refine ⟨c (0, true), fun i => ?_⟩
    fin_cases i <;> simp [h3] <;> linarith
  · rintro ⟨t, ht⟩
    refine ⟨⟨Set.toFinite _, fun ⟨i, b⟩ => ?_⟩, fun x => ?_⟩
    · cases b <;> simp [triangle, ht]
    · simp only [ht]
      fin_cases x <;> simp [Fin.sum_univ_three]

/-- In a bouquet of circles every chain is a cycle. -/
theorem cycles_rose {ι : Type*} [Finite ι] : cycles R (rose ι) = chains R (rose ι) :=
  Submodule.ext fun _ => mem_cycles_of_unit.trans ⟨fun h => ⟨Set.toFinite _, h⟩, fun h => h.2⟩

end Published2.GraphHomology.BasicSanity
