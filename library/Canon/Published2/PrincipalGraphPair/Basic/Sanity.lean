import Canon.Lemmas.Links2.PrincipalGraphPair.Basic
import Canon.PrincipalGraph.Haagerup
import Canon.Published2.PrincipalGraphPair.Basic
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-!
# Tests of pairs of principal graphs

The Haagerup pair with its dual data and its 4-partite graph, the two stars of a finite group acting
on a factor, and first properties: the base vertices are self-dual, the two graphs have equally many
vertices at every odd depth, and a biunitary connection forces the associativity constraint.
-/

namespace Published2.PrincipalGraphPair.Sanity

open Published2.PointedGraph

/-! ### The Haagerup pair -/

theorem isLevel_haagerup : IsLevel PointedGraph.haagerup ![0, 1, 2, 3, 4, 5, 6, 4, 5, 6] :=
  ⟨rfl, by decide, by decide⟩

theorem isLevel_haagerupDual : IsLevel PointedGraph.haagerupDual ![0, 1, 2, 3, 4, 4, 5, 5] :=
  ⟨rfl, by decide, by decide⟩

/-- The Haagerup pair with a given duality between the vertices `0`, …, `9` and `0`, …, `7`. -/
def haagerupPair (f : Fin 10 ⊕ Fin 8 → Fin 10 ⊕ Fin 8) (hf : ∀ x, f (f x) = x)
    (h : ∀ x, Sum.elim ![0, 1, 2, 3, 4, 5, 6, 4, 5, 6] ![0, 1, 2, 3, 4, 4, 5, 5] (f x) =
      Sum.elim ![0, 1, 2, 3, 4, 5, 6, 4, 5, 6] ![0, 1, 2, 3, 4, 4, 5, 5] x)
    (hl : ∀ v, (f (.inl v)).isLeft ↔ Even (![0, 1, 2, 3, 4, 5, 6, 4, 5, 6] v))
    (hr : ∀ w, (f (.inr w)).isRight ↔ Even (![0, 1, 2, 3, 4, 4, 5, 5] w)) :
    PrincipalGraphPair (Fin 10) (Fin 8) where
  principal := .haagerup
  dualPrincipal := .haagerupDual
  isConnected_principal := isLevel_haagerup.isConnected
  isConnected_dualPrincipal := isLevel_haagerupDual.isConnected
  depth_ne_principal _ _ := isLevel_haagerup.depth_ne
  depth_ne_dualPrincipal _ _ := isLevel_haagerupDual.depth_ne
  dual := f
  dual_dual := hf
  depth_dual x := by
    have key : ∀ y, Sum.elim (depth PointedGraph.haagerup) (depth PointedGraph.haagerupDual) y =
        (Sum.elim ![0, 1, 2, 3, 4, 5, 6, 4, 5, 6] ![0, 1, 2, 3, 4, 4, 5, 5] y : ℕ) :=
      Sum.rec isLevel_haagerup.depth_eq isLevel_haagerupDual.depth_eq
    rw [key, key, h]
  isLeft_dual_inl v := (hl v).trans (isLevel_haagerup.mem_evenVertices v).symm
  isRight_dual_inr w := (hr w).trans (isLevel_haagerupDual.mem_evenVertices w).symm

/-- The Haagerup pair: the far ends `6` and `9` are dual to each other, all other even vertices are
self-dual, and the odd vertices of equal depth are dual in their order. -/
def haagerup : PrincipalGraphPair (Fin 10) (Fin 8) :=
  haagerupPair (Sum.elim
      ![.inl 0, .inr 1, .inl 2, .inr 3, .inl 4, .inr 6, .inl 9, .inl 7, .inr 7, .inl 6]
      ![.inr 0, .inl 1, .inr 2, .inl 3, .inr 4, .inr 5, .inl 5, .inl 8])
    (by decide) (by decide) (by decide) (by decide)

/-- The same graphs with all even vertices self-dual. -/
def untwisted : PrincipalGraphPair (Fin 10) (Fin 8) :=
  haagerupPair (Sum.elim
      ![.inl 0, .inr 1, .inl 2, .inr 3, .inl 4, .inr 6, .inl 6, .inl 7, .inr 7, .inl 9]
      ![.inr 0, .inl 1, .inr 2, .inl 3, .inr 4, .inr 5, .inl 5, .inl 8])
    (by decide) (by decide) (by decide) (by decide)

/-- The Haagerup pair satisfies the associativity constraint. -/
theorem isAssociative_haagerup : haagerup.IsAssociative := by
  rw [isAssociative_iff]
  decide

/-- With all even vertices self-dual it fails. -/
theorem not_isAssociative_untwisted : ¬ untwisted.IsAssociative := by
  rw [isAssociative_iff]
  decide

/-- The vertical edges of the 4-partite graph of the Haagerup pair. -/
theorem card_edge_haagerup (d : Fin 10 ⊕ Fin 8 → ℝ) (hd : ∀ x, 0 < d x) (v : Fin 10)
    (w : Fin 8) : Fintype.card ((haagerup.fourGraphs d hd).Edge v w) =
      if (v, w) ∈ [(0, 1), (2, 1), (2, 3), (4, 3), (7, 3), (4, 6), (9, 6), (7, 7), (6, 7),
        (1, 0), (1, 2), (3, 2), (3, 4), (3, 5), (5, 4), (8, 4)] then 1 else 0 := by
  rw [card_edge_fourGraphs]
  revert v w
  decide

/-! ### The stars of a group -/

/-- A star: a centre joined to the leaf `i` by `m i` edges. -/
def star {ι : Type} (m : ι → ℕ) (i₀ : ι) : PointedGraph (Option ι) where
  adj
    | none, some i => m i
    | some i, none => m i
    | _, _ => 0
  adj_comm := by rintro (_ | i) (_ | j) <;> rfl
  base := some i₀

theorem isLevel_star {ι : Type} [DecidableEq ι] {m : ι → ℕ} (hm : ∀ i, m i ≠ 0) (i₀ : ι) :
    IsLevel (star m i₀) fun x => x.elim 1 fun i => if i = i₀ then 0 else 2 where
  base := by simp [star]
  adj := by
    rintro (_ | i) (_ | j) h <;> simp [star] at h ⊢
    exacts [em _, (em _).symm]
  down := by
    rintro (_ | i) h
    · exact ⟨some i₀, hm i₀, by simp⟩
    · exact ⟨none, hm i, by simpa [star] using h⟩

open Classical in
/-- The pair of a finite group that acts on a factor by outer automorphisms: a star whose leaves are
the elements of the group, an element being dual to its inverse, and a star whose leaves are joined
to the centre by `n j` edges and are self-dual. -/
def groupPair (G : Type) [Group G] {κ : Type} (n : κ → ℕ) (hn : ∀ j, n j ≠ 0) (j₀ : κ) :
    PrincipalGraphPair (Option G) (Option κ) where
  principal := star (fun _ => 1) 1
  dualPrincipal := star n j₀
  isConnected_principal := (isLevel_star (by simp) _).isConnected
  isConnected_dualPrincipal := (isLevel_star hn _).isConnected
  depth_ne_principal _ _ := (isLevel_star (by simp) _).depth_ne
  depth_ne_dualPrincipal _ _ := (isLevel_star hn _).depth_ne
  dual
    | .inl none => .inr none
    | .inl (some g) => .inl (some g⁻¹)
    | .inr none => .inl none
    | .inr (some j) => .inr (some j)
  dual_dual := by rintro ((_ | g) | (_ | j)) <;> simp
  depth_dual := by
    rintro ((_ | g) | (_ | j)) <;>
      simp [(isLevel_star (fun _ : G => one_ne_zero) 1).depth_eq, (isLevel_star hn j₀).depth_eq]
  isLeft_dual_inl := by
    rintro (_ | g) <;> simp [(isLevel_star (fun _ : G => one_ne_zero) 1).mem_evenVertices]
    split_ifs <;> decide
  isRight_dual_inr := by
    rintro (_ | g) <;> simp [(isLevel_star hn j₀).mem_evenVertices]
    split_ifs <;> decide

/-- For these stars the associativity constraint says that the order of the group is the sum of the
squares of the multiplicities. -/
theorem isAssociative_groupPair_iff {G : Type} [Group G] [Fintype G] {κ : Type} [Fintype κ]
    (n : κ → ℕ) (hn : ∀ j, n j ≠ 0) (j₀ : κ) :
    (groupPair G n hn j₀).IsAssociative ↔ Fintype.card G = ∑ j, n j ^ 2 := by
  rw [isAssociative_iff]
  constructor
  · intro h
    have := h (.inl none) (.inr none)
    simpa [groupPair, adj, star, Fintype.sum_option, sq] using this
  · rintro h ((_ | g) | (_ | j)) ((_ | g') | (_ | j')) <;>
      simp [groupPair, adj, star, Fintype.sum_option, ← sq, h]

/-- The group `S₃` with the dimensions `1`, `1`, `2` of its irreducible representations satisfies
it. -/
theorem isAssociative_permThree :
    (groupPair (Equiv.Perm (Fin 3)) ![1, 1, 2] (by decide) 0).IsAssociative := by
  rw [isAssociative_groupPair_iff]
  decide

/-- Stars with six and with three leaves and without multiple edges do not. -/
theorem not_isAssociative_permThree :
    ¬ (groupPair (Equiv.Perm (Fin 3)) ![1, 1, 1] (by decide) 0).IsAssociative := by
  rw [isAssociative_groupPair_iff]
  decide

/-! ### Properties -/

section General

variable {V W : Type} (P : PrincipalGraphPair V W)

/-- The base vertices are self-dual. -/
theorem dual_base : P.dual (.inl P.principal.base) = .inl P.principal.base := by
  have h1 := (P.isLeft_dual_inl P.principal.base).2 ⟨0, Even.zero, depth_base _⟩
  have h2 := P.depth_dual (.inl P.principal.base)
  revert h1 h2
  cases P.dual (.inl P.principal.base) with
  | inl v =>
    intro _ h2
    rw [Sum.elim_inl, Sum.elim_inl, depth_base] at h2
    rw [SimpleGraph.edist_eq_zero_iff.1 h2]
  | inr w => exact fun h => by simp at h

/-- The dual of an odd vertex lies in the other graph and has the same depth. -/
theorem exists_dual_eq_inr {n : ℕ} (hn : Odd n) {v : V} (hv : depth P.principal v = n) :
    ∃ w, P.dual (.inl v) = .inr w ∧ depth P.dualPrincipal w = n := by
  have h1 := P.isLeft_dual_inl v
  have h2 := P.depth_dual (.inl v)
  have h3 : v ∉ evenVertices P.principal := by
    rintro ⟨m, hm, h⟩
    obtain rfl : m = n := Nat.cast_injective (h.symm.trans hv)
    exact Nat.not_even_iff_odd.2 hn hm
  revert h1 h2
  cases P.dual (.inl v) with
  | inl v' => exact fun h1 => absurd (h1.1 rfl) h3
  | inr w => exact fun _ h2 => ⟨w, rfl, h2.trans hv⟩

/-- The two graphs have equally many vertices at every odd depth. -/
theorem nonempty_equiv_odd {n : ℕ} (hn : Odd n) :
    Nonempty ({v // depth P.principal v = n} ≃ {w // depth P.dualPrincipal w = n}) := by
  choose f hf hf' using fun v : {v // depth P.principal v = n} => exists_dual_eq_inr P hn v.2
  choose g hg hg' using fun w : {w // depth P.dualPrincipal w = n} =>
    exists_dual_eq_inr P.swap hn w.2
  have hP : Function.Injective P.dual := Function.LeftInverse.injective P.dual_dual
  have hQ : Function.Injective P.swap.dual := Function.LeftInverse.injective P.swap.dual_dual
  refine Function.Embedding.antisymm ⟨fun v => ⟨f v, hf' v⟩, fun v v' h => ?_⟩
    ⟨fun w => ⟨g w, hg' w⟩, fun w w' h => ?_⟩
  · have h' : f v = f v' := congrArg Subtype.val h
    exact Subtype.ext (Sum.inl_injective (hP ((hf v).trans (h' ▸ (hf v').symm))))
  · have h' : g w = g w' := congrArg Subtype.val h
    exact Subtype.ext (Sum.inl_injective (hQ ((hg w).trans (h' ▸ (hg w').symm))))

/-- Exchanging the graphs twice gives the pair back. -/
theorem swap_swap : P.swap.swap = P := by
  cases P
  simp [swap]

/-- The number of vertical edges does not change when the graphs are exchanged. -/
theorem card_edge_swap (d : V ⊕ W → ℝ) (hd : ∀ x, 0 < d x) (e : W ⊕ V → ℝ) (he : ∀ x, 0 < e x)
    (v : V) (w : W) : Fintype.card ((P.swap.fourGraphs e he).Edge w v) =
      Fintype.card ((P.fourGraphs d hd).Edge v w) := by
  rw [card_edge_fourGraphs, card_edge_fourGraphs, P.adj_comm]
  simp only [swap, Sum.swap_inl, Sum.swap_inr]
  cases P.dual (.inl v) <;> cases P.dual (.inr w) <;> rfl

/-- A biunitary connection on the 4-partite graph forces the associativity constraint. -/
theorem isAssociative_of_isBiunitary [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {d : V ⊕ W → ℝ} {hd : ∀ x, 0 < d x} {α : (P.fourGraphs d hd).Connection} (h : α.IsBiunitary) :
    P.IsAssociative := by
  have key : ∀ a d', ∑ c, P.adj (P.dual (.inl a)) (P.dual (.inr c)) * P.dualPrincipal.adj c d' =
      ∑ b, P.principal.adj a b * P.adj (P.dual (.inl b)) (P.dual (.inr d')) := by
    intro a d'
    have := Matrix.square_of_invertible _ _ (h.block_mul_conjTranspose a d')
      (h.conjTranspose_mul_block a d')
    simp only [Fintype.card_sigma, Fintype.card_prod, card_edge_fourGraphs, Fintype.card_fin]
      at this
    exact this
  rw [isAssociative_iff]
  rintro (a | d') (a' | d'') <;> rw [Fintype.sum_sum_type, Fintype.sum_sum_type] <;>
    simp only [adj_dual_inl_inl, adj_dual_inr_inr]
  · simp [adj]
  · simpa [adj] using (key a d'').symm
  · have := key a' d'
    simp only [adj_comm P (P.dual (.inl _)) (P.dual (.inr _)),
      P.dualPrincipal.adj_comm _ d', P.principal.adj_comm a', mul_comm] at this ⊢
    simpa [adj] using this
  · simp [adj]

end General

end Published2.PrincipalGraphPair.Sanity
