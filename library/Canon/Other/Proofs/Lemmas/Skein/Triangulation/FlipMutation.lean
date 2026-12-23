import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.ExchangeMatrix
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.Adjacency
import Canon.Other.Proofs.Skein.ChekhovFock.Seed
import Mathlib.Tactic.Abel

/-!
# Diagonal exchanges mutate the exchange matrix

When no corner comes back to itself on turning anticlockwise, every interior edge separates two
faces, the two diagonally opposite pairs of sides of its square are disjoint, and exchanging it
changes the exchange matrix of the triangulation by mutation at that edge.

## Main results

* `Canon.TriangleGluing.IsFlip.interiorEdges_eq`;
* `Canon.TriangleGluing.IsFlip.skewAdjacency_eq`;
* `Canon.TriangleGluing.IsFlip.clusterExchangeMatrix_eq`;
* `Canon.TriangleGluing.exists_isSquare`, `Canon.TriangleGluing.exists_isFlip`.
-/

namespace Canon.TriangleGluing

variable {E F F' : Type*} {G : TriangleGluing E F} {G' : TriangleGluing E F'} {i j k l m : E}

/-- The number of sides of a face that lie on a given edge. -/
def faceIncidence [DecidableEq E] (t : Fin 3 → E) (e : E) : ℕ :=
  ∑ n, if t n = e then 1 else 0

/-- The number of sides on an edge does not depend on where the numbering of the face starts. -/
theorem faceIncidence_congr [DecidableEq E] {s t : Fin 3 → E} (h : IsRotation s t) (e : E) :
    faceIncidence s e = faceIncidence t e :=
  h.sum_eq fun _ b => if b = e then 1 else 0

/-- The sides on an edge of the face with sides `a, b, c`. -/
theorem faceIncidence_triple [DecidableEq E] (a b c e : E) : faceIncidence ![a, b, c] e =
    (if a = e then 1 else 0) + (if b = e then 1 else 0) + (if c = e then 1 else 0) := by
  simp only [faceIncidence, Fin.sum_univ_three]
  rfl

/-- The sides on an edge are counted face by face. -/
theorem ncard_eq_sum_faceIncidence [DecidableEq E] [Fintype F] (side : F → Fin 3 → E) (e : E) :
    {p : F × Fin 3 | side p.1 p.2 = e}.ncard = ∑ f, faceIncidence (side f) e := by
  classical
  rw [Set.ncard_eq_toFinset_card', show (∑ f, faceIncidence (side f) e) =
    ∑ p : F × Fin 3, if side p.1 p.2 = e then 1 else 0 from
      (Fintype.sum_prod_type' fun f n => if side f n = e then 1 else 0).symm, Finset.sum_boole]
  simp

/-- An exchange keeps the number of sides on each edge. -/
theorem sum_faceIncidence_of_exchange [DecidableEq E] [Fintype F] [Fintype F']
    (side : F → Fin 3 → E) (side' : F' → Fin 3 → E) (π : F ≃ F') {T₁ T₂ : F} (hne : T₁ ≠ T₂)
    (h₁ : IsRotation (side T₁) ![l, k, i]) (h₂ : IsRotation (side T₂) ![j, m, i])
    (h₁' : IsRotation (side' (π T₁)) ![m, l, i]) (h₂' : IsRotation (side' (π T₂)) ![k, j, i])
    (hf : ∀ f, f ≠ T₁ → f ≠ T₂ → IsRotation (side' (π f)) (side f)) (e : E) :
    ∑ f, faceIncidence (side' f) e = ∑ f, faceIncidence (side f) e := by
  have := Classical.decEq F
  have hT₂ : T₂ ∈ Finset.univ.erase T₁ := by simp [hne.symm]
  rw [← π.sum_comp, ← Finset.add_sum_erase _ _ (Finset.mem_univ T₁),
    ← Finset.add_sum_erase _ _ hT₂, ← Finset.add_sum_erase _ _ (Finset.mem_univ T₁),
    ← Finset.add_sum_erase _ (fun f => faceIncidence (side f) e) hT₂, faceIncidence_congr h₁,
    faceIncidence_congr h₂, faceIncidence_congr h₁', faceIncidence_congr h₂',
    Finset.sum_congr rfl fun f hf' => faceIncidence_congr
      (hf f (Finset.mem_erase.1 (Finset.mem_erase.1 hf').2).1 (Finset.mem_erase.1 hf').1) e]
  simp only [faceIncidence_triple]
  ring

/-- After an exchange each edge has as many sides on it as before. -/
theorem IsFlip.ncard_incidences_eq [Finite F] (h : G.IsFlip G' i) (e : E) :
    (G'.incidences e).ncard = (G.incidences e).ncard := by
  classical
  obtain ⟨j, k, l, m, T₁, T₂, π, hne, h₁, h₂, h₁', h₂', hf⟩ := h
  have := Fintype.ofFinite F
  have := Fintype.ofEquiv F π
  rw [incidences, incidences, ncard_eq_sum_faceIncidence, ncard_eq_sum_faceIncidence]
  exact sum_faceIncidence_of_exchange _ _ π hne h₁ h₂ h₁' h₂' hf e

/-- An exchange keeps the interior edges. -/
theorem IsFlip.interiorEdges_eq [Fintype E] [Finite F] (h : G.IsFlip G' i) :
    G'.interiorEdges = G.interiorEdges := by
  ext e
  simp [interiorEdges, IsInteriorEdge, h.ncard_incidences_eq e]

/-- An exchanged edge is an interior edge. -/
theorem IsFlip.mem_interiorEdges [Fintype E] (h : G.IsFlip G' i) : i ∈ G.interiorEdges := by
  obtain ⟨j, k, l, m, T₁, T₂, π, hne, ⟨d₁, h₁⟩, ⟨d₂, h₂⟩, -⟩ := h
  have : G.incidences i = {(T₁, 2 - d₁), (T₂, 2 - d₂)} := by
    ext ⟨f, n⟩
    refine ⟨fun hp => incidence_of_square hne h₁ h₂ hp, ?_⟩
    rintro (h | h) <;> simp [incidences, Prod.mk.injEq] at h ⊢ <;> simp [h, h₁, h₂]
  simp [interiorEdges, IsInteriorEdge, this, hne]

/-- Without a cycle of corners about a vertex, sides of a square that follow one another round
either face, or that meet at an end of the diagonal, are different edges. -/
theorem IsSquare.sides_ne (hsq : G.IsSquare i j k l m)
    (hc : ∀ c, ¬ Relation.TransGen G.NextCorner c c) : j ≠ k ∧ j ≠ m ∧ l ≠ k ∧ l ≠ m := by
  obtain ⟨T₁, T₂, hne, ⟨d₁, h₁⟩, ⟨d₂, h₂⟩⟩ := hsq
  have a : ∀ d : Fin 3, 2 - d + 1 + d = 0 ∧ 1 - d + 1 + d = 2 ∧ 0 - d + 1 + d = 1 :=
    fun d => by refine ⟨?_, ?_, ?_⟩ <;> abel
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have s₁ : G.NextCorner (T₁, 1 - d₁) (T₂, 2 - d₂) :=
      ⟨by simp only [h₁, h₂, (a d₂).1, sub_add_cancel]; simp [e], by simp [hne.symm]⟩
    have s₂ : G.NextCorner (T₂, 2 - d₂) (T₁, 1 - d₁) :=
      ⟨by simp only [h₁, h₂, (a d₁).2.1, sub_add_cancel]; simp, by simp [hne]⟩
    exact hc _ (.tail (.single s₁) s₂)
  · exact hc (T₂, 0 - d₂) (.single
      ⟨by simp only [h₂, (a d₂).2.2, sub_add_cancel]; simp [e], by simp⟩)
  · exact hc (T₁, 0 - d₁) (.single
      ⟨by simp only [h₁, (a d₁).2.2, sub_add_cancel]; simp [e], by simp⟩)
  · have s₁ : G.NextCorner (T₂, 1 - d₂) (T₁, 2 - d₁) :=
      ⟨by simp only [h₁, h₂, (a d₁).1, sub_add_cancel]; simp [e], by simp [hne]⟩
    have s₂ : G.NextCorner (T₁, 2 - d₁) (T₂, 1 - d₂) :=
      ⟨by simp only [h₁, h₂, (a d₂).2.1, sub_add_cancel]; simp, by simp [hne.symm]⟩
    exact hc _ (.tail (.single s₁) s₂)

/-- The skew adjacency matrix after an exchange, when no corner comes back to itself, is the
mutation at the exchanged edge of the matrix before. -/
theorem IsFlip.skewAdjacency_eq [DecidableEq E] [Finite F]
    (hc : ∀ c, ¬ Relation.TransGen G.NextCorner c c) (h : G.IsFlip G' i) (x y : E) :
    G'.skewAdjacency x y = if x = i ∨ y = i then -G.skewAdjacency x y else
      G.skewAdjacency x y +
        (|G.skewAdjacency x i| * G.skewAdjacency i y +
          G.skewAdjacency x i * |G.skewAdjacency i y|) / 2 := by
  obtain ⟨j, k, l, m, T₁, T₂, π, hne, h₁, h₂, h₁', h₂', hf⟩ := h
  have := Fintype.ofFinite F
  have := Fintype.ofEquiv F π
  have hsq : G.IsSquare i j k l m := ⟨T₁, T₂, hne, h₁, h₂⟩
  obtain ⟨hj, hk, hl, hm⟩ := side_ne_of_square hsq
  obtain ⟨hjk, hjm, hlk, hlm⟩ := hsq.sides_ne hc
  have anti : ∀ a b, G.skewAdjacency a b = -G.skewAdjacency b a := fun a b => by
    simp [skewAdjacency]
  have hii : G.skewAdjacency i i = 0 := by simp [skewAdjacency]
  have shift : ∀ a, a ≠ i → exchangeShift i k m a = max (G.skewAdjacency i a) 0 := fun a ha => by
    rw [skewAdjacency_row_of_square hsq]
    simp only [exchangeShift, if_neg (Ne.symm ha), mul_zero, sub_zero]
    by_cases e₁ : k = a
    · subst e₁; simp [hjk, hlk]; split <;> simp
    by_cases e₂ : m = a
    · subst e₂; simp [hjm, hlm, e₁]
    simp [e₁, e₂]
    split <;> split <;> simp
  have shift_i : exchangeShift i k m i = -2 := by simp [exchangeShift, hk, hm]
  rw [skewAdjacency_of_exchange G' π hne h₁ h₂ h₁' h₂' hf]
  by_cases hx : x = i
  · subst hx; rw [if_pos (.inl rfl), shift_i, hii]; ring
  by_cases hy : y = i
  · subst hy; rw [if_pos (.inr rfl), shift_i, hii, anti y x]; ring
  rw [if_neg (by simp [hx, hy]), shift x hx, shift y hy, abs_mul_add_mul_abs_ediv_two, anti x i]
  rcases le_total 0 (G.skewAdjacency i x) with a | a <;>
    rcases le_total 0 (G.skewAdjacency i y) with b | b <;>
    simp [a, b] <;> ring

/-- The exchange matrix after an exchange, when no corner comes back to itself, is the mutation at
the exchanged edge of the exchange matrix before. -/
theorem IsFlip.clusterExchangeMatrix_eq [DecidableEq E] [Fintype E] [Finite F]
    (hc : ∀ c, ¬ Relation.TransGen G.NextCorner c c) (h : G.IsFlip G' i) (x : E)
    (y : G'.interiorEdges) :
    G'.clusterExchangeMatrix x y = mutateExchangeMatrix G.clusterExchangeMatrix
      ⟨i, h.mem_interiorEdges⟩ x ⟨y, h.interiorEdges_eq ▸ y.2⟩ := by
  simp only [clusterExchangeMatrix, mutateExchangeMatrix, h.skewAdjacency_eq hc, Subtype.mk.injEq]
  split
  · rfl
  · simp only [abs_mul_add_mul_abs_ediv_two, neg_neg]
    ring

/-- Without a cycle of corners every interior edge is the diagonal of a square. -/
theorem exists_isSquare (hc : ∀ c, ¬ Relation.TransGen G.NextCorner c c)
    (hi : G.IsInteriorEdge i) : ∃ j k l m, G.IsSquare i j k l m := by
  obtain ⟨⟨f, a⟩, ⟨g, b⟩, hab, hs⟩ := Set.ncard_eq_two.1 hi
  have hf : G.side f a = i := (hs ▸ Or.inl rfl : (f, a) ∈ G.incidences i)
  have hg : G.side g b = i := (hs ▸ Or.inr rfl : (g, b) ∈ G.incidences i)
  have hfg : f ≠ g := by
    rintro rfl
    rcases (by omega : b = a + 1 ∨ a = b + 1 ∨ a = b) with rfl | rfl | rfl
    · exact hc (f, a) (.single ⟨hg.trans hf.symm, by simp⟩)
    · exact hc (f, b) (.single ⟨hf.trans hg.symm, by simp⟩)
    · exact hab rfl
  refine ⟨G.side g (b + 1), G.side f (a + 2), G.side f (a + 1), G.side g (b + 2), f, g, hfg,
    ⟨2 - a, ?_⟩, ⟨2 - b, ?_⟩⟩ <;> intro n
  · obtain ⟨d, rfl⟩ : ∃ d, n = a + d := ⟨n - a, (add_sub_cancel a n).symm⟩
    rw [show a + d + (2 - a) = d + 2 by abel]
    fin_cases d <;> simp [hf]
  · obtain ⟨d, rfl⟩ : ∃ d, n = b + d := ⟨n - b, (add_sub_cancel b n).symm⟩
    rw [show b + d + (2 - b) = d + 2 by abel]
    fin_cases d <;> simp [hg]

/-- An edge that is the diagonal of a square has a diagonal exchange. -/
theorem IsSquare.exists_isFlip [Finite F] (hsq : G.IsSquare i j k l m) :
    ∃ G'' : TriangleGluing E F, G.IsFlip G'' i := by
  classical
  obtain ⟨T₁, T₂, hne, h₁, h₂⟩ := hsq
  have := Fintype.ofFinite F
  let side : F → Fin 3 → E := fun f =>
    if f = T₁ then ![m, l, i] else if f = T₂ then ![k, j, i] else G.side f
  have self : ∀ s : Fin 3 → E, IsRotation s s := fun s => ⟨0, fun n => by rw [add_zero]⟩
  have e₁ : side T₁ = ![m, l, i] := if_pos rfl
  have e₂ : side T₂ = ![k, j, i] := by simp [side, hne.symm]
  have e₃ : ∀ f, f ≠ T₁ → f ≠ T₂ → side f = G.side f := fun f a b => by simp [side, a, b]
  have hn : ∀ e, {p : F × Fin 3 | side p.1 p.2 = e}.ncard =
      {p : F × Fin 3 | G.side p.1 p.2 = e}.ncard := fun e => by
    rw [ncard_eq_sum_faceIncidence, ncard_eq_sum_faceIncidence]
    exact sum_faceIncidence_of_exchange G.side side (Equiv.refl F) hne h₁ h₂
      (by simp [e₁, self]) (by simp [e₂, self]) (fun f a b => by simp [e₃ f a b, self]) e
  refine ⟨⟨side, fun e => by rw [hn]; exact G.ncard_incidences e⟩, j, k, l, m, T₁, T₂,
    Equiv.refl F, hne, h₁, h₂, ?_, ?_, fun f a b => ?_⟩
  · simpa [e₁] using self _
  · simpa [e₂] using self _
  · simpa [e₃ f a b] using self _

/-- Without a cycle of corners every interior edge has a diagonal exchange. -/
theorem exists_isFlip [Finite F] (hc : ∀ c, ¬ Relation.TransGen G.NextCorner c c)
    (hi : G.IsInteriorEdge i) : ∃ G'' : TriangleGluing E F, G.IsFlip G'' i := by
  obtain ⟨j, k, l, m, hsq⟩ := exists_isSquare hc hi
  exact hsq.exists_isFlip

end Canon.TriangleGluing
