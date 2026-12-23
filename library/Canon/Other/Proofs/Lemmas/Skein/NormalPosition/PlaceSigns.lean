import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.SidePlaces
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.StateSum

/-!
# Signs at the places of the sides

For ends put in the places of the sides, states are read as sets of negative places: the sum of
the signs on a side counts these twice down from all, and at a corner the arc of a place comes in
through its place on the next side.

## Main definitions

* `Canon.SurfaceGluing.placesWhere`: the places whose ends have a property.

## Main results

* `Canon.signSum_eq_sub_two_mul`
* `Canon.SurfaceGluing.place_nextSide_eq`
-/

noncomputable section

open scoped Manifold

namespace Canon

open Finset in
/-- A sum of signs over places counts the negative ones twice down from all. -/
theorem signSum_eq_sub_two_mul {P K : Type*} [Fintype P] [DecidableEq K] {onEdge : P → K}
    (s : P → ℤˣ) {e : K} {n : ℕ} (g : Fin n ≃ {p // onEdge p = e})
    [DecidablePred fun i => ∃ hi : i < n, s (g ⟨i, hi⟩).1 = -1] :
    signSum onEdge s e = (n : ℤ) -
      2 * ((range n).filter fun i => ∃ hi : i < n, s (g ⟨i, hi⟩).1 = -1).card := by
  rw [signSum, Finset.sum_subtype _ (p := fun p => onEdge p = e) (fun p => by simp),
    ← Equiv.sum_comp g, card_filter, ← Fin.sum_univ_eq_sum_range
      (fun i => if ∃ hi : i < n, s (g ⟨i, hi⟩).1 = -1 then 1 else 0)]
  push_cast
  rw [mul_sum, eq_sub_iff_add_eq, ← sum_add_distrib]
  conv_rhs => rw [← Fintype.card_fin n, ← card_univ, card_eq_sum_ones, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rcases Int.units_eq_one_or (s (g i).1) with h | h
  · rw [h, if_neg fun ⟨_, h'⟩ => by rw [h] at h'; exact absurd h' (by decide)]
    norm_num
  · rw [h, if_pos ⟨i.isLt, h⟩]
    norm_num

namespace SurfaceGluing

open Skein TriangleGluing IdealTriangulation

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)}
  {β : ∀ k, Tangle (G.piece k).punctured}
  {c : Fin T.numFaces × Fin 3 → ℕ} {Φ : Fin T.numFaces ≃ Fin G.numPieces}
  {E : ∀ f, Fin 3 ≃ Fin (Tp (Φ f)).numEdges}
  (place : ∀ l : Fin T.numFaces × Fin 3, Fin (sideCount c l) ≃
    {p : (β (Φ l.1)).End // (Tp (Φ l.1)).endEdge (β (Φ l.1)) p = E l.1 l.2})

/-- The places whose ends have a property. -/
def placesWhere (q : (Σ k, (β k).End) → Prop) (l : Fin T.numFaces × Fin 3) (p : ℕ) :
    Prop :=
  ∃ hp : p < sideCount c l, q ⟨Φ l.1, (place l ⟨p, hp⟩).1⟩

/-- Every end has a place. -/
lemma exists_place (k : Fin G.numPieces) (p : (β k).End) :
    ∃ l i, (⟨k, p⟩ : Σ k, (β k).End) = ⟨Φ l.1, (place l i).1⟩ := by
  obtain ⟨f, rfl⟩ := Φ.surjective k
  refine ⟨(f, (E f).symm ((Tp (Φ f)).endEdge (β (Φ f)) p)),
    (place _).symm ⟨p, ((E f).apply_symm_apply _).symm⟩, ?_⟩
  simp

/-- An end has one place. -/
lemma place_inj {l l' : Fin T.numFaces × Fin 3} {i : Fin (sideCount c l)}
    {i' : Fin (sideCount c l')}
    (e : (⟨Φ l.1, (place l i).1⟩ : Σ k, (β k).End) = ⟨Φ l'.1, (place l' i').1⟩) :
    l = l' ∧ (i : ℕ) = i' := by
  obtain ⟨f, n⟩ := l
  obtain ⟨f', n'⟩ := l'
  obtain ⟨e₁, e₂⟩ := Sigma.mk.inj e
  obtain rfl := Φ.injective e₁
  have e₃ := eq_of_heq e₂
  obtain rfl : n = n' := (E f).injective
    ((place (f, n) i).2.symm.trans (e₃ ▸ (place (f, n') i').2))
  exact ⟨rfl, congrArg Fin.val ((place (f, n)).injective (Subtype.ext e₃))⟩

/-- The two ends of the arc at a place of a corner, and which of them comes in. -/
lemma place_nextSide_eq (b : ∀ k, Fin (β k).numArcs → Bool)
    (hb : ∀ k i, ∃ f n, (Tp k).side f (n + 1) = (Tp k).endEdge (β k) (i, b k i) ∧
      (Tp k).side f n = (Tp k).endEdge (β k) (i, !b k i))
    (hrot : ∀ f f₀, ∃ d, ∀ m, E f m = (Tp (Φ f)).side f₀ (m + d))
    (hcorner : ∀ k (p : Fin (sideCount c k)) (q : Fin (sideCount c (nextSide k))), (p : ℕ) < c k →
      (p : ℕ) + q + 1 = sideCount c (nextSide k) →
      (place (nextSide k) q).1 = ((place k p).1.1, !(place k p).1.2))
    {l : Fin T.numFaces × Fin 3} (p : Fin (sideCount c l)) (q : Fin (sideCount c (nextSide l)))
    (hp : (p : ℕ) < c l) (hpq : (p : ℕ) + q + 1 = sideCount c (nextSide l)) :
    (place l p).1 = ((place l p).1.1, !b (Φ l.1) (place l p).1.1) ∧
      (place (nextSide l) q).1 = ((place l p).1.1, b (Φ l.1) (place l p).1.1) := by
  have e := hcorner l p q hp hpq
  suffices hx : b (Φ l.1) (place l p).1.1 = !(place l p).1.2 by
    rw [e, hx, Bool.not_not]
    exact ⟨rfl, rfl⟩
  have eout := (place l p).2
  have ein := (place (nextSide l) q).2
  rw [e] at ein
  generalize ((place l p).1 : (β (Φ l.1)).End) = P at eout ein
  obtain ⟨i, x⟩ := P
  obtain ⟨f₀, n, h₁, h₂⟩ := hb (Φ l.1) i
  obtain ⟨d, hd⟩ := hrot l.1 f₀
  have hEs : ∀ m, (Tp (Φ l.1)).side f₀ m = E l.1 (m - d) := fun m => by rw [hd, sub_add_cancel]
  rw [hEs] at h₁ h₂
  refine (Bool.eq_or_eq_not (b (Φ l.1) i) x).resolve_left fun hx => ?_
  rw [hx] at h₁ h₂
  have a₁ : n + 1 - d = l.2 := (E l.1).injective (h₁.trans eout)
  have a₂ : n - d = l.2 + 1 := (E l.1).injective (h₂.trans ein)
  exact (show ∀ n d m : Fin 3, n + 1 - d = m → n - d ≠ m + 1 by decide) n d _ a₁ a₂

end SurfaceGluing

end Canon
