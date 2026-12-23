import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FlipGluing
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.Density.FlipReach
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.Density.FlipWalk
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ClusterBounds

/-!
# The chambers of triangulations are dense

An exponent is carried along a chain of flips by the tropical mutation. If the walks of its opposite
have no loop, the flips that lower the total of its crossings end at a triangulation where it is
non-negative on every interior edge. In particular this holds for `K x + 1`, for `K` in the
multiples of some positive integer, so such chambers come near every exponent.

## Main definitions

* `Canon.IdealTriangulation.IsExponentFlip`

## Main results

* `Canon.IdealTriangulation.exists_exponentFlips_nonneg`
* `Canon.IdealTriangulation.exists_exponentFlips_smul_add_one_nonneg`
-/

noncomputable section

namespace Canon

open Function

namespace TriangleGluing

variable {E E' F : Type*} {G : TriangleGluing E F} (e : E ≃ E')

lemma isBoundarySide_relabel (s : F × Fin 3) :
    (G.relabel e).IsBoundarySide s ↔ G.IsBoundarySide s := by
  simp [IsBoundarySide, IsBoundaryEdge, incidences, relabel]

variable [Finite F]

lemma glueSide_relabel (s : F × Fin 3) : (G.relabel e).glueSide s = G.glueSide s := by
  by_cases h : G.glueSide s = s
  · rw [h, glueSide_eq_self_iff, isBoundarySide_relabel, ← glueSide_eq_self_iff]
    exact h
  · exact glueSide_eq_of_side_eq h (congrArg e (side_glueSide s))

lemma fanShift_relabel (x : E' → ℤ) (ρ : F × Fin 3 → ℤ) (s : F × Fin 3) :
    (G.relabel e).fanShift x ρ s = G.fanShift (fun a => x (e a)) ρ s := by
  by_cases hs : G.IsBoundarySide s
  · rw [fanShift_of_isBoundarySide hs,
      fanShift_of_isBoundarySide ((isBoundarySide_relabel e s).2 hs)]
  · rw [fanShift_of_not_isBoundarySide hs,
      fanShift_of_not_isBoundarySide (mt (isBoundarySide_relabel e s).1 hs), glueSide_relabel]
    rfl

lemma isFanReach_relabel {x : E' → ℤ} {ρ : F × Fin 3 → ℤ} :
    (G.relabel e).IsFanReach x ρ ↔ G.IsFanReach (fun a => x (e a)) ρ := by
  simp [IsFanReach, fanShift_relabel]

lemma crossings_relabel (x : E' → ℤ) (ρ : F × Fin 3 → ℤ) (s : F × Fin 3) :
    (G.relabel e).crossings x ρ s = G.crossings (fun a => x (e a)) ρ s := by
  simp [crossings, fanShift_relabel]

lemma shearStep_relabel (x : E' → ℤ) :
    (G.relabel e).shearStep x = G.shearStep fun a => x (e a) := by
  funext p
  simp only [shearStep, glueSide_relabel]
  rfl

lemma walksFor_relabel {x : E' → ℤ} {k : ℕ} {p : (F × Fin 3) × ℤ} :
    (G.relabel e).WalksFor x k p ↔ G.WalksFor (fun a => x (e a)) k p := by
  simp [WalksFor, shearStep_relabel, isBoundarySide_relabel]

end TriangleGluing

namespace IdealTriangulation

open TriangleGluing MarkedSurface

variable {S : MarkedSurface}

/-- A diagonal exchange that keeps the other edges and has the links of its exchange relation,
with an exponent carried by the tropical mutation at the exchanged edge. -/
def IsExponentFlip (p q : Σ T : IdealTriangulation S, Fin T.numEdges → ℤ) : Prop :=
  ∃ (f₁ : Fin p.1.numFaces) (k₁ : Fin 3) (f₂ : Fin p.1.numFaces) (k₂ : Fin 3)
    (hn : p.1.numEdges = q.1.numEdges) (X Y A B C D : Link S) (τ σ₁ σ₂ : ℤ),
    f₁ ≠ f₂ ∧ p.1.side f₁ k₁ = p.1.side f₂ k₂ ∧ p.1.IsFlip q.1 (p.1.side f₁ k₁) ∧
    (∀ j, j ≠ p.1.side f₁ k₁ → q.1.edge (Fin.cast hn j) = p.1.edge j) ∧
    q.1.IsEdgeLink (Fin.cast hn (p.1.side f₁ k₁)) Y ∧
    p.1.ExchangeLinks f₁ k₁ f₂ k₂ X Y A B C D τ σ₁ σ₂ ∧
    ∀ j, q.2 (Fin.cast hn j) = p.1.gluing.flipExponent (p.1.side f₁ k₁) p.2 j

/-- **Descent by flips**: an exponent whose opposite has no looping walk is carried by flips to an
exponent that is non-negative on the interior edges. -/
theorem exists_exponentFlips_nonneg (hb : S.BoundaryMarked) (hflips : HasExchangeFlips S)
    (T : IdealTriangulation S) (x : Fin T.numEdges → ℤ)
    (hloop : ∀ p k, 0 < k → (T.gluing.shearStep fun a => -x a)^[k] p = p →
      ¬T.gluing.WalksFor (fun a => -x a) k p) :
    ∃ q, Relation.ReflTransGen IsExponentFlip ⟨T, x⟩ q ∧
      ∀ j ∈ q.1.gluing.interiorEdges, 0 ≤ q.2 j := by
  obtain ⟨ρ, hρ⟩ := exists_isFanReach (T.not_transGen_nextCorner hb) x
  induction hN : (∑ s, T.gluing.crossings x ρ s).toNat using Nat.strong_induction_on
    generalizing T with
  | _ N ih =>
    by_cases hz : ∀ s, T.gluing.crossings x ρ s = 0
    · refine ⟨⟨T, x⟩, .refl, fun j hj => ?_⟩
      obtain ⟨f, k, -, -, -, rfl, -⟩ := T.exists_side_eq_side hb hj
      refine hρ.nonneg_of_crossings_eq_zero (s := (f, k)) (fun h => ?_) (hz _)
      have h' : T.gluing.IsInteriorEdge (T.side f k) := by
        simpa [TriangleGluing.interiorEdges] using hj
      rw [IsBoundarySide, TriangleGluing.IsBoundaryEdge] at h
      rw [TriangleGluing.IsInteriorEdge] at h'
      exact absurd (h.symm.trans h') (by decide)
    push Not at hz
    obtain ⟨s₀, hs₀⟩ := hz
    have hpos : 0 < T.gluing.crossings x ρ s₀ := (le_max_left _ _).lt_of_ne (Ne.symm hs₀)
    obtain ⟨h, hh, hlt⟩ := hρ.exists_flipCrossings_lt hloop hpos
    have hne := fst_glueSide_ne (T.not_transGen_nextCorner hb) hh
    have hside : T.side h.1 h.2 = T.side (T.gluing.glueSide h).1 (T.gluing.glueSide h).2 :=
      (side_glueSide (G := T.gluing) h).symm
    obtain ⟨T', hn, X, Y, A, B, C, D, τ, σ₁, σ₂, hflip, hedge, hY, hE⟩ :=
      hflips T h.1 h.2 _ _ hne.symm hside
    obtain ⟨hn', hG⟩ := hflip.gluing_isFlip
    let x' : Fin T'.numEdges → ℤ := fun a =>
      T.gluing.flipExponent (T.side h.1 h.2) x (finCongr hn' a)
    obtain ⟨σ, ρ', -, hreach, hoff, hon⟩ := hG.exists_isFanReach hρ (k := h) rfl
    rw [isFanReach_relabel] at hreach
    simp only [crossings_relabel] at hoff hon
    have hstep : IsExponentFlip ⟨T, x⟩ ⟨T', x'⟩ :=
      ⟨h.1, h.2, _, _, hn, X, Y, A, B, C, D, τ, σ₁, σ₂, hne.symm, hside, hflip, hedge, hY, hE,
        fun j => congrArg (T.gluing.flipExponent _ x) (Fin.ext rfl)⟩
    have hdrop : ∑ p, T'.gluing.crossings x' ρ' p < ∑ s, T.gluing.crossings x ρ s := by
      rw [← σ.sum_comp]
      refine Finset.sum_lt_sum (fun s _ => ?_) ⟨h, Finset.mem_univ _, (hon h rfl).trans_lt hlt⟩
      by_cases hs : T.gluing.side s.1 s.2 = T.gluing.side h.1 h.2
      · refine (hon s hs).le.trans ?_
        rcases side_eq_side_iff.1 hs with rfl | rfl
        · exact hlt.le
        · exact hlt.le.trans (IsFanReach.crossings_glueSide h).ge
      · exact (hoff s hs).le
    have hloop' : ∀ p k, 0 < k → (T'.gluing.shearStep fun a => -x' a)^[k] p = p →
        ¬T'.gluing.WalksFor (fun a => -x' a) k p := fun p k hk hp hw => by
      refine hG.forall_not_walksFor hloop p k hk ?_ ?_
      · rw [shearStep_relabel]
        exact hp
      · rw [walksFor_relabel]
        exact hw
    have hnn : 0 ≤ ∑ p, T'.gluing.crossings x' ρ' p :=
      Finset.sum_nonneg fun p _ => le_max_left _ _
    obtain ⟨q, hq, hq'⟩ := ih _ (by omega) T' x' hloop' ρ' hreach rfl
    exact ⟨q, .head hstep hq, hq'⟩

/-- **Density of the chambers**: for every exponent `x` some multiples `K` make `K x + 1`
non-negative on the interior edges of a triangulation reached by flips. -/
theorem exists_exponentFlips_smul_add_one_nonneg (hb : S.BoundaryMarked)
    (hflips : HasExchangeFlips S) (T : IdealTriangulation S) (x : Fin T.numEdges → ℤ) :
    ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ K : ℕ, 0 < K → K₀ ∣ K →
      ∃ q, Relation.ReflTransGen IsExponentFlip ⟨T, fun a => (K : ℤ) * x a + 1⟩ q ∧
        ∀ j ∈ q.1.gluing.interiorEdges, 0 ≤ q.2 j := by
  obtain ⟨K₀, hK₀, h⟩ := exists_forall_not_periodic (T.not_transGen_nextCorner hb) fun a => -x a
  refine ⟨K₀, hK₀, fun K hK hdvd => exists_exponentFlips_nonneg hb hflips T _ ?_⟩
  intro p k hk hp hw
  have e : (fun a => -((K : ℤ) * x a + 1)) = fun a => (K : ℤ) * -x a + -1 := funext fun a => by ring
  rw [e] at hp hw
  exact h K hK hdvd (-1) (.inr rfl) p k hk hp hw

end IdealTriangulation

end Canon

end
