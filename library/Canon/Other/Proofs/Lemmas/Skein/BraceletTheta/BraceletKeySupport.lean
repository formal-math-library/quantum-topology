import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.BraceletStratum
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.ChamberTransfer
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.ComponentColouring

/-!
# The key inequalities on the support of a bracelet

In the seed of a triangulation, let loops and a multicurve of arcs have bangles whose exponents
are those of dominated signings of their colourings, and be their lead and, for a loop, its
opposite where no segment changes sign. Then a pointed expansion of the product of Chebyshev
polynomials of the loops and of the arcs has the key inequalities on its support, the witnesses
being degrees of signings of the colouring of the bangle.

## Main definitions

* `Canon.TriangleGluing.dominatedExponents`
* `Canon.TriangleGluing.signingDegrees`

## Main results

* `Canon.TriangleGluing.eq_zero_or_eq_full_of_pairing_eq_zero`
* `Canon.TriangleGluing.IsComponentLabelling.exists_flipDegree`
* `Canon.TriangleGluing.IsComponentLabelling.pairing_edgeCoordinate_eq_zero`
* `Canon.TriangleGluing.IsComponentLabelling.isKeySupport_bracelet`
-/

noncomputable section

open Finset Matrix
open scoped LaurentPolynomial

namespace Canon

/-- The key inequalities with witnesses in a set hold with witnesses in a larger one. -/
theorem QuantumSeed.IsKeySupport.mono {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι}
    {k : Type*} [CommRing k] {v : kˣ} {D : Type*} [DivisionRing D] [Algebra k D]
    {R : Type*} [Zero R] {S : QuantumSeed v D ex} {m : ι → ℤ} {P : (ex →₀ ℕ) → R}
    {N N' : Set (ex →₀ ℕ)} (h : S.IsKeySupport m P N) (hN : N ⊆ N') : S.IsKeySupport m P N' :=
  ⟨h.apply_zero_ne, h.pairing_le, fun n hn hn' =>
    let ⟨κ, hle, hκ, hlt⟩ := h.exists_below n hn hn'
    ⟨κ, hle, hN hκ, hlt⟩⟩

namespace TriangleGluing

variable {E F : Type*} (G : TriangleGluing E F) [Fintype E]

open scoped Classical in
/-- The exponents `m + B n` of the degrees `n` counting the negative places of the dominated
signings of a colouring, with `m` the coordinates of its exponent. -/
def dominatedExponents (c : F × Fin 3 → ℕ) : Set (E → ℤ) :=
  {α | ∃ (M M' : F × Fin 3 → ℕ → Prop) (k : E → ℕ) (n : G.interiorEdges →₀ ℕ),
    G.IsDominatedSigning c M M' ∧
    (∀ h, k (G.side h.1 h.2) = ((range (sideCount c h)).filter (M h)).card) ∧
    (∀ j : G.interiorEdges, n j = k j) ∧
    α = G.edgeCoordinate (G.edgeSum fun l => (c l : ℤ)) +
      QuantumSeed.seriesExponent G.clusterExchangeMatrix n}

open scoped Classical in
/-- The degrees counting the negative places of the signings of a colouring. -/
def signingDegrees (c : F × Fin 3 → ℕ) : Set (G.interiorEdges →₀ ℕ) :=
  {n | ∃ (M : F × Fin 3 → ℕ → Prop) (k : E → ℕ), G.IsSigning c M ∧
    (∀ h, k (G.side h.1 h.2) = ((range (sideCount c h)).filter (M h)).card) ∧
    ∀ j : G.interiorEdges, n j = k j}

variable {G}

/-- The degree zero is that of the signing without negative places. -/
theorem zero_mem_signingDegrees (c : F × Fin 3 → ℕ) : 0 ∈ G.signingDegrees c := by
  classical
  exact ⟨fun _ _ => False, 0, ⟨fun _ _ _ _ _ => Iff.rfl, fun _ _ _ _ h => h, fun _ _ _ h => h⟩,
    fun _ => by simp, fun _ => rfl⟩

variable [Fintype F]

open scoped Classical in
/-- **The stratum of one component.** If the strands of a colouring have no set of interior spots
closed along them but the empty and possibly the full one, an exponent of a dominated signing that
pairs to zero is the lead, or the opposite of it if the full set is interior. -/
theorem eq_zero_or_eq_full_of_pairing_eq_zero (hG : ∀ l, ¬Relation.TransGen G.NextCorner l l)
    {c : F × Fin 3 → ℕ} (hc : G.IsCornerData fun l => (c l : ℤ))
    (hconn : ∀ A : Spot c → Prop, (∀ q, A (otherEnd c q) ↔ A q) →
      (∀ q, A (glueSpot hc q) ↔ A q) → (∀ q, G.IsBoundarySide q.1 → ¬A q) →
      (∀ q, A q) ∨ ∀ q, ¬A q)
    {α : E → ℤ} (hα : α ∈ G.dominatedExponents c) :
    G.edgeCoordinate (G.edgeSum fun l => (c l : ℤ)) ⬝ᵥ G.orientationMatrix *ᵥ α < 0 ∨
      α = G.edgeCoordinate (G.edgeSum fun l => (c l : ℤ)) ∨
      (α = -G.edgeCoordinate (G.edgeSum fun l => (c l : ℤ)) ∧
        ∀ q : Spot c, ¬G.IsBoundarySide q.1) := by
  obtain ⟨M, M', k, n, hM, hk, hn, rfl⟩ := hα
  set g := G.edgeCoordinate (G.edgeSum fun l => (c l : ℤ)) with hg
  have hskew : g ⬝ᵥ G.orientationMatrix *ᵥ g = 0 := by
    have h : G.orientationMatrixᵀ = -G.orientationMatrix := by
      ext i j
      simp [orientationMatrix]
    have h' : g ⬝ᵥ G.orientationMatrix *ᵥ g = -(g ⬝ᵥ G.orientationMatrix *ᵥ g) := by
      conv_lhs => rw [dotProduct_comm, ← Matrix.vecMul_transpose, ← dotProduct_mulVec, h,
        Matrix.neg_mulVec, dotProduct_neg]
    omega
  rw [Matrix.mulVec_add, dotProduct_add, hskew, zero_add]
  rcases (hM.seriesPairing_edgeCoordinate_nonpos hc k hG hk n hn).lt_or_eq with hlt | heq
  · exact Or.inl hlt
  right
  have hsum : ∑ e, g e * k e = 0 := by
    have := heq.symm
    rw [hM.sum_mul_negative k hk g, ← mul_right_inj' (four_ne_zero : (4 : ℤ) ≠ 0), mul_zero]
    rw [← Eq.trans (seriesPairing_clusterExchangeMatrix hG n g).symm this.symm]
    simp only [hn]
  obtain ⟨-, hMs, hu⟩ := hM.eq_of_sum_eq_zero hc k hk hsum
  rcases hconn (IsNegativeSpot M) (hMs.isNegativeSpot_otherEnd hu)
    (hMs.isNegativeSpot_glueSpot hc) (fun q hq => hMs.not_isNegativeSpot hq) with hall | hnone
  · right
    refine ⟨?_, fun q hq => hMs.not_isNegativeSpot hq (hall q)⟩
    have hneg : negativeSegments c M = c := funext fun l => by
      rw [negativeSegments, filter_true_of_mem fun j hj =>
        (isNegativeSpot_strandEnd_false (M := M) ⟨l, ⟨j, mem_range.1 hj⟩⟩).1 (hall _), card_range]
    funext e
    have := hMs.clusterExchangeMatrix_mulVec_negative hc hu k hk e
    rw [hneg, ← hg] at this
    simp only [Pi.add_apply, Pi.neg_apply, QuantumSeed.seriesExponent, hn]
    rw [this]
    ring
  · left
    have hn0 : n = 0 := Finsupp.ext fun j => by
      obtain ⟨h, hh⟩ := G.exists_side_eq (j : E)
      rw [hn j, ← hh, hk h, Finsupp.coe_zero, Pi.zero_apply, ← card_filter_isNegativeSpot,
        card_eq_zero, filter_eq_empty_iff]
      exact fun q _ hq => hnone q hq.1
    rw [hn0, QuantumSeed.seriesExponent_zero, add_zero]

namespace IsComponentLabelling

variable {J : Type*} {cW : F × Fin 3 → ℕ} {hcW : G.IsCornerData fun l => (cW l : ℤ)}
  {c : J → F × Fin 3 → ℕ} {w : J → ℕ} {lab : Spot cW → J}
  (h : IsComponentLabelling hcW w c lab)
include h

open scoped Classical in
/-- **The degree of a flip.** Flipping closed components has a degree `n` whose exponent is minus
twice their weighted leads and which pairs to zero with every lead. -/
theorem exists_flipDegree (hw : ∀ o, 1 ≤ w o) (hG : ∀ l, ¬Relation.TransGen G.NextCorner l l)
    (A : Finset J) (hA : ∀ q, lab q ∈ A → ¬G.IsBoundarySide q.1) :
    ∃ (M : F × Fin 3 → ℕ → Prop) (k : E → ℕ) (n : G.interiorEdges →₀ ℕ), G.IsSigning cW M ∧
      (∀ l, ∀ j < cW l, M l j → M (nextSide l) (sideCount cW (nextSide l) - 1 - j)) ∧
      (∀ q, IsNegativeSpot M q ↔ lab q ∈ A) ∧
      (∀ l, k (G.side l.1 l.2) = ((range (sideCount cW l)).filter (M l)).card) ∧
      (∀ j : G.interiorEdges, n j = k j) ∧
      QuantumSeed.seriesExponent G.clusterExchangeMatrix n =
        -∑ o ∈ A, (2 * (w o : ℤ)) • G.edgeCoordinate (G.edgeSum fun l => (c o l : ℤ)) ∧
      ∀ o, QuantumSeed.seriesPairing G.clusterExchangeMatrix G.orientationMatrix n
        (G.edgeCoordinate (G.edgeSum fun l => (c o l : ℤ))) = 0 := by
  obtain ⟨M, hM, hu, hMA, hcard⟩ := h.exists_isSigning_flip A hA
  let k : E → ℕ := fun e => ((range (sideCount cW (G.exists_side_eq e).choose)).filter
    (M (G.exists_side_eq e).choose)).card
  have hk : ∀ l, k (G.side l.1 l.2) = ((range (sideCount cW l)).filter (M l)).card := fun l =>
    hM.card_negative_eq_of_side_eq hcW (G.exists_side_eq (G.side l.1 l.2)).choose_spec.symm
  refine ⟨M, k, Finsupp.equivFunOnFinite.symm fun j => k j, hM, hu, hMA, hk, fun _ => rfl, ?_,
    fun o => ?_⟩
  · have hkc : (fun e => (k e : ℤ)) =
        G.edgeSum fun l => ∑ o ∈ A, (w o : ℤ) * (c o l : ℤ) := funext fun e => by
      obtain ⟨l, rfl⟩ := G.exists_side_eq e
      rw [hk, hcard, edgeSum_side fun a b eab => by
        simp only [← sum_add_distrib, ← mul_add]
        exact sum_congr rfl fun o _ => by rw [h.isCornerData_component (hw o) a b eab]]
      push_cast
      simp only [← sum_add_distrib, mul_add]
    funext e
    have := hM.clusterExchangeMatrix_mulVec_negative hcW hu k hk e
    rw [funext (hM.edgeSum_negativeSegments hcW hu k hk), hkc,
      edgeCoordinate_sum A _ _ fun o _ => h.isCornerData_component (hw o)] at this
    simp only [QuantumSeed.seriesExponent, Finsupp.coe_equivFunOnFinite_symm]
    rw [this]
    simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum,
      ← sum_neg_distrib]
    exact sum_congr rfl fun o _ => by ring
  · rw [seriesPairing_clusterExchangeMatrix hG]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    rw [← hM.isDominatedSigning.sum_mul_negative k hk,
      h.sum_edgeCoordinate_mul_eq_zero o (hw o) A hA k fun l => (hk l).trans (hcard l), mul_zero]

variable {k : Type*} [CommRing k] {v : kˣ} {D : Type*} [DivisionRing D] [Algebra k D]
  [DecidableEq E] {S : QuantumSeed v D G.interiorEdges}

/-- The coordinates of a component pair to zero with those of a closed one. -/
theorem pairing_edgeCoordinate_eq_zero (hΛ : S.Λ = G.orientationMatrix) (hw : ∀ o, 1 ≤ w o)
    (hG : ∀ l, ¬Relation.TransGen G.NextCorner l l) {o' : J}
    (hint : ∀ q, lab q = o' → ¬G.IsBoundarySide q.1) (o : J) :
    S.pairing (G.edgeCoordinate (G.edgeSum fun l => (c o l : ℤ)))
      (G.edgeCoordinate (G.edgeSum fun l => (c o' l : ℤ))) = 0 := by
  classical
  obtain ⟨M, k', n, -, -, -, -, -, hn, h0⟩ := h.exists_flipDegree hw hG {o'}
    fun q hq => hint q (mem_singleton.1 hq)
  have h2 := h0 o
  rw [QuantumSeed.seriesPairing, hn, sum_singleton, Matrix.mulVec_neg, Matrix.mulVec_smul,
    dotProduct_neg, dotProduct_smul, neg_eq_zero, smul_eq_mul, ← hΛ] at h2
  exact (mul_eq_zero.1 h2).resolve_left (by have := hw o'; omega)

/-- The coordinates of a closed component with a spot are not zero. -/
theorem edgeCoordinate_ne_zero (hB : S.B = G.clusterExchangeMatrix) (hw : ∀ o, 1 ≤ w o)
    (hG : ∀ l, ¬Relation.TransGen G.NextCorner l l) {o : J}
    (hint : ∀ q, lab q = o → ¬G.IsBoundarySide q.1) (hne : ∃ q, lab q = o) :
    G.edgeCoordinate (G.edgeSum fun l => (c o l : ℤ)) ≠ 0 := fun h0 => by
  classical
  obtain ⟨M, k', n, hM, -, hMA, hk, hn', hn, -⟩ := h.exists_flipDegree hw hG {o}
    fun q hq => hint q (mem_singleton.1 hq)
  obtain ⟨q, hq⟩ := hne
  have hint' : G.side q.1.1 q.1.2 ∈ G.interiorEdges := by
    rw [interiorEdges, Set.Finite.mem_toFinset]
    exact (G.ncard_incidences _).resolve_left (hint q hq)
  have hn0 : n = 0 := S.seriesExponent_injective (by
    rw [hB, hn, sum_singleton, h0, smul_zero, neg_zero, QuantumSeed.seriesExponent_zero])
  have := hn' ⟨_, hint'⟩
  rw [hn0, Finsupp.coe_zero, Pi.zero_apply, hk, ← card_filter_isNegativeSpot, eq_comm,
    card_eq_zero, filter_eq_empty_iff] at this
  exact this (mem_univ q) ⟨(hMA q).2 (mem_singleton.2 hq), rfl⟩

end IsComponentLabelling

open QuantumSeed Submodule Polynomial in
open scoped Classical in
/-- **The key inequalities for a bracelet.** In the seed of a triangulation let `x j` be loops and
`y` arcs such that the bangle of every weighting lies in the exponents of the dominated signings
of its colouring, and a loop is the sum of its lead and its opposite, the arcs their lead, outside
the other exponents. Then a pointed expansion of `y` times the Chebyshev polynomials of the loops
has the key inequalities on its support, with witnesses among the degrees of signings. -/
theorem IsComponentLabelling.isKeySupport_bracelet {k : Type*} [CommRing k] {v : kˣ} {D : Type*}
    [DivisionRing D] [Algebra k D] [DecidableEq E] {S : QuantumSeed v D G.interiorEdges}
    (hB : S.B = G.clusterExchangeMatrix) (hΛ : S.Λ = G.orientationMatrix)
    (hG : ∀ l, ¬Relation.TransGen G.NextCorner l l) {J : Type*} [Fintype J]
    {c : Option J → F × Fin 3 → ℕ} {W : J → ℕ} (hW : ∀ j, 1 ≤ W j) {cW : F × Fin 3 → ℕ}
    {hcW : G.IsCornerData fun l => (cW l : ℤ)} {lab : Spot cW → Option J}
    (hlab : IsComponentLabelling hcW (fun o => o.elim 1 W) c lab)
    (hint : ∀ q j, lab q = some j → ¬G.IsBoundarySide q.1)
    (hpar : ∀ p q, lab q ≠ none →
      (∀ i, ((strandStep hcW)^[i] p).1 = ((strandStep hcW)^[i] q).1) → lab p = lab q)
    (hnonempty : ∀ j, ∃ q, lab q = some j)
    (hc : ∀ o, G.IsCornerData fun l => (c o l : ℤ))
    (hconn : ∀ j, ∀ A : Spot (c (some j)) → Prop, (∀ q, A (TriangleGluing.otherEnd _ q) ↔ A q) →
      (∀ q, A (glueSpot (hc (some j)) q) ↔ A q) → (∀ q, G.IsBoundarySide q.1 → ¬A q) →
      (∀ q, A q) ∨ ∀ q, ¬A q)
    (hopen : ∀ A : Spot (c none) → Prop, (∀ q, A (TriangleGluing.otherEnd _ q) ↔ A q) →
      (∀ q, A (glueSpot (hc none) q) ↔ A q) → (∀ q, G.IsBoundarySide q.1 → ¬A q) → ∀ q, ¬A q)
    {x : J → D} {y : D} (hxt : ∀ j, x j ∈ S.laurentTorus) (hyt : y ∈ S.laurentTorus)
    (hx : ∀ j, x j - (S.M (G.edgeCoordinate (G.edgeSum fun l => (c (some j) l : ℤ))) +
        S.M (-G.edgeCoordinate (G.edgeSum fun l => (c (some j) l : ℤ)))) ∈
      span k (S.M '' (G.dominatedExponents (c (some j)) \
        {G.edgeCoordinate (G.edgeSum fun l => (c (some j) l : ℤ)),
          -G.edgeCoordinate (G.edgeSum fun l => (c (some j) l : ℤ))})))
    (hy : y - S.M (G.edgeCoordinate (G.edgeSum fun l => (c none l : ℤ))) ∈
      span k (S.M '' (G.dominatedExponents (c none) \
        {G.edgeCoordinate (G.edgeSum fun l => (c none l : ℤ))})))
    (hbangle : ∀ w : Option J → ℕ, (∀ o, 1 ≤ w o) →
      (Finset.univ.toList.map fun o : Option J => o.elim y x ^ w o).prod ∈
        span k (S.M '' G.dominatedExponents fun l => ∑ o, w o * c o l))
    {P : (G.interiorEdges →₀ ℕ) → ℤ[T;T⁻¹]} {z : D}
    (hz : ∃ u : k,
      z = u • ((Finset.univ.toList.map fun j => aeval (x j) (Chebyshev.C k (W j))).prod * y))
    (hP : S.IsPointedExpansion (G.edgeCoordinate (G.edgeSum fun l => (cW l : ℤ))) P z)
    (hv : Function.Injective (LaurentPolynomial.eval₂ (Int.castRingHom k) v)) :
    S.IsKeySupport (G.edgeCoordinate (G.edgeSum fun l => (cW l : ℤ))) P
      (G.signingDegrees cW) := by
  let g : Option J → E → ℤ := fun o => G.edgeCoordinate (G.edgeSum fun l => (c o l : ℤ))
  have hwW : ∀ o : Option J, 1 ≤ o.elim 1 W := fun o => by cases o <;> simp [hW]
  have hlead : ∀ w : Option J → ℕ,
      G.edgeCoordinate (G.edgeSum fun l => ((∑ o, w o * c o l : ℕ) : ℤ)) =
        ∑ o, (w o : ℤ) • g o := fun w => by
    simp only [Nat.cast_sum, Nat.cast_mul]
    exact edgeCoordinate_sum univ _ _ fun o _ => hc o
  have hpair : ∀ (a : E → ℤ) n, S.pairing a (a + seriesExponent S.B n) =
      seriesPairing G.clusterExchangeMatrix G.orientationMatrix n a := fun a n => by
    rw [S.pairing_add_right, S.pairing_self, zero_add, ← hB, ← hΛ]
    rfl
  set m := G.edgeCoordinate (G.edgeSum fun l => (cW l : ℤ)) with hm
  have hmW : m = g none + ∑ j, (W j : ℤ) • g (some j) := by
    rw [hm, funext fun l => congrArg (Nat.cast : ℕ → ℤ) (hlab.eq_sum l), hlead,
      Fintype.sum_option]
    simp
  -- the flip of each set of loops
  have hflip := fun A : Finset J => hlab.exists_flipDegree hwW hG (A.map Function.Embedding.some)
    fun q hq => by
      obtain ⟨j, -, hj⟩ := Finset.mem_map.1 hq
      exact hint q j hj.symm
  have horth : ∀ o j, S.pairing (g o) (g (some j)) = 0 := fun o j =>
    hlab.pairing_edgeCoordinate_eq_zero hΛ hwW hG (fun q hq => hint q j hq) o
  have hg0 : ∀ j, g (some j) ≠ 0 := fun j =>
    hlab.edgeCoordinate_ne_zero hB hwW hG (fun q hq => hint q j hq) (hnonempty j)
  -- the hypotheses of the stratum theorem
  have hloop : ∀ j, x j - (S.M (g (some j)) + S.M (-g (some j))) ∈
      span k (S.M '' {α | S.pairing (g (some j)) α < 0}) := fun j => by
    refine span_image_mono ?_ (hx j)
    rintro α ⟨hα, hne⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    rcases eq_zero_or_eq_full_of_pairing_eq_zero hG (hc (some j)) (hconn j) hα with
      h | h | ⟨h, -⟩
    · show S.pairing _ α < 0
      rw [QuantumSeed.pairing, hΛ]
      exact h
    · exact absurd h hne.1
    · exact absurd h hne.2
  have harc : y - S.M (g none) ∈ span k (S.M '' {α | S.pairing (g none) α < 0}) := by
    refine span_image_mono ?_ hy
    rintro α ⟨hα, hne⟩
    rcases eq_zero_or_eq_full_of_pairing_eq_zero hG (hc none)
        (fun A h₁ h₂ h₃ => Or.inr (hopen A h₁ h₂ h₃)) hα with h | h | ⟨h, hi⟩
    · show S.pairing _ α < 0
      rw [QuantumSeed.pairing, hΛ]
      exact h
    · exact absurd h hne
    · -- there is then no spot at all
      refine absurd ?_ hne
      have hempty : ∀ q : Spot (c none), False := fun q =>
        hopen (fun _ => True) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
          (fun p hp _ => hi p hp) q trivial
      have hzero : ∀ l, c none l = 0 := fun l => Nat.eq_zero_of_not_pos fun hl =>
        hempty (strandEnd _ (⟨l, ⟨0, hl⟩⟩, true))
      have hg : g none = 0 := by
        have : G.edgeSum (fun l => (c none l : ℤ)) = 0 := funext fun e => by
          simp [edgeSum, hzero]
        funext e
        simp [g, this, edgeCoordinate]
      rw [h]
      change -g none = g none
      rw [hg, neg_zero]
  have hkey : ∀ w : Option J → ℕ, (∀ o, 1 ≤ w o) →
      (Finset.univ.toList.map fun o : Option J => o.elim y x ^ w o).prod ∈
        span k (S.M '' {α | S.pairing
          (∑ o : Option J, (w o : ℤ) • o.elim (g none) (fun j => g (some j))) α ≤ 0}) :=
    fun w hw => by
      refine span_image_mono ?_ (hbangle w hw)
      rintro α ⟨M, M', k', n, hM, hk, hn, rfl⟩
      show S.pairing _ _ ≤ 0
      rw [show (∑ o : Option J, (w o : ℤ) • o.elim (g none) fun j => g (some j)) =
        G.edgeCoordinate (G.edgeSum fun l => ((∑ o, w o * c o l : ℕ) : ℤ)) by
          rw [hlead]; exact sum_congr rfl fun o _ => by cases o <;> rfl, ← hB, hpair]
      exact hM.seriesPairing_edgeCoordinate_nonpos (fun a b eab => by
        push_cast
        simp only [← sum_add_distrib, ← mul_add]
        exact sum_congr rfl fun o _ => by rw [hc o a b eab]) k' hG hk n hn
  have hstr := prod_chebyshev_mem_span hxt hyt hg0 (fun i j => horth (some i) j)
    (fun j => horth none j) hloop harc hkey hW
  obtain ⟨u, rfl⟩ := hz
  have hz' := Submodule.smul_mem _ u hstr
  rw [← hmW] at hz'
  have hne : ∀ n, P n ≠ 0 → LaurentPolynomial.eval₂ (Int.castRingHom k) v (P n) ≠ 0 :=
    fun n hn h0 => hn (hv (h0.trans (map_zero _).symm))
  refine IsKeySupport.of_equality (by rw [hP.1]; exact one_ne_zero) (zero_mem_signingDegrees cW)
    (fun n hn => hP.seriesPairing_nonpos_of_stratum hz' (fun j => ?_) (hne n hn))
    fun n hn0 hn heq => ?_
  · rw [hmW, S.pairing_add_left, horth, pairing_sum_smul_left, zero_add]
    exact Finset.sum_eq_zero fun i _ => by rw [horth, mul_zero]
  rcases hP.exponent_mem hz' (hne n hn) with hlt | ⟨A, hA⟩
  · have : S.pairing m (m + seriesExponent S.B n) < 0 := hlt
    rw [hpair, ← hB, ← hΛ, heq] at this
    exact absurd this (lt_irrefl 0)
  obtain ⟨M, k', nA, hM, hu, hMA, hk, hn', hexp, -⟩ := hflip A
  have hnA : n = nA := S.seriesExponent_injective <| by
    rw [sub_eq_add_neg] at hA
    rw [add_left_cancel hA, hB, hexp, sum_map]
    rfl
  subst hnA
  have hparM : ∀ p q : Spot cW, IsNegativeSpot M q →
      (∀ i, ((strandStep hcW)^[i] p).1 = ((strandStep hcW)^[i] q).1) → IsNegativeSpot M p :=
    fun p q hq hs => by
      have hq' := (hMA q).1 hq
      have hne : lab q ≠ none := fun h => by rw [h] at hq'; simp at hq'
      rw [hMA, hpar p q hne hs]
      exact hq'
  obtain ⟨T', l, κ, hT, hl, hκ, hle, hlt⟩ :=
    hM.exists_isSigning_pairing_lt hcW hu hG hparM k' hk n hn' hn0
  refine ⟨κ, hle, ⟨T', l, hT, hl, hκ⟩, ?_⟩
  rw [hB, hΛ]
  exact hlt

end TriangleGluing

end Canon
