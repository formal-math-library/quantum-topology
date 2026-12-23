import Canon.Topology.Knot.FiniteType.ChordDiagram.Primitive
import Canon.Topology.Knot.FiniteType.Vassiliev.PrintQuotient

noncomputable section

open JacobiDiagram JacobiDiagram.HalfEdge LinearChordDiagram ChordDiagram

namespace ChordDiagramPrimitiveSanity

/-- `Θᵏ` has `k` chords. -/
@[simp] theorem isolatedChords_degree (k : ℕ) : (isolatedChords k).degree = k := rfl

/-- The degree of the closure of a linear diagram. -/
@[simp] theorem degree_mk (D : LinearChordDiagram) : (ChordDiagram.mk D).degree = D.degree := rfl

/-- Reversal keeps the degree. -/
@[simp] theorem reverse_degree (D : LinearChordDiagram) : D.reverse.degree = D.degree := rfl

/-- The empty diagram has no chords. -/
@[simp] theorem empty_degree : LinearChordDiagram.empty.degree = 0 := rfl

/-- The degree of a product of linear diagrams. -/
@[simp] theorem concat_degree (D E : LinearChordDiagram) :
    (D.concat E).degree = D.degree + E.degree := rfl

/-- A cut of `C` has the degree of `C`. -/
theorem degree_out (C : ChordDiagram) : (Quot.out C : LinearChordDiagram).degree = C.degree :=
  congrArg ChordDiagram.degree (Quot.out_eq C)

/-- `pair` keeps the endpoints below `2n`. -/
theorem pair_lt (D : LinearChordDiagram) {i : ℕ} (hi : i < 2 * D.degree) :
    D.pair i < 2 * D.degree := by
  by_contra h
  exact absurd ((D.pair_eq_self i).1 (((D.pair_eq_self _).2 (not_lt.1 h)).symm.trans
    (D.pair_pair i))) (not_le.2 hi)

/-- A diagram with no chords is the empty diagram. -/
theorem eq_empty_of_degree (D : LinearChordDiagram) (h : D.degree = 0) : D = empty := by
  ext i
  · exact h
  · exact (D.pair_eq_self i).2 (by omega)

/-- A diagram with one chord is `Θ`. -/
theorem eq_theta_of_degree (D : LinearChordDiagram) (h : D.degree = 1) : D = isolatedChords 1 := by
  have h0 := pair_lt D (i := 0) (by omega)
  have h1 := pair_lt D (i := 1) (by omega)
  have n0 := (D.pair_eq_self 0).not.2 (by omega)
  have n1 := (D.pair_eq_self 1).not.2 (by omega)
  have e0 : D.pair 0 = 1 := by omega
  have e1 : D.pair 1 = 0 := by rw [← e0, D.pair_pair]
  ext i
  · exact h
  · simp only [isolatedChords]
    rcases Nat.lt_or_ge i 2 with hi | hi
    · interval_cases i
      · simp [e0]
      · simp [e1]
    · rw [if_neg (by omega)]; exact (D.pair_eq_self i).2 (by omega)

/-- Reading a diagram backwards twice gives it back. -/
theorem reverse_reverse (D : LinearChordDiagram) : D.reverse.reverse = D := by
  ext i
  · rfl
  · show (if i < 2 * D.degree then 2 * D.degree - 1 -
        (if 2 * D.degree - 1 - i < 2 * D.degree then 2 * D.degree - 1 -
          D.pair (2 * D.degree - 1 - (2 * D.degree - 1 - i)) else 2 * D.degree - 1 - i)
        else i) = D.pair i
    split_ifs with h1 h2
    · have := pair_lt D h1
      rw [show 2 * D.degree - 1 - (2 * D.degree - 1 - i) = i by omega]
      omega
    · omega
    · exact ((D.pair_eq_self i).2 (by omega)).symm

/-- The chords of `Θ`. -/
theorem chords_theta : (isolatedChords 1).chords = {0} := by decide

/-- `D_∅` is the empty diagram. -/
theorem restrict_empty (D : LinearChordDiagram) : D.restrict ∅ = empty := by
  have hc : Nat.count (D.IsKept ∅) (2 * D.degree) = 0 :=
    Nat.count_iff_forall_not.2 fun m _ h => Finset.notMem_empty _ h.2
  ext k
  · show ((Finset.range (2 * D.degree)).filter fun i => D.IsKept ∅ i ∧ i < D.pair i).card = 0
    simp [LinearChordDiagram.IsKept]
  · show (if k < Nat.count (D.IsKept ∅) (2 * D.degree) then _ else k) = k
    rw [hc, if_neg (Nat.not_lt_zero k)]

/-- `D_J` has `|J|` chords for `J ⊆ [D]`. -/
theorem degree_restrict (D : LinearChordDiagram) {J : Finset ℕ} (hJ : J ⊆ D.chords) :
    (D.restrict J).degree = J.card := by
  show ((Finset.range (2 * D.degree)).filter fun i => D.IsKept J i ∧ i < D.pair i).card = J.card
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨-, ⟨-, h⟩, hlt⟩
    rwa [min_eq_left hlt.le] at h
  · intro hi
    have := hJ hi
    simp only [chords, Finset.mem_filter, Finset.mem_range] at this
    exact ⟨this.1, ⟨this.1, by rwa [min_eq_left this.2.le]⟩, this.2⟩

/-- `p*(w)` vanishes on `Θ`, for every `w`. -/
theorem deframeWeight_theta {S : Type*} [CommRing S] (w : ChordDiagram → S) :
    deframeWeight w (.mk (isolatedChords 1)) = 0 := by
  have hout := eq_theta_of_degree _ (degree_out (ChordDiagram.mk (isolatedChords 1)))
  have hΘ : ((isolatedChords 1).restrict {0}).degree = 1 := by
    rw [degree_restrict _ (by rw [chords_theta])]; rfl
  rw [deframeWeight, hout, chords_theta,
    show ({0} : Finset ℕ).powerset = {∅, {0}} by decide,
    Finset.sum_pair (by simp), restrict_empty,
    eq_theta_of_degree
      ((isolatedChords ((isolatedChords 1).degree - (∅ : Finset ℕ).card)).concat empty) rfl,
    eq_theta_of_degree
      ((isolatedChords ((isolatedChords 1).degree - ({0} : Finset ℕ).card)).concat
        ((isolatedChords 1).restrict {0})) (by show (1 - 1) + _ = 1; rw [hΘ])]
  simp

/-- `p*(w)` agrees with `w` on the empty diagram. -/
theorem deframeWeight_empty {S : Type*} [CommRing S] (w : ChordDiagram → S) :
    deframeWeight w (.mk empty) = w (.mk empty) := by
  have hout := eq_empty_of_degree _ (degree_out (ChordDiagram.mk empty))
  rw [deframeWeight, hout, show empty.chords = ∅ by decide, Finset.powerset_empty,
    Finset.sum_singleton, restrict_empty,
    eq_empty_of_degree ((isolatedChords (empty.degree - (∅ : Finset ℕ).card)).concat empty) rfl]
  simp

/-- A chord diagram with one chord is `Θ`. -/
theorem eq_mk_theta (C : ChordDiagram) (h : C.degree = 1) :
    C = ChordDiagram.mk (isolatedChords 1) :=
  (Quot.out_eq C).symm.trans
    (congrArg ChordDiagram.mk (eq_theta_of_degree _ ((degree_out C).trans h)))

/-- A chord diagram with no chords is the empty diagram. -/
theorem eq_mk_empty (C : ChordDiagram) (h : C.degree = 0) : C = ChordDiagram.mk empty :=
  (Quot.out_eq C).symm.trans
    (congrArg ChordDiagram.mk (eq_empty_of_degree _ ((degree_out C).trans h)))

/-- The term of `J` in `p*(w)(C)` is evaluated on a diagram of degree
`(deg C - |J|) + |J|`, and `|J| ≤ 2 deg C`. -/
theorem deframe_term_degree (C : ChordDiagram) {J : Finset ℕ}
    (hJ : J ∈ (Quot.out C).chords.powerset) :
    (ChordDiagram.mk ((isolatedChords ((Quot.out C).degree - J.card)).concat
      ((Quot.out C).restrict J))).degree = C.degree - J.card + J.card ∧
      J.card ≤ 2 * C.degree := by
  refine ⟨?_, (Finset.card_le_card (Finset.mem_powerset.1 hJ)).trans
    ((Finset.card_filter_le _ _).trans (by rw [Finset.card_range, degree_out]))⟩
  rw [degree_mk, concat_degree, isolatedChords_degree,
    degree_restrict _ (Finset.mem_powerset.1 hJ), degree_out]

/-- Characterisation: the deframing kills the degree-`1` primitive, `p*(I₁) = 0`. -/
theorem deframeWeight_degreeIndicator_one :
    deframeWeight (degreeIndicator ℚ 1) = 0 := by
  funext C
  show deframeWeight (degreeIndicator ℚ 1) C = 0
  by_cases hC : C.degree = 1
  · rw [eq_mk_theta C hC]; exact deframeWeight_theta _
  · refine Finset.sum_eq_zero fun J hJ => ?_
    obtain ⟨h1, h2⟩ := deframe_term_degree C hJ
    rw [degreeIndicator, if_neg (by omega), mul_zero]

/-- Characterisation: the deframing is unital, `p*(I₀) = I₀`. -/
theorem deframeWeight_degreeIndicator_zero :
    deframeWeight (degreeIndicator ℚ 0) = degreeIndicator ℚ 0 := by
  funext C
  show deframeWeight (degreeIndicator ℚ 0) C = _
  by_cases hC : C.degree = 0
  · rw [eq_mk_empty C hC]; exact deframeWeight_empty _
  · rw [degreeIndicator, if_neg hC]
    refine Finset.sum_eq_zero fun J hJ => ?_
    obtain ⟨h1, h2⟩ := deframe_term_degree C hJ
    rw [degreeIndicator, if_neg (by omega), mul_zero]

/-- The algebra map `A → ℚ` sending every chord diagram to `1`. -/
def augmentOne : ChordDiagramAlgebra ℚ →ₐ[ℚ] ℚ :=
  RingQuot.liftAlgHom ℚ ⟨LinearChordDiagram.liftMul ℚ (fun _ : LinearChordDiagram => (1 : ℚ))
    rfl (fun _ _ => (one_mul _).symm), fun {x y} h => by
      refine h.map_eq _ ?_ ?_ <;> intros <;> simp only [LinearChordDiagram.liftMul_of]⟩

/-- `augmentOne` is `1` on every chord diagram. -/
theorem augmentOne_mk (D : LinearChordDiagram) : augmentOne (ChordDiagramAlgebra.mk ℚ D) = 1 := by
  rw [augmentOne, ChordDiagramAlgebra.mk, RingQuot.liftAlgHom_mkAlgHom_apply,
    LinearChordDiagram.liftMul_of]

/-- `τ` on the class of a linear diagram. -/
theorem orientationReversal_mk (R : Type*) [CommRing R] (D : LinearChordDiagram) :
    ChordDiagramAlgebra.orientationReversal R (ChordDiagramAlgebra.mk R D) =
      ChordDiagramAlgebra.mk R D.reverse := by
  rw [ChordDiagramAlgebra.mk, ChordDiagramAlgebra.orientationReversal,
    RingQuot.liftAlgHom_mkAlgHom_apply, LinearChordDiagram.liftMul_of]; rfl

/-- `τ Θ = Θ`. -/
theorem orientationReversal_theta (R : Type*) [CommRing R] :
    ChordDiagramAlgebra.orientationReversal R (ChordDiagramAlgebra.mk R (isolatedChords 1)) =
      ChordDiagramAlgebra.mk R (isolatedChords 1) := by
  rw [orientationReversal_mk, eq_theta_of_degree (isolatedChords 1).reverse rfl]

/-- `τ` is an involution. -/
theorem orientationReversal_involutive (R : Type*) [CommRing R] (x : ChordDiagramAlgebra R) :
    ChordDiagramAlgebra.orientationReversal R (ChordDiagramAlgebra.orientationReversal R x) =
      x := by
  have : (ChordDiagramAlgebra.orientationReversal R).comp
      (ChordDiagramAlgebra.orientationReversal R) = AlgHom.id R _ := by
    apply RingQuot.ringQuot_ext'
    refine MonoidAlgebra.algHom_ext (fun D => ?_) (Subsingleton.elim _ _)
    simp only [AlgHom.comp_apply, AlgHom.id_apply, ← MonoidAlgebra.of_apply]
    have h := orientationReversal_mk R D
    rw [ChordDiagramAlgebra.mk] at h
    rw [h, orientationReversal_mk, reverse_reverse, ChordDiagramAlgebra.mk]
  exact AlgHom.congr_fun this x

/-- Reversal turns a rotation into the opposite rotation (restated from the private
obligation `LinearChordDiagram.IsCutShift.reverse` of `ChordDiagramAlgebra.orientationReversal`). -/
theorem isRotation_reverse {D E : LinearChordDiagram} (h : D.IsCutShift E) :
    E.reverse.IsCutShift D.reverse := by
  obtain ⟨hd, hrot⟩ := h
  refine ⟨hd.symm, ?_⟩
  show ∀ i < 2 * E.degree,
    (if i < 2 * D.degree then 2 * D.degree - 1 - D.pair (2 * D.degree - 1 - i) else i) =
      ((if (i + 1) % (2 * E.degree) < 2 * E.degree then 2 * E.degree - 1 -
        E.pair (2 * E.degree - 1 - (i + 1) % (2 * E.degree)) else (i + 1) % (2 * E.degree)) +
        (2 * E.degree - 1)) % (2 * E.degree)
  have hp := fun x (hx : x < 2 * D.degree) => pair_lt D hx
  rw [hd]
  generalize 2 * D.degree = N at hrot hp ⊢
  intro i hi
  have hnext : ∀ x < N, (x + 1) % N = if x + 1 < N then x + 1 else 0 := fun x hx => by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show x + 1 = N by omega, Nat.mod_self]
  have hprev : ∀ y < N, 0 < y → (y + (N - 1)) % N = y - 1 := fun y hy h0 => by
    rw [show y + (N - 1) = y - 1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hprev0 : (0 + (N - 1)) % N = N - 1 := by rw [zero_add, Nat.mod_eq_of_lt (by omega)]
  rw [if_pos hi, if_pos (Nat.mod_lt _ (by omega)),
    hrot _ (by have := Nat.mod_lt (i + 1) (show 0 < N by omega); omega)]
  have harg : (N - 1 - (i + 1) % N + 1) % N = N - 1 - i := by
    rw [hnext i hi]; split_ifs with h
    · rw [show N - 1 - (i + 1) + 1 = N - 1 - i by omega, Nat.mod_eq_of_lt (by omega)]
    · rw [show N - 1 - 0 + 1 = N by omega, Nat.mod_self]; omega
  rw [harg]
  have hpi := hp (N - 1 - i) (by omega)
  generalize D.pair (N - 1 - i) = p at hpi ⊢
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · rw [hprev0, show N - 1 - (N - 1) = 0 by omega, hprev0]; omega
  · rw [hprev p hpi hp0, hprev (N - 1 - (p - 1)) (by omega) (by omega)]; omega

/-- Reversal carries a four-term quadruple `D₁, D₂, D₃, D₄` to the quadruple
`D₄, D₃, D₂, D₁` of the reversed diagrams (restated from the private obligation
`LinearChordDiagram.IsFourTerm.reverse` of `ChordDiagramAlgebra.orientationReversal`). -/
theorem isFourTerm_reverse {D₁ D₂ D₃ D₄ : LinearChordDiagram} (h : IsFourTerm D₁ D₂ D₃ D₄) :
    IsFourTerm D₄.reverse D₃.reverse D₂.reverse D₁.reverse := by
  obtain ⟨h2, h3, h4, a, b, ha, hab, h1ab, hp2, hp3, hp4⟩ := h
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * D₁.degree := ⟨_, rfl⟩
  have hba : D₁.pair b = a := by rw [← h1ab, D₁.pair_pair]
  have haN : a < N := by
    by_contra h; have := (D₁.pair_eq_self a).2 (by omega); omega
  have hbN : b < N := by rw [← h1ab, hN]; exact pair_lt D₁ (by omega)
  have hsw : ∀ x y z : ℕ, (z = x ∧ Equiv.swap x y z = y) ∨
      (z ≠ x ∧ z = y ∧ Equiv.swap x y z = x) ∨ (z ≠ x ∧ z ≠ y ∧ Equiv.swap x y z = z) := by
    intro x y z
    by_cases h1 : z = x
    · subst h1; exact Or.inl ⟨rfl, Equiv.swap_apply_left _ _⟩
    · by_cases h2 : z = y
      · subst h2; exact Or.inr (Or.inl ⟨h1, rfl, Equiv.swap_apply_right _ _⟩)
      · exact Or.inr (Or.inr ⟨h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2⟩)
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℕ, ∀ i, r i = if i < N then N - 1 - i else i := ⟨_, fun _ => rfl⟩
  have hrs : ∀ i, (i < N ∧ r i = N - 1 - i) ∨ (N ≤ i ∧ r i = i) := fun i => by
    rw [hr]; split_ifs <;> omega
  have hR : ∀ D : LinearChordDiagram, D.degree = D₁.degree → ∀ i,
      D.reverse.pair i = r (D.pair (r i)) := by
    intro D hD i
    show (if i < 2 * D.degree then 2 * D.degree - 1 - D.pair (2 * D.degree - 1 - i) else i) = _
    rw [hr, hr, hD, ← hN]
    by_cases hi : i < N
    · have := pair_lt D (i := N - 1 - i) (by omega)
      rw [if_pos hi, if_pos hi, if_pos (by omega)]
    · rw [if_neg hi, if_neg hi, (D.pair_eq_self i).2 (by omega), if_neg hi]
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, ∀ i,
      g i = if i = b - 1 then a - 1 else if a - 1 ≤ i ∧ i < b - 1 then i + 1 else i :=
    ⟨_, fun _ => rfl⟩
  have hgs : ∀ i, (i = b - 1 ∧ g i = a - 1) ∨ (i ≠ b - 1 ∧ a - 1 ≤ i ∧ i < b - 1 ∧ g i = i + 1) ∨
      (i ≠ b - 1 ∧ ¬ (a - 1 ≤ i ∧ i < b - 1) ∧ g i = i) := fun i => by
    rw [hg]; split_ifs <;> omega
  obtain ⟨gi, hgi⟩ : ∃ gi : ℕ → ℕ, ∀ j,
      gi j = if j = a - 1 then b - 1 else if a ≤ j ∧ j < b then j - 1 else j := ⟨_, fun _ => rfl⟩
  have hgis : ∀ j, (j = a - 1 ∧ gi j = b - 1) ∨ (j ≠ a - 1 ∧ a ≤ j ∧ j < b ∧ gi j = j - 1) ∨
      (j ≠ a - 1 ∧ ¬ (a ≤ j ∧ j < b) ∧ gi j = j) := fun j => by
    rw [hgi]; split_ifs <;> omega
  have hq3 : ∀ i, D₃.pair i = gi (D₁.pair (g i)) := fun i => by rw [hp3, hg, hgi]
  have hR1 := hR D₁ rfl
  have hR2 : ∀ i, D₂.reverse.pair i =
      r (Equiv.swap (a - 1) a (D₁.pair (Equiv.swap (a - 1) a (r i)))) := fun i => by
    rw [hR D₂ h2, hp2]
  have hR3 : ∀ i, D₃.reverse.pair i = r (gi (D₁.pair (g (r i)))) := fun i => by
    rw [hR D₃ h3, hq3]
  have hR4 : ∀ i, D₄.reverse.pair i = r (Equiv.swap (b - 1) b
      (gi (D₁.pair (g (Equiv.swap (b - 1) b (r i)))))) := fun i => by
    rw [hR D₄ h4, hp4, hq3]
  refine ⟨h3.trans h4.symm, h2.trans h4.symm, h4.symm, N - b, N - a, by omega, by omega, ?_,
    fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [hR4]
    have e : g (Equiv.swap (b - 1) b (r (N - b))) = b := by
      have := hrs (N - b); have := hsw (b - 1) b (r (N - b))
      have := hgs (Equiv.swap (b - 1) b (r (N - b))); omega
    rw [e, hba]
    have := hgis a; have := hsw (b - 1) b (gi a); have := hrs (Equiv.swap (b - 1) b (gi a))
    omega
  · rw [hR3, hR4]
    have e : Equiv.swap (b - 1) b (r (Equiv.swap (N - b - 1) (N - b) i)) = r i := by
      have := hsw (N - b - 1) (N - b) i; have := hrs (Equiv.swap (N - b - 1) (N - b) i)
      have := hsw (b - 1) b (r (Equiv.swap (N - b - 1) (N - b) i)); have := hrs i; omega
    rw [e]
    generalize gi (D₁.pair (g (r i))) = x
    have := hsw (b - 1) b x; have := hrs (Equiv.swap (b - 1) b x)
    have := hsw (N - b - 1) (N - b) (r (Equiv.swap (b - 1) b x)); have := hrs x; omega
  · obtain ⟨g', hg'⟩ : ∃ g' : ℕ → ℕ, ∀ i, g' i = if i = N - a - 1 then N - b - 1 else
        if N - b - 1 ≤ i ∧ i < N - a - 1 then i + 1 else i := ⟨_, fun _ => rfl⟩
    obtain ⟨f', hf'⟩ : ∃ f' : ℕ → ℕ, ∀ j, f' j = if j = N - b - 1 then N - a - 1 else
        if N - b ≤ j ∧ j < N - a then j - 1 else j := ⟨_, fun _ => rfl⟩
    have hg's : ∀ i, (i = N - a - 1 ∧ g' i = N - b - 1) ∨
        (i ≠ N - a - 1 ∧ N - b - 1 ≤ i ∧ i < N - a - 1 ∧ g' i = i + 1) ∨
        (i ≠ N - a - 1 ∧ ¬ (N - b - 1 ≤ i ∧ i < N - a - 1) ∧ g' i = i) := fun i => by
      rw [hg']; split_ifs <;> omega
    have hf's : ∀ j, (j = N - b - 1 ∧ f' j = N - a - 1) ∨
        (j ≠ N - b - 1 ∧ N - b ≤ j ∧ j < N - a ∧ f' j = j - 1) ∨
        (j ≠ N - b - 1 ∧ ¬ (N - b ≤ j ∧ j < N - a) ∧ f' j = j) := fun j => by
      rw [hf']; split_ifs <;> omega
    beta_reduce
    rw [← hg' i, ← hf', hR2, hR4]
    have e : g (Equiv.swap (b - 1) b (r (g' i))) = Equiv.swap (a - 1) a (r i) := by
      have := hg's i; have := hrs (g' i); have := hsw (b - 1) b (r (g' i))
      have := hgs (Equiv.swap (b - 1) b (r (g' i))); have := hrs i
      have := hsw (a - 1) a (r i); omega
    rw [e]
    generalize D₁.pair (Equiv.swap (a - 1) a (r i)) = x
    have := hsw (a - 1) a x; have := hrs (Equiv.swap (a - 1) a x); have := hgis x
    have := hsw (b - 1) b (gi x); have := hrs (Equiv.swap (b - 1) b (gi x))
    have := hf's (r (Equiv.swap (b - 1) b (gi x))); omega
  · rw [hR1, hR2]
    have e : Equiv.swap (a - 1) a (r (Equiv.swap (N - a - 1) (N - a) i)) = r i := by
      have := hsw (N - a - 1) (N - a) i; have := hrs (Equiv.swap (N - a - 1) (N - a) i)
      have := hsw (a - 1) a (r (Equiv.swap (N - a - 1) (N - a) i)); have := hrs i; omega
    rw [e]
    generalize D₁.pair (r i) = x
    have := hsw (a - 1) a x; have := hrs (Equiv.swap (a - 1) a x)
    have := hsw (N - a - 1) (N - a) (r (Equiv.swap (a - 1) a x)); have := hrs x; omega

/-- Reversal of chord diagrams, well defined on the circle. -/
def reverseDiagram : ChordDiagram → ChordDiagram :=
  Quot.lift (fun D => ChordDiagram.mk D.reverse) fun _ _ h =>
    (Quot.sound (isRotation_reverse h)).symm

/-- Reversing a cut of `C` gives `reverseDiagram C`. -/
theorem mk_reverse_out (C : ChordDiagram) :
    ChordDiagram.mk (Quot.out C).reverse = reverseDiagram C :=
  congrArg reverseDiagram (Quot.out_eq C)

/-- `(ψ⁻¹)* w = w ∘ reverseDiagram`. -/
theorem reverseWeight_apply {R : Type*} [CommRing R] (w : ChordDiagram → R) (C : ChordDiagram) :
    reverseWeight R w C = w (reverseDiagram C) := by
  rw [reverseWeight, LinearMap.funLeft_apply, mk_reverse_out]

/-- `reverseDiagram` is an involution. -/
theorem reverseDiagram_reverseDiagram (C : ChordDiagram) :
    reverseDiagram (reverseDiagram C) = C := by
  induction C using Quot.ind with
  | mk D => exact congrArg ChordDiagram.mk (reverse_reverse D)

/-- `reverseDiagram` keeps the degree. -/
theorem degree_reverseDiagram (C : ChordDiagram) : (reverseDiagram C).degree = C.degree := by
  induction C using Quot.ind with
  | mk D => rfl

/-- `(ψ⁻¹)*` is an involution. -/
theorem reverseWeight_reverseWeight {R : Type*} [CommRing R] (w : ChordDiagram → R) :
    reverseWeight R (reverseWeight R w) = w :=
  funext fun C => by rw [reverseWeight_apply, reverseWeight_apply, reverseDiagram_reverseDiagram]

/-- `(ψ⁻¹)*` keeps the four-term relations: if `w` satisfies every relation
`D₂ - D₁ + D₄ - D₃ = 0`, so does `(ψ⁻¹)* w`, since reversal carries a four-term quadruple to a
four-term quadruple in the opposite order. -/
theorem reverseWeight_fourTerm {R : Type*} [CommRing R] {w : ChordDiagram → R}
    (hw : ∀ D₁ D₂ D₃ D₄ : LinearChordDiagram, IsFourTerm D₁ D₂ D₃ D₄ →
      w (.mk D₂) - w (.mk D₁) + w (.mk D₄) - w (.mk D₃) = 0)
    {D₁ D₂ D₃ D₄ : LinearChordDiagram} (h : IsFourTerm D₁ D₂ D₃ D₄) :
    reverseWeight R w (.mk D₂) - reverseWeight R w (.mk D₁) + reverseWeight R w (.mk D₄) -
      reverseWeight R w (.mk D₃) = 0 := by
  have := hw _ _ _ _ (isFourTerm_reverse h)
  simp only [reverseWeight_apply]
  show w (.mk D₂.reverse) - w (.mk D₁.reverse) + w (.mk D₄.reverse) - w (.mk D₃.reverse) = 0
  linear_combination -this

/-- `(ψ⁻¹)*` keeps the order: if `w` vanishes off the diagrams with `n` chords, so does
`(ψ⁻¹)* w`. With `reverseWeight_fourTerm`, `(ψ⁻¹)*` maps the framed weight systems of order `n`
to themselves. -/
theorem reverseWeight_apply_eq_zero {R : Type*} [CommRing R] {w : ChordDiagram → R} {n : ℕ}
    (hw : ∀ C : ChordDiagram, C.degree ≠ n → w C = 0) (C : ChordDiagram) (hC : C.degree ≠ n) :
    reverseWeight R w C = 0 := by
  rw [reverseWeight_apply]
  exact hw _ (by rwa [degree_reverseDiagram])

/-- Instance: `Θ` is even, `ψ⁻¹ Θ = Θ`. Fails if even means the `-1` eigenspace. -/
theorem theta_mem_evenPart :
    ChordDiagramAlgebra.mk ℚ (isolatedChords 1) ∈ ChordDiagramAlgebra.evenPart ℚ :=
  Module.End.mem_eigenspace_iff.2 (by
    rw [AlgHom.toLinearMap_apply, orientationReversal_theta, one_smul])

/-- Non-instance: `Θ` is not odd over `ℚ` (`Θ = -Θ` fails under `augmentOne`). Fails if odd means
the `+1` eigenspace. -/
theorem theta_not_mem_oddPart :
    ChordDiagramAlgebra.mk ℚ (isolatedChords 1) ∉ ChordDiagramAlgebra.oddPart ℚ := by
  intro h
  have h1 := Module.End.mem_eigenspace_iff.1 h
  rw [AlgHom.toLinearMap_apply, orientationReversal_theta, neg_one_smul] at h1
  have := congrArg augmentOne h1
  rw [map_neg, augmentOne_mk] at this
  norm_num at this

/-- Instance: `x - ψ⁻¹ x` is odd for every `x`. Fails if `oddPart` is `⊥` or the `+1`
eigenspace. -/
theorem sub_orientationReversal_mem_oddPart (R : Type*) [CommRing R]
    (x : ChordDiagramAlgebra R) :
    x - ChordDiagramAlgebra.orientationReversal R x ∈ ChordDiagramAlgebra.oddPart R :=
  Module.End.mem_eigenspace_iff.2 (by
    rw [AlgHom.toLinearMap_apply, map_sub, orientationReversal_involutive, neg_one_smul, neg_sub])

/-- Non-instance: `Θ` is not antisymmetric over `ℚ`. Fails if `τ` is replaced by the mirror map
`σ` (`σ Θ = -Θ`) or antisymmetry means `τ x = x`. -/
theorem not_isAntisymmetric_theta :
    ¬ ChordDiagramAlgebra.IsAntisymmetric ℚ (ChordDiagramAlgebra.mk ℚ (isolatedChords 1)) := by
  intro h
  rw [ChordDiagramAlgebra.IsAntisymmetric, orientationReversal_theta] at h
  have := congrArg augmentOne h
  rw [map_neg, augmentOne_mk] at this
  norm_num at this

/-- Characterisation: `x - τ x` is antisymmetric for every `x`. Fails if antisymmetry is taken
for a map other than the involution `τ`, or with the sign `+1`. -/
theorem isAntisymmetric_sub (R : Type*) [CommRing R] (x : ChordDiagramAlgebra R) :
    ChordDiagramAlgebra.IsAntisymmetric R (x - ChordDiagramAlgebra.orientationReversal R x) := by
  rw [ChordDiagramAlgebra.IsAntisymmetric, map_sub, orientationReversal_involutive, neg_sub]

/-- The algebra map `A → ℚ` sending the empty diagram to `1` and every diagram with a
chord to `0` (it respects 1T since a diagram with an isolated chord has a chord). -/
def augmentZero : ReducedChordDiagramAlgebra ℚ →ₐ[ℚ] ℚ :=
  RingQuot.liftAlgHom ℚ ⟨LinearChordDiagram.liftMul ℚ
    (fun D : LinearChordDiagram => if D.degree = 0 then (1 : ℚ) else 0) (if_pos empty_degree)
    (show ∀ D E : LinearChordDiagram, (if (D.concat E).degree = 0 then (1 : ℚ) else 0) =
        (if D.degree = 0 then 1 else 0) * (if E.degree = 0 then 1 else 0) from fun D E => by
      rw [concat_degree]; split_ifs <;> first | omega | norm_num), fun {x y} h => by
      refine h.map_eq _ ?_ ?_ ?_
      · intro D₁ D₂ D₃ D₄ hF
        obtain ⟨h2, h3, h4, -⟩ := hF
        simp only [LinearChordDiagram.liftMul_of, h2, h3, h4]
      · intro D E hr
        simp only [LinearChordDiagram.liftMul_of, hr.1]
      · intro D hD
        obtain ⟨i, hi, -⟩ := hD
        have : D.degree ≠ 0 := fun h0 => absurd ((D.pair_eq_self i).2 (by omega)) (by omega)
        rw [LinearChordDiagram.liftMul_of]
        exact if_neg this⟩

/-- `augmentZero` on the class of a linear diagram. -/
theorem augmentZero_mk (D : LinearChordDiagram) :
    augmentZero (ReducedChordDiagramAlgebra.mk ℚ D) = if D.degree = 0 then 1 else 0 := by
  rw [augmentZero, ReducedChordDiagramAlgebra.mk, RingQuot.liftAlgHom_mkAlgHom_apply,
    LinearChordDiagram.liftMul_of]

/-- In `A`, `1 ≠ -1` over `ℚ`. -/
theorem one_ne_neg_one_reduced : (1 : ReducedChordDiagramAlgebra ℚ) ≠ -1 := by
  intro h
  have := congrArg augmentZero h
  rw [map_neg, map_one] at this
  norm_num at this

/-- `Θ` has an isolated chord. -/
theorem hasIsolatedChord_theta : (isolatedChords 1).HasIsolatedChord :=
  ⟨0, by decide, fun k h1 h2 => absurd h2 (by change ¬ k < 1; omega)⟩

/-- The quotient map `A^fr → A` sends the class of a diagram to its class. -/
theorem ofFramed_mk (R : Type*) [CommRing R] (D : LinearChordDiagram) :
    ReducedChordDiagramAlgebra.ofFramed R (ChordDiagramAlgebra.mk R D) =
      ReducedChordDiagramAlgebra.mk R D := by
  rw [ReducedChordDiagramAlgebra.ofFramed, ChordDiagramAlgebra.mk,
    RingQuot.liftAlgHom_mkAlgHom_apply]; rfl

/-- `τ` on `A` sends the class of a diagram to the class of its reverse. Fails if `τ` is
replaced by the mirror map `σ` (a sign `(-1)^{deg}`). Does not tell τ from the identity of A:
whether D = τD in A is open (CDM p. 250). -/
theorem reducedOrientationReversal_mk (R : Type*) [CommRing R] (D : LinearChordDiagram) :
    ReducedChordDiagramAlgebra.reducedOrientationReversal R (ReducedChordDiagramAlgebra.mk R D) =
      ReducedChordDiagramAlgebra.mk R D.reverse := by
  rw [ReducedChordDiagramAlgebra.reducedOrientationReversal, ReducedChordDiagramAlgebra.mk,
    RingQuot.liftAlgHom_mkAlgHom_apply, AlgHom.comp_apply, AlgHom.comp_apply,
    ← ChordDiagramAlgebra.mk, orientationReversal_mk, ofFramed_mk, ReducedChordDiagramAlgebra.mk]

/-- Characterisation: the quotient map `A^fr → A` commutes with `τ`. -/
theorem ofFramed_orientationReversal (R : Type*) [CommRing R] (x : ChordDiagramAlgebra R) :
    ReducedChordDiagramAlgebra.ofFramed R (ChordDiagramAlgebra.orientationReversal R x) =
      ReducedChordDiagramAlgebra.reducedOrientationReversal R
        (ReducedChordDiagramAlgebra.ofFramed R x) := by
  have : (ReducedChordDiagramAlgebra.ofFramed R).comp (ChordDiagramAlgebra.orientationReversal R) =
      (ReducedChordDiagramAlgebra.reducedOrientationReversal R).comp
        (ReducedChordDiagramAlgebra.ofFramed R) := by
    apply RingQuot.ringQuot_ext'
    refine MonoidAlgebra.algHom_ext (fun D => ?_) (Subsingleton.elim _ _)
    simp only [AlgHom.comp_apply, ← MonoidAlgebra.of_apply]
    rw [← ChordDiagramAlgebra.mk, orientationReversal_mk, ofFramed_mk, ofFramed_mk,
      reducedOrientationReversal_mk]
  exact AlgHom.congr_fun this x

/-- Characterisation: an antisymmetric element of `A^fr` maps to an antisymmetric element of
`A`. Fails if the two notions are taken for different involutions. -/
theorem isAntisymmetricElement_ofFramed (R : Type*) [CommRing R] (x : ChordDiagramAlgebra R)
    (h : ChordDiagramAlgebra.IsAntisymmetric R x) :
    ReducedChordDiagramAlgebra.IsAntisymmetricElement R
      (ReducedChordDiagramAlgebra.ofFramed R x) := by
  rw [ReducedChordDiagramAlgebra.IsAntisymmetricElement, ← ofFramed_orientationReversal,
    h, map_neg]

/-- Characterisation: a symmetric element of `A^fr` maps to a symmetric element of `A`. -/
theorem isSymmetricElement_ofFramed (R : Type*) [CommRing R] (x : ChordDiagramAlgebra R)
    (h : ChordDiagramAlgebra.IsSymmetric R x) :
    ReducedChordDiagramAlgebra.IsSymmetricElement R (ReducedChordDiagramAlgebra.ofFramed R x) := by
  rw [ReducedChordDiagramAlgebra.IsSymmetricElement, ← ofFramed_orientationReversal, h]

/-- Instance (the printed carrier): in `A` there is a one-chord diagram whose class is
antisymmetric, `τ Θ = -Θ`, since `Θ = 0` by the one-term relation. Fails on the framed carrier
`A^fr`, where `τ Θ = Θ ≠ -Θ` (`not_isAntisymmetric_theta`). -/
theorem isAntisymmetricElement_theta :
    ReducedChordDiagramAlgebra.IsAntisymmetricElement ℚ
      (ReducedChordDiagramAlgebra.mk ℚ (isolatedChords 1)) := by
  have h0 : ReducedChordDiagramAlgebra.mk ℚ (isolatedChords 1) = 0 :=
    (RingQuot.mkAlgHom_rel ℚ (LinearChordDiagram.reducedRel.isolated hasIsolatedChord_theta)).trans
      (map_zero _)
  rw [ReducedChordDiagramAlgebra.IsAntisymmetricElement, h0, map_zero, neg_zero]

/-- Non-instance: the unit of `A` is not antisymmetric over `ℚ` (`τ 1 = 1 ≠ -1`). Fails if
antisymmetry means `τ x = x`, or is vacuous. -/
theorem not_isAntisymmetricElement_one :
    ¬ ReducedChordDiagramAlgebra.IsAntisymmetricElement ℚ 1 := by
  intro h
  rw [ReducedChordDiagramAlgebra.IsAntisymmetricElement, map_one] at h
  exact one_ne_neg_one_reduced h

/-- Instance: the unit of `A` is symmetric over `ℚ`. Fails if symmetry means `τ x = -x`. -/
theorem isSymmetricElement_one : ReducedChordDiagramAlgebra.IsSymmetricElement ℚ 1 :=
  map_one _

/-- Characterisation: `D + τ D` is symmetric and `D - τ D` antisymmetric in `A`, for every chord
diagram `D`. Fails if the signs are exchanged. -/
theorem isSymmetricElement_add_and_isAntisymmetricElement_sub (R : Type*) [CommRing R]
    (D : LinearChordDiagram) :
    ReducedChordDiagramAlgebra.IsSymmetricElement R
        (ReducedChordDiagramAlgebra.mk R D + ReducedChordDiagramAlgebra.mk R D.reverse) ∧
      ReducedChordDiagramAlgebra.IsAntisymmetricElement R
        (ReducedChordDiagramAlgebra.mk R D - ReducedChordDiagramAlgebra.mk R D.reverse) := by
  constructor
  · rw [ReducedChordDiagramAlgebra.IsSymmetricElement, map_add, reducedOrientationReversal_mk,
      reducedOrientationReversal_mk, reverse_reverse, add_comm]
  · rw [ReducedChordDiagramAlgebra.IsAntisymmetricElement, map_sub, reducedOrientationReversal_mk,
      reducedOrientationReversal_mk, reverse_reverse, neg_sub]

/-- Degenerate: `φ^{St}_{𝔤𝔩_N}(∅) = N`, the dimension of the standard representation. Fails for
`N^{s(D) - 1}` or for a count of segments instead of components. -/
theorem glStandardWeight_empty : glStandardWeight ℤ (.mk empty) = Polynomial.X := by
  have hout : Quot.out (ChordDiagram.mk empty) = empty :=
    eq_empty_of_degree _ (degree_out _)
  have h1 : empty.resolutionComponents ⟨empty.chords, Finset.Subset.refl _⟩ = 1 := by decide
  show Polynomial.X ^ (Quot.out (ChordDiagram.mk empty)).resolutionComponents
    ⟨_, Finset.Subset.refl _⟩ = _
  rw [hout, h1, pow_one]

/-- `φ^{St}_{𝔤𝔩_N}(Θ) = N²` (the Casimir acts by `N` on `ℂ^N`). Fails if no chord (or
only some) is doubled. -/
theorem glStandardWeight_theta :
    glStandardWeight ℤ (.mk (isolatedChords 1)) = Polynomial.X ^ 2 := by
  have hout : Quot.out (ChordDiagram.mk (isolatedChords 1)) = isolatedChords 1 :=
    eq_theta_of_degree _ (degree_out _)
  have h1 : (isolatedChords 1).resolutionComponents
      ⟨(isolatedChords 1).chords, Finset.Subset.refl _⟩ = 2 := by decide
  show Polynomial.X ^ (Quot.out (ChordDiagram.mk (isolatedChords 1))).resolutionComponents
    ⟨_, Finset.Subset.refl _⟩ = _
  rw [hout, h1]

/-- Degenerate: the limit weight system is `lim N / N = 1` on the empty diagram. Fails without the
division by `N` (the value `φ'(∅)(0) = 0`) or dividing by `N²`. -/
theorem slStandardWeightLimit_empty : slStandardWeightLimit ℤ (.mk empty) = 1 := by
  show (deframeWeight (glStandardWeight ℤ) (.mk empty)).coeff 1 = 1
  rw [deframeWeight_empty, glStandardWeight_empty, Polynomial.coeff_X_one]

/-- Characterisation: the limit weight system is unframed, `0` on `Θ` (1T). Fails without the
deframing if the coefficient of `N²` is taken. -/
theorem slStandardWeightLimit_theta : slStandardWeightLimit ℤ (.mk (isolatedChords 1)) = 0 := by
  show (deframeWeight (glStandardWeight ℤ) (.mk (isolatedChords 1))).coeff 1 = 0
  rw [deframeWeight_theta, Polynomial.coeff_zero]

/-- A half-edge of a diagram is paired with a half-edge of the diagram. -/
theorem pair_mem {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) (e : HalfEdge X Y)
    (he : e ∈ D.ends) : D.pair e ∈ D.ends := by
  by_contra hn
  have := (D.pair_eq_self (D.pair e)).2 hn
  rw [D.pair_pair] at this
  exact (D.pair_eq_self e).1 this.symm he

/-- In a diagram without trivalent vertices a leg reaches only itself and its partner. -/
theorem reach_iff {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y)
    (hD : ∀ x ∈ D.ends, x.isInner = false) {e : HalfEdge X Y} (he : e.isInner = false)
    (b : HalfEdge X Y) : Relation.ReflTransGen D.Adj e b ↔ b = e ∨ b = D.pair e := by
  have hp : (D.pair e).isInner = false := by
    by_cases hm : e ∈ D.ends
    · exact hD _ (pair_mem D e hm)
    · rw [(D.pair_eq_self e).2 hm]; exact he
  constructor
  · intro h
    induction h with
    | refl => exact .inl rfl
    | tail _ hbc ih =>
      rcases hbc with rfl | ⟨v, k, k', rfl, rfl⟩
      · rcases ih with rfl | rfl
        · exact .inr rfl
        · exact .inl (D.pair_pair e)
      · rcases ih with h | h <;> simp [← h, HalfEdge.isInner] at he hp
  · rintro (rfl | rfl)
    · exact .refl
    · exact .single (.inl rfl)

/-- The internal graph of `λ(Θ)`. -/
def thetaGraph : JacobiDiagram (.twist 0) Unit :=
  (LinearChordDiagram.theta.toClosed).1.internalGraph

/-- `λ(Θ)` is connected. -/
theorem hasOneComponent_thetaGraph : thetaGraph.HasOneComponent := by
  have hE : thetaGraph.ends = {leg () 0, leg () 1} := by decide
  have hD : ∀ x ∈ thetaGraph.ends, x.isInner = false := by rw [hE]; decide
  have c : ∀ a b : ℕ, thetaGraph.pair (leg () a) = leg () b →
      {x | Relation.ReflTransGen thetaGraph.Adj (leg () a) x} = {leg () a, leg () b} := by
    intro a b h; ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [reach_iff _ hD rfl, h]
  have c0 := c 0 1 (by decide)
  have c1 := c 1 0 (by decide)
  have hc : thetaGraph.components = {{leg () 0, leg () 1}} := by
    ext S
    simp only [components, hE, Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨e, he, rfl⟩
      rcases he with rfl | rfl
      · exact c0
      · exact c1.trans (Set.pair_comm _ _)
    · rintro rfl
      exact ⟨_, .inl rfl, c0.symm⟩
  rw [HasOneComponent, hc, Set.ncard_singleton]

section LegBound

variable {X : TangleSkeleton} {Y : Type*}

/-- The vertex at a half-edge, a trivalent vertex `v` named by its slot `inner v 0`, a
univalent vertex by its half-edge. -/
def vertexOf : HalfEdge X Y → HalfEdge X Y
  | .inner v _ => .inner v 0
  | e => e

/-- `vertexOf` keeps whether a half-edge is trivalent. -/
theorem isInner_vertexOf (e : HalfEdge X Y) : (vertexOf e).isInner = e.isInner := by
  cases e <;> rfl

/-- A univalent half-edge is its own vertex. -/
theorem vertexOf_of_isInner_eq_false {e : HalfEdge X Y} (h : e.isInner = false) :
    vertexOf e = e := by
  cases e <;> first | rfl | cases h

/-- At most three half-edges of `D` sit at a vertex. -/
theorem card_filter_vertexOf_le [DecidableEq Y] (D : JacobiDiagram X Y) (x : HalfEdge X Y) :
    (D.ends.filter fun e => vertexOf e = x).card ≤ 3 := by
  cases x with
  | inner v k =>
    refine (Finset.card_le_card fun e he => ?_).trans
      (Finset.card_le_three (a := HalfEdge.inner v 0) (b := .inner v 1) (c := .inner v 2))
    have he := (Finset.mem_filter.1 he).2
    cases e with
    | inner w j =>
      simp only [vertexOf, HalfEdge.inner.injEq] at he
      obtain ⟨rfl, -⟩ := he
      fin_cases j <;> simp
    | leg => simp [vertexOf] at he
    | foot => simp [vertexOf] at he
  | leg y n =>
    refine (Finset.card_le_card fun e he => ?_).trans
      (by simp : ({.leg y n} : Finset (HalfEdge X Y)).card ≤ 3)
    have he := (Finset.mem_filter.1 he).2
    cases e <;> simp_all [vertexOf]
  | foot j t =>
    refine (Finset.card_le_card fun e he => ?_).trans
      (by simp : ({.foot j t} : Finset (HalfEdge X Y)).card ≤ 3)
    have he := (Finset.mem_filter.1 he).2
    cases e <;> simp_all [vertexOf]

/-- The graph of `D` on its vertices, two vertices adjacent when an edge of `D` joins them
(loops and multiple edges forgotten). -/
def vertexGraph [DecidableEq Y] (D : JacobiDiagram X Y) : SimpleGraph (D.ends.image vertexOf) :=
  SimpleGraph.fromRel fun x y => ∃ e ∈ D.ends, vertexOf e = x.1 ∧ vertexOf (D.pair e) = y.1

open Classical in
/-- The degree of a vertex of `vertexGraph D` is at most its number of half-edges. -/
theorem degree_vertexGraph_le [DecidableEq Y] (D : JacobiDiagram X Y) (x : D.ends.image vertexOf) :
    (vertexGraph D).degree x ≤ (D.ends.filter fun e => vertexOf e = x.1).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map (Function.Embedding.subtype _)]
  refine (Finset.card_le_card fun b hb => ?_).trans (Finset.card_image_le
    (s := D.ends.filter fun e => vertexOf e = x.1) (f := fun e => vertexOf (D.pair e)))
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hb
  rw [SimpleGraph.mem_neighborFinset, vertexGraph, SimpleGraph.fromRel_adj] at hy
  obtain ⟨-, ⟨e, he, h1, h2⟩ | ⟨e, he, h1, h2⟩⟩ := hy
  · exact Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨he, h1⟩, h2⟩
  · exact Finset.mem_image.2 ⟨D.pair e, Finset.mem_filter.2 ⟨pair_mem D e he, h2⟩,
      by rw [D.pair_pair]; exact h1⟩

open Classical in
/-- `vertexGraph D` has at most half as many edges as `D` has half-edges. -/
theorem two_mul_card_edgeFinset_le [DecidableEq Y] (D : JacobiDiagram X Y) :
    2 * (vertexGraph D).edgeFinset.card ≤ D.ends.card := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges,
    Finset.card_eq_sum_card_fiberwise (f := vertexOf) (t := D.ends.image vertexOf)
      fun e he => Finset.mem_image_of_mem _ he]
  exact (Finset.sum_le_sum fun x _ => degree_vertexGraph_le D x).trans_eq
    (Finset.sum_coe_sort (D.ends.image vertexOf) fun b =>
      (D.ends.filter fun a => vertexOf a = b).card)

/-- Half-edges joined in the graph of `D` sit at vertices joined in `vertexGraph D`. -/
theorem reachable_of_reflTransGen [DecidableEq Y] (D : JacobiDiagram X Y) {e b : HalfEdge X Y}
    (he : e ∈ D.ends) (h : Relation.ReflTransGen D.Adj e b) : ∃ hb : b ∈ D.ends,
      (vertexGraph D).Reachable ⟨vertexOf e, Finset.mem_image_of_mem _ he⟩
        ⟨vertexOf b, Finset.mem_image_of_mem _ hb⟩ := by
  induction h with
  | refl => exact ⟨he, .refl _⟩
  | @tail a c _ hac ih =>
    obtain ⟨ha, hr⟩ := ih
    rcases hac with rfl | ⟨v, k, k', rfl, rfl⟩
    · refine ⟨pair_mem D a ha, hr.trans ?_⟩
      by_cases hv : vertexOf a = vertexOf (D.pair a)
      · have hx : (⟨vertexOf a, Finset.mem_image_of_mem _ ha⟩ : D.ends.image vertexOf) =
            ⟨vertexOf (D.pair a), Finset.mem_image_of_mem _ (pair_mem D a ha)⟩ := Subtype.ext hv
        rw [hx]
      · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2
          ⟨fun h => hv (congrArg Subtype.val h), .inl ⟨a, ha, rfl, rfl⟩⟩)
    · exact ⟨D.inner_mem v k k' ha, hr⟩

/-- A connected diagram (with a half-edge) has a connected `vertexGraph`. -/
theorem connected_vertexGraph [DecidableEq Y] (D : JacobiDiagram X Y) (hD : D.HasOneComponent)
    (hne : D.ends.Nonempty) : (vertexGraph D).Connected := by
  obtain ⟨S, hS⟩ := Set.ncard_eq_one.1 hD
  have key : ∀ e ∈ D.ends, {b | Relation.ReflTransGen D.Adj e b} = S := fun e he => by
    have : {b | Relation.ReflTransGen D.Adj e b} ∈ D.components := ⟨e, he, rfl⟩
    rwa [hS] at this
  have : Nonempty (D.ends.image vertexOf) :=
    ⟨⟨_, Finset.mem_image_of_mem vertexOf hne.choose_spec⟩⟩
  refine { preconnected := fun x y => ?_ }
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hy
  have h : e' ∈ {b | Relation.ReflTransGen D.Adj e b} := by
    rw [key e he, ← key e' he']; exact Relation.ReflTransGen.refl
  exact (reachable_of_reflTransGen D he h).2

/-- A connected diagram has at most `deg + 1` univalent vertices. -/
theorem card_legs_le_degree_add_one [DecidableEq Y] (D : JacobiDiagram X Y)
    (hD : D.HasOneComponent) :
    D.legs.card ≤ D.degree + 1 := by
  classical
  rcases D.ends.eq_empty_or_nonempty with h | hne
  · simp [legs, h]
  have hc := (connected_vertexGraph D hD hne).card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_eq_fintype_card,
    ← SimpleGraph.edgeFinset_card] at hc
  have hE2 := two_mul_card_edgeFinset_le D
  have hI : (D.ends.filter (·.isInner)).card ≤
      3 * ((D.ends.filter (·.isInner)).image vertexOf).card :=
    Finset.card_le_mul_card_image _ 3 fun a _ =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
        (card_filter_vertexOf_le D a)
  have hV : D.legs.card + ((D.ends.filter (·.isInner)).image vertexOf).card ≤
      (D.ends.image vertexOf).card := by
    rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun x hx => ?_
      rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨hx, hi⟩ := Finset.mem_filter.1 hx
        exact Finset.mem_image.2 ⟨x, hx, vertexOf_of_isInner_eq_false (by simpa using hi)⟩
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.1 he).1
    · refine Finset.disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx'
      have h1 := (Finset.mem_filter.1 hx).2
      have h2 := (Finset.mem_filter.1 he).2
      rw [isInner_vertexOf] at h1
      simp_all
  have hL : D.legs = D.ends.filter fun e => ¬ e.isInner = true :=
    Finset.filter_congr fun e _ => by simp
  have hE : (D.ends.filter (·.isInner)).card + D.legs.card = D.ends.card := by
    rw [hL]; exact Finset.card_filter_add_card_filter_not _
  have hdeg : D.degree = ((D.ends.filter (·.isInner)).card / 3 + D.legs.card) / 2 := rfl
  omega

/-- A renaming keeping every trivalent slot keeps whether a half-edge is trivalent. -/
theorem isInner_equiv_apply {X' : TangleSkeleton} {Y' : Type*} (e : HalfEdge X Y ≃ HalfEdge X' Y')
    (he : ∀ v k, e (.inner v k) = .inner v k) (x : HalfEdge X Y) :
    (e x).isInner = x.isInner := by
  cases x with
  | inner v k => exact congrArg HalfEdge.isInner (he v k)
  | leg y n =>
    cases h : e (.leg y n) with
    | inner v k => cases e.injective (h.trans (he v k).symm)
    | leg => rfl
    | foot => rfl
  | foot j t =>
    cases h : e (.foot j t) with
    | inner v k => cases e.injective (h.trans (he v k).symm)
    | leg => rfl
    | foot => rfl

/-- Renaming keeps the legs and the degree. -/
theorem card_legs_rename_and_degree {X' : TangleSkeleton} {Y' : Type*}
    (e : HalfEdge X Y ≃ HalfEdge X' Y') (he : ∀ v k, e (.inner v k) = .inner v k)
    (D : JacobiDiagram X Y) :
    (D.rename e he).legs.card = D.legs.card ∧ (D.rename e he).degree = D.degree := by
  have hf : ∀ b : Bool, ((D.ends.map e.toEmbedding).filter fun x => x.isInner = b).card =
      (D.ends.filter fun x => x.isInner = b).card := fun b => by
    rw [Finset.filter_map, Finset.card_map]
    exact congrArg Finset.card (Finset.filter_congr fun x _ => by
      simp [isInner_equiv_apply e he])
  have hl : ∀ E : JacobiDiagram X' Y', E.legs = E.ends.filter fun x => x.isInner = false :=
    fun E => Finset.filter_congr fun x _ => by simp
  have hl' : D.legs = D.ends.filter fun x => x.isInner = false :=
    Finset.filter_congr fun x _ => by simp
  refine ⟨by rw [hl, hl']; exact hf false, ?_⟩
  show (((D.ends.map e.toEmbedding).filter (·.isInner)).card / 3 +
      (D.rename e he).legs.card) / 2 = ((D.ends.filter (·.isInner)).card / 3 + D.legs.card) / 2
  rw [hl, hl', show (D.rename e he).ends = D.ends.map e.toEmbedding from rfl, hf false, hf true]

/-- A connected closed diagram of order `n` has at most `n + 1` legs (so
`P_n^k = P_n^{n+1}` for `k ≥ n + 1`). Fails if connectedness is dropped from the notion. -/
theorem card_legs_le_of_hasOneComponent (n : ℕ) (D : NamedChineseCharacterDiagram)
    (hn : D.1.degree = n) (hc : D.1.internalGraph.HasOneComponent) : D.1.legs.card ≤ n + 1 := by
  obtain ⟨h1, h2⟩ := card_legs_rename_and_degree loopLegEquiv (fun _ _ => rfl) D.1
  have h := card_legs_le_degree_add_one _ hc
  rw [show D.1.internalGraph = D.1.rename loopLegEquiv (fun _ _ => rfl) from rfl, h1, h2] at h
  omega

end LegBound

end ChordDiagramPrimitiveSanity
