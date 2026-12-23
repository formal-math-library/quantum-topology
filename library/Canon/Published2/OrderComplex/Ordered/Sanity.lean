import Canon.Published2.OrderComplex.Ordered

/-!
# Tests for the order complex as an ordered complex

* Its simplices are those of the order complex.
* The face numbered `i` of a simplex `x₀ < x₁ < ⋯ < x_k` leaves out `x_i`.
* The simplicial maps between order complexes are the monotone maps.
-/

namespace Published2.OrderComplex.OrderedSanity

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- The simplices are those of the order complex. -/
theorem mem_faces_iff {s : Finset P} : s ∈ (orderedComplex P).faces ↔ s ∈ orderComplex P := Iff.rfl

/-- The face numbered `i` of a simplex `x₀ < x₁ < ⋯ < x_k` leaves out `x_i`. -/
theorem faceMap_image [DecidableEq P] {k : ℕ} {x : Fin (k + 1) → P} (hx : StrictMono x)
    (i : Fin (k + 1)) :
    (orderedComplex P).faceMap (Finset.univ.image x) i = (Finset.univ.image x).erase (x i) := by
  classical
  ext v
  simp only [OrderedSimplicialComplex.faceMap, Finset.mem_filter, Finset.mem_erase]
  refine and_comm.trans (and_congr_left fun hv => ?_)
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
  have h : ((Finset.univ.image x).filter fun w => (orderedComplex P).lt w (x j)) =
      (Finset.Iio j).map ⟨x, hx.injective⟩ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_Iio, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨l, rfl⟩, hl⟩
      exact ⟨l, hx.lt_iff_lt.1 hl, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨⟨l, rfl⟩, hx hl⟩
  rw [hx.injective.ne_iff]
  convert_to (j : ℕ) ≠ i ↔ _ using 2
  · convert (congrArg Finset.card h).trans ((Finset.card_map _).trans (Fin.card_Iio j))
  · exact Fin.val_ne_iff

/-- A map of the vertices is a simplicial map of the order complexes exactly when it is monotone. -/
theorem isSimplicialMap_iff [DecidableEq Q] {f : P → Q} :
    (orderedComplex P).IsSimplicialMap (orderedComplex Q) f ↔ Monotone f := by
  constructor
  · intro h v w hvw
    rcases hvw.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (h.2 v w hlt).elim le_of_eq le_of_lt
  · refine fun h => ⟨fun s hs => ⟨hs.1.image f, ?_⟩, fun v w hvw => (h hvw.le).eq_or_lt⟩
    rw [Finset.coe_image]
    exact h.isChain_image hs.2

/-- Two neighbouring members of a chain are an edge that goes from the smaller one to the larger
one, and no edge goes back. -/
theorem lt_zero_one : (orderedComplex ℕ).lt 0 1 ∧ ¬(orderedComplex ℕ).lt 1 0 :=
  ⟨Nat.one_pos, Nat.not_lt_zero 1⟩

end Published2.OrderComplex.OrderedSanity
