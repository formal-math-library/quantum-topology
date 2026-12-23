import Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra.Widening.Agreement


noncomputable section

namespace ChordDiagramBialgebraFurtherChecks4

open scoped TensorProduct
open LinearChordDiagram ChordDiagramBialgebraAgreement


theorem concat_degree (D E : LinearChordDiagram) :
    (D.concat E).degree = D.degree + E.degree := rfl

theorem concat_pair_lt (D E : LinearChordDiagram) {i : ℕ} (hi : i < 2 * D.degree) :
    (D.concat E).pair i = D.pair i := by
  show (if i < 2 * D.degree then D.pair i else _) = _
  exact if_pos hi

theorem concat_pair_add (D E : LinearChordDiagram) (j : ℕ) :
    (D.concat E).pair (j + 2 * D.degree) = E.pair j + 2 * D.degree := by
  show (if j + 2 * D.degree < 2 * D.degree then D.pair (j + 2 * D.degree) else
    E.pair (j + 2 * D.degree - 2 * D.degree) + 2 * D.degree) = _
  rw [if_neg (Nat.not_lt.2 (Nat.le_add_left _ _)), Nat.add_sub_cancel]

theorem lt_of_mem_chords (D : LinearChordDiagram) {a : ℕ} (ha : a ∈ D.chords) :
    a < 2 * D.degree := by
  rw [chords, Finset.mem_filter, Finset.mem_range] at ha
  exact ha.1

theorem mem_shift {J : Finset ℕ} {m a : ℕ} :
    a ∈ (J.filter (m ≤ ·)).image (· - m) ↔ a + m ∈ J := by
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨b, ⟨hb, hmb⟩, rfl⟩
    rwa [Nat.sub_add_cancel hmb]
  · intro h
    exact ⟨a + m, ⟨h, Nat.le_add_left m a⟩, Nat.add_sub_cancel a m⟩

theorem add_mem_image_add {B : Finset ℕ} {m a : ℕ} :
    a + m ∈ B.image (· + m) ↔ a ∈ B := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨b, hb, e⟩
    rwa [Nat.add_right_cancel e] at hb
  · intro h
    exact ⟨a, h, rfl⟩

theorem not_mem_image_add {B : Finset ℕ} {m a : ℕ} (ha : a < m) :
    a ∉ B.image (· + m) := by
  rw [Finset.mem_image]
  rintro ⟨b, -, e⟩
  omega

theorem chords_concat (D E : LinearChordDiagram) :
    (D.concat E).chords = D.chords ∪ E.chords.image (· + 2 * D.degree) := by
  ext i
  rw [Finset.mem_union]
  by_cases hi : i < 2 * D.degree
  · rw [iff_false_intro (not_mem_image_add hi), or_false]
    simp only [chords, Finset.mem_filter, Finset.mem_range, concat_degree,
      concat_pair_lt D E hi]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨hi, h⟩
    · rintro ⟨-, h⟩
      exact ⟨by omega, h⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 * D.degree := ⟨i - 2 * D.degree, by omega⟩
    rw [add_mem_image_add, iff_false_intro (fun h => hi (lt_of_mem_chords D h)), false_or]
    simp only [chords, Finset.mem_filter, Finset.mem_range, concat_degree, concat_pair_add]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, by omega⟩


theorem restrict_concat_of (D E : LinearChordDiagram) {J J₁ J₂ : Finset ℕ}
    (h₁ : ∀ a < 2 * D.degree, a ∈ J ↔ a ∈ J₁) (h₂ : ∀ a, a + 2 * D.degree ∈ J ↔ a ∈ J₂) :
    (D.concat E).restrict J = (D.restrict J₁).concat (E.restrict J₂) := by
  have hdeg : 2 * (D.concat E).degree = 2 * D.degree + 2 * E.degree := by
    rw [concat_degree]; omega
  have hP₁ : ∀ i < 2 * D.degree, (D.concat E).IsKept J i ↔ D.IsKept J₁ i := by
    intro i hi
    show (i < 2 * (D.concat E).degree ∧ min i ((D.concat E).pair i) ∈ J) ↔
      (i < 2 * D.degree ∧ min i (D.pair i) ∈ J₁)
    rw [concat_pair_lt D E hi, h₁ _ (lt_of_le_of_lt (min_le_left _ _) hi), hdeg]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨hi, h⟩
    · rintro ⟨-, h⟩
      exact ⟨by omega, h⟩
  have hP₂ : ∀ j, (D.concat E).IsKept J (2 * D.degree + j) ↔ E.IsKept J₂ j := by
    intro j
    show (2 * D.degree + j < 2 * (D.concat E).degree ∧
      min (2 * D.degree + j) ((D.concat E).pair (2 * D.degree + j)) ∈ J) ↔
      (j < 2 * E.degree ∧ min j (E.pair j) ∈ J₂)
    rw [Nat.add_comm (2 * D.degree) j, concat_pair_add, min_add_add_right, h₂, hdeg]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨by omega, h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨by omega, h'⟩
  have hc₁ : ∀ m, m ≤ 2 * D.degree →
      Nat.count ((D.concat E).IsKept J) m = Nat.count (D.IsKept J₁) m := by
    intro m
    induction m with
    | zero => intro _; rw [Nat.count_zero, Nat.count_zero]
    | succ m ih =>
      intro hm
      rw [Nat.count_succ, Nat.count_succ, ih (by omega), if_congr (hP₁ m (by omega)) rfl rfl]
  have hc₂ : ∀ m, Nat.count ((D.concat E).IsKept J) (2 * D.degree + m) =
      Nat.count (D.IsKept J₁) (2 * D.degree) + Nat.count (E.IsKept J₂) m := by
    intro m
    induction m with
    | zero => rw [Nat.add_zero, Nat.count_zero, Nat.add_zero, hc₁ _ le_rfl]
    | succ m ih =>
      rw [← Nat.add_assoc, Nat.count_succ, ih, Nat.count_succ, Nat.add_assoc,
        if_congr (hP₂ m) rfl rfl]
  have dX := two_mul_degree_restrict D J₁
  have hN : Nat.count ((D.concat E).IsKept J) (2 * (D.concat E).degree) =
      Nat.count (D.IsKept J₁) (2 * D.degree) + Nat.count (E.IsKept J₂) (2 * E.degree) :=
    (congrArg (Nat.count ((D.concat E).IsKept J)) hdeg).trans (hc₂ _)
  have rX : ∀ k, (D.restrict J₁).pair k = if k < Nat.count (D.IsKept J₁) (2 * D.degree) then
      Nat.count (D.IsKept J₁) (D.pair (Nat.nth (D.IsKept J₁) k)) else k := fun _ => rfl
  have rY : ∀ k, (E.restrict J₂).pair k = if k < Nat.count (E.IsKept J₂) (2 * E.degree) then
      Nat.count (E.IsKept J₂) (E.pair (Nat.nth (E.IsKept J₂) k)) else k := fun _ => rfl
  refine ext_of_pair fun k => ?_
  show (if k < Nat.count ((D.concat E).IsKept J) (2 * (D.concat E).degree) then
      Nat.count ((D.concat E).IsKept J)
        ((D.concat E).pair (Nat.nth ((D.concat E).IsKept J) k)) else k) =
    (if k < 2 * (D.restrict J₁).degree then (D.restrict J₁).pair k
      else (E.restrict J₂).pair (k - 2 * (D.restrict J₁).degree) + 2 * (D.restrict J₁).degree)
  rw [dX, hN]
  by_cases hk : k < Nat.count (D.IsKept J₁) (2 * D.degree) + Nat.count (E.IsKept J₂) (2 * E.degree)
  · rw [if_pos hk]
    rw [← hN] at hk
    have hx : (D.concat E).IsKept J (Nat.nth ((D.concat E).IsKept J) k) :=
      Nat.nth_mem _ fun hf => hk.trans_le (Nat.count_le_card hf _)
    have hxc : Nat.count ((D.concat E).IsKept J) (Nat.nth ((D.concat E).IsKept J) k) = k :=
      Nat.count_nth fun hf => hk.trans_le (Nat.count_le_card hf _)
    by_cases hxd : Nat.nth ((D.concat E).IsKept J) k < 2 * D.degree
    · have hx₁ := (hP₁ _ hxd).1 hx
      have hkc : Nat.count (D.IsKept J₁) (Nat.nth ((D.concat E).IsKept J) k) = k :=
        (hc₁ _ hxd.le).symm.trans hxc
      have hk₁ : k < Nat.count (D.IsKept J₁) (2 * D.degree) :=
        hkc ▸ Nat.count_strict_mono hx₁ hxd
      have hnth : Nat.nth (D.IsKept J₁) k = Nat.nth ((D.concat E).IsKept J) k := by
        have := Nat.nth_count hx₁
        rwa [hkc] at this
      rw [if_pos hk₁, rX, if_pos hk₁, hnth, concat_pair_lt D E hxd, hc₁ _ (pair_lt D hxd).le]
    · obtain ⟨j, hj⟩ : ∃ j, Nat.nth ((D.concat E).IsKept J) k = 2 * D.degree + j :=
        ⟨Nat.nth ((D.concat E).IsKept J) k - 2 * D.degree, by omega⟩
      rw [hj] at hx hxc
      have hx₂ := (hP₂ j).1 hx
      rw [hc₂] at hxc
      have hk₂ : Nat.count (E.IsKept J₂) j < Nat.count (E.IsKept J₂) (2 * E.degree) :=
        Nat.count_strict_mono hx₂ hx₂.1
      have hkk : k - Nat.count (D.IsKept J₁) (2 * D.degree) = Nat.count (E.IsKept J₂) j := by
        omega
      rw [if_neg (show ¬ k < Nat.count (D.IsKept J₁) (2 * D.degree) by omega), rY, hkk,
        if_pos hk₂, Nat.nth_count hx₂, hj, Nat.add_comm (2 * D.degree) j, concat_pair_add,
        Nat.add_comm (E.pair j) (2 * D.degree), hc₂]
      omega
  · rw [if_neg hk, if_neg (show ¬ k < Nat.count (D.IsKept J₁) (2 * D.degree) by omega), rY,
      if_neg (show ¬ k - Nat.count (D.IsKept J₁) (2 * D.degree) <
        Nat.count (E.IsKept J₂) (2 * E.degree) by omega)]
    omega


theorem diagramComul_concat (R : Type*) [CommRing R] (D E : LinearChordDiagram) :
    ChordDiagramAlgebra.diagramComul R (D.concat E) =
      ChordDiagramAlgebra.diagramComul R D * ChordDiagramAlgebra.diagramComul R E := by
  rw [ChordDiagramAlgebra.diagramComul, ChordDiagramAlgebra.diagramComul,
    ChordDiagramAlgebra.diagramComul, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => p.1 ∪ p.2.image (· + 2 * D.degree))
    (fun J => (J.filter (· < 2 * D.degree), (J.filter (2 * D.degree ≤ ·)).image
      (· - 2 * D.degree))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A, B⟩ hp
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
    rw [Finset.mem_powerset, chords_concat]
    exact Finset.union_subset_union hp.1 (Finset.image_subset_image hp.2)
  · intro J hJ
    rw [Finset.mem_powerset, chords_concat] at hJ
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
    constructor
    · intro a ha
      rw [Finset.mem_filter] at ha
      rcases Finset.mem_union.1 (hJ ha.1) with h | h
      · exact h
      · exact absurd h (not_mem_image_add ha.2)
    · intro a ha
      rw [mem_shift] at ha
      rcases Finset.mem_union.1 (hJ ha) with h | h
      · exact absurd (lt_of_mem_chords D h) (by omega)
      · exact add_mem_image_add.1 h
  · rintro ⟨A, B⟩ hp
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
    refine Prod.ext ?_ ?_
    · ext a
      rw [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, ha⟩
        · exact h
        · exact absurd h (not_mem_image_add ha)
      · intro h
        exact ⟨Or.inl h, lt_of_mem_chords D (hp.1 h)⟩
    · ext a
      rw [mem_shift, Finset.mem_union, add_mem_image_add]
      constructor
      · rintro (h | h)
        · exact absurd (lt_of_mem_chords D (hp.1 h)) (by omega)
        · exact h
      · exact Or.inr
  · intro J _
    ext a
    rw [Finset.mem_union, Finset.mem_filter]
    by_cases ha : a < 2 * D.degree
    · rw [iff_false_intro (not_mem_image_add ha), or_false]
      exact ⟨fun h => h.1, fun h => ⟨h, ha⟩⟩
    · obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 * D.degree := ⟨a - 2 * D.degree, by omega⟩
      rw [add_mem_image_add, mem_shift]
      exact ⟨fun h => h.elim (fun h => h.1) id, fun h => Or.inr h⟩
  · rintro ⟨A, B⟩ hp
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
    have hA : ∀ a ∈ A, a < 2 * D.degree := fun a ha => lt_of_mem_chords D (hp.1 ha)
    dsimp only
    rw [restrict_concat_of D E (J₁ := A) (J₂ := B), restrict_concat_of D E
      (J₁ := D.chords \ A) (J₂ := E.chords \ B), Algebra.TensorProduct.tmul_mul_tmul,
      mk_concat, mk_concat]
    · intro a ha
      rw [Finset.mem_sdiff, Finset.mem_sdiff, chords_concat, Finset.mem_union, Finset.mem_union,
        iff_false_intro (not_mem_image_add ha), iff_false_intro (not_mem_image_add ha),
        or_false, or_false]
    · intro a
      rw [Finset.mem_sdiff, Finset.mem_sdiff, chords_concat, Finset.mem_union, Finset.mem_union,
        add_mem_image_add, add_mem_image_add]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact absurd (lt_of_mem_chords D h) (by omega)
        · exact ⟨h, fun hb => h' (Or.inr hb)⟩
      · rintro ⟨h, h'⟩
        refine ⟨Or.inr h, fun h'' => h''.elim (fun hb => ?_) h'⟩
        exact absurd (hA _ hb) (by omega)
    · intro a ha
      rw [Finset.mem_union, iff_false_intro (not_mem_image_add ha), or_false]
    · intro a
      rw [Finset.mem_union, add_mem_image_add]
      constructor
      · rintro (h | h)
        · exact absurd (hA _ h) (by omega)
        · exact h
      · exact Or.inr

theorem lift_diagramComul_rel_of_fourTerm (R : Type*) [CommRing R]
    (h4 : ∀ ⦃D₁ D₂ D₃ D₄ : LinearChordDiagram⦄, IsFourTerm D₁ D₂ D₃ D₄ →
      ChordDiagramAlgebra.diagramComul R D₂ + ChordDiagramAlgebra.diagramComul R D₄ =
        ChordDiagramAlgebra.diagramComul R D₁ + ChordDiagramAlgebra.diagramComul R D₃) :
    ∀ ⦃x y⦄, LinearChordDiagram.circleRel R x y →
      liftMul R (ChordDiagramAlgebra.diagramComul R)
          (show ChordDiagramAlgebra.diagramComul R empty = 1 by
            rw [diagramComul_empty, Algebra.TensorProduct.one_def])
          (diagramComul_concat R) x =
        liftMul R (ChordDiagramAlgebra.diagramComul R)
          (show ChordDiagramAlgebra.diagramComul R empty = 1 by
            rw [diagramComul_empty, Algebra.TensorProduct.one_def])
          (diagramComul_concat R) y := by
  intro x y h
  refine h.map_eq _ ?_ ?_
  · intro D₁ D₂ D₃ D₄ h
    simp only [liftMul_of]
    exact h4 h
  · intro D E h
    simp only [liftMul_of]
    exact (diagramComul_eq_of_isRotation R h).symm

end ChordDiagramBialgebraFurtherChecks4
