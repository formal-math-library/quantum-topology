import Canon.Lemmas.Surface.IdealRealization.DiagonalExchange
import Canon.Lemmas.Surface.IdealRealization.ExchangeUnique
import Canon.Published3.Surface.TriangulationChain
import Canon.Published3.Surface.Witnesses.SquareIsotopy
import Canon.Surface.IdealTriangulation.Moves.Sanity
import Canon.Surface.IdealTriangulation.SkewAdjacency
import Canon.Surface.IdealTriangulation.Witnesses.Triangle

/-!
# Tests for chains of moves between ideal triangulations

* Isotopy with faces is an equivalence relation, forgets to isotopy, and keeps the boundary edges
  and the signed count of corners.
* Example: the ideal triangle with its sides numbered from another one on.  Non-example: the
  square with its sides read clockwise, which is isotopic to itself read counterclockwise, but not
  with its faces.
* Chains of moves: finite sequences in the class, both ends in the class, composition, and
  symmetry for a class that is closed under isotopy.
* Example: the two diagonals of the square.  Non-example: the same two triangulations, one of them
  with two sides renumbered, in the class of these two alone, where the step in between is missing.
* A chain of moves with faces is a chain of moves; the square read clockwise is reached from the
  square read counterclockwise by a chain of moves, and by no chain of moves with faces.
-/

namespace Published3

open Set

namespace IdealTriangulation

open Surface.IdealTriangulation (square squareFlip triangle edgeSet_disjoint relabel_edgeSet)
open Surface.IdealTriangulationMovesSanity (isIsotopic_refl isIsotopic_symm isIsotopic_trans)

variable {S F F' F'' E E' E'' : Type*} [TopologicalSpace S]
  {T : Surface.IdealTriangulation S F E} {T' : Surface.IdealTriangulation S F' E'}
  {T'' : Surface.IdealTriangulation S F'' E''}

section FaceIsotopy

/-- Every ideal triangulation is isotopic to itself with its faces. -/
theorem isFaceIsotopic_refl (T : Surface.IdealTriangulation S F E) :
    IsFaceIsotopic T T (Equiv.refl E) (Equiv.refl F) :=
  ⟨Homeomorph.refl S, Homeomorph.IsotopicB.refl _, fun e => by simp, fun f => by simp,
    fun f => ⟨0, fun k => by simp⟩⟩

/-- Isotopy with faces is symmetric. -/
theorem isFaceIsotopic_symm {σ : E ≃ E'} {τ : F ≃ F'} (h : IsFaceIsotopic T T' σ τ) :
    IsFaceIsotopic T' T σ.symm τ.symm := by
  obtain ⟨g, hg, he, hf, hs⟩ := h
  refine ⟨g.symm, ?_, fun e => ?_, fun f => ?_, fun f => ?_⟩
  · have h1 := hg.trans_homeomorph (Homeomorph.IsotopicB.refl g.symm)
    have h2 : g.trans g.symm = Homeomorph.refl S := by
      ext x
      simp
    rw [h2] at h1
    exact h1.symm
  · have h3 := he (σ.symm e)
    rw [Equiv.apply_symm_apply] at h3
    rw [← h3, image_image]
    simp
  · have h3 := hf (τ.symm f)
    rw [Equiv.apply_symm_apply] at h3
    rw [← h3, image_image]
    simp
  · obtain ⟨r, hr⟩ := hs (τ.symm f)
    refine ⟨-r, fun k => σ.injective ?_⟩
    have h3 := hr (k + -r)
    rw [Equiv.apply_symm_apply, neg_add_cancel_right] at h3
    rw [Equiv.apply_symm_apply, h3]

/-- Isotopy with faces is transitive. -/
theorem isFaceIsotopic_trans {σ : E ≃ E'} {τ : F ≃ F'} {σ' : E' ≃ E''} {τ' : F' ≃ F''}
    (h : IsFaceIsotopic T T' σ τ) (h' : IsFaceIsotopic T' T'' σ' τ') :
    IsFaceIsotopic T T'' (σ.trans σ') (τ.trans τ') := by
  obtain ⟨g, hg, he, hf, hs⟩ := h
  obtain ⟨g', hg', he', hf', hs'⟩ := h'
  refine ⟨g.trans g', hg.trans_homeomorph hg', fun e => ?_, fun f => ?_, fun f => ?_⟩
  · rw [Equiv.trans_apply, ← he', ← he, image_image]
    rfl
  · rw [Equiv.trans_apply, ← hf', ← hf, image_image]
    rfl
  · obtain ⟨r, hr⟩ := hs f
    obtain ⟨r', hr'⟩ := hs' (τ f)
    exact ⟨r + r', fun k => by
      rw [Equiv.trans_apply, Equiv.trans_apply, ← add_assoc, hr', hr]⟩

/-- Isotopy with faces is an isotopy. -/
theorem isIsotopic_of_isFaceIsotopic {σ : E ≃ E'} {τ : F ≃ F'} (h : IsFaceIsotopic T T' σ τ) :
    T.IsIsotopic T' σ := by
  obtain ⟨g, hg, he, -⟩ := h
  exact ⟨g, hg, he⟩

/-- Every point of a face is moved, along a path in the surface, into the corresponding face. -/
theorem exists_joined_of_isFaceIsotopic {σ : E ≃ E'} {τ : F ≃ F'} (h : IsFaceIsotopic T T' σ τ)
    {f : F} {x : S} (hx : x ∈ T.faceSet f) : ∃ y ∈ T'.faceSet (τ f), Joined x y := by
  obtain ⟨g, hg, -, hf, -⟩ := h
  refine ⟨g x, hf f ▸ mem_image_of_mem g hx, ?_⟩
  obtain ⟨G, h0, h1, -⟩ := Homeomorph.isotopic_iff.1 hg
  exact ⟨⟨⟨fun t => G (t, x), by fun_prop⟩, h0 x, h1 x⟩⟩

/-- The signed number of corners between two edges is the same for triangulations that are isotopic
with their faces. -/
theorem skewAdjacency_of_isFaceIsotopic [Fintype F] [Fintype F'] [DecidableEq E] [DecidableEq E']
    {σ : E ≃ E'} {τ : F ≃ F'} (h : IsFaceIsotopic T T' σ τ) (a b : E) :
    T'.skewAdjacency (σ a) (σ b) = T.skewAdjacency a b := by
  obtain ⟨-, -, -, -, hs⟩ := h
  choose r hr using hs
  simp only [Surface.IdealTriangulation.skewAdjacency, Surface.skewAdjacency, Matrix.of_apply]
  rw [← τ.sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight (r f))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Equiv.coe_addRight, hr, add_right_comm, hr]
  simp only [σ.injective.eq_iff]

/-- A triangulation is not isotopic with its faces to the same triangulation read clockwise, the
edges keeping their numbers, as soon as the signed number of corners between two edges is not
zero; it is isotopic to it. -/
theorem not_isFaceIsotopic_mirrored [Fintype F] [DecidableEq E]
    (T : Surface.IdealTriangulation S F E) {a b : E} (hab : T.skewAdjacency a b ≠ 0) (τ : F ≃ F) :
    ¬ IsFaceIsotopic T T.mirrored (Equiv.refl E) τ ∧ T.IsIsotopic T.mirrored (Equiv.refl E) := by
  refine ⟨fun h => hab ?_, Homeomorph.refl S, Homeomorph.IsotopicB.refl _, fun e => by
    rw [Equiv.refl_apply, T.mirrored_edgeSet]
    simp⟩
  have h1 := skewAdjacency_of_isFaceIsotopic h a b
  have h2 : T.mirrored.skewAdjacency a b = -T.skewAdjacency a b := by
    have key : ∀ s : Fin 3 → E, (∑ k, ((if s (-k) = a ∧ s (-(k + 1)) = b then (1 : ℤ) else 0) -
        (if s (-k) = b ∧ s (-(k + 1)) = a then 1 else 0))) =
        -∑ k, ((if s k = a ∧ s (k + 1) = b then 1 else 0) -
          (if s k = b ∧ s (k + 1) = a then 1 else 0)) := fun s => by
      rw [← Equiv.sum_comp ((Equiv.addRight (1 : Fin 3)).trans (Equiv.neg _)),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : -(-(k + 1) + 1) = k := by abel
      simp only [Equiv.trans_apply, Equiv.coe_addRight, Equiv.neg_apply, neg_neg, hk, and_comm,
        neg_sub]
    change (∑ f, _ : ℤ) = -∑ f, _
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun f _ => key (T.side f)
  rw [Equiv.refl_apply, Equiv.refl_apply, h2] at h1
  omega

/-- The rotation of the ideal triangle that takes the side `k` to the side `k + 1`. -/
private noncomputable def rotation : Surface.idealTriangle ≃ₜ Surface.idealTriangle where
  toFun := Surface.DiagonalExchange.turn 0 1
  invFun := Surface.DiagonalExchange.turn 1 0
  left_inv := Surface.DiagonalExchange.turn_turn 0 1
  right_inv := Surface.DiagonalExchange.turn_turn 1 0
  continuous_toFun := Surface.DiagonalExchange.continuous_turn 0 1
  continuous_invFun := Surface.DiagonalExchange.continuous_turn 1 0

/-- An ideal triangle whose sides are numbered from the next one on: the triangulation is isotopic
with its faces to the first one, the numbers of the edges and of the sides being shifted. -/
theorem isFaceIsotopic_rotated :
    ∃ T : Surface.IdealTriangulation Surface.idealTriangle Unit (Fin 3),
      (∀ k, T.side () k = k ∧ T.edgeSet k = triangle.edgeSet (k + 1)) ∧
        IsFaceIsotopic triangle T (Equiv.subRight 1) (Equiv.refl Unit) := by
  have hedge : ∀ k, (triangle.congr rotation).edgeSet k = triangle.edgeSet (k + 1) := by
    intro k
    have e : k + 1 + 2 - 1 + 0 = k + 2 := by abel
    have e' : k + 2 - 0 + 1 = k + 1 + 2 := by abel
    rw [Surface.IdealTriangulation.congr_edgeSet, Surface.IdealTriangulation.triangle_edgeSet_eq,
      Surface.IdealTriangulation.triangle_edgeSet_eq]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change (y : Fin 3 → ℝ) (k + 1 + 2 - 1 + 0) = 0
      rw [e]
      exact hy
    · intro hx
      refine ⟨rotation.symm x, ?_, rotation.apply_symm_apply x⟩
      change (x : Fin 3 → ℝ) (k + 2 - 0 + 1) = 0
      rw [e']
      exact hx
  refine ⟨triangle.congr rotation, fun k => ⟨rfl, hedge k⟩, Homeomorph.refl _,
    Homeomorph.IsotopicB.refl _, fun e => ?_, fun f => ?_, fun f => ⟨-1, fun k => ?_⟩⟩
  · rw [hedge, Equiv.subRight_apply, sub_add_cancel]
    simp
  · have h : ∀ T : Surface.IdealTriangulation Surface.idealTriangle Unit (Fin 3),
        T.faceSet () = univ := fun T => eq_univ_of_forall fun s => by
      obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq s
      exact ⟨x, rfl⟩
    rw [h, h]
    simp
  · exact (sub_eq_add_neg k 1).symm

end FaceIsotopy

section Chain

/-- A chain in a class is a finite sequence in it. -/
private theorem chain_iff {α : Type*} {P : Set α} {R : α → α → Prop} {a b : α} :
    (a ∈ P ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ R x y) a b) ↔
      ∃ (m : ℕ) (L : ℕ → α), L 0 = a ∧ L m = b ∧ (∀ i ≤ m, L i ∈ P) ∧
        ∀ i < m, R (L i) (L (i + 1)) := by
  constructor
  · rintro ⟨ha, h⟩
    induction h with
    | refl => exact ⟨0, fun _ => a, rfl, rfl, fun _ _ => ha, fun i hi => absurd hi i.not_lt_zero⟩
    | @tail b c _ hbc ih =>
      obtain ⟨m, L, h0, hm, hP, hR⟩ := ih
      refine ⟨m + 1, fun i => if i ≤ m then L i else c, by simp [h0], by simp, fun i hi => ?_,
        fun i hi => ?_⟩
      · by_cases h : i ≤ m
        · simpa [h] using hP i h
        · simpa [h] using hbc.1
      · by_cases h : i < m
        · simpa [h.le, Nat.succ_le_of_lt h] using hR i h
        · obtain rfl : i = m := by omega
          simpa [hm] using hbc.2
  · rintro ⟨m, L, rfl, rfl, hP, hR⟩
    refine ⟨hP 0 m.zero_le, ?_⟩
    induction m with
    | zero => exact .refl
    | succ m ih =>
      exact (ih (fun i hi => hP i (by omega)) fun i hi => hR i (by omega)).tail
        ⟨hP _ le_rfl, hR m (by omega)⟩

variable [DecidableEq F] {P : Set (Surface.IdealTriangulation S F E)}
  {T₁ T₂ T₃ : Surface.IdealTriangulation S F E}

/-- A chain of moves is a finite sequence of ideal triangulations in the class. -/
theorem isMoveChain_iff :
    IsMoveChain P T₁ T₂ ↔ ∃ (m : ℕ) (L : ℕ → Surface.IdealTriangulation S F E),
      L 0 = T₁ ∧ L m = T₂ ∧ (∀ i ≤ m, L i ∈ P) ∧
        ∀ i < m, IsExchange (L i) (L (i + 1)) ∨ ∃ σ, (L i).IsIsotopic (L (i + 1)) σ :=
  chain_iff

/-- A chain of moves with faces is a finite sequence of ideal triangulations in the class. -/
theorem isFaceMoveChain_iff :
    IsFaceMoveChain P T₁ T₂ ↔ ∃ (m : ℕ) (L : ℕ → Surface.IdealTriangulation S F E),
      L 0 = T₁ ∧ L m = T₂ ∧ (∀ i ≤ m, L i ∈ P) ∧
        ∀ i < m, IsExchange (L i) (L (i + 1)) ∨ ∃ σ τ, IsFaceIsotopic (L i) (L (i + 1)) σ τ :=
  chain_iff

/-- Both ends of a chain of moves lie in the class. -/
theorem mem_of_isMoveChain (h : IsMoveChain P T₁ T₂) : T₁ ∈ P ∧ T₂ ∈ P := by
  obtain ⟨m, L, rfl, rfl, hP, -⟩ := isMoveChain_iff.1 h
  exact ⟨hP 0 m.zero_le, hP m le_rfl⟩

/-- Both ends of a chain of moves with faces lie in the class. -/
theorem mem_of_isFaceMoveChain (h : IsFaceMoveChain P T₁ T₂) : T₁ ∈ P ∧ T₂ ∈ P := by
  obtain ⟨m, L, rfl, rfl, hP, -⟩ := isFaceMoveChain_iff.1 h
  exact ⟨hP 0 m.zero_le, hP m le_rfl⟩

/-- Chains of moves can be composed. -/
theorem isMoveChain_trans (h : IsMoveChain P T₁ T₂) (h' : IsMoveChain P T₂ T₃) :
    IsMoveChain P T₁ T₃ :=
  ⟨h.1, h.2.trans h'.2⟩

/-- Chains of moves with faces can be composed. -/
theorem isFaceMoveChain_trans (h : IsFaceMoveChain P T₁ T₂) (h' : IsFaceMoveChain P T₂ T₃) :
    IsFaceMoveChain P T₁ T₃ :=
  ⟨h.1, h.2.trans h'.2⟩

/-- A chain of moves with faces is a chain of moves. -/
theorem isMoveChain_of_isFaceMoveChain (h : IsFaceMoveChain P T₁ T₂) : IsMoveChain P T₁ T₂ :=
  ⟨h.1, Relation.ReflTransGen.mono (fun _ _ h => ⟨h.1, h.2.imp_right fun ⟨σ, _, h⟩ =>
    ⟨σ, isIsotopic_of_isFaceIsotopic h⟩⟩) _ _ h.2⟩

/-- Every diagonal exchange can be undone, up to isotopy. -/
private theorem exists_exchange_back (h : IsExchange T₁ T₂) :
    ∃ T₃, IsExchange T₂ T₃ ∧ T₁.IsIsotopic T₃ (Equiv.refl E) := by
  obtain ⟨f₁, k₁, f₂, k₂, h⟩ := h
  by_cases hf : f₁ = f₂
  · subst hf
    have hside : T₂.side = T₁.side := by
      rw [h.2.2.1]
      funext g k
      simp [Surface.flipSide]
    have h' : T₂.IsDiagonalExchange T₂ f₁ k₁ f₁ k₂ := by
      refine ⟨h.1, by rw [hside]; exact h.2.1, ?_, fun _ _ => rfl, fun _ => rfl,
        fun hne => absurd rfl hne⟩
      funext g k
      simp [Surface.flipSide]
    exact ⟨T₂, ⟨f₁, k₁, f₁, k₂, h'⟩, h.isIsotopic_twice h'⟩
  · have hd : T₂.side f₁ k₁ = T₂.side f₂ k₂ := by
      rw [h.2.2.1]
      exact Surface.DiagonalExchange.flipSide_diag hf h.2.1
    exact ⟨_, ⟨f₁, k₁, f₂, k₂, T₂.isDiagonalExchange_diagonalExchange hf hd⟩,
      h.isIsotopic_twice (T₂.isDiagonalExchange_diagonalExchange hf hd)⟩

/-- In a class that is closed under isotopy a chain of moves can be run backwards. -/
theorem isMoveChain_symm
    (hP : ∀ T₁ ∈ P, ∀ T₂, T₁.IsIsotopic T₂ (Equiv.refl E) → T₂ ∈ P) (h : IsMoveChain P T₁ T₂) :
    IsMoveChain P T₂ T₁ := by
  refine ⟨(mem_of_isMoveChain h).2, ?_⟩
  obtain ⟨h1, h⟩ := h
  induction h with
  | refl => exact .refl
  | @tail T₂ T₃ h h23 ih =>
    have h2 : T₂ ∈ P := (mem_of_isMoveChain ⟨h1, h⟩).2
    refine Relation.ReflTransGen.trans ?_ ih
    rcases h23.2 with hex | ⟨σ, hiso⟩
    · obtain ⟨T₄, hex', hiso⟩ := exists_exchange_back hex
      exact (Relation.ReflTransGen.single ⟨hP _ h2 _ hiso, Or.inl hex'⟩).tail
        ⟨h2, Or.inr ⟨_, isIsotopic_symm hiso⟩⟩
    · exact .single ⟨h2, Or.inr ⟨_, isIsotopic_symm hiso⟩⟩

end Chain

section Examples

open SquareIsotopy

/-- The square cut by one diagonal and the square cut by the other are joined by a chain of moves
with faces, which is a single diagonal exchange. -/
theorem isFaceMoveChain_square : IsFaceMoveChain univ square squareFlip :=
  ⟨mem_univ _, .single ⟨mem_univ _, Or.inl ⟨0, 2, 1, 0,
    Surface.IdealTriangulationMovesSanity.isDiagonalExchange_square.1⟩⟩⟩

/-- The four sides of the square are edges of both triangulations, with the same numbers. -/
private theorem squareFlip_edgeSet_of_ne {e : Fin 5} (he : e ≠ 0) :
    squareFlip.edgeSet e = square.edgeSet e := by
  rw [Surface.IdealTriangulation.squareFlip_edgeSet, Surface.IdealTriangulation.square_edgeSet]
  fin_cases e
  · exact absurd rfl he
  all_goals rfl

/-- The triangulations on the way have to lie in the class.  The square cut by one diagonal and the
square cut by the other, with the numbers of two sides interchanged, are joined by two moves, an
exchange and a renumbering, but not by a chain in the class of these two triangulations. -/
theorem not_isMoveChain_square :
    IsMoveChain univ square (squareFlip.relabel (Equiv.swap 1 2)) ∧
      ¬ IsMoveChain {square, squareFlip.relabel (Equiv.swap 1 2)} square
        (squareFlip.relabel (Equiv.swap 1 2)) := by
  have hrel : squareFlip.IsIsotopic (squareFlip.relabel (Equiv.swap 1 2)) (Equiv.swap 1 2) :=
    ⟨Homeomorph.refl _, Homeomorph.IsotopicB.refl _, fun e => by rw [relabel_edgeSet]; simp⟩
  refine ⟨isMoveChain_trans (isMoveChain_of_isFaceMoveChain isFaceMoveChain_square)
    ⟨mem_univ _, .single ⟨mem_univ _, Or.inr ⟨_, hrel⟩⟩⟩, fun h => ?_⟩
  -- no single move leads from the one triangulation to the other
  have hstep : ¬ (IsExchange square (squareFlip.relabel (Equiv.swap 1 2)) ∨
      ∃ σ, square.IsIsotopic (squareFlip.relabel (Equiv.swap 1 2)) σ) := by
    rintro (⟨f₁, k₁, f₂, k₂, hex⟩ | ⟨σ, hiso⟩)
    · have h0 : ∀ p q : Fin 2 × Fin 3, p ≠ q → square.side p.1 p.2 = square.side q.1 q.2 →
          square.side p.1 p.2 = 0 := by
        change ∀ p q : Fin 2 × Fin 3, p ≠ q → Surface.IdealTriangulation.squareSide p.1 p.2 =
          Surface.IdealTriangulation.squareSide q.1 q.2 →
          Surface.IdealTriangulation.squareSide p.1 p.2 = 0
        decide
      have h1 := hex.2.2.2.1 1 (by rw [h0 (f₁, k₁) (f₂, k₂) hex.1 hex.2.1]; decide)
      have h2 := relabel_edgeSet squareFlip (Equiv.swap 1 2) 2
      rw [Equiv.swap_apply_right, h1, squareFlip_edgeSet_of_ne (by decide)] at h2
      obtain ⟨x, hx⟩ := square.edgeSet_nonempty 1
      exact disjoint_left.1 (edgeSet_disjoint square (e := 1) (e' := 2) (by decide)) hx (h2 ▸ hx)
    · exact not_isIsotopic_squareFlip _ (isIsotopic_trans hiso (isIsotopic_symm hrel))
  obtain ⟨-, h⟩ := h
  have hall : ∀ T, Relation.ReflTransGen (fun T₁ T₂ =>
      T₂ ∈ ({square, squareFlip.relabel (Equiv.swap 1 2)} : Set _) ∧
        (IsExchange T₁ T₂ ∨ ∃ σ, T₁.IsIsotopic T₂ σ)) square T → T = square := by
    intro T hT
    induction hT with
    | refl => rfl
    | tail _ hbc ih =>
      subst ih
      rcases hbc.1 with h | h
      · exact h
      · rw [h] at hbc
        exact absurd hbc.2 hstep
  exact hstep (Or.inr ⟨Equiv.refl _, hall _ h ▸ isIsotopic_refl _⟩)

/-- The four sides of the square are edges of the triangulation, and two of them that follow each
other in the numbering of the sides of a face follow each other counterclockwise around the
square. -/
private def ReadsCounterclockwise (T : Surface.IdealTriangulation CutSquare (Fin 2) (Fin 5)) :
    Prop :=
  ∃ b : Fin 4 → Fin 5, (∀ i, T.edgeSet (b i) ⊆ square.edgeSet i.succ) ∧
    (∀ i, T.IsBoundaryEdge (b i)) ∧
    ∀ f k i j, T.side f k = b i → T.side f (k + 1) = b j → j = i + 1

private theorem readsCounterclockwise_of_isExchange
    {T T' : Surface.IdealTriangulation CutSquare (Fin 2) (Fin 5)} (hT : ReadsCounterclockwise T)
    (h : IsExchange T T') : ReadsCounterclockwise T' := by
  obtain ⟨b, hb, hbd, hccw⟩ := hT
  obtain ⟨f₁, k₁, f₂, k₂, h⟩ := h
  have hbe : ∀ i, b i ≠ T.side f₁ k₁ := fun i hi =>
    Surface.IdealTriangulationMovesSanity.not_isBoundaryEdge_of_isDiagonalExchange h (hi ▸ hbd i)
  refine ⟨b, fun i => by rw [h.2.2.2.1 _ (hbe i)]; exact hb i, fun i =>
    (Surface.IdealTriangulationMovesSanity.isBoundaryEdge_iff_of_isDiagonalExchange h _).2 (hbd i),
    ?_⟩
  by_cases hf : f₁ = f₂
  · have hside : T'.side = T.side := by
      rw [h.2.2.1]
      funext g k
      simp [Surface.flipSide, hf]
    rw [hside]
    exact hccw
  -- the labels of the four sides, and the label of the diagonal, are all the labels
  have hinj : Function.Injective b := by
    intro i j hij
    by_contra hne
    obtain ⟨x, hx⟩ := T.edgeSet_nonempty (b i)
    exact disjoint_left.1 (edgeSet_disjoint square (fun h => hne (Fin.succ_injective _ h)))
      (hb i hx) (hb j (hij ▸ hx))
  have hsurj : ∀ e, e ≠ T.side f₁ k₁ → ∃ i, b i = e := by
    have hcard : (insert (T.side f₁ k₁) (Finset.univ.image b)).card = Fintype.card (Fin 5) := by
      rw [Finset.card_insert_of_notMem (by simpa using hbe), Finset.card_image_of_injective _ hinj]
      rfl
    intro e he
    have := Finset.eq_univ_of_card _ hcard ▸ Finset.mem_univ e
    simpa [he] using this
  -- the outer sides of the two faces
  have hout : ∀ p : Fin 2 × Fin 3, p ≠ (f₁, k₁) → p ≠ (f₂, k₂) → ∃ i, b i = T.side p.1 p.2 := by
    intro p h1 h2
    refine hsurj _ fun hp => ?_
    rcases T.side_le_two p (f₁, k₁) (f₂, k₂) hp h.2.1 with h3 | h3 | h3
    · exact h1 h3
    · exact h.1 h3
    · exact h2 h3
  have hk : ∀ k : Fin 3, k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 1 ≠ k + 2 := by decide
  obtain ⟨i₁, h1⟩ := hout (f₁, k₁ + 1) (by simp [hk]) (by simp [hf])
  obtain ⟨i₂, h2⟩ := hout (f₁, k₁ + 2) (by simp [hk]) (by simp [hf])
  obtain ⟨i₃, h3⟩ := hout (f₂, k₂ + 1) (by simp [Ne.symm hf]) (by simp [hk])
  obtain ⟨i₄, h4⟩ := hout (f₂, k₂ + 2) (by simp [Ne.symm hf]) (by simp [hk])
  simp only at h1 h2 h3 h4
  have e12 : i₂ = i₁ + 1 := hccw f₁ (k₁ + 1) i₁ i₂ h1.symm (by rw [add_assoc]; exact h2.symm)
  have e34 : i₄ = i₃ + 1 := hccw f₂ (k₂ + 1) i₃ i₄ h3.symm (by rw [add_assoc]; exact h4.symm)
  have hne : ∀ {p q : Fin 2 × Fin 3} {i j : Fin 4}, p ≠ q → b i = T.side p.1 p.2 →
      b j = T.side q.1 q.2 → i ≠ j := fun {p q i j} hpq hi hj hij =>
    hpq ((hbd i).unique hi.symm (hj.symm.trans (hij ▸ rfl)))
  have n13 : i₁ ≠ i₃ := hne (p := (f₁, k₁ + 1)) (q := (f₂, k₂ + 1)) (by simp [hf]) h1 h3
  have n14 : i₁ ≠ i₄ := hne (p := (f₁, k₁ + 1)) (q := (f₂, k₂ + 2)) (by simp [hf]) h1 h4
  have n23 : i₂ ≠ i₃ := hne (p := (f₁, k₁ + 2)) (q := (f₂, k₂ + 1)) (by simp [hf]) h2 h3
  have n24 : i₂ ≠ i₄ := hne (p := (f₁, k₁ + 2)) (q := (f₂, k₂ + 2)) (by simp [hf]) h2 h4
  have hfour : ∀ i j : Fin 4, i ≠ j → i ≠ j + 1 → i + 1 ≠ j → i + 1 ≠ j + 1 →
      j = i + 1 + 1 ∧ i = j + 1 + 1 := by decide
  have hi : i₃ = i₂ + 1 ∧ i₁ = i₄ + 1 := by
    rw [e12, e34] at *
    exact hfour i₁ i₃ n13 n14 n23 n24
  obtain ⟨s1, s2, s3, s4, s5, s6, -⟩ :=
    Surface.IdealTriangulationMovesSanity.side_of_isDiagonalExchange h hf
  have hcases : ∀ k l : Fin 3, k = l ∨ k = l + 1 ∨ k = l + 2 := by decide
  have hthree : ∀ l : Fin 3, l + 2 + 1 = l ∧ l + 1 + 1 = l + 2 := by decide
  intro f k i j hfi hfj
  have hff : f = f₁ ∨ f = f₂ := by omega
  rcases hff with rfl | rfl
  · rcases hcases k k₁ with rfl | rfl | rfl
    · exact absurd (hfi.symm.trans s1) (hbe i)
    · rw [s2, ← h2] at hfi
      rw [(hthree k₁).2, s3, ← h3] at hfj
      rw [← hinj hfi, ← hinj hfj, hi.1]
    · rw [(hthree k₁).1] at hfj
      exact absurd (hfj.symm.trans s1) (hbe j)
  · rcases hcases k k₂ with rfl | rfl | rfl
    · exact absurd (hfi.symm.trans s4) (hbe i)
    · rw [s5, ← h4] at hfi
      rw [(hthree k₂).2, s6, ← h1] at hfj
      rw [← hinj hfi, ← hinj hfj, hi.2]
    · rw [(hthree k₂).1] at hfj
      exact absurd (hfj.symm.trans s4) (hbe j)

private theorem readsCounterclockwise_of_isFaceIsotopic
    {T T' : Surface.IdealTriangulation CutSquare (Fin 2) (Fin 5)} (hT : ReadsCounterclockwise T)
    {σ : Fin 5 ≃ Fin 5} {τ : Fin 2 ≃ Fin 2} (h : IsFaceIsotopic T T' σ τ) :
    ReadsCounterclockwise T' := by
  obtain ⟨b, hb, hbd, hccw⟩ := hT
  obtain ⟨g, hg, he, -, hs⟩ := h
  choose r hr using hs
  have hr' : ∀ f k, T'.side f k = σ (T.side (τ.symm f) (k - r (τ.symm f))) := fun f k => by
    rw [← hr, Equiv.apply_symm_apply, sub_add_cancel]
  refine ⟨σ ∘ b, fun i => ?_, fun i => ?_, fun f k i j hi hj => ?_⟩
  · rw [Function.comp_apply, ← he]
    rintro _ ⟨x, hx, rfl⟩
    exact mem_edgeSet_of_isotopic hg (Fin.succ_ne_zero i) (hb i hx)
  · obtain ⟨⟨f, k⟩, hp, huniq⟩ := hbd i
    refine ⟨(τ f, k + r f), (hr f k).trans (congrArg σ hp), fun q hq => ?_⟩
    have hq : T'.side q.1 q.2 = σ (b i) := hq
    rw [hr', σ.injective.eq_iff] at hq
    obtain ⟨h1, h2⟩ := Prod.mk.inj (huniq (τ.symm q.1, q.2 - r (τ.symm q.1)) hq)
    exact Prod.ext (by rw [← h1, Equiv.apply_symm_apply]) (by rw [← h2, ← h1, sub_add_cancel])
  · rw [Function.comp_apply, hr', σ.injective.eq_iff] at hi hj
    exact hccw _ _ i j hi (by rw [← add_sub_right_comm]; exact hj)

/-- Chains of moves with faces are finer than chains of moves.  The square cut by a diagonal, with
the sides of its faces read clockwise, has the edges and the faces of the same square with the sides
read counterclockwise, so that a chain of moves joins the two; but no chain of moves with faces
does, whatever triangulations it passes through. -/
theorem not_isFaceMoveChain_square :
    IsMoveChain univ square square.mirrored ∧ ¬ IsFaceMoveChain univ square square.mirrored := by
  refine ⟨⟨mem_univ _, .single ⟨mem_univ _, Or.inr ⟨Equiv.refl _, Homeomorph.refl _,
    Homeomorph.IsotopicB.refl _, fun e => by rw [square.mirrored_edgeSet]; simp⟩⟩⟩, fun h => ?_⟩
  have hstart : ReadsCounterclockwise square := by
    refine ⟨Fin.succ, fun i => Subset.rfl, fun i => ?_, ?_⟩
    · have h : ∀ i : Fin 4, ∃ p : Fin 2 × Fin 3,
          Surface.IdealTriangulation.squareSide p.1 p.2 = i.succ ∧
          ∀ q : Fin 2 × Fin 3, Surface.IdealTriangulation.squareSide q.1 q.2 = i.succ → q = p := by
        decide
      exact h i
    · change ∀ f k i j, Surface.IdealTriangulation.squareSide f k = Fin.succ i →
        Surface.IdealTriangulation.squareSide f (k + 1) = Fin.succ j → j = i + 1
      decide
  have hall : ∀ {T}, IsFaceMoveChain univ square T → ReadsCounterclockwise T := by
    rintro T ⟨-, h⟩
    induction h with
    | refl => exact hstart
    | tail _ hbc ih =>
      rcases hbc.2 with h | ⟨σ, τ, h⟩
      · exact readsCounterclockwise_of_isExchange ih h
      · exact readsCounterclockwise_of_isFaceIsotopic ih h
  obtain ⟨b, hb, -, hccw⟩ := hall h
  have hbi : ∀ i, b i = i.succ := fun i => by
    by_contra hne
    obtain ⟨x, hx⟩ := square.edgeSet_nonempty (b i)
    rw [← square.mirrored_edgeSet] at hx
    exact disjoint_left.1 (edgeSet_disjoint square hne) (square.mirrored_edgeSet _ ▸ hx) (hb i hx)
  have := hccw 0 2 1 0 (by rw [hbi]; decide) (by rw [hbi]; decide)
  exact absurd this (by decide)

end Examples

end IdealTriangulation

end Published3
