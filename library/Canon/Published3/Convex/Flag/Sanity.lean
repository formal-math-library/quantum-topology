import Canon.Lemmas.Links3.Convex.Flag
import Canon.Published3.Convex.Flag
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Tests for the faces and the flags of convex polyhedra

The examples are the unit interval and the unit square.
-/

namespace Published3

open Set

section General

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The vertices are the exposed points. -/
theorem isFace_zero_singleton_iff {P : Set E} {v : E} :
    IsFace P 0 {v} ↔ v ∈ P.exposedPoints ℝ := by
  rw [isFace_zero_iff]
  refine ⟨?_, fun h => ⟨v, h, rfl⟩⟩
  rintro ⟨w, hw, h⟩
  rwa [singleton_injective h]

/-- A segment that is an exposed set is an edge when its ends are distinct. -/
theorem isFace_one_segment_iff {P : Set E} {v w : E} :
    IsFace P 1 (segment ℝ v w) ↔ v ≠ w ∧ IsExposed ℝ P (segment ℝ v w) :=
  isFace_segment_iff

/-- Every face is an extreme subset. -/
theorem IsFace.isExtreme {P F : Set E} {k : ℕ} (h : IsFace P k F) : IsExtreme ℝ P F :=
  h.2.1.isExtreme

end General

/-- The exposed subsets of the unit interval for the functional `x ↦ p * x`. -/
theorem maximum_Icc (p : ℝ) : {x ∈ Icc (0 : ℝ) 1 | ∀ y ∈ Icc (0 : ℝ) 1, p * y ≤ p * x} =
    if 0 < p then {1} else if p < 0 then {0} else Icc 0 1 := by
  split_ifs with h1 h2
  · ext x
    simp only [mem_ofPred_eq, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨h0, h1'⟩, h⟩
      have := h 1 ⟨zero_le_one, le_rfl⟩
      nlinarith
    · rintro rfl
      exact ⟨⟨zero_le_one, le_rfl⟩, fun y hy => mul_le_mul_of_nonneg_left hy.2 h1.le⟩
  · ext x
    simp only [mem_ofPred_eq, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨h0, h1'⟩, h⟩
      have := h 0 ⟨le_rfl, zero_le_one⟩
      nlinarith
    · rintro rfl
      exact ⟨⟨le_rfl, zero_le_one⟩, fun y hy => mul_le_mul_of_nonpos_left hy.1 h2.le⟩
  · have : p = 0 := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    ext x
    simp [this]

/-- The end `1` of the unit interval is a vertex. -/
theorem isFace_Icc_one : IsFace (Icc (0 : ℝ) 1) 0 {1} := by
  refine isFace_zero_singleton_iff.2 (mem_exposedPoints_iff_exposed_singleton.2 fun _ =>
    ⟨ContinuousLinearMap.id ℝ ℝ, ?_⟩)
  have h := maximum_Icc 1
  rw [if_pos one_pos] at h
  simpa using h.symm

/-- The empty set is no face. -/
theorem not_isFace_empty : ¬ IsFace (Icc (0 : ℝ) 1) 0 ∅ := fun h => h.1.ne_empty rfl

/-- The unit square. -/
abbrev unitSquare : Set (ℝ × ℝ) :=
  Icc 0 1 ×ˢ Icc 0 1

/-- The nonempty faces of the unit square are the products of nonempty faces of the interval. -/
theorem isExposed_unitSquare_iff {F : Set (ℝ × ℝ)} (hF : F.Nonempty) :
    IsExposed ℝ unitSquare F ↔ ∃ A B : Set ℝ, (A = {0} ∨ A = {1} ∨ A = Icc 0 1) ∧
      (B = {0} ∨ B = {1} ∨ B = Icc 0 1) ∧ F = A ×ˢ B := by
  have key : ∀ p q : ℝ, {x ∈ unitSquare | ∀ y ∈ unitSquare, p * y.1 + q * y.2 ≤ p * x.1 + q * x.2} =
      {x ∈ Icc (0 : ℝ) 1 | ∀ y ∈ Icc (0 : ℝ) 1, p * y ≤ p * x} ×ˢ
        {x ∈ Icc (0 : ℝ) 1 | ∀ y ∈ Icc (0 : ℝ) 1, q * y ≤ q * x} := by
    intro p q
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨hx, hy⟩, h⟩
      exact ⟨⟨hx, fun x' hx' => by simpa using h (x', y) ⟨hx', hy⟩⟩,
        ⟨hy, fun y' hy' => by simpa using h (x, y') ⟨hx, hy'⟩⟩⟩
    · rintro ⟨⟨hx, h⟩, ⟨hy, h'⟩⟩
      exact ⟨⟨hx, hy⟩, fun z hz => add_le_add (h _ hz.1) (h' _ hz.2)⟩
  constructor
  · intro h
    obtain ⟨l, hl⟩ := h hF
    have hl' : ∀ x : ℝ × ℝ, l x = l (1, 0) * x.1 + l (0, 1) * x.2 := by
      intro x
      have : x = x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [this]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (x.2)]
    have hset : {x ∈ unitSquare | ∀ y ∈ unitSquare, l y ≤ l x} = {x ∈ unitSquare | ∀ y ∈ unitSquare,
        l (1, 0) * y.1 + l (0, 1) * y.2 ≤ l (1, 0) * x.1 + l (0, 1) * x.2} := by
      ext x
      exact and_congr_right fun _ => forall₂_congr fun y _ => by rw [hl' x, hl' y]
    refine ⟨_, _, ?_, ?_, (hl.trans hset).trans (key (l (1, 0)) (l (0, 1)))⟩
    all_goals
      rw [maximum_Icc]
      split_ifs <;> simp
  · rintro ⟨A, B, hA, hB, rfl⟩ -
    have hI : ∀ C : Set ℝ, (C = {0} ∨ C = {1} ∨ C = Icc 0 1) →
        ∃ p : ℝ, C = {x ∈ Icc (0 : ℝ) 1 | ∀ y ∈ Icc (0 : ℝ) 1, p * y ≤ p * x} := by
      rintro C (rfl | rfl | rfl)
      · exact ⟨-1, by rw [maximum_Icc]; norm_num⟩
      · exact ⟨1, by rw [maximum_Icc]; norm_num⟩
      · exact ⟨0, by rw [maximum_Icc]; norm_num⟩
    obtain ⟨p, hp⟩ := hI A hA
    obtain ⟨q, hq⟩ := hI B hB
    refine ⟨p • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.snd ℝ ℝ ℝ, ?_⟩
    rw [hp, hq, ← key]
    rfl

theorem vertical_eq_segment (a : ℝ) :
    ({a} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 = segment ℝ (a, 0) (a, 1) := by
  rw [singleton_prod, ← segment_eq_Icc zero_le_one, Prod.image_mk_segment_right]

theorem horizontal_eq_segment (a : ℝ) :
    Icc (0 : ℝ) 1 ×ˢ ({a} : Set ℝ) = segment ℝ (0, a) (1, a) := by
  rw [prod_singleton, ← segment_eq_Icc zero_le_one, Prod.image_mk_segment_left]

theorem rank_vertical (a : ℝ) :
    Module.rank ℝ (vectorSpan ℝ (({a} : Set ℝ) ×ˢ Icc (0 : ℝ) 1)) = 1 := by
  rw [vertical_eq_segment, rank_vectorSpan_segment]
  simp

theorem rank_horizontal (a : ℝ) :
    Module.rank ℝ (vectorSpan ℝ (Icc (0 : ℝ) 1 ×ˢ ({a} : Set ℝ))) = 1 := by
  rw [horizontal_eq_segment, rank_vectorSpan_segment]
  simp

/-- The square has dimension two. -/
theorem rank_unitSquare : Module.rank ℝ (vectorSpan ℝ unitSquare) = 2 := by
  have h0 : (0 : ℝ × ℝ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have h : ∀ x ∈ unitSquare, x ∈ vectorSpan ℝ unitSquare := fun x hx => by
    simpa using vsub_mem_vectorSpan ℝ hx h0
  have htop : vectorSpan ℝ unitSquare = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have : x = x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [this]
    exact add_mem (Submodule.smul_mem _ _ (h _ ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩))
      (Submodule.smul_mem _ _ (h _ ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩))
  rw [htop, rank_top, rank_prod', Module.rank_self, one_add_one_eq_two]

/-- The vertices of the unit square are its four corners. -/
theorem isFace_unitSquare_zero {F : Set (ℝ × ℝ)} : IsFace unitSquare 0 F ↔
    ∃ a b : ℝ, (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧ F = {(a, b)} := by
  constructor
  · rintro ⟨hne, hexp, hr⟩
    obtain ⟨A, B, hA, hB, rfl⟩ := (isExposed_unitSquare_iff hne).1 hexp
    rw [Nat.cast_zero] at hr
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    · exact ⟨0, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
    · simp [rank_vertical] at hr
    · exact ⟨1, 0, by simp⟩
    · exact ⟨1, 1, by simp⟩
    · simp [rank_vertical] at hr
    · simp [rank_horizontal] at hr
    · simp [rank_horizontal] at hr
    · exact absurd (rank_unitSquare.symm.trans hr) two_ne_zero
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨singleton_nonempty _, (isExposed_unitSquare_iff (singleton_nonempty _)).2
      ⟨{a}, {b}, ?_, ?_, singleton_prod_singleton.symm⟩, by simp⟩
    · rcases ha with rfl | rfl <;> simp
    · rcases hb with rfl | rfl <;> simp

/-- The edges of the unit square are its four sides. -/
theorem isFace_unitSquare_one {F : Set (ℝ × ℝ)} : IsFace unitSquare 1 F ↔
    ∃ a : ℝ, (a = 0 ∨ a = 1) ∧ (F = {a} ×ˢ Icc 0 1 ∨ F = Icc 0 1 ×ˢ {a}) := by
  constructor
  · rintro ⟨hne, hexp, hr⟩
    obtain ⟨A, B, hA, hB, rfl⟩ := (isExposed_unitSquare_iff hne).1 hexp
    rw [Nat.cast_one] at hr
    have hpt : ∀ {a b : ℝ}, Module.rank ℝ (vectorSpan ℝ (({a} : Set ℝ) ×ˢ ({b} : Set ℝ))) ≠ 1 := by
      intro a b
      rw [singleton_prod_singleton, vectorSpan_singleton, rank_bot]
      exact zero_ne_one
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    · exact absurd hr hpt
    · exact absurd hr hpt
    · exact ⟨0, by simp⟩
    · exact absurd hr hpt
    · exact absurd hr hpt
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact absurd (rank_unitSquare.symm.trans hr) (by norm_num)
  · rintro ⟨a, ha, rfl | rfl⟩
    · have hne : (({a} : Set ℝ) ×ˢ Icc (0 : ℝ) 1).Nonempty := ⟨(a, 0), by simp⟩
      exact ⟨hne, (isExposed_unitSquare_iff hne).2 ⟨{a}, Icc 0 1,
        by rcases ha with rfl | rfl <;> simp, by simp, rfl⟩, by simp [rank_vertical]⟩
    · have hne : (Icc (0 : ℝ) 1 ×ˢ ({a} : Set ℝ)).Nonempty := ⟨(0, a), by simp⟩
      exact ⟨hne, (isExposed_unitSquare_iff hne).2 ⟨Icc 0 1, {a}, by simp,
        by rcases ha with rfl | rfl <;> simp, rfl⟩, by simp [rank_horizontal]⟩

/-- The unit square is its own face of dimension two. -/
theorem isFace_unitSquare_self : IsFace unitSquare 2 unitSquare :=
  ⟨⟨(0, 0), by simp⟩, IsExposed.refl _, rank_unitSquare⟩

/-- The flags of the unit square are the eight pairs of a corner and a side that ends there. -/
theorem isFlag_unitSquare_iff {F : Fin 2 → Set (ℝ × ℝ)} : IsFlag unitSquare F ↔
    ∃ a b : ℝ, (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧ F 0 = {(a, b)} ∧
      (F 1 = {a} ×ˢ Icc 0 1 ∨ F 1 = Icc 0 1 ×ˢ {b}) := by
  rw [IsFlag, and_iff_right isFace_unitSquare_self, Fin.forall_fin_two, Fin.monotone_iff_le_succ]
  simp only [Fin.val_zero, Fin.val_one, Fin.forall_fin_one]
  rw [isFace_unitSquare_zero, isFace_unitSquare_one]
  constructor
  · rintro ⟨⟨⟨a, b, ha, hb, h0⟩, c, hc, h1⟩, h⟩
    refine ⟨a, b, ha, hb, h0, ?_⟩
    have hab : (a, b) ∈ F 1 := h (by rw [Fin.castSucc_zero, h0]; exact rfl)
    rcases h1 with h1 | h1
    · rw [h1] at hab
      exact Or.inl (by rw [h1, ← mem_singleton_iff.1 hab.1])
    · rw [h1] at hab
      exact Or.inr (by rw [h1, ← mem_singleton_iff.1 hab.2])
  · rintro ⟨a, b, ha, hb, h0, h1⟩
    have ha' : a ∈ Icc (0 : ℝ) 1 := by rcases ha with rfl | rfl <;> simp
    have hb' : b ∈ Icc (0 : ℝ) 1 := by rcases hb with rfl | rfl <;> simp
    refine ⟨⟨⟨a, b, ha, hb, h0⟩, ?_⟩, ?_⟩
    · rcases h1 with h1 | h1
      · exact ⟨a, ha, Or.inl h1⟩
      · exact ⟨b, hb, Or.inr h1⟩
    · rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, h0]
      refine singleton_subset_iff.2 ?_
      rcases h1 with h1 | h1 <;> rw [h1]
      · exact ⟨rfl, hb'⟩
      · exact ⟨ha', rfl⟩

/-- The corner `(0, 0)` of the unit square and the side from there to `(1, 0)` are a flag. -/
theorem isFlag_corner_side :
    IsFlag (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ![{(0, 0)}, Icc 0 1 ×ˢ {0}] :=
  isFlag_unitSquare_iff.2 ⟨0, 0, Or.inl rfl, Or.inl rfl, rfl, Or.inr rfl⟩

/-- A corner of the unit square alone is no flag: a flag also has a side. -/
theorem not_isFlag_corner : ¬ IsFlag (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ![{(0, 0)}] := fun h =>
  absurd (h.1.unique isFace_unitSquare_self) (by decide)

/-- A corner of the unit square and a side that does not contain it are no flag. -/
theorem not_isFlag_unitSquare : ¬ IsFlag unitSquare ![{(1, 1)}, Icc 0 1 ×ˢ {0}] := by
  rintro ⟨-, -, h⟩
  have h1 := h (Fin.zero_le 1) (mem_singleton ((1 : ℝ), (1 : ℝ)))
  exact one_ne_zero (mem_singleton_iff.1 h1.2)

/-- A simplex of the barycentric subdivision of the boundary of a polyhedron of dimension `n` has at
most `n` vertices. -/
theorem card_le {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {P : Set E} {n : ℕ}
    (hP : IsFace P n P) : ∀ s ∈ boundarySubdivision P, s.card ≤ n := fun s hs => by
  choose d hd using fun F : {F : Set E // F ≠ P ∧ ∃ k : ℕ, IsFace P k F} => F.2.2
  refine (Finset.card_le_card_of_injOn d (t := Finset.range n) (fun F _ =>
    Finset.mem_coe.2 (Finset.mem_range.2 (hP.lt_of_ne (hd F) F.2.1))) fun F hF G hG h => ?_).trans
    (Finset.card_range n).le
  rcases hs.2.total hF hG with hFG | hFG
  · exact hFG.eq_or_lt.resolve_right fun hlt => ((hd F).lt_of_ssubset (hd G) hlt).ne h
  · exact (hFG.eq_or_lt.resolve_right fun hlt => ((hd G).lt_of_ssubset (hd F) hlt).ne h.symm).symm

/-- A corner or a side is a proper face of the unit square. -/
theorem ne_unitSquare {k : ℕ} {F : Set (ℝ × ℝ)} (hF : IsFace unitSquare k F) (hk : k ≠ 2) :
    F ≠ unitSquare := by
  rintro rfl
  exact hk (hF.unique isFace_unitSquare_self)

/-- The corner `(0, 0)` of the unit square and the side from there to `(1, 0)` are joined by an edge
of the barycentric subdivision. -/
theorem exists_corner_side : ∃ s ∈ boundarySubdivision (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1),
    (∃ F ∈ s, (F : Set (ℝ × ℝ)) = {(0, 0)}) ∧ ∃ F ∈ s, (F : Set (ℝ × ℝ)) = Icc 0 1 ×ˢ {0} := by
  classical
  have h0 : IsFace unitSquare 0 {(0, 0)} := isFace_unitSquare_zero.2 ⟨0, 0, by simp⟩
  have h1 : IsFace unitSquare 1 (Icc 0 1 ×ˢ {0}) := isFace_unitSquare_one.2 ⟨0, by simp⟩
  refine ⟨{⟨_, ne_unitSquare h0 (by decide), 0, h0⟩, ⟨_, ne_unitSquare h1 (by decide), 1, h1⟩},
    ⟨Finset.insert_nonempty _ _, ?_⟩, ⟨_, Finset.mem_insert_self _ _, rfl⟩,
    ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩⟩
  rw [Finset.coe_pair]
  exact IsChain.pair (singleton_subset_iff.2 (by simp))

/-- The edges of the barycentric subdivision of the boundary of the unit square are the eight pairs
of a corner and a side that ends there. -/
theorem mem_boundarySubdivision_unitSquare_iff
    {s : Finset {F : Set (ℝ × ℝ) // F ≠ unitSquare ∧ ∃ k : ℕ, IsFace unitSquare k F}} :
    s ∈ boundarySubdivision unitSquare ∧ s.card = 2 ↔
      ∃ a b : ℝ, (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧
        ((∀ F, F ∈ s ↔ F.1 = {(a, b)} ∨ F.1 = {a} ×ˢ Icc 0 1) ∨
          ∀ F, F ∈ s ↔ F.1 = {(a, b)} ∨ F.1 = Icc 0 1 ×ˢ {b}) := by
  rw [mem_boundarySubdivision_and_card_iff two_ne_zero isFace_unitSquare_self]
  have hmem : ∀ F : Fin 2 → {F : Set (ℝ × ℝ) // F ≠ unitSquare ∧ ∃ k : ℕ, IsFace unitSquare k F},
      range F = s ↔ ∀ G, G ∈ s ↔ G.1 = F 0 ∨ G.1 = F 1 := fun F => by
    rw [Set.ext_iff]
    simp only [mem_range, Fin.exists_fin_two, Finset.mem_coe, ← Subtype.ext_iff, eq_comm (a := F _)]
    exact forall_congr' fun G => iff_comm
  constructor
  · rintro ⟨F, hF, hs⟩
    obtain ⟨a, b, ha, hb, h0, h1⟩ := isFlag_unitSquare_iff.1 hF
    rw [hmem] at hs
    rw [h0] at hs
    refine ⟨a, b, ha, hb, h1.imp ?_ ?_⟩
    all_goals
      intro h1
      rwa [h1] at hs
  · rintro ⟨a, b, ha, hb, hs⟩
    have h0 : IsFace unitSquare 0 {(a, b)} := isFace_unitSquare_zero.2 ⟨a, b, ha, hb, rfl⟩
    obtain ⟨G, h1, hG, hs⟩ : ∃ G, IsFace unitSquare 1 G ∧
        (G = {a} ×ˢ Icc 0 1 ∨ G = Icc 0 1 ×ˢ {b}) ∧ ∀ F, F ∈ s ↔ F.1 = {(a, b)} ∨ F.1 = G := by
      rcases hs with hs | hs
      exacts [⟨_, isFace_unitSquare_one.2 ⟨a, ha, Or.inl rfl⟩, Or.inl rfl, hs⟩,
        ⟨_, isFace_unitSquare_one.2 ⟨b, hb, Or.inr rfl⟩, Or.inr rfl, hs⟩]
    refine ⟨![⟨_, ne_unitSquare h0 (by decide), 0, h0⟩, ⟨_, ne_unitSquare h1 (by decide), 1, h1⟩],
      isFlag_unitSquare_iff.2 ⟨a, b, ha, hb, rfl, hG⟩, (hmem _).2 hs⟩

end Published3
