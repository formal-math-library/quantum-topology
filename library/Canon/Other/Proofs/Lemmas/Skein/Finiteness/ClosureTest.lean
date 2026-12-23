import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ProbeMatrixLeading
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ClosureTest.FlatValue
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ClosureTest.NestedArcs
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ClosureTest.SlideOff

/-!
# The coefficients of a reduction are read off from closures

Closing the row of a reduction by caps of two matchings gives flat links and meridians round them
that slide off, so all values are powers of `δ = -(A² + A⁻²)`. Where the matrix of the powers of `δ`
of the closed up pairs of matchings is invertible, as for transcendental `δ`, this determines the
sums of the coefficients: the value of the polynomial at `δ` times the inverse of that matrix.
-/

noncomputable section

open Set Function Bundle Polynomial
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space framed)
open PlanarMatching

variable {n : ℕ} {x : Fin n → ℝ}

/-- The caps of two matchings below and above the row, cut off at the times `u` from their ends. -/
def closureSet (x : Fin n → ℝ) (u : ℝ) (a b : PlanarMatching 0 n) : Set (ℝ × ℝ) :=
  capSet x (-1) u (rowMap a) ∪ capSet x 1 u (rowMap b)

/-- A cut set of caps keeps near the axis and beyond the cuts, within the depth of the row. -/
lemma mem_capSet_bounds {r : ℝ} (hr : ∀ i, |x i| < r) {ν : ℝ} (hν : |ν| = 1) {u : ℝ} (hu₀ : 0 ≤ u)
    (hu : u ≤ 1 / 6) {f : Fin n → Fin n} {p : ℝ × ℝ} (hp : p ∈ capSet x ν u f) :
    |p.1| < r ∧ 6 * u ≤ |p.2| ∧ |p.2| ≤ 5 * n + 4 := by
  obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
  obtain ⟨⟨h₁, h₂⟩, -⟩ := capHeight_bounds hu i (f i) ht
  obtain ⟨⟨s0, s1⟩, -⟩ := capTurn_spec t
  refine ⟨?_, ?_⟩
  · simp only [capCurve]
    obtain ⟨a₁, a₂⟩ := abs_lt.1 (hr i)
    obtain ⟨b₁, b₂⟩ := abs_lt.1 (hr (f i))
    rcases le_total (x i) (x (f i)) with h | h
    · have := mul_le_of_le_one_right (sub_nonneg.2 h) s1
      have := mul_nonneg (sub_nonneg.2 h) s0
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    · have := mul_le_of_le_one_right (sub_nonneg.2 h) s1
      have := mul_nonneg (sub_nonneg.2 h) s0
      exact abs_lt.2 ⟨by linarith, by linarith⟩
  · simp only [capCurve]
    rw [abs_mul, hν, one_mul, abs_of_nonneg (le_trans (by positivity) h₁)]
    exact ⟨h₁, h₂.le⟩

/-- The whole caps are the cut ones and the straight parts. -/
lemma capSet_zero {ν : ℝ} (hν : ν * ν = 1) (f : Fin n → Fin n) :
    capSet x ν 0 f = capSet x ν (1 / 6) f ∪ {p | (∃ i, p.1 = x i) ∧ ν * p.2 ∈ Icc (0 : ℝ) 1} := by
  refine subset_antisymm ?_ (union_subset (fun p hp => ?_) ?_)
  · intro p hp
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    rw [sub_zero] at ht
    by_cases h₁ : t < 1 / 6
    · rw [(capCurve_cut x ν i (f i) (show t ≤ 1 / 3 by linarith)).1]
      exact .inr ⟨⟨i, rfl⟩, by rw [← mul_assoc, hν, one_mul]; constructor <;> linarith [ht.1]⟩
    by_cases h₂ : 5 / 6 < t
    · have e := (capCurve_cut x ν i (f i) (show 1 - t ≤ 1 / 3 by linarith)).2
      rw [sub_sub_cancel] at e
      rw [e]
      exact .inr ⟨⟨f i, rfl⟩, by rw [← mul_assoc, hν, one_mul]; constructor <;> linarith [ht.2]⟩
    · exact .inl (mem_iUnion.2 ⟨i, t, ⟨by linarith, by linarith⟩, rfl⟩)
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    exact mem_iUnion.2 ⟨i, t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
  · rintro p ⟨⟨i, hi⟩, h₀, h₁⟩
    refine mem_iUnion.2 ⟨i, ν * p.2 / 6, ⟨by linarith, by linarith⟩, ?_⟩
    rw [(capCurve_cut x ν i (f i) (by linarith)).1, ← hi]
    refine Prod.ext rfl ?_
    show ν * (6 * (ν * p.2 / 6)) = p.2
    linear_combination p.2 * hν

/-- The closure is its cut part and the row inside the box. -/
lemma closureSet_zero (a b : PlanarMatching 0 n) :
    closureSet x 0 a b =
      closureSet x (1 / 6) a b ∪ {p | (∃ i, p.1 = x i) ∧ |p.2| < 1} := by
  rw [closureSet, capSet_zero (by norm_num), capSet_zero (one_mul 1), closureSet]
  ext p
  simp only [mem_union, mem_ofPred_eq, mem_Icc, neg_one_mul, one_mul, abs_lt]
  constructor
  · rintro ((h | ⟨⟨i, hi⟩, h₁, h₂⟩) | (h | ⟨⟨i, hi⟩, h₁, h₂⟩))
    · exact .inl (.inl h)
    · rcases h₂.lt_or_eq with h₂ | h₂
      · exact .inr ⟨⟨i, hi⟩, by constructor <;> linarith⟩
      · refine .inl (.inl (mem_iUnion.2 ⟨i, 1 / 6, ⟨le_rfl, by norm_num⟩, ?_⟩))
        rw [(capCurve_cut x _ _ _ (by norm_num)).1, ← hi]
        exact Prod.ext rfl (by linarith)
    · exact .inl (.inr h)
    · rcases h₂.lt_or_eq with h₂ | h₂
      · exact .inr ⟨⟨i, hi⟩, by constructor <;> linarith⟩
      · refine .inl (.inr (mem_iUnion.2 ⟨i, 1 / 6, ⟨le_rfl, by norm_num⟩, ?_⟩))
        rw [(capCurve_cut x _ _ _ (by norm_num)).1, ← hi]
        exact Prod.ext rfl (by linarith)
  · rintro ((h | h) | ⟨hi, h₁, h₂⟩)
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · rcases le_total p.2 0 with h | h
      · exact .inl (.inr ⟨hi, by linarith, by linarith⟩)
      · exact .inr (.inr ⟨hi, by linarith, by linarith⟩)

/-- Stacking tangles without ends adds no loops. -/
lemma loopCount_zero_zero (D D' : PlanarMatching 0 0) : loopCount D D' = 0 := by
  refine @Nat.card_of_isEmpty _ ⟨fun c => ?_⟩
  induction c.1 using Quotient.inductionOn with
  | h z => exact z.elim Fin.elim0 fun z => z.elim Fin.elim0 Fin.elim0

/-- The closure of the row by two matchings is a tangle without ends, with their loops. -/
lemma isPlanarTangle_closureSet (hx : StrictMono x) (a b : PlanarMatching 0 n) :
    IsPlanarTangle Fin.elim0 Fin.elim0 (-(5 * n + 4)) (5 * n + 4) (closureSet x 0 a b)
      (a.comp b.reflect) (Gluing.loops (rowMap a) (rowMap b)) := by
  have h₁ := isPlanarTangle_capSet_below hx a (u := 0) (by norm_num)
  have h₂ := isPlanarTangle_capSet_above hx b (u := 0) (by norm_num)
  rw [mul_zero, neg_zero] at h₁
  rw [mul_zero] at h₂
  have hpos : (0 : ℝ) < 5 * n + 4 := by positivity
  simpa [closureSet, loopCount_reflect_eq_loops] using
    h₁.stack (by linarith) hpos hx.injective h₂

/-- A split tangle closed up by two matchings is a tangle without ends. -/
lemma exists_isPlanarTangle_closed (hx : StrictMono x) (a b : PlanarMatching 0 n)
    (T : SplitTangle x) : ∃ D, IsPlanarTangle Fin.elim0 Fin.elim0 (-(5 * n + 4)) (5 * n + 4)
      (closureSet x (1 / 6) a b ∪ (T.lower ∪ T.upper)) D
      (T.circles + Gluing.loops (rowMap a) (rowMap T.lowerMatching) +
        Gluing.loops (rowMap T.upperMatching) (rowMap b)) := by
  have h₁ := isPlanarTangle_capSet_below hx a (u := 1 / 6) le_rfl
  have h₂ := isPlanarTangle_capSet_above hx b (u := 1 / 6) le_rfl
  rw [show (6 : ℝ) * (1 / 6) = 1 by norm_num] at h₁ h₂
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlow := h₁.stack (by linarith) (by norm_num) hx.injective T.isPlanarTangle_lower
  have hupp := T.isPlanarTangle_upper.stack one_pos (by linarith) hx.injective h₂
  have h := hlow.stack (by linarith) (by linarith) (fun i => i.elim0) hupp
  rw [loopCount_reflect_eq_loops, loopCount_reflect_eq_loops, loopCount_zero_zero, add_zero] at h
  rw [closureSet, union_union_union_comm, union_comm (capSet x 1 (1 / 6) _) T.upper]
  refine ⟨(a.comp T.lowerMatching.reflect).comp (T.upperMatching.comp b.reflect), ?_⟩
  convert h using 1
  rw [SplitTangle.circles]
  omega

/-- A split tangle reaches the sides of the box at the ends of the row only. -/
lemma SplitTangle.eq_end_of_le_abs (T : SplitTangle x) {p : ℝ × ℝ} (hp : p ∈ T.lower ∪ T.upper)
    (hp2 : 1 ≤ |p.2|) : ∃ i, p = (x i, -1) ∨ p = (x i, 1) := by
  rcases hp with hp | hp
  · obtain ⟨K, O, hT, hK, hO, -, -, -⟩ := T.isPlanarTangle_lower.exists_pieces
    rw [hT] at hp
    rcases hp with hp | hp <;> obtain ⟨z, hz⟩ := mem_iUnion.1 hp
    · obtain ⟨⟨h₁, h₂⟩, hends⟩ := (hK z).2.2.2.2 p hz
      have hy : p.2 = -1 := by
        rcases le_abs.1 hp2 with h | h <;> linarith
      obtain ⟨w, rfl⟩ : ∃ w, p = stripEnd x Fin.elim0 (-1) 0 w :=
        (hends (.inl hy)).elim (fun e => ⟨_, e⟩) fun e => ⟨_, e⟩
      rcases w with i | k
      exacts [⟨i, .inl rfl⟩, k.elim0]
    · have := (hO z).2.2 p hz
      rcases le_abs.1 hp2 with h | h <;> linarith [this.1, this.2]
  · obtain ⟨K, O, hT, hK, hO, -, -, -⟩ := T.isPlanarTangle_upper.exists_pieces
    rw [hT] at hp
    rcases hp with hp | hp <;> obtain ⟨z, hz⟩ := mem_iUnion.1 hp
    · obtain ⟨⟨h₁, h₂⟩, hends⟩ := (hK z).2.2.2.2 p hz
      have hy : p.2 = 1 := by
        rcases le_abs.1 hp2 with h | h <;> linarith
      obtain ⟨w, rfl⟩ : ∃ w, p = stripEnd Fin.elim0 x 0 1 w :=
        (hends (.inr hy)).elim (fun e => ⟨_, e⟩) fun e => ⟨_, e⟩
      rcases w with k | i
      exacts [k.elim0, ⟨i, .inr rfl⟩]
    · have := (hO z).2.2 p hz
      rcases le_abs.1 hp2 with h | h <;> linarith [this.1, this.2]

/-- The ends of a split tangle on the sides of the box are ends of the cut caps. -/
lemma mem_closureSet_of_le_abs (a b : PlanarMatching 0 n) (T : SplitTangle x) {p : ℝ × ℝ}
    (hp : p ∈ T.lower ∪ T.upper) (hp2 : 1 ≤ |p.2|) : p ∈ closureSet x (1 / 6) a b := by
  obtain ⟨i, rfl | rfl⟩ := T.eq_end_of_le_abs hp hp2
  · refine .inl (mem_iUnion.2 ⟨i, 1 / 6, ⟨le_rfl, by norm_num⟩, ?_⟩)
    rw [(capCurve_cut x _ _ _ (by norm_num)).1]
    norm_num
  · refine .inr (mem_iUnion.2 ⟨i, 1 / 6, ⟨le_rfl, by norm_num⟩, ?_⟩)
    rw [(capCurve_cut x _ _ _ (by norm_num)).1]
    norm_num

/-- The straight row inside the box. -/
lemma inBox_lineSet (hx : ∀ i, |x i| < 1) :
    inBox (lineSet (Finset.univ.image x)) =
      planarLift {p | (∃ i, p.1 = x i) ∧ |p.2| < 1} := by
  ext q
  constructor
  · rintro ⟨⟨h, h2, hv⟩, hq⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    exact ⟨⟨⟨i, hi.symm⟩, hq 1⟩, h2, hv⟩
  · rintro ⟨⟨⟨i, hi⟩, hy⟩, h2, hv⟩
    refine ⟨⟨Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi.symm⟩, h2, hv⟩, fun k => ?_⟩
    fin_cases k
    exacts [(by rw [show q.1 0 = x i from hi]; exact hx i : |q.1 0| < 1), hy, by simp [h2]]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : ManifoldOrientation I M}
  {K : Type*} [Field K] {A : Kˣ} {φ : Space → M}

/-- A flat link through a tangle without ends has the value of its circles. -/
lemma mk_eq_pow_smul_of_isPlanarTangle (hφ : IsPositiveEmbedding o φ) {L : FramedLink I M}
    {T : Set (ℝ × ℝ)} (hL : L.support = framed I φ '' planarLift T) {e e' : Fin 0 → ℝ} {a b : ℝ}
    {D : PlanarMatching 0 0} {c : ℕ} (hT : IsPlanarTangle e e' a b T D c) :
    SkeinModule.mk o K A L =
      (-((A : K) ^ 2 + (↑A⁻¹ : K) ^ 2)) ^ c • SkeinModule.mk o K A (FramedLink.emptyLink I M) := by
  rw [mk_eq_pow_smul_empty_of_flat hφ L (hL.subset.trans (image_mono fun q hq =>
      ⟨mem_univ _, hq.2⟩)),
    numComponents_eq_of_isPlanarTangle hφ.2.1.continuous hφ.1.injective hT L ?_]
  rw [FramedLink.image, hL, image_image]
  ext z
  simp only [mem_image, mem_planarLift]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩

/-- Flat framed points beyond the levels of the box, with flat points inside it, make up the
flat points of the union. -/
lemma union_inBox_planarLift {W V : Set (ℝ × ℝ)} (hV : ∀ p ∈ V, |p.1| < 1)
    (hout : ∀ p ∈ V, 1 ≤ |p.2| → p ∈ W) :
    planarLift W ∪ inBox (planarLift V) = planarLift (W ∪ V) := by
  ext q
  constructor
  · rintro (⟨h, h'⟩ | ⟨⟨h, h'⟩, -⟩)
    exacts [⟨.inl h, h'⟩, ⟨.inr h, h'⟩]
  · rintro ⟨h | h, h'⟩
    · exact .inl ⟨h, h'⟩
    by_cases hq : |q.1 1| < 1
    · refine .inr ⟨⟨h, h'⟩, fun i => ?_⟩
      fin_cases i
      exacts [hV _ h, hq, by simp [h'.1]]
    · exact .inl ⟨hout _ h (not_lt.1 hq), h'⟩

/-- A link through the closure of the row holds the straight row in the box, and meridians round
it make it the closed up looped row, worth one factor each. -/
theorem exists_closure_links {φ₀ : Space → M} (hφ₀ : IsPositiveEmbedding o φ₀) (hx : StrictMono x)
    (hxb : ∀ i, |x i| < 1 / 16) (a b : PlanarMatching 0 n) :
    ∃ (φ : Space → M) (L : ℕ → FramedLink I M) (τ : ℕ → Finset ℝ),
      IsPositiveEmbedding o φ ∧ ∀ j,
        (τ j).card = j ∧ (∀ t ∈ τ j, |t| < 3 / 4) ∧
        HoldsInBox φ (framed I φ '' planarLift (closureSet x (1 / 6) a b)) (loopedRow x (τ j))
          (L j) ∧
        SkeinModule.mk o K A (L j) =
          (-((A : K) ^ 2 + (↑A⁻¹ : K) ^ 2)) ^ (j + Gluing.loops (rowMap a) (rowMap b)) •
            SkeinModule.mk o K A (FramedLink.emptyLink I M) := by
  classical
  set Y : ℝ := 10 * n + 8 with hY
  have hY0 : 0 < Y := by positivity
  have hY1 : 1 ≤ Y := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  obtain ⟨hφ, hsq⟩ := isPositiveEmbedding_comp_squeezeLevels hφ₀ hY0
  set φ := φ₀ ∘ squeezeLevels Y
  obtain ⟨L₀, hL₀⟩ := exists_link_capSet hφ hx a b
  set C : Set (TangentBundle I M) := framed I φ '' planarLift (closureSet x (1 / 6) a b)
  have hbounds : ∀ {u}, (0 : ℝ) ≤ u → u ≤ 1 / 6 → ∀ p ∈ closureSet x u a b,
      |p.1| < 1 / 16 ∧ 6 * u ≤ |p.2| ∧ |p.2| ≤ 5 * n + 4 := by
    rintro u hu₀ hu p (hp | hp)
    exacts [mem_capSet_bounds hxb (by norm_num) hu₀ hu hp,
      mem_capSet_bounds hxb abs_one hu₀ hu hp]
  have hrow := inBox_lineSet fun i => (hxb i).trans (by norm_num : (1 / 16 : ℝ) < 1)
  have h₀ : HoldsInBox φ C (lineSet (Finset.univ.image x)) L₀ := by
    refine ⟨Set.disjoint_left.2 ?_, ?_⟩
    · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ ⟨z, hz, e⟩
      have hzq : z = q.1 := hφ.1.injective e
      have := (hbounds (by norm_num) le_rfl _ hq.1).2.1
      exact absurd (hzq ▸ hz 1) (by dsimp only at this; linarith)
    · rw [hL₀, hrow, ← image_union, ← closureSet, closureSet_zero]
      refine congrArg (framed I φ '' ·) ?_
      ext q
      exact ⟨fun ⟨h, h'⟩ => h.imp (⟨·, h'⟩) (⟨·, h'⟩),
        fun h => h.elim (fun h => ⟨.inl h.1, h.2⟩) fun h => ⟨.inr h.1, h.2⟩⟩
  let τ : ℕ → Finset ℝ := fun j =>
    (Finset.range j).image fun k : ℕ => ((k : ℝ) + 1) / (2 * (j + 1))
  have hτ : ∀ j, ∀ t ∈ τ j, |t| < 3 / 4 := fun j t ht => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
    have : (k : ℝ) + 1 ≤ j := by exact_mod_cast Finset.mem_range.1 hk
    rw [abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
    linarith
  have hcard : ∀ j, (τ j).card = j := fun j => by
    rw [Finset.card_image_of_injective _ fun k l e => ?_, Finset.card_range]
    field_simp at e
    exact_mod_cast add_right_cancel e
  have hQ : ∀ q ∈ lineSet (Finset.univ.image x), axisRadiusSq q.1 ≤ 25 / 64 := by
    rintro q ⟨h, h2, -⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    rw [axisRadiusSq, h2, ← hi]
    nlinarith [abs_lt.1 (hxb i)]
  have hL : ∀ j, ∃ L, HoldsInBox φ C (loopedRow x (τ j)) L := fun j =>
    h₀.exists_addMeridians hφ hQ fun t ht => (hτ j t ht).trans (by norm_num)
  choose L hL using hL
  refine ⟨φ, L, τ, hφ, fun j => ⟨hcard j, hτ j, hL j, ?_⟩⟩
  -- in the coordinates before squeezing all of the link keeps to the middle half of the levels
  set sq : Space × Space → Space × Space := fun q => (squeezeLevels Y q.1, squeezeLevels Y q.2)
  set Q : Set (Space × Space) := sq '' planarLift (closureSet x 0 a b)
  have hQ' : ∀ q ∈ Q, axisRadiusSq q.1 ≤ 25 / 64 ∧ |q.1 1| ≤ 1 / 2 ∧ q.1 ∈ modelBox := by
    rintro _ ⟨q, ⟨hq, h2, -⟩, rfl⟩
    obtain ⟨h₁, -, h₃⟩ := hbounds le_rfl (by norm_num) _ hq
    dsimp only at h₁ h₃
    have hy : |q.1 1 / Y| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hY0, div_le_iff₀ hY0]
      linarith
    refine ⟨?_, hy, fun k => ?_⟩
    · simp [sq, axisRadiusSq, squeezeLevels, h2]
      nlinarith [abs_lt.1 h₁]
    · fin_cases k
      exacts [(h₁.trans (by norm_num) : |q.1 0| < 1),
        (lt_of_le_of_lt hy (by norm_num : (1 / 2 : ℝ) < 1) :),
        by simp [sq, squeezeLevels, h2]]
  have hmer : ∀ t, sq '' meridianAt t = meridianAt (t / Y) := fun t => by
    rw [meridianAt, meridianAt, ← range_comp]
    refine congrArg range (funext fun s => Prod.ext ?_ ?_) <;> ext k <;> fin_cases k <;>
      simp [sq, squeezeLevels, circlePt]
  have himage : ∀ S, framed I φ '' S = framed I φ₀ '' (sq '' S) := fun S => by
    rw [image_image]
    exact image_congr fun q _ => hsq q
  have hmerU : sq '' (⋃ t ∈ τ j, meridianAt t) = ⋃ t ∈ (τ j).image (· / Y), meridianAt t := by
    rw [image_iUnion₂]
    ext q
    simp only [hmer, mem_iUnion₂, exists_prop, Finset.exists_mem_image]
  have hL₀' : L₀.support = framed I φ₀ '' Q := by
    rw [hL₀, ← closureSet, himage]
  have h₀' : HoldsInBox φ₀ ∅ Q L₀ := by
    refine ⟨by simp, ?_⟩
    rw [hL₀', empty_union]
    exact congrArg (framed I φ₀ '' ·) (subset_antisymm (fun q hq => ⟨hq, (hQ' q hq).2.2⟩)
      fun q hq => hq.1)
  have hL' : HoldsInBox φ₀ ∅ (Q ∪ ⋃ t ∈ (τ j).image (· / Y), meridianAt t) (L j) := by
    refine ⟨by simp, ?_⟩
    have hbox : inBox (⋃ t ∈ τ j, meridianAt t) = ⋃ t ∈ τ j, meridianAt t :=
      subset_antisymm (fun q hq => hq.1) fun q hq => ⟨hq, by
        obtain ⟨t, ht, hq⟩ := mem_iUnion₂.1 hq
        exact mem_modelBox_of_mem_meridianAt ((hτ j t ht).trans (by norm_num)) hq⟩
    rw [(hL j).2, loopedRow, show inBox (lineSet (Finset.univ.image x) ∪ ⋃ t ∈ τ j, meridianAt t) =
      inBox (lineSet (Finset.univ.image x)) ∪ inBox (⋃ t ∈ τ j, meridianAt t) from
        ext fun q => or_and_right, image_union, ← union_assoc, ← h₀.2, hbox, hL₀', himage,
      ← image_union, empty_union, hmerU]
    refine congrArg (framed I φ₀ '' ·) (subset_antisymm (fun q hq => ⟨hq, ?_⟩) fun q hq => hq.1)
    rcases hq with hq | hq
    · exact (hQ' q hq).2.2
    · obtain ⟨t, ht, hq⟩ := mem_iUnion₂.1 hq
      refine mem_modelBox_of_mem_meridianAt ?_ hq
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
      rw [abs_div, abs_of_pos hY0, div_lt_iff₀ hY0]
      linarith [hτ j s hs]
  have hT : ∀ t ∈ (τ j).image (· / Y), |t| < 3 / 4 := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    rw [abs_div, abs_of_pos hY0, div_lt_iff₀ hY0]
    nlinarith [hτ j s hs]
  rw [hL'.mk_eq_pow_smul_of_meridians hφ₀ h₀' (fun q hq => ⟨(hQ' q hq).1, (hQ' q hq).2.1⟩) hT,
    Finset.card_image_of_injective _ fun s t e => (div_left_inj' hY0.ne').1 e, hcard,
    mk_eq_pow_smul_of_isPlanarTangle hφ (by rw [hL₀, ← closureSet])
      (isPlanarTangle_closureSet hx a b),
    smul_smul, ← pow_add]

/-- Each closure of the row tests the coefficients of a reduction. -/
theorem Reduces.sum_coef_mul_pow_eq {φ₀ : Space → M} (hφ₀ : IsPositiveEmbedding o φ₀)
    (hempty : SkeinModule.mk o K A (FramedLink.emptyLink I M) ≠ 0) (hx : StrictMono x)
    (hxb : ∀ i, |x i| < 1 / 16) {q : K[X]} {ι : Type} [Fintype ι] {coef : ι → K}
    {T : ι → SplitTangle x} (h : Reduces o A x q coef T) (a b : PlanarMatching 0 n) :
    ∑ i, coef i * (-((A : K) ^ 2 + (↑A⁻¹ : K) ^ 2)) ^ ((T i).circles +
        Gluing.loops (rowMap a) (rowMap (T i).lowerMatching) +
        Gluing.loops (rowMap (T i).upperMatching) (rowMap b)) =
      q.eval (-((A : K) ^ 2 + (↑A⁻¹ : K) ^ 2)) *
        TL.gramMatrix (-((A : K) ^ 2 + (↑A⁻¹ : K) ^ 2)) n a b := by
  obtain ⟨φ, L, τ, hφ, hL⟩ := exists_closure_links (K := K) (A := A) hφ₀ hx hxb a b
  obtain ⟨L', hL', hsum⟩ := h φ hφ _ L τ fun j _ => ⟨(hL j).1, (hL j).2.1, (hL j).2.2.1⟩
  set δ : K := -((A : K) ^ 2 + (↑A⁻¹ : K) ^ 2)
  set z := SkeinModule.mk o K A (FramedLink.emptyLink I M)
  have hval : ∀ i, SkeinModule.mk o K A (L' i) = δ ^ ((T i).circles +
      Gluing.loops (rowMap a) (rowMap (T i).lowerMatching) +
      Gluing.loops (rowMap (T i).upperMatching) (rowMap b)) • z := fun i => by
    obtain ⟨D, hD⟩ := exists_isPlanarTangle_closed hx a b (T i)
    refine mk_eq_pow_smul_of_isPlanarTangle hφ ?_ hD
    rw [(hL' i).2, SplitTangle.framedPoints, ← image_union, union_inBox_planarLift
      (fun p hp => ((T i).abs_fst_le p hp).trans_lt (by norm_num))
      fun p hp hp2 => mem_closureSet_of_le_abs a b (T i) hp hp2]
  simp only [hval, (hL _).2.2.2, smul_smul, ← Finset.sum_smul] at hsum
  rw [← smul_left_injective K hempty hsum, eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add, TL.gramMatrix, Matrix.of_apply]
  ring

/-- The matrix of the powers of a transcendental loop value of the closed up matchings of a row is
invertible. -/
lemma isUnit_det_gramMatrix {δ : K} (hδ : Injective (aeval (R := ℤ) δ)) (n : ℕ) :
    IsUnit (TL.gramMatrix δ n).det := by
  obtain ⟨q, Q, -, hQ, hinv⟩ := TL.exists_gramMatrix_inv hδ n
  have hδ0 : δ ≠ 0 := fun h => Polynomial.X_ne_zero (hδ (by simp [h]))
  by_contra hdet
  rcases isEmpty_or_nonempty (PlanarMatching 0 n) with he | ⟨⟨D⟩⟩
  · exact hdet (by simp)
  have h := hinv D D
  rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet, Matrix.zero_apply, mul_zero] at h
  have h' := (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero _ (inv_ne_zero hδ0))
  have h'' := congrArg (Polynomial.eval 0)
    (TL.injective_aeval_inv hδ (h'.trans (map_zero _).symm))
  simp [hQ] at h''

/-- **Closure test.** The coefficients of a reduction of a polynomial in loops round a row, sorted
by the matchings below and above with the circles evaluated, form the value of the polynomial at
`δ` times the inverse matrix of the closed up matchings. -/
theorem Reduces.sum_coef_eq {φ₀ : Space → M} (hφ₀ : IsPositiveEmbedding o φ₀)
    (hempty : SkeinModule.mk o K A (FramedLink.emptyLink I M) ≠ 0)
    (hdet : IsUnit (TL.gramMatrix (-((A : K) ^ 2 + (↑A⁻¹ : K) ^ 2)) n).det)
    (hx : StrictMono x) (hxb : ∀ i, |x i| < 1 / 16) {q : K[X]} {ι : Type} [Fintype ι]
    {coef : ι → K} {T : ι → SplitTangle x} (h : Reduces o A x q coef T)
    (m m' : PlanarMatching 0 n) :
    ∑ i ∈ Finset.univ.filter
        (fun i => (T i).lowerMatching = m ∧ (T i).upperMatching = m'),
      coef i * (-((A : K) ^ 2 + (↑A⁻¹ : K) ^ 2)) ^ (T i).circles =
      q.eval (-((A : K) ^ 2 + (↑A⁻¹ : K) ^ 2)) *
        (TL.gramMatrix (-((A : K) ^ 2 + (↑A⁻¹ : K) ^ 2)) n)⁻¹ m m' := by
  classical
  set δ : K := -((A : K) ^ 2 + (↑A⁻¹ : K) ^ 2)
  set G := TL.gramMatrix δ n with hG
  set X : Matrix (PlanarMatching 0 n) (PlanarMatching 0 n) K := Matrix.of fun m m' =>
    ∑ i ∈ Finset.univ.filter (fun i => (T i).lowerMatching = m ∧ (T i).upperMatching = m'),
      coef i * δ ^ (T i).circles
  have hGXG : G * X * G = q.eval δ • G := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.smul_apply, smul_eq_mul, ← h.sum_coef_mul_pow_eq hφ₀ hempty hx hxb a b,
      ← Finset.sum_fiberwise Finset.univ (fun i => (T i).upperMatching), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul, ← Finset.sum_fiberwise
      (Finset.univ.filter fun i => (T i).upperMatching = m') (fun i => (T i).lowerMatching)]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [X, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun i _ => by rw [and_comm]) fun i hi => ?_
    obtain ⟨e', e⟩ := (Finset.mem_filter.1 hi).2
    simp only [hG, TL.gramMatrix, Matrix.of_apply, ← e, ← e', pow_add]
    ring
  have hX : X = q.eval δ • G⁻¹ := by
    have h' := congrArg (fun Z => G⁻¹ * Z * G⁻¹) hGXG
    simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_nonsing_inv G hdet,
      Matrix.mul_one] at h'
    rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul G hdet, Matrix.one_mul] at h'
  simpa only [X, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] using
    congrFun₂ hX m m'

end Canon.Skein.Encircling
