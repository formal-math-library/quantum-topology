import Canon.Other.Proofs.Lemmas.Topology.GateWords
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Profile

/-!
# Generators of the fundamental group of the standard handlebody

Slit along the parts below its holes, or along those above, the open standard handlebody of genus
`g` is simply connected, and the two slit pieces meet in the `g + 1` convex strips beside the
holes. So loops that run below to the strip after a hole, above to the strip before it and below
back generate the fundamental group, one for each hole.

## Main results

* `Canon.HandlebodyGates.isSimplyConnected_piece`: the slit pieces;
* `Canon.HandlebodyGates.closure_eq_top`: the generators.
-/

noncomputable section

open Set
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace Canon.HandlebodyGates

variable {g : ℕ}

/-- The open standard handlebody in coordinates. -/
lemma mem_iff {p : EuclideanSpace ℝ (Fin 3)} : p ∈ standardHandlebodyUnion [g] ↔
    (p 0 ^ 2 + p 1 ^ 2 < (3 * (g : ℝ) + 2) ^ 2 ∧
      ∀ i : Fin g, 1 < (p 0 - 3 * ((i : ℝ) + 1)) ^ 2 + p 1 ^ 2) ∧ p 2 ∈ Ioo (0 : ℝ) 1 := by
  rw [HandlebodyProfile.mem_handlebody, HandlebodyProfile.profile_pos_iff, Option.forall]
  simp [HandlebodyProfile.factor]

/-- The handlebody slit below its holes for `ε = 1`, above them for `ε = -1`. -/
def piece (g : ℕ) (ε : ℝ) : Set (standardHandlebodyUnion [g]) :=
  {p | ∀ i : Fin g, |p.1 0 - 3 * ((i : ℝ) + 1)| ≤ 1 → 0 < ε * p.1 1}

/-- The strip after `j` holes. -/
def strip (g : ℕ) (j : Fin (g + 1)) : Set (standardHandlebodyUnion [g]) :=
  {p | ∀ i : Fin g, if (i : ℕ) < j then 3 * ((i : ℝ) + 1) + 1 < p.1 0
    else p.1 0 < 3 * ((i : ℝ) + 1) - 1}

/-- The point below the origin at half height. -/
def base (g : ℕ) : standardHandlebodyUnion [g] :=
  ⟨!₂[0, -(3 * g + 3 / 2), 1 / 2], mem_iff.2 ⟨⟨by
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    simp; nlinarith, fun i => by
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    simp; nlinarith⟩, by simp; norm_num⟩⟩

/-- The base point, and a point of the axis in each other strip. -/
def mark (g : ℕ) : Fin (g + 1) → standardHandlebodyUnion [g] :=
  Fin.cases (base g) fun i => ⟨!₂[3 * ((i : ℝ) + 1) + 3 / 2, 0, 1 / 2], mem_iff.2 ⟨⟨by
    have : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
    simp; nlinarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)], fun l => by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases le_or_gt (l : ℕ) i with h | h
    · have : ((l : ℕ) : ℝ) ≤ i := by exact_mod_cast h
      nlinarith
    · have : ((i : ℕ) : ℝ) + 1 ≤ l := by exact_mod_cast h
      nlinarith⟩, by simp; norm_num⟩⟩

lemma mark_mem_strip (j : Fin (g + 1)) : mark g j ∈ strip g j := by
  intro i
  induction j using Fin.cases with
  | zero =>
    have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    simp [mark, base]
    linarith
  | succ j =>
    simp only [mark, Fin.cases_succ, Fin.val_succ, PiLp.toLp_apply, Matrix.cons_val_zero]
    split_ifs with h
    · have : ((i : ℕ) : ℝ) ≤ (j : ℕ) := by exact_mod_cast Nat.lt_succ_iff.1 h
      linarith
    · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast Nat.not_lt.1 h
      linarith

/-- A strip lies in both slit pieces. -/
lemma strip_subset_piece (j : Fin (g + 1)) (ε : ℝ) : strip g j ⊆ piece g ε := fun p hp i hi => by
  have := abs_le.1 hi
  have := hp i
  split_ifs at this <;> linarith

/-- Strips are convex, hence path connected. -/
lemma isPathConnected_strip (j : Fin (g + 1)) : IsPathConnected (strip g j) := by
  refine ⟨mark g j, mark_mem_strip j, fun {p} hp => ?_⟩
  have hq := mark_mem_strip j
  set q := mark g j
  obtain ⟨⟨hp1, -⟩, hp2⟩ := mem_iff.1 p.2
  obtain ⟨⟨hq1, -⟩, hq2⟩ := mem_iff.1 q.2
  let f : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => (1 - s) • q.1 + s • p.1
  have hs : ∀ s : I, f s ∈ standardHandlebodyUnion [g] ∧ ∀ i : Fin g,
      if (i : ℕ) < j then 3 * ((i : ℝ) + 1) + 1 < f s 0 else f s 0 < 3 * ((i : ℝ) + 1) - 1 := by
    intro s
    obtain ⟨h0, h1⟩ := s.2
    have hx : ∀ i : Fin g, if (i : ℕ) < j then 3 * ((i : ℝ) + 1) + 1 < f s 0
        else f s 0 < 3 * ((i : ℝ) + 1) - 1 := fun i => by
      have a := hp i
      have b := hq i
      simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rcases h0.lt_or_eq with h0 | h0
      · split_ifs at a b ⊢ <;> nlinarith
      · rw [← h0]
        split_ifs at a b ⊢ <;> linarith
    refine ⟨mem_iff.2 ⟨⟨?_, fun i => ?_⟩, ?_⟩, hx⟩
    · simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hc := convex_Iio ((3 * (g : ℝ) + 2) ^ 2) hq1 hp1 (sub_nonneg.2 h1) h0 (by ring)
      simp only [mem_Iio, smul_eq_mul] at hc
      nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (q.1 0 - p.1 0)),
        mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (q.1 1 - p.1 1))]
    · have := hx i
      split_ifs at this <;> nlinarith
    · simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact convex_Ioo (0 : ℝ) 1 hq2 hp2 (by linarith) h0 (by ring)
  refine ⟨{
    toFun := fun s => ⟨f s, (hs s).1⟩
    continuous_toFun := Continuous.subtype_mk (by fun_prop) _
    source' := Subtype.ext (by simp [f])
    target' := Subtype.ext (by simp [f]) }, fun s => (hs s).2⟩

/-- The height of the arc over or under all holes. -/
def arcHeight (g : ℕ) (x : ℝ) : ℝ := √((3 * g + 3 / 2) ^ 2 - x ^ 2)

/-- The slit pieces are simply connected. -/
theorem isSimplyConnected_piece {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    IsSimplyConnected (piece g ε) := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hm0 : ∀ x, 0 ≤ arcHeight g x := fun x => Real.sqrt_nonneg _
  have hR : ∀ x y : ℝ, x ^ 2 + y ^ 2 < (3 * (g : ℝ) + 2) ^ 2 →
      x ^ 2 + arcHeight g x ^ 2 < (3 * (g : ℝ) + 2) ^ 2 := fun x y h => by
    rcases le_total (x ^ 2) ((3 * (g : ℝ) + 3 / 2) ^ 2) with h' | h'
    · rw [arcHeight, Real.sq_sqrt (by linarith)]; nlinarith
    · rw [arcHeight, Real.sqrt_eq_zero'.2 (by linarith)]; nlinarith
  have hm1 : ∀ (x : ℝ) (i : Fin g), |x - 3 * ((i : ℝ) + 1)| ≤ 1 → 1 < arcHeight g x :=
    fun x i h => by
    have := abs_le.1 h
    have : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
    have := Nat.cast_nonneg (α := ℝ) (i : ℕ)
    rw [arcHeight, Real.lt_sqrt zero_le_one]
    nlinarith
  have key : ∀ x Y z : ℝ, x ^ 2 + Y ^ 2 < (3 * (g : ℝ) + 2) ^ 2 → z ∈ Ioo (0 : ℝ) 1 →
      (∀ i : Fin g, |x - 3 * ((i : ℝ) + 1)| ≤ 1 →
        0 < ε * Y ∧ 1 < (x - 3 * ((i : ℝ) + 1)) ^ 2 + Y ^ 2) →
      ∃ p : piece g ε, p.1.1 = !₂[x, Y, z] := fun x Y z h1 h2 h3 =>
    ⟨⟨⟨!₂[x, Y, z], mem_iff.2 ⟨⟨by simpa using h1, fun i => by
      rcases le_or_gt |x - 3 * ((i : ℝ) + 1)| 1 with h | h
      · simpa using (h3 i h).2
      · have : 1 < (x - 3 * ((i : ℝ) + 1)) ^ 2 := (one_lt_sq_iff_one_lt_abs _).2 h
        simp; nlinarith⟩, by simpa using h2⟩⟩,
      fun i hi => by simpa using (h3 i (by simpa using hi)).1⟩, rfl⟩
  -- up or down to the arc
  have h₁ : ∀ z : I × piece g ε, ∃ p : piece g ε, p.1.1 = !₂[z.2.1.1 0,
      (1 - (z.1 : ℝ)) * z.2.1.1 1 + z.1 * (ε * arcHeight g (z.2.1.1 0)),
      (1 - (z.1 : ℝ)) * z.2.1.1 2 + z.1 * (1 / 2)] := by
    rintro ⟨s, p⟩
    obtain ⟨⟨hp1, hp2⟩, hp3⟩ := mem_iff.1 p.1.2
    obtain ⟨h0, h1⟩ := s.2
    set x := p.1.1 0
    set y := p.1.1 1
    set m := arcHeight g x
    refine key _ _ _ ?_ (convex_Ioo (0 : ℝ) 1 hp3 ⟨by norm_num, by norm_num⟩ (by linarith) h0
      (by ring)) fun i hi => ?_
    · have := hR x y hp1
      have e : (ε * m) ^ 2 = m ^ 2 := by rw [mul_pow, sq ε, hε2, one_mul]
      have hc := convex_Iio ((3 * (g : ℝ) + 2) ^ 2) hp1 this (sub_nonneg.2 h1) h0 (by ring)
      simp only [mem_Iio, smul_eq_mul] at hc
      nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (y - ε * m))]
    · have hy : 0 < ε * y := p.2 i hi
      have hm : 1 < m := hm1 x i hi
      have e : ε * ((1 - (s : ℝ)) * y + s * (ε * m)) = (1 - (s : ℝ)) * (ε * y) + s * m := by
        rw [mul_add, mul_left_comm ε, mul_left_comm ε (s : ℝ), ← mul_assoc ε ε, hε2, one_mul]
      have hsq : ((1 - (s : ℝ)) * y + s * (ε * m)) ^ 2 =
          ((1 - (s : ℝ)) * (ε * y) + s * m) ^ 2 := by
        rw [← e, mul_pow, sq ε, hε2, one_mul]
      have hy2 : (ε * y) ^ 2 = y ^ 2 := by rw [mul_pow, sq ε, hε2, one_mul]
      have h2 := hp2 i
      have hlow : min (ε * y) m ≤ (1 - (s : ℝ)) * (ε * y) + s * m := by
        rcases le_total (ε * y) m with h | h
        · rw [min_eq_left h]; nlinarith
        · rw [min_eq_right h]; nlinarith
      have hpos : 0 < min (ε * y) m := lt_min hy (by linarith)
      refine ⟨e ▸ hpos.trans_le hlow, ?_⟩
      rw [hsq]
      rcases le_total (ε * y) m with h | h
      · rw [min_eq_left h] at hlow
        nlinarith [pow_le_pow_left₀ hy.le hlow 2]
      · rw [min_eq_right h] at hlow
        nlinarith [pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ m) hlow 2,
          sq_nonneg (x - 3 * ((i : ℝ) + 1))]
  -- along the arc to the middle
  have h₂ : ∀ z : I × piece g ε, ∃ p : piece g ε, p.1.1 = !₂[(1 - (z.1 : ℝ)) * z.2.1.1 0,
      ε * arcHeight g ((1 - (z.1 : ℝ)) * z.2.1.1 0), 1 / 2] := by
    rintro ⟨s, p⟩
    obtain ⟨⟨hp1, -⟩, -⟩ := mem_iff.1 p.1.2
    obtain ⟨h0, h1⟩ := s.2
    set x := (1 - (s : ℝ)) * p.1.1 0
    have e : (ε * arcHeight g x) ^ 2 = arcHeight g x ^ 2 := by
      rw [mul_pow, sq ε, hε2, one_mul]
    refine key _ _ _ (e.symm ▸ hR x 0 ?_) ⟨by norm_num, by norm_num⟩ fun i hi => ?_
    · have hs : (1 - (s : ℝ)) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      rw [mul_pow]
      nlinarith [sq_nonneg (p.1.1 1), mul_le_mul_of_nonneg_right hs (sq_nonneg (p.1.1 0))]
    · have hm := hm1 x i hi
      rw [← mul_assoc, hε2, one_mul, e]
      exact ⟨by linarith, by nlinarith [sq_nonneg (x - 3 * ((i : ℝ) + 1))]⟩
  choose H₁ hH₁ using h₁
  choose H₂ hH₂ using h₂
  have hc : ∀ (F : I × piece g ε → piece g ε) (G : I × piece g ε → EuclideanSpace ℝ (Fin 3)),
      (∀ z, (F z).1.1 = G z) → Continuous G → Continuous F := fun F G e hG => by
    rw [Topology.IsEmbedding.subtypeVal.continuous_iff,
      Topology.IsEmbedding.subtypeVal.continuous_iff]
    exact hG.congr fun z => (e z).symm
  have c₁ := hc H₁ _ hH₁ (by unfold arcHeight; fun_prop)
  have c₂ := hc H₂ _ hH₂ (by unfold arcHeight; fun_prop)
  obtain ⟨a, ha⟩ := key 0 (ε * arcHeight g 0) (1 / 2) (by
      rw [mul_pow, sq ε, hε2, one_mul]; exact hR 0 0 (by simp; positivity))
      (by norm_num) fun i hi => by
    have := hm1 0 i hi
    rw [← mul_assoc, hε2, one_mul, mul_pow, sq ε, hε2, one_mul]
    exact ⟨by linarith, by nlinarith⟩
  have : ContractibleSpace (piece g ε) := by
    rw [contractible_iff_id_nullhomotopic]
    refine ⟨a, ContinuousMap.Homotopic.trans (g := ⟨fun p => H₁ (1, p), c₁.comp (by fun_prop)⟩)
      ⟨⟨⟨H₁, c₁⟩, fun p => ?_, fun p => rfl⟩⟩ ⟨⟨⟨H₂, c₂⟩, fun p => ?_, fun p => ?_⟩⟩⟩
    · refine Subtype.ext (Subtype.ext ?_)
      rw [hH₁]
      ext l
      fin_cases l <;> simp
    · refine Subtype.ext (Subtype.ext ?_)
      show (H₂ (0, p)).1.1 = (H₁ (1, p)).1.1
      rw [hH₁, hH₂]
      ext l
      fin_cases l <;> simp
    · refine Subtype.ext (Subtype.ext ?_)
      show (H₂ (1, p)).1.1 = a.1.1
      rw [hH₂, ha]
      ext l
      fin_cases l <;> simp
  exact SimplyConnectedSpace.ofContractible _

lemma isOpen_piece (ε : ℝ) : IsOpen (piece g ε) := by
  have : piece g ε = ⋂ i : Fin g, ({p : standardHandlebodyUnion [g] |
      1 < |p.1 0 - 3 * ((i : ℝ) + 1)|} ∪ {p | 0 < ε * p.1 1}) := by
    ext p; simp [piece, imp_iff_not_or]
  rw [this]
  exact isOpen_iInter_of_finite fun i => (isOpen_lt continuous_const (by fun_prop)).union
    (isOpen_lt continuous_const (by fun_prop))

/-- Every point is in one of the slit pieces. -/
lemma mem_piece_or (p : standardHandlebodyUnion [g]) : p ∈ piece g 1 ∨ p ∈ piece g (-1) := by
  by_contra h
  simp only [piece, mem_ofPred_eq, not_or, not_forall, exists_prop, one_mul, neg_one_mul,
    not_lt] at h
  obtain ⟨⟨i, hi, hy⟩, l, -, hy'⟩ := h
  have := (mem_iff.1 p.2).1.2 i
  rw [show p.1 1 = 0 by linarith] at this
  nlinarith [abs_le.1 hi]

/-- The points of both slit pieces are in strips. -/
lemma exists_strip {p : standardHandlebodyUnion [g]} (h : p ∈ piece g 1) (h' : p ∈ piece g (-1)) :
    ∃ j, p ∈ strip g j := by
  classical
  have hfar : ∀ i : Fin g, 1 < |p.1 0 - 3 * ((i : ℝ) + 1)| := fun i => by
    by_contra hc
    have := h i (not_lt.1 hc)
    have := h' i (not_lt.1 hc)
    linarith
  have hex : ∃ n, ∀ i : Fin g, n ≤ (i : ℕ) → p.1 0 < 3 * ((i : ℝ) + 1) :=
    ⟨g, fun i hi => absurd i.isLt (not_lt.2 hi)⟩
  refine ⟨⟨Nat.find hex, Nat.lt_succ_of_le <| Nat.find_min' hex fun i hi =>
    absurd i.isLt (not_lt.2 hi)⟩, fun i => ?_⟩
  split_ifs with hi
  · obtain ⟨l, hl, hl'⟩ : ∃ l : Fin g, (i : ℕ) ≤ l ∧ 3 * ((l : ℝ) + 1) ≤ p.1 0 := by
      have := Nat.find_min hex hi
      push Not at this
      exact this
    have : (((i : Fin g) : ℕ) : ℝ) ≤ (l : ℕ) := by exact_mod_cast hl
    have := hfar i
    rw [abs_of_nonneg (by linarith)] at this
    linarith
  · have h2 := Nat.find_spec hex i (Nat.not_lt.1 hi)
    have := hfar i
    rw [abs_of_neg (by linarith)] at this
    linarith

/-- The open standard handlebody is path connected. -/
instance : PathConnectedSpace (standardHandlebodyUnion [g]) := by
  have h1 := (isSimplyConnected_piece (g := g) (ε := 1) (Or.inl rfl)).isPathConnected
  have h2 := (isSimplyConnected_piece (g := g) (ε := -1) (Or.inr rfl)).isPathConnected
  refine pathConnectedSpace_iff_univ.2 ?_
  have e : (univ : Set (standardHandlebodyUnion [g])) = piece g 1 ∪ piece g (-1) :=
    (eq_univ_of_forall fun p => mem_piece_or p).symm
  exact e ▸ h1.union h2 ⟨mark g 0, strip_subset_piece _ 1 (mark_mem_strip 0),
    strip_subset_piece _ (-1) (mark_mem_strip 0)⟩

/-- A path class followed by the reverse of another cancels in front of it. -/
private lemma cancel {X : Type*} [TopologicalSpace X] {a b c : X} (p : Quotient a b)
    (q : Quotient a c) : p.trans (p.symm.trans q) = q := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

private lemma cancel' {X : Type*} [TopologicalSpace X] {a b c : X} (p : Quotient a b)
    (q : Quotient b c) : p.symm.trans (p.trans q) = q := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- Loops that run below to the strip after a hole, above to the strip before it and below back
generate the fundamental group, one for each hole. -/
theorem closure_eq_top (a : Fin g → FundamentalGroup (standardHandlebodyUnion [g]) (mark g 0))
    (ha : ∀ i : Fin g, ∃ (q q' : standardHandlebodyUnion [g]) (u : Path (mark g 0) q)
      (v : Path q q') (w : Path q' (mark g 0)), q ∈ strip g i.succ ∧ q' ∈ strip g i.castSucc ∧
        range u ⊆ piece g (-1) ∧ range v ⊆ piece g 1 ∧ range w ⊆ piece g (-1) ∧
        a i = FundamentalGroup.fromPath (mk ((u.trans v).trans w))) :
    Subgroup.closure (range a) = ⊤ := by
  set K := Subgroup.closure (range a)
  have htrans : ∀ x y : Quotient (mark g 0) (mark g 0), FundamentalGroup.fromPath x ∈ K →
      FundamentalGroup.fromPath y ∈ K → FundamentalGroup.fromPath (x.trans y) ∈ K :=
    fun x y hx hy => K.mul_mem hy hx
  have hsymm : ∀ x : Quotient (mark g 0) (mark g 0), FundamentalGroup.fromPath x ∈ K →
      FundamentalGroup.fromPath x.symm ∈ K := fun x hx => K.inv_mem hx
  have hone : FundamentalGroup.fromPath (Quotient.refl (mark g 0)) ∈ K := K.one_mem
  have hlow := isSimplyConnected_piece (g := g) (ε := -1) (Or.inr rfl)
  have hup := isSimplyConnected_piece (g := g) (ε := 1) (Or.inl rfl)
  have hmk : ∀ {ε : ℝ} (j : Fin (g + 1)), mark g j ∈ piece g ε := fun {ε} j =>
    strip_subset_piece j ε (mark_mem_strip j)
  choose c hc using fun j => hlow.isPathConnected.joinedIn _ (hmk 0) _ (hmk j)
  choose d hd using fun j => hup.isPathConnected.joinedIn _ (hmk 0) _ (hmk j)
  have hc' : ∀ j, range (c j) ⊆ piece g (-1) := fun j => range_subset_iff.2 (hc j)
  have hd' : ∀ j, range (d j) ⊆ piece g 1 := fun j => range_subset_iff.2 (hd j)
  let ℓ : Fin (g + 1) → Quotient (mark g 0) (mark g 0) :=
    fun j => (mk (d j)).trans (mk (c j)).symm
  have hℓ : ∀ j, FundamentalGroup.fromPath (ℓ j) ∈ K := by
    intro j
    induction j using Fin.induction with
    | zero =>
      have hr : range (Path.refl (mark g 0)) ⊆ piece g 1 ∩ piece g (-1) := by
        simp [Path.refl_range, hmk]
      simp only [ℓ]
      rw [IsSimplyConnected.mk_eq_mk hup (d 0) (Path.refl _) (hd' 0) (hr.trans inter_subset_left),
        IsSimplyConnected.mk_eq_mk hlow (c 0) (Path.refl _) (hc' 0)
          (hr.trans inter_subset_right)]
      simpa using hone
    | succ i ih =>
      obtain ⟨q, q', u, v, w, hq, hq', hu, hv, hw, hai⟩ := ha i
      obtain ⟨r, hr⟩ := (isPathConnected_strip i.succ).joinedIn _ (mark_mem_strip i.succ) _ hq
      obtain ⟨r', hr'⟩ :=
        (isPathConnected_strip i.castSucc).joinedIn _ (mark_mem_strip i.castSucc) _ hq'
      have hrs : ∀ ε, range r ⊆ piece g ε := fun ε =>
        range_subset_iff.2 fun t => strip_subset_piece _ _ (hr t)
      have hrs' : ∀ ε, range r' ⊆ piece g ε := fun ε =>
        range_subset_iff.2 fun t => strip_subset_piece _ _ (hr' t)
      have eu : mk u = (mk (c i.succ)).trans (mk r) :=
        IsSimplyConnected.mk_eq_mk hlow u ((c i.succ).trans r) hu
          (by rw [Path.trans_range]; exact union_subset (hc' _) (hrs _))
      have ev : mk v = ((mk r).symm.trans ((mk (d i.succ)).symm.trans (mk (d i.castSucc)))).trans
          (mk r') :=
        IsSimplyConnected.mk_eq_mk hup v
          ((r.symm.trans ((d i.succ).symm.trans (d i.castSucc))).trans r') hv (by
          simp only [Path.trans_range, Path.symm_range]
          exact union_subset (union_subset (hrs _) (union_subset (hd' _) (hd' _))) (hrs' _))
      have ew : mk w = (mk r').symm.trans (mk (c i.castSucc)).symm :=
        IsSimplyConnected.mk_eq_mk hlow w (r'.symm.trans (c i.castSucc).symm) hw (by
          simp only [Path.trans_range, Path.symm_range]
          exact union_subset (hrs' _) (hc' _))
      have e' : (ℓ i.succ).trans (((mk u).trans (mk v)).trans (mk w)) = ℓ i.castSucc := by
        simp [ℓ, eu, ev, ew, Path.Homotopic.Quotient.trans_assoc, cancel, cancel']
      have e : ℓ i.succ = (ℓ i.castSucc).trans ((mk u).trans (mk v) |>.trans (mk w)).symm := by
        rw [← e', Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
          Path.Homotopic.Quotient.trans_refl]
      rw [e]
      refine htrans _ _ ih (hsymm _ ?_)
      have : a i ∈ K := Subgroup.subset_closure (mem_range_self i)
      rwa [hai, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at this
  let U : Bool → Set (standardHandlebodyUnion [g]) := fun b => piece g (if b then 1 else -1)
  have hcov : ∀ p, ∃ b, p ∈ U b := fun p =>
    (mem_piece_or p).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
  have hgate : ∀ b b' x, b ≠ b' → x ∈ U b → x ∈ U b' →
      ∃ j, x ∈ strip g j ∧ strip g j ⊆ U b ∩ U b' := by
    intro b b' x hne hx hx'
    obtain ⟨j, hj⟩ : ∃ j, x ∈ strip g j := by
      cases b <;> cases b'
      exacts [absurd rfl hne, exists_strip hx' hx, exists_strip hx hx', absurd rfl hne]
    exact ⟨j, hj, subset_inter (strip_subset_piece _ _) (strip_subset_piece _ _)⟩
  let P : ∀ j, Quotient (mark g 0) (mark g j) → Prop :=
    fun j x => FundamentalGroup.fromPath (x.trans (mk (c j)).symm) ∈ K
  have hc0 : mk (c 0) = Quotient.refl (mark g 0) :=
    IsSimplyConnected.mk_eq_mk hlow (c 0) (Path.refl _) (hc' 0) (by simp [hmk])
  have h₀ : P 0 (Quotient.refl _) := by
    simp only [P, hc0, Path.Homotopic.Quotient.refl_trans]
    exact hsymm _ hone
  have hstep : ∀ b j j' (p : Path (mark g j) (mark g j')), range p ⊆ U b → mark g j ∈ U b →
      mark g j' ∈ U b → ∀ x, P j x → P j' (x.trans (mk p)) := by
    intro b j j' p hp _ _ x hx
    simp only [P] at hx ⊢
    cases b with
    | false =>
      have e : mk p = (mk (c j)).symm.trans (mk (c j')) :=
        IsSimplyConnected.mk_eq_mk hlow p ((c j).symm.trans (c j')) hp
          (by rw [Path.trans_range, Path.symm_range]; exact union_subset (hc' _) (hc' _))
      have e' : (x.trans (mk p)).trans (mk (c j')).symm = x.trans (mk (c j)).symm := by
        rw [e]
        simp [Path.Homotopic.Quotient.trans_assoc]
      rwa [e']
    | true =>
      have e : mk p = (mk (d j)).symm.trans (mk (d j')) :=
        IsSimplyConnected.mk_eq_mk hup p ((d j).symm.trans (d j')) hp
          (by rw [Path.trans_range, Path.symm_range]; exact union_subset (hd' _) (hd' _))
      have e₁ : (ℓ j).symm = (mk (c j)).trans (mk (d j)).symm := by
        calc (ℓ j).symm = (ℓ j).symm.trans ((ℓ j).trans ((mk (c j)).trans (mk (d j)).symm)) := by
              simp [ℓ, Path.Homotopic.Quotient.trans_assoc, cancel']
          _ = _ := cancel' _ _
      have e' : (x.trans (mk p)).trans (mk (c j')).symm =
          (x.trans (mk (c j)).symm).trans ((ℓ j).symm.trans (ℓ j')) := by
        rw [e, e₁]
        simp [ℓ, Path.Homotopic.Quotient.trans_assoc, cancel']
      rw [e']
      exact htrans _ _ hx (htrans _ _ (hsymm _ (hℓ j)) (hℓ j'))
  refine eq_top_iff.2 fun w _ => ?_
  have key := induction_on_gates (U := U) (fun b => isOpen_piece _) hcov (m := mark g)
    (M := strip g) mark_mem_strip isPathConnected_strip hgate (g₀ := (0 : Fin (g + 1))) (P := P)
    h₀ hstep (g := (0 : Fin (g + 1))) w.toPath
  simp only [P, hc0] at key
  have e : w.toPath.trans (Quotient.refl (mark g 0)).symm = w.toPath := by
    rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
  rwa [e] at key

end Canon.HandlebodyGates
