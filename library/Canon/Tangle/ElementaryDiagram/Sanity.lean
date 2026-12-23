/-
Tests of the elementary tangle diagrams: the crossing, the cup and the cap alone are the models
with two places; the models exist for all indices with `1 ≤ k < n` and for no others; the
tensor products `id ⊗ ⋯ ⊗ id ⊗ X ⊗ id ⊗ ⋯ ⊗ id` are models; the box, the numbers of components
and of end points, the words of signs, the crossing and its sign are those of the source; the
models are in generic position; a tangle is at most one of the models. The models, their
rescalings and their lifts with other depths are elementary tangle diagrams, and so is a crossing
whose strands have another shape or whose height in the strip is another; the numbers of
components and of end points and the crossing of an elementary tangle diagram are those of the
source; parallel strands, two crossings side by side, and a crossing beside a strand that is not
straight are none; the diagrams with two places are elementary tangles.
-/
import Canon.Tangle.ElementaryDiagram
import Canon.Lemmas.Tangle.ElementaryDiagram
import Canon.Tangle.Diagram.Sanity
import Canon.Tangle.IsElementary
import Canon.Tangle.DiagramEquivalence.Sanity
import Canon.Lemmas.Tangle.Isotopy
import Canon.Lemmas.Tangle.IsElementary
import Canon.Lemmas.Tangle.RescaleCrossingSign
import Canon.Lemmas.Tangle.DiagramEquivalence
import Canon.Lemmas.Tangle.XShearDiagram

namespace TangleB.ElementaryDiagramSanity

variable {a c : ℕ} {k n : ℕ} {T : TangleB a c}

/-! ### The models -/

/-- A tangle of height `1` stands between the vertical strands of two empty words: these add
nothing. -/
theorem isBetweenStrands_nil {a₀ c₀ : ℕ} (P : TangleB a₀ c₀) (hP : P.height = 1) :
    IsBetweenStrands [] P [] P := by
  have z3 : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 := rfl
  refine ⟨by simp, hP, ?_⟩
  rw [orientedCarrier_strands_nil, Set.empty_union, Set.image_empty, Set.union_empty]
  simp only [List.length_nil, Nat.cast_zero, z3, add_zero, Prod.mk.eta, Set.image_id']

/-- The crossings `X₊` and `X₋` alone, with any directions of their strands, are the diagrams
`X⁺_{1,2}` and `X⁻_{1,2}`. -/
theorem crossing_isXDiagram (pos up₀ up₁ : Bool) : IsXDiagram pos 1 2 (crossing pos up₀ up₁) :=
  ⟨[], [], up₀, up₁, rfl, rfl, isBetweenStrands_nil _ rfl⟩

/-- The cup alone, with either direction, is the diagram `U_{1,2}`. -/
theorem cup_isUDiagram (rightward : Bool) : IsUDiagram 1 2 (cup rightward) :=
  ⟨[], [], rightward, rfl, rfl, isBetweenStrands_nil _ rfl⟩

/-- The cap alone, with either direction, is the diagram `V_{1,2}`. -/
theorem cap_isVDiagram (rightward : Bool) : IsVDiagram 1 2 (cap rightward) :=
  ⟨[], [], rightward, rfl, rfl, isBetweenStrands_nil _ rfl⟩

/-- The points of a tangle lie strictly between the two side faces of its box. -/
theorem fst_mem_Ioo_of_mem_carrier {a₀ c₀ : ℕ} (P : TangleB a₀ c₀) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ P.carrier) : 0 < p.1 ∧ p.1 < P.width := by
  rcases hp with hp | hp
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hp
    obtain ⟨t, ht, rfl⟩ := hi
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · have h := P.arc_zero_mem i
      rw [← h0]
      exact ⟨h.1, h.2.1⟩
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · have h := P.arc_one_mem i
      rw [h1]
      exact ⟨h.1, h.2.1⟩
    · have h := P.arc_mem_openBox i t ⟨h0, h1⟩
      exact ⟨h.1, h.2.1⟩
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hp
    obtain ⟨t, rfl⟩ := hj
    have h := P.circle_mem_openBox j t
    exact ⟨h.1, h.2.1⟩

/-- A point of a tangle on the bottom face or on the top face of its box is an end point of an
arc. -/
theorem exists_endPoint_eq_of_mem_carrier {a₀ c₀ : ℕ} (P : TangleB a₀ c₀) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ P.carrier) (hz : q.2.2 = 0 ∨ q.2.2 = P.height) :
    ∃ e : Fin a₀ × Bool, P.endPoint e = q := by
  rcases hq with hq | hq
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hq
    obtain ⟨t, ht, rfl⟩ := hi
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · exact ⟨(i, false), by rw [← h0]; rfl⟩
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · exact ⟨(i, true), by rw [h1]; rfl⟩
    · have h := P.arc_mem_openBox i t ⟨h0, h1⟩
      rcases hz with hz | hz
      · exact absurd hz h.2.2.2.2.1.ne'
      · exact absurd hz h.2.2.2.2.2.ne
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hq
    obtain ⟨t, rfl⟩ := hj
    have h := P.circle_mem_openBox j t
    rcases hz with hz | hz
    · exact absurd hz h.2.2.2.2.1.ne'
    · exact absurd hz h.2.2.2.2.2.ne

/-- A point of a tangle with a piece `P` between vertical strands lies on one of the strands on
the left, over a point `x = 1/2 + n`, or on the piece `P` moved to the right, or on one of the
strands on the right. -/
theorem mem_carrier_cases_of_isBetweenStrands {a₀ c₀ : ℕ} {l r : List Bool} {P : TangleB a₀ c₀}
    {M : TangleB a c} (h : IsBetweenStrands l P r M) {p : ℝ × ℝ × ℝ} (hp : p ∈ M.carrier) :
    (∃ m : ℕ, m < l.length ∧ p.1 = 1 / 2 + m) ∨ p - ((l.length : ℝ), 0, 0) ∈ P.carrier ∨
      ∃ m : ℕ, p.1 = 1 / 2 + m + (l.length + P.width) := by
  rw [← image_fst_orientedCarrier] at hp
  obtain ⟨⟨p', v⟩, hq, rfl⟩ := hp
  rw [h.2.2] at hq
  rcases hq with (hq | hq) | hq
  · obtain ⟨m, hm, h1, -⟩ := (mem_orientedCarrier_strands l _).1 hq
    exact Or.inl ⟨m, hm, h1⟩
  · rw [mem_image_add_iff] at hq
    refine Or.inr (Or.inl ?_)
    rw [← image_fst_orientedCarrier]
    exact ⟨_, hq, rfl⟩
  · rw [mem_image_add_iff] at hq
    obtain ⟨m, -, h1, -⟩ := (mem_orientedCarrier_strands r _).1 hq
    refine Or.inr (Or.inr ⟨m, ?_⟩)
    have h2 : p'.1 - ((l.length : ℝ) + P.width) = 1 / 2 + m := h1
    show p'.1 = _
    linarith

/-- A continuous function on the unit interval whose values are half-integers or lie in the open
interval from `L` to `L + 2` is constant or takes all its values in that interval. -/
theorem forall_eq_or_forall_mem_Ioo {X : ℝ → ℝ} (hX : ContinuousOn X (Set.Icc 0 1)) (L : ℕ)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, (∃ m : ℤ, X t = m + 1 / 2) ∨ X t ∈ Set.Ioo (L : ℝ) (L + 2)) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, X t = X 0) ∨
      ∀ t ∈ Set.Icc (0 : ℝ) 1, X t ∈ Set.Ioo (L : ℝ) (L + 2) := by
  by_cases hall : ∀ t ∈ Set.Icc (0 : ℝ) 1, X t ∈ Set.Ioo (L : ℝ) (L + 2)
  · exact Or.inr hall
  left
  push Not at hall
  obtain ⟨t₀, ht₀, hout⟩ := hall
  obtain ⟨m, hm⟩ := (h t₀ ht₀).resolve_right hout
  have hd : (m : ℝ) + 1 ≤ L ∨ (L : ℝ) + 2 ≤ m := by
    rw [hm] at hout
    by_contra hcon
    push Not at hcon
    have h1 : (L : ℤ) < m + 1 := by exact_mod_cast hcon.1
    have h2 : m < (L : ℤ) + 2 := by exact_mod_cast hcon.2
    have h1' : ((L : ℤ) : ℝ) ≤ m := by exact_mod_cast Int.lt_add_one_iff.1 h1
    have h2' : (m : ℝ) + 1 ≤ ((L : ℤ) : ℝ) + 2 := by exact_mod_cast Int.add_one_le_iff.2 h2
    push_cast at h1' h2'
    exact hout ⟨by linarith, by linarith⟩
  have key : ∀ t ∈ Set.Icc (0 : ℝ) 1, X t = m + 1 / 2 := by
    by_contra hne
    push Not at hne
    obtain ⟨t₁, ht₁, hne⟩ := hne
    have hS : IsPreconnected (X '' Set.Icc (0 : ℝ) 1) := isPreconnected_Icc.image X hX
    have hd_mem : (m : ℝ) + 1 / 2 ∈ X '' Set.Icc (0 : ℝ) 1 := ⟨t₀, ht₀, hm⟩
    have he_mem : X t₁ ∈ X '' Set.Icc (0 : ℝ) 1 := ⟨t₁, ht₁, rfl⟩
    obtain ⟨y, hyS, hy0, hy1⟩ : ∃ y ∈ X '' Set.Icc (0 : ℝ) 1, y ≠ (m : ℝ) + 1 / 2 ∧
        |y - ((m : ℝ) + 1 / 2)| ≤ 1 / 4 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : max (X t₁) ((m : ℝ) + 1 / 2 - 1 / 4) < (m : ℝ) + 1 / 2 :=
          max_lt hlt (by linarith)
        have h2 := le_max_right (X t₁) ((m : ℝ) + 1 / 2 - 1 / 4)
        refine ⟨max (X t₁) ((m : ℝ) + 1 / 2 - 1 / 4),
          hS.Icc_subset he_mem hd_mem ⟨le_max_left _ _, h1.le⟩, h1.ne, ?_⟩
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      · have h1 : (m : ℝ) + 1 / 2 < min (X t₁) ((m : ℝ) + 1 / 2 + 1 / 4) :=
          lt_min hgt (by linarith)
        have h2 := min_le_right (X t₁) ((m : ℝ) + 1 / 2 + 1 / 4)
        refine ⟨min (X t₁) ((m : ℝ) + 1 / 2 + 1 / 4),
          hS.Icc_subset hd_mem he_mem ⟨h1.le, min_le_left _ _⟩, h1.ne', ?_⟩
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
    obtain ⟨t, ht, rfl⟩ := hyS
    rw [abs_le] at hy1
    rcases h t ht with ⟨m', hm'⟩ | hin
    · have h3 : (m' : ℝ) < m + 1 := by linarith
      have h4 : (m : ℝ) < m' + 1 := by linarith
      have h3' : m' < m + 1 := by exact_mod_cast h3
      have h4' : m < m' + 1 := by exact_mod_cast h4
      have hmm : m' = m := by omega
      exact hy0 (by rw [hm', hmm])
    · rcases hd with hd | hd
      · have := hin.1
        linarith
      · have := hin.2
        linarith
  intro t ht
  rw [key t ht, key 0 ⟨le_rfl, zero_le_one⟩]

/-- In a tangle with a piece `P` of width `2` between vertical strands, every arc stands over one
point of the bottom line, or runs between the two vertical lines that bound the place of `P`. -/
theorem arc_vertical_or_mem_band {a₀ c₀ : ℕ} {l r : List Bool} {P : TangleB a₀ c₀}
    {M : TangleB a c} (h : IsBetweenStrands l P r M) (hw : P.width = 2) (i : Fin a) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (M.arc i t).1 = (M.arc i 0).1) ∨
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (M.arc i t).1 ∈ Set.Ioo (l.length : ℝ) (l.length + 2) := by
  have hc : ContinuousOn (fun t => (M.arc i t).1) (Set.Icc 0 1) :=
    (continuous_fst.comp (M.arc_contDiff i).continuous).continuousOn
  refine forall_eq_or_forall_mem_Ioo hc l.length fun t ht => ?_
  have hp : M.arc i t ∈ M.carrier := Or.inl (Set.mem_iUnion.2 ⟨i, t, ht, rfl⟩)
  rcases mem_carrier_cases_of_isBetweenStrands h hp with ⟨m, -, h1⟩ | h1 | ⟨m, h1⟩
  · exact Or.inl ⟨m, by rw [h1]; push_cast; ring⟩
  · have h2 := fst_mem_Ioo_of_mem_carrier P h1
    rw [hw] at h2
    have h3 : (M.arc i t - ((l.length : ℝ), 0, 0)).1 = (M.arc i t).1 - l.length := rfl
    rw [h3] at h2
    exact Or.inr ⟨by linarith [h2.1], by linarith [h2.2]⟩
  · exact Or.inl ⟨m + l.length + 2, by rw [h1, hw]; push_cast; ring⟩

/-- A height function of an arc without critical points takes every value between `0` and the
height of the box. -/
theorem exists_height_eq_of_deriv_ne_zero (T : TangleB a c) (i : Fin a)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv (fun s => (T.arc i s).2.2) t ≠ 0) {w : ℝ}
    (hw : w ∈ Set.Icc 0 T.height) : ∃ t ∈ Set.Icc (0 : ℝ) 1, (T.arc i t).2.2 = w := by
  have hc : ContinuousOn (fun t => (T.arc i t).2.2) (Set.Icc 0 1) :=
    (T.arc_contDiff i).continuous.snd.snd.continuousOn
  have hne : (T.arc i 0).2.2 ≠ (T.arc i 1).2.2 := fun e => by
    obtain ⟨t, ht, h0⟩ := exists_deriv_eq_zero zero_lt_one hc e
    exact hd t (Set.Ioo_subset_Icc_self ht) h0
  have h0 := (T.arc_zero_mem i).2.2.2
  have h1 := (T.arc_one_mem i).2.2.2
  have hmem : w ∈ Set.uIcc (T.arc i 0).2.2 (T.arc i 1).2.2 := by
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · rw [h0, h1, Set.uIcc_of_le (hw.1.trans hw.2)]
      exact hw
    · rw [h0, h1, Set.uIcc_of_ge (hw.1.trans hw.2)]
      exact hw
    · exact absurd (h0.trans h1.symm) hne
  rw [← Set.uIcc_of_le zero_le_one] at hc ⊢
  exact intermediate_value_uIcc hc hmem

/-- In a tangle with a piece `P` of width `2` between vertical strands, take a height `w` at which
every point of `P` lies over the point `x₀`, and suppose that no crossing of the tangle is over
that place. An arc that contains no crossing and whose height has no critical point is then a
straight vertical strand. -/
theorem arc_vertical_of_isBetweenStrands {a₀ c₀ : ℕ} {l r : List Bool} {P : TangleB a₀ c₀}
    {M : TangleB a c} (h : IsBetweenStrands l P r M) (hw : P.width = 2) {w x₀ : ℝ}
    (hwI : w ∈ Set.Icc (0 : ℝ) 1)
    (hP : ∀ p ∈ P.carrier, p.2.2 = w → p.1 = x₀ ∧ ((l.length : ℝ) + x₀, w) ∈ M.crossings)
    (i : Fin a) (hi : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      proj (M.arc i t) ∉ M.crossings ∧ deriv (fun s => (M.arc i s).2.2) t ≠ 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, (M.arc i t).1 = (M.arc i 0).1 := by
  by_contra hnv
  have hband := (arc_vertical_or_mem_band h hw i).resolve_left hnv
  obtain ⟨t, ht, hz⟩ := exists_height_eq_of_deriv_ne_zero M i (fun t ht => (hi t ht).2)
    (w := w) (by rw [h.2.1]; exact hwI)
  have hp : M.arc i t ∈ M.carrier := Or.inl (Set.mem_iUnion.2 ⟨i, t, ht, rfl⟩)
  have hx := hband t ht
  rcases mem_carrier_cases_of_isBetweenStrands h hp with ⟨m, hm, h1⟩ | h1 | ⟨m, h1⟩
  · have h2 : (m : ℝ) + 1 ≤ l.length := by exact_mod_cast hm
    linarith [hx.1]
  · have hz' : (M.arc i t - ((l.length : ℝ), 0, 0)).2.2 = w := by
      show (M.arc i t).2.2 - 0 = w
      rw [sub_zero, hz]
    obtain ⟨hx₀, hcross⟩ := hP _ h1 hz'
    have hx₁ : (M.arc i t).1 - l.length = x₀ := hx₀
    refine (hi t ht).1 ?_
    have e : proj (M.arc i t) = ((l.length : ℝ) + x₀, w) :=
      Prod.ext (by show (M.arc i t).1 = _; linarith) hz
    rw [e]
    exact hcross
  · have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [hw] at h1
    linarith [hx.2]

/-- At the height `1/2` both arcs of a crossing stand over `x = 1`. -/
theorem fst_eq_one_of_mem_crossing (pos up₀ up₁ : Bool) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ (crossing pos up₀ up₁).carrier) (hz : p.2.2 = 1 / 2) : p.1 = 1 := by
  rcases hp with hp | hp
  · obtain ⟨i, t, -, rfl⟩ := Set.mem_iUnion.1 hp
    have key : ∀ (up : Bool) (x d e : ℝ), x + d / 2 = 1 →
        (Curve.directed up (Curve.crossArc x d e) t).2.2 = 1 / 2 →
        (Curve.directed up (Curve.crossArc x d e) t).1 = 1 := by
      intro up x d e hxd hu
      have hu' : (if up then t else 1 - t) = 1 / 2 := hu
      show (Curve.crossArc x d e (if up then t else 1 - t)).1 = 1
      rw [hu', Curve.crossArc_half]
      exact hxd
    match i with
    | 0 => exact key up₀ (1 / 2) 1 (crossSign pos) (by norm_num) hz
    | 1 => exact key up₁ (3 / 2) (-1) (-crossSign pos) (by norm_num) hz
  · obtain ⟨j, -⟩ := Set.mem_iUnion.1 hp
    exact j.elim0

/-- The hump of an arch is at most `1/2`. -/
theorem smoothHump_le_half (t : ℝ) : Curve.smoothHump t ≤ 1 / 2 := by
  rcases eq_or_ne t (1 / 2) with rfl | h
  · exact Curve.smoothHump_half.le
  · exact (Curve.smoothHump_lt_half h).le

/-- A cup has no point below the height `1/2`. -/
theorem half_le_of_mem_cup (d : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ (cup d).carrier) :
    1 / 2 ≤ p.2.2 := by
  rcases hp with hp | hp
  · obtain ⟨i, t, -, rfl⟩ := Set.mem_iUnion.1 hp
    show 1 / 2 ≤ 1 - Curve.smoothHump (if d then t else 1 - t)
    linarith [smoothHump_le_half (if d then t else 1 - t)]
  · obtain ⟨j, -⟩ := Set.mem_iUnion.1 hp
    exact j.elim0

/-- A cap has no point above the height `1/2`. -/
theorem le_half_of_mem_cap (d : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ (cap d).carrier) :
    p.2.2 ≤ 1 / 2 := by
  rcases hp with hp | hp
  · obtain ⟨i, t, -, rfl⟩ := Set.mem_iUnion.1 hp
    exact smoothHump_le_half _
  · obtain ⟨j, -⟩ := Set.mem_iUnion.1 hp
    exact j.elim0

/-- The crossing of a standard model of `X^±_{k,n}` lies over the point `(k, 1/2)`. -/
theorem crossings_of_isBetweenStrands_crossing {l r : List Bool} {pos up₀ up₁ : Bool}
    {M : TangleB a c} (h : IsBetweenStrands l (crossing pos up₀ up₁) r M) :
    ((l.length : ℝ) + 1, 1 / 2) ∈ M.crossings := by
  obtain ⟨-, -, -, -, hcr, -⟩ :=
    between_strands_invariants l r (crossing pos up₀ up₁) rfl h.1 h.2.1 h.2.2
  rw [hcr, crossings_crossing, Set.image_singleton]
  refine Prod.ext ?_ ?_
  · exact add_comm _ _
  · exact (add_zero _).symm

/-- A rescaling of strips keeps the arcs without a crossing or a critical point of the height, and
keeps vertical arcs vertical. -/
theorem arc_vertical_of_isRescalingVia {M T : TangleB a c} {f g : ℝ → ℝ}
    (hr : M.IsRescalingVia T f g) {i : Fin a}
    (hi : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      proj (T.arc i t) ∉ T.crossings ∧ deriv (fun s => (T.arc i s).2.2) t ≠ 0)
    (hM : (∀ t ∈ Set.Icc (0 : ℝ) 1,
        proj (M.arc i t) ∉ M.crossings ∧ deriv (fun s => (M.arc i s).2.2) t ≠ 0) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (M.arc i t).1 = (M.arc i 0).1) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, (T.arc i t).1 = (T.arc i 0).1 := by
  intro t ht
  rw [hr.arc_eq, hr.arc_eq]
  refine congrArg f (hM (fun s hs => ⟨fun hx => (hi s hs).1 ?_, fun h0 => (hi s hs).2 ?_⟩) t ht)
  · rw [hr.crossings_eq]
    refine ⟨_, hx, ?_⟩
    rw [hr.arc_eq]
    rfl
  · have e : (fun u => (T.arc i u).2.2) = fun u => g (M.arc i u).2.2 :=
      funext fun u => by rw [hr.arc_eq]
    have hz : HasDerivAt (fun u => (M.arc i u).2.2) 0 s := h0 ▸
      (((M.arc_contDiff i).snd.snd).differentiable (by simp) s).hasDerivAt
    have hg : HasDerivAt g (deriv g (M.arc i s).2.2) (M.arc i s).2.2 :=
      (hr.diffeo_snd.contDiff.differentiable (by simp) _).hasDerivAt
    rw [e]
    have hcomp : HasDerivAt (fun u => g (M.arc i u).2.2) _ s := hg.comp s hz
    rw [hcomp.deriv, mul_zero]


/-- The image of a standard model under a rescaling of strips is an elementary tangle diagram:
it is in generic position, and each of its components is straight or holds the crossing or a
critical point of the height. -/
theorem isElementaryDiagram_of_model_rescaling {M : TangleB a c} (hr : M.IsRescaling T)
    (h : (∃ pos : Bool, IsXDiagram pos k n M) ∨ IsUDiagram k n M ∨ IsVDiagram k n M) :
    IsElementaryDiagram T := by
  have hM : M.HasGenericProjection := by
    obtain ⟨pos, l, r, u₀, u₁, -, -, h⟩ | ⟨l, r, d, -, -, h⟩ | ⟨l, r, d, -, -, h⟩ := h
    · exact (between_strands_invariants l r _ rfl h.1 h.2.1 h.2.2).2.2.2.2.2.2
        (hasGenericProjection_crossing pos u₀ u₁)
    · exact (between_strands_invariants l r _ rfl h.1 h.2.1 h.2.2).2.2.2.2.2.2
        (hasGenericProjection_cup d).1
    · exact (between_strands_invariants l r _ rfl h.1 h.2.1 h.2.2).2.2.2.2.2.2
        (hasGenericProjection_cap d).1
  refine ⟨⟨k, n, M, T, h, hr, DiagramEquivalent.refl (hr.hasGenericProjection hM)⟩, fun i hi => ?_⟩
  obtain ⟨f, g, hr⟩ := hr
  refine arc_vertical_of_isRescalingVia hr hi fun hi => ?_
  rcases h with ⟨pos, l, r, u₀, u₁, -, -, hb⟩ | ⟨l, r, d, -, -, hb⟩ | ⟨l, r, d, -, -, hb⟩
  · exact arc_vertical_of_isBetweenStrands hb rfl (w := 1 / 2) (x₀ := 1) (by norm_num)
      (fun p hp hz => ⟨fst_eq_one_of_mem_crossing pos u₀ u₁ hp hz,
        crossings_of_isBetweenStrands_crossing hb⟩) i hi
  · exact arc_vertical_of_isBetweenStrands hb rfl (w := 1 / 4) (x₀ := 1) (by norm_num)
      (fun p hp hz => absurd (half_le_of_mem_cup d hp) (by rw [hz]; norm_num)) i hi
  · exact arc_vertical_of_isBetweenStrands hb rfl (w := 3 / 4) (x₀ := 1) (by norm_num)
      (fun p hp hz => absurd (le_half_of_mem_cap d hp) (by rw [hz]; norm_num)) i hi

/-- A standard model is an elementary tangle diagram. -/
theorem isElementaryDiagram_of_model
    (h : (∃ pos : Bool, IsXDiagram pos k n T) ∨ IsUDiagram k n T ∨ IsVDiagram k n T) :
    IsElementaryDiagram T :=
  isElementaryDiagram_of_model_rescaling (IsRescaling.refl T) h

/-- The crossings, the cups and the caps are elementary tangle diagrams. -/
theorem isElementaryDiagram_models (pos up₀ up₁ rightward : Bool) :
    IsElementaryDiagram (crossing pos up₀ up₁) ∧ IsElementaryDiagram (cup rightward) ∧
      IsElementaryDiagram (cap rightward) :=
  ⟨isElementaryDiagram_of_model (Or.inl ⟨pos, crossing_isXDiagram pos up₀ up₁⟩),
    isElementaryDiagram_of_model (Or.inr (Or.inl (cup_isUDiagram rightward))),
    isElementaryDiagram_of_model (Or.inr (Or.inr (cap_isVDiagram rightward)))⟩

/-- The crossings `X₊` and `X₋` alone are the diagrams `X⁺_{1,2}` and `X⁻_{1,2}` of the list, the
places of the strip being counted from `1`, and they are elementary tangle diagrams. -/
theorem isElementaryDiagram_crossing_model (pos up₀ up₁ : Bool) :
    IsXDiagram pos 1 2 (crossing pos up₀ up₁) ∧ IsElementaryDiagram (crossing pos up₀ up₁) :=
  ⟨crossing_isXDiagram pos up₀ up₁, (isElementaryDiagram_models pos up₀ up₁ true).1⟩

/-- The cup alone is the diagram `U_{1,2}` of the list, and it is an elementary tangle
diagram. -/
theorem isElementaryDiagram_cup_model (rightward : Bool) :
    IsUDiagram 1 2 (cup rightward) ∧ IsElementaryDiagram (cup rightward) :=
  ⟨cup_isUDiagram rightward, (isElementaryDiagram_models true true true rightward).2.1⟩

/-- The cap alone is the diagram `V_{1,2}` of the list, and it is an elementary tangle
diagram. -/
theorem isElementaryDiagram_cap_model (rightward : Bool) :
    IsVDiagram 1 2 (cap rightward) ∧ IsElementaryDiagram (cap rightward) :=
  ⟨cap_isVDiagram rightward, (isElementaryDiagram_models true true true rightward).2.2⟩

/-! ### The diagrams exist for the indices `1 ≤ k < n` -/

/-- The diagrams `X⁺_{k,n}` and `X⁻_{k,n}` exist with any directions of their components: for
the words `l` and `r` of the directions of the straight strands and any directions of the two
strands that cross, some tangle with `n` arcs and no closed component is the diagram, and its
word of signs on the bottom line is made of `l`, of the two letters of the crossing and of `r`. -/
theorem exists_isXDiagram (pos up₀ up₁ : Bool) (l r : List Bool) :
    ∃ T : TangleB (l.length + 2 + r.length) 0,
      IsXDiagram pos (l.length + 1) (l.length + 2 + r.length) T ∧
        T.botWord = l ++ [!up₀, !up₁] ++ r := by
  obtain ⟨_, _, T, rfl, rfl, hw, hh, ho, -, hb, -⟩ :=
    exists_between_strands l r (crossing pos up₀ up₁) rfl
  exact ⟨T, ⟨l, r, up₀, up₁, rfl, rfl, hw, hh, ho⟩, by rw [hb, crossing_botWord]⟩

/-- For all indices with `1 ≤ k < n` each of the diagrams `X⁺_{k,n}`, `X⁻_{k,n}`, `U_{k,n}` and
`V_{k,n}` is some tangle without closed components. -/
theorem exists_diagram_of_lt (hk : 1 ≤ k) (hkn : k < n) :
    (∀ pos : Bool, ∃ (a : ℕ) (T : TangleB a 0), IsXDiagram pos k n T) ∧
      (∃ (a : ℕ) (T : TangleB a 0), IsUDiagram k n T) ∧
      ∃ (a : ℕ) (T : TangleB a 0), IsVDiagram k n T := by
  obtain ⟨l, hl⟩ : ∃ l : List Bool, l.length + 1 = k :=
    ⟨List.replicate (k - 1) true, by rw [List.length_replicate]; omega⟩
  obtain ⟨r, hr⟩ : ∃ r : List Bool, l.length + 2 + r.length = n :=
    ⟨List.replicate (n - k - 1) true, by rw [List.length_replicate]; omega⟩
  refine ⟨fun pos => ?_, ?_, ?_⟩
  · obtain ⟨a, c, T, -, hc, hw, hh, ho, -⟩ :=
      exists_between_strands l r (crossing pos true true) rfl
    subst hc
    exact ⟨a, T, l, r, true, true, hl, hr, hw, hh, ho⟩
  · obtain ⟨a, c, T, -, hc, hw, hh, ho, -⟩ := exists_between_strands l r (cup true) rfl
    subst hc
    exact ⟨a, T, l, r, true, hl, hr, hw, hh, ho⟩
  · obtain ⟨a, c, T, -, hc, hw, hh, ho, -⟩ := exists_between_strands l r (cap true) rfl
    subst hc
    exact ⟨a, T, l, r, true, hl, hr, hw, hh, ho⟩

/-- No tangle is a diagram with `k = 0` or with `n ≤ k`: the piece that is not a straight strand
takes the places `k` and `k + 1` among the `n` places of the strip. -/
theorem le_and_lt_of_diagram
    (h : (∃ pos : Bool, IsXDiagram pos k n T) ∨ IsUDiagram k n T ∨ IsVDiagram k n T) :
    1 ≤ k ∧ k < n := by
  rcases h with ⟨pos, l, r, up₀, up₁, hk, hn, -⟩ | ⟨l, r, d, hk, hn, -⟩ | ⟨l, r, d, hk, hn, -⟩ <;>
    constructor <;> omega

/-! ### Tensor products -/

/-- A tensor product of the vertical strands of a nonempty word, a tangle of height `1` and the
vertical strands of another nonempty word is that tangle between the strands of the two
words. -/
theorem isBetweenStrands_of_isTensor {a₀ c₀ a₁ c₁ : ℕ} {P : TangleB a₀ c₀} {A : TangleB a₁ c₁}
    {l r : List Bool} (hl : l ≠ []) (hr : r ≠ []) (hP : P.height = 1)
    (hA : IsTensor (strands l) P A) (hT : IsTensor A (strands r) T) :
    IsBetweenStrands l P r T := by
  have hlw := strands_width_of_ne_nil hl
  have hrw := strands_width_of_ne_nil hr
  refine ⟨?_, ?_, ?_⟩
  · rw [hT.width_eq, hA.width_eq, hlw, hrw]
  · rw [hT.height_left, hA.height_right, hP]
  · rw [hT.orientedCarrier_eq_union, hA.orientedCarrier_eq_union, hA.width_eq, hlw]

/-- The tangles `id ⊗ ⋯ ⊗ id ⊗ X± ⊗ id ⊗ ⋯ ⊗ id`, with `k - 1` strands before the crossing and
`n - k - 1` after it, are the diagrams `X^±_{k,n}`; likewise with a cup they are the diagrams
`U_{k,n}` and with a cap the diagrams `V_{k,n}`. -/
theorem diagram_of_isTensor {a₁ c₁ : ℕ} {A : TangleB a₁ c₁} {l r : List Bool}
    (hl : l ≠ []) (hr : r ≠ []) (hT : IsTensor A (strands r) T) :
    (∀ pos up₀ up₁ : Bool, IsTensor (strands l) (crossing pos up₀ up₁) A →
      IsXDiagram pos (l.length + 1) (l.length + 2 + r.length) T) ∧
    (∀ d : Bool, IsTensor (strands l) (cup d) A →
      IsUDiagram (l.length + 1) (l.length + 2 + r.length) T) ∧
    ∀ d : Bool, IsTensor (strands l) (cap d) A →
      IsVDiagram (l.length + 1) (l.length + 2 + r.length) T :=
  ⟨fun _ up₀ up₁ hA => ⟨l, r, up₀, up₁, rfl, rfl, isBetweenStrands_of_isTensor hl hr rfl hA hT⟩,
    fun d hA => ⟨l, r, d, rfl, rfl, isBetweenStrands_of_isTensor hl hr rfl hA hT⟩,
    fun d hA => ⟨l, r, d, rfl, rfl, isBetweenStrands_of_isTensor hl hr rfl hA hT⟩⟩

/-- The generator of the braid group on three strands that crosses the last two strands, and
its inverse: a tensor product `id ⊗ X±` of one vertical strand and a crossing is the diagram
`X^±_{2,3}`. -/
theorem strand_tensor_crossing_isXDiagram (d pos up₀ up₁ : Bool)
    (h : IsTensor (strands [d]) (crossing pos up₀ up₁) T) : IsXDiagram pos 2 3 T := by
  have hw : (strands [d]).width = ([d].length : ℝ) :=
    strands_width_of_ne_nil (List.cons_ne_nil _ _)
  refine ⟨[d], [], up₀, up₁, rfl, rfl, ?_, ?_, ?_⟩
  · rw [h.width_eq, hw]
    simp
  · rw [h.height_right]
    rfl
  · rw [orientedCarrier_strands_nil, Set.image_empty, Set.union_empty, h.orientedCarrier_eq_union,
      hw]

/-! ### The box, the components and the end points -/

/-- A diagram with the indices `k` and `n` fills the box of width `n` and height `1`. -/
theorem width_height_of_diagram
    (h : (∃ pos : Bool, IsXDiagram pos k n T) ∨ IsUDiagram k n T ∨ IsVDiagram k n T) :
    T.width = n ∧ T.height = 1 := by
  rcases h with ⟨pos, l, r, up₀, up₁, -, rfl, h⟩ | ⟨l, r, d, -, rfl, h⟩ | ⟨l, r, d, -, rfl, h⟩
  · exact ⟨by rw [h.1]; push_cast; rfl, h.2.1⟩
  · exact ⟨by rw [h.1]; push_cast; rfl, h.2.1⟩
  · exact ⟨by rw [h.1]; push_cast; rfl, h.2.1⟩

/-- The diagrams `X^±_{k,n}` have `n` components, all of them arcs, and `n` end points on each
line. The two strands that cross exchange their places: the word of signs on the top line is the
word on the bottom line with its letters at the places `k` and `k + 1` exchanged. -/
theorem counts_X {pos : Bool} (h : IsXDiagram pos k n T) :
    a = n ∧ c = 0 ∧ T.topWord.length = n ∧ T.botWord.length = n ∧
      ∃ (l r : List Bool) (u v : Bool), l.length + 1 = k ∧
        T.botWord = l ++ [u, v] ++ r ∧ T.topWord = l ++ [v, u] ++ r := by
  obtain ⟨l, r, up₀, up₁, rfl, rfl, h⟩ := h
  obtain ⟨ha, hc, ht, hb, -⟩ := between_strands_invariants l r _ rfl h.1 h.2.1 h.2.2
  rw [crossing_topWord] at ht
  rw [crossing_botWord] at hb
  exact ⟨ha, hc, by rw [ht]; simp; omega, by rw [hb]; simp; omega, l, r, !up₀, !up₁, rfl, hb, ht⟩

/-- The diagrams `U_{k,n}` have `n - 1` components, all of them arcs, with `n` end points on the
upper line and `n - 2` on the lower line. The two ends of the `k`-th component are neighbours
on the upper line, at the places `k` and `k + 1`, and the component is directed downwards at
one of them and upwards at the other. -/
theorem counts_U (h : IsUDiagram k n T) :
    a + 1 = n ∧ c = 0 ∧ T.topWord.length = n ∧ T.botWord.length + 2 = n ∧
      ∃ (l r : List Bool) (d : Bool), l.length + 1 = k ∧
        T.topWord = l ++ [d, !d] ++ r ∧ T.botWord = l ++ r := by
  obtain ⟨l, r, d, rfl, rfl, h⟩ := h
  obtain ⟨ha, hc, ht, hb, -⟩ := between_strands_invariants l r _ rfl h.1 h.2.1 h.2.2
  rw [cup_topWord] at ht
  rw [cup_botWord, List.append_nil] at hb
  exact ⟨by omega, hc, by rw [ht]; simp; omega, by rw [hb]; simp; omega, l, r, d, rfl, ht, hb⟩

/-- The diagrams `V_{k,n}` have `n - 1` components, all of them arcs, with `n - 2` end points on
the upper line and `n` on the lower line. The two ends of the `k`-th component are neighbours
on the lower line, at the places `k` and `k + 1`, and the component is directed upwards at one
of them and downwards at the other. -/
theorem counts_V (h : IsVDiagram k n T) :
    a + 1 = n ∧ c = 0 ∧ T.topWord.length + 2 = n ∧ T.botWord.length = n ∧
      ∃ (l r : List Bool) (d : Bool), l.length + 1 = k ∧
        T.botWord = l ++ [!d, d] ++ r ∧ T.topWord = l ++ r := by
  obtain ⟨l, r, d, rfl, rfl, h⟩ := h
  obtain ⟨ha, hc, ht, hb, -⟩ := between_strands_invariants l r _ rfl h.1 h.2.1 h.2.2
  rw [cap_topWord, List.append_nil] at ht
  rw [cap_botWord] at hb
  exact ⟨by omega, hc, by rw [ht]; simp; omega, by rw [hb]; simp; omega, l, r, d, rfl, hb, ht⟩

/-! ### The crossing and its sign -/

/-- The diagrams `X^±_{k,n}` have exactly one crossing: the `k`-th and the `(k+1)`-st strands
meet over the point `(k, 1/2)` of the strip, after `k - 1` straight strands. -/
theorem crossings_X {pos : Bool} (h : IsXDiagram pos k n T) :
    T.crossings = {((k : ℝ), 1 / 2)} := by
  obtain ⟨l, r, up₀, up₁, rfl, rfl, h⟩ := h
  obtain ⟨-, -, -, -, hx, -⟩ := between_strands_invariants l r _ rfl h.1 h.2.1 h.2.2
  rw [hx, crossings_crossing, Set.image_singleton]
  congr 1
  refine Prod.ext ?_ ?_
  · show (1 : ℝ) + (l.length : ℝ) = ((l.length + 1 : ℕ) : ℝ)
    push_cast
    ring
  · show (1 / 2 : ℝ) + 0 = 1 / 2
    ring

/-- The diagrams `U_{k,n}` and `V_{k,n}` have no crossing. -/
theorem crossings_U_V (h : IsUDiagram k n T ∨ IsVDiagram k n T) : T.crossings = ∅ := by
  rcases h with ⟨l, r, d, rfl, rfl, h⟩ | ⟨l, r, d, rfl, rfl, h⟩
  · obtain ⟨-, -, -, -, hx, -⟩ := between_strands_invariants l r _ rfl h.1 h.2.1 h.2.2
    rw [hx, (hasGenericProjection_cup d).2, Set.image_empty]
  · obtain ⟨-, -, -, -, hx, -⟩ := between_strands_invariants l r _ rfl h.1 h.2.1 h.2.2
    rw [hx, (hasGenericProjection_cap d).2, Set.image_empty]

/-- The sign of the crossing of `X^±_{k,n}`. The letters of the two strands that cross stand at
the places `k` and `k + 1` of the word of signs on the bottom line. When the two letters agree,
so that both strands are directed downwards or both upwards, the crossing of `X⁺_{k,n}` is
positive and that of `X⁻_{k,n}` is not; when they differ it is the other way round. -/
theorem isPositiveCrossing_iff {pos : Bool} (h : IsXDiagram pos k n T) :
    T.IsPositiveCrossing ((k : ℝ), 1 / 2) ↔
      (pos = true ↔ T.botWord[k - 1]? = T.botWord[k]?) := by
  obtain ⟨l, r, up₀, up₁, rfl, rfl, h⟩ := h
  obtain ⟨-, -, -, hb, -, hp, -⟩ := between_strands_invariants l r _ rfl h.1 h.2.1 h.2.2
  have e : ((((l.length + 1 : ℕ) : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ) - ((l.length : ℝ), 0) =
      (1, 1 / 2) := by
    refine Prod.ext ?_ ?_
    · show ((l.length + 1 : ℕ) : ℝ) - (l.length : ℝ) = 1
      push_cast
      ring
    · show (1 / 2 : ℝ) - 0 = 1 / 2
      ring
  rw [hp, e, isPositiveCrossing_crossing, hb, crossing_botWord]
  have h0 : (l ++ [!up₀, !up₁] ++ r)[l.length + 1 - 1]? = some (!up₀) := by simp
  have h1 : (l ++ [!up₀, !up₁] ++ r)[l.length + 1]? = some (!up₁) := by simp
  rw [h0, h1]
  cases up₀ <;> cases up₁ <;> simp

/-- When the two strands that cross are both directed downwards, the crossing of `X⁺_{k,n}` is a
positive one and the crossing of `X⁻_{k,n}` is not. -/
theorem isPositiveCrossing_of_downwards {pos : Bool} (h : IsXDiagram pos k n T)
    (h₀ : T.botWord[k - 1]? = some true) (h₁ : T.botWord[k]? = some true) :
    T.IsPositiveCrossing ((k : ℝ), 1 / 2) ↔ pos = true := by
  rw [isPositiveCrossing_iff h, h₀, h₁]
  simp

/-- A standard model is in generic position: its projection to the plane is a tangle
diagram. -/
theorem hasGenericProjection_of_model
    (h : (∃ pos : Bool, IsXDiagram pos k n T) ∨ IsUDiagram k n T ∨ IsVDiagram k n T) :
    T.HasGenericProjection := by
  obtain ⟨pos, l, r, up₀, up₁, -, -, h⟩ | ⟨l, r, d, -, -, h⟩ | ⟨l, r, d, -, -, h⟩ := h
  · exact (between_strands_invariants l r _ rfl h.1 h.2.1 h.2.2).2.2.2.2.2.2
      (hasGenericProjection_crossing pos up₀ up₁)
  · exact (between_strands_invariants l r _ rfl h.1 h.2.1 h.2.2).2.2.2.2.2.2
      (hasGenericProjection_cup d).1
  · exact (between_strands_invariants l r _ rfl h.1 h.2.1 h.2.2).2.2.2.2.2.2
      (hasGenericProjection_cap d).1

/-! ### A tangle is at most one of the diagrams -/

/-- The end points of `U_{k,n}` on the lower line are those of straight strands at the places
`1, …, k - 1` and `k + 2, …, n`: no end point stands at the places `k` and `k + 1`, under the
cup. -/
theorem botRays_U (h : IsUDiagram k n T) :
    ∃ l r : List Bool, l.length + 1 = k ∧
      T.botRays = wordRays 0 l ∪ wordRays ((l.length : ℝ) + 2) r := by
  obtain ⟨l, r, d, rfl, rfl, h⟩ := h
  refine ⟨l, r, rfl, ?_⟩
  rw [botRays_of_between_strands l r (cup d) h.2.2, botRays_cup, Set.image_empty,
    Set.union_empty]
  rfl

/-- The end points of `V_{k,n}` on the upper line are those of straight strands at the places
`1, …, k - 1` and `k + 2, …, n`: no end point stands at the places `k` and `k + 1`, over the
cap. -/
theorem topRays_V (h : IsVDiagram k n T) :
    ∃ l r : List Bool, l.length + 1 = k ∧
      T.topRays = wordRays 0 l ∪ wordRays ((l.length : ℝ) + 2) r := by
  obtain ⟨l, r, d, rfl, rfl, h⟩ := h
  refine ⟨l, r, rfl, ?_⟩
  rw [topRays_of_between_strands l r (cap d) rfl h.2.1 h.2.2, topRays_cap, Set.image_empty,
    Set.union_empty]
  rfl

/-- A tangle is at most one diagram `X^±_{k,n}`: the sign and the two indices are determined by
the tangle. -/
theorem isXDiagram_unique {pos pos' : Bool} {k' n' : ℕ} (h : IsXDiagram pos k n T)
    (h' : IsXDiagram pos' k' n' T) : pos = pos' ∧ k = k' ∧ n = n' := by
  have hn : n = n' := Nat.cast_injective (R := ℝ)
    ((width_height_of_diagram (Or.inl ⟨pos, h⟩)).1.symm.trans
      (width_height_of_diagram (Or.inl ⟨pos', h'⟩)).1)
  have hc := (crossings_X h).symm.trans (crossings_X h')
  have hk : k = k' := Nat.cast_injective (R := ℝ)
    (congrArg Prod.fst (Set.singleton_eq_singleton_iff.1 hc))
  subst hk
  have hp := (isPositiveCrossing_iff h).symm.trans (isPositiveCrossing_iff h')
  refine ⟨?_, rfl, hn⟩
  by_cases hw : T.botWord[k - 1]? = T.botWord[k]?
  · simp only [hw, iff_true] at hp
    cases pos <;> cases pos' <;> simp_all
  · simp only [hw, iff_false] at hp
    cases pos <;> cases pos' <;> simp_all

/-- A tangle is at most one diagram `U_{k,n}` and at most one diagram `V_{k,n}`: the two indices
are determined by the tangle. -/
theorem isUDiagram_isVDiagram_unique {k' n' : ℕ} :
    (IsUDiagram k n T → IsUDiagram k' n' T → k = k' ∧ n = n') ∧
      (IsVDiagram k n T → IsVDiagram k' n' T → k = k' ∧ n = n') := by
  constructor
  · intro h h'
    have hn : n = n' := Nat.cast_injective (R := ℝ)
      ((width_height_of_diagram (Or.inr (Or.inl h))).1.symm.trans
        (width_height_of_diagram (Or.inr (Or.inl h'))).1)
    obtain ⟨l, r, rfl, hl⟩ := botRays_U h
    obtain ⟨l', r', rfl, hl'⟩ := botRays_U h'
    exact ⟨by rw [length_eq_of_wordRays_union_eq (hl.symm.trans hl')], hn⟩
  · intro h h'
    have hn : n = n' := Nat.cast_injective (R := ℝ)
      ((width_height_of_diagram (Or.inr (Or.inr h))).1.symm.trans
        (width_height_of_diagram (Or.inr (Or.inr h'))).1)
    obtain ⟨l, r, rfl, hl⟩ := topRays_V h
    obtain ⟨l', r', rfl, hl'⟩ := topRays_V h'
    exact ⟨by rw [length_eq_of_wordRays_union_eq (hl.symm.trans hl')], hn⟩

/-- The three families have no tangle in common: a diagram `X^±_{k,n}` is no diagram
`U_{k',n'}` or `V_{k',n'}`, and a diagram `U_{k,n}` is no diagram `V_{k',n'}`. -/
theorem families_disjoint {pos : Bool} {k' n' : ℕ} :
    (IsXDiagram pos k n T → ¬ IsUDiagram k' n' T ∧ ¬ IsVDiagram k' n' T) ∧
      (IsUDiagram k n T → ¬ IsVDiagram k' n' T) := by
  refine ⟨fun h => ⟨fun h' => ?_, fun h' => ?_⟩, fun h h' => ?_⟩
  · exact Set.singleton_ne_empty _ ((crossings_X h).symm.trans (crossings_U_V (Or.inl h')))
  · exact Set.singleton_ne_empty _ ((crossings_X h).symm.trans (crossings_U_V (Or.inr h')))
  · have hn : n = n' := Nat.cast_injective (R := ℝ)
      ((width_height_of_diagram (Or.inr (Or.inl h))).1.symm.trans
        (width_height_of_diagram (Or.inr (Or.inr h'))).1)
    have h1 := (counts_U h).2.2.1
    have h2 := (counts_V h').2.2.1
    omega

/-- The crossing `X₊` is the diagram `X⁺_{1,2}` and no other diagram, and `X₋` is the diagram
`X⁻_{1,2}` and no other: so `X₊` is not the diagram `X⁻_{1,2}`. -/
theorem isXDiagram_crossing_iff (pos' pos up₀ up₁ : Bool) :
    (IsXDiagram pos' k n (crossing pos up₀ up₁) ↔ pos' = pos ∧ k = 1 ∧ n = 2) ∧
      ¬ IsUDiagram k n (crossing pos up₀ up₁) ∧ ¬ IsVDiagram k n (crossing pos up₀ up₁) := by
  refine ⟨⟨fun h => isXDiagram_unique h (crossing_isXDiagram pos up₀ up₁), ?_⟩,
    (families_disjoint.1 (crossing_isXDiagram pos up₀ up₁)).1,
    (families_disjoint.1 (crossing_isXDiagram pos up₀ up₁)).2⟩
  rintro ⟨rfl, rfl, rfl⟩
  exact crossing_isXDiagram pos' up₀ up₁

/-- A cup is the diagram `U_{1,2}` and no other diagram `U_{k,n}`, and it is no diagram
`V_{k,n}`; a cap is the diagram `V_{1,2}` and no other diagram `V_{k,n}`, and it is no diagram
`U_{k,n}`. -/
theorem isUDiagram_cup_iff (d : Bool) :
    (IsUDiagram k n (cup d) ↔ k = 1 ∧ n = 2) ∧ ¬ IsVDiagram k n (cup d) ∧
      (IsVDiagram k n (cap d) ↔ k = 1 ∧ n = 2) ∧ ¬ IsUDiagram k n (cap d) := by
  refine ⟨⟨fun h => isUDiagram_isVDiagram_unique.1 h (cup_isUDiagram d), ?_⟩,
    families_disjoint (pos := true).2 (cup_isUDiagram d),
    ⟨fun h => isUDiagram_isVDiagram_unique.2 h (cap_isVDiagram d), ?_⟩,
    fun h => families_disjoint (pos := true).2 h (cap_isVDiagram d)⟩
  · rintro ⟨rfl, rfl⟩
    exact cup_isUDiagram d
  · rintro ⟨rfl, rfl⟩
    exact cap_isVDiagram d

/-! ### Elementary tangle diagrams with straight strands on both sides -/

/-- Elementary tangle diagrams with straight strands exist on every number of places: for any
words `l` and `r` of directions of the strands on the left and on the right, and any directions
of the two strands that cross, some tangle with `n = |l| + 2 + |r|` arcs and no closed component
is an elementary tangle diagram with one crossing, and the word of signs on its bottom line is
made of `l`, of the two letters of the crossing and of `r`, in this order: the straight strands
stand on the two sides of the crossing.  The crossing is positive when the diagram is `X⁺` with
the two strands directed alike, or `X⁻` with the two strands directed against each other. -/
theorem exists_isElementaryDiagram_crossing (pos up₀ up₁ : Bool) (l r : List Bool) :
    ∃ T : TangleB (l.length + 2 + r.length) 0, IsElementaryDiagram T ∧
      T.botWord = l ++ [!up₀, !up₁] ++ r ∧
      ∃ x, T.crossings = {x} ∧ (T.IsPositiveCrossing x ↔ (pos = true ↔ up₀ = up₁)) := by
  obtain ⟨T, hT, hb⟩ := exists_isXDiagram pos up₀ up₁ l r
  refine ⟨T, isElementaryDiagram_of_model (Or.inl ⟨pos, hT⟩), hb, _, crossings_X hT, ?_⟩
  rw [isPositiveCrossing_iff hT, hb]
  have h0 : (l ++ [!up₀, !up₁] ++ r)[l.length + 1 - 1]? = some (!up₀) := by
    simp
  have h1 : (l ++ [!up₀, !up₁] ++ r)[l.length + 1]? = some (!up₁) := by
    simp
  rw [h0, h1]
  cases up₀ <;> cases up₁ <;> simp

/-- Likewise for a cup and for a cap between straight strands: for any words `l` and `r` some
tangle with `|l| + 1 + |r|` arcs and no closed component is an elementary tangle diagram
without crossing whose word of signs is `l ++ r` on the line where the two ends are missing;
on the other line it has two letters more. -/
theorem exists_isElementaryDiagram_cup_cap (l r : List Bool) :
    (∃ T : TangleB (l.length + 1 + r.length) 0, IsElementaryDiagram T ∧ T.crossings = ∅ ∧
        T.botWord = l ++ r ∧ T.topWord.length = l.length + 2 + r.length) ∧
      ∃ T : TangleB (l.length + 1 + r.length) 0, IsElementaryDiagram T ∧ T.crossings = ∅ ∧
        T.topWord = l ++ r ∧ T.botWord.length = l.length + 2 + r.length := by
  constructor
  · obtain ⟨_, _, T, rfl, rfl, hw, hh, ho, ht, hb, -⟩ :=
      exists_between_strands l r (cup true) rfl
    have hU : IsUDiagram (l.length + 1) (l.length + 2 + r.length) T :=
      ⟨l, r, true, rfl, rfl, hw, hh, ho⟩
    refine ⟨T, isElementaryDiagram_of_model (Or.inr (Or.inl hU)), crossings_U_V (Or.inl hU), ?_,
      ?_⟩
    · rw [hb, cup_botWord, List.append_nil]
    · rw [ht, cup_topWord]
      simp only [List.length_append, List.length_cons, List.length_nil]
  · obtain ⟨_, _, T, rfl, rfl, hw, hh, ho, ht, hb, -⟩ :=
      exists_between_strands l r (cap true) rfl
    have hV : IsVDiagram (l.length + 1) (l.length + 2 + r.length) T :=
      ⟨l, r, true, rfl, rfl, hw, hh, ho⟩
    refine ⟨T, isElementaryDiagram_of_model (Or.inr (Or.inr hV)), crossings_U_V (Or.inr hV), ?_,
      ?_⟩
    · rw [ht, cap_topWord, List.append_nil]
    · rw [hb, cap_botWord]
      simp only [List.length_append, List.length_cons, List.length_nil]

/-- The tangles `id ⊗ ⋯ ⊗ id ⊗ A ⊗ id ⊗ ⋯ ⊗ id`, for a crossing, a cup or a cap `A` and straight
strands of any directions before and after it, are elementary tangle diagrams. -/
theorem isElementaryDiagram_of_isTensor {a₁ c₁ : ℕ} {A : TangleB a₁ c₁} {l r : List Bool}
    (hl : l ≠ []) (hr : r ≠ []) (hT : IsTensor A (strands r) T) :
    (∀ pos up₀ up₁ : Bool, IsTensor (strands l) (crossing pos up₀ up₁) A →
      IsElementaryDiagram T) ∧
    (∀ d : Bool, IsTensor (strands l) (cup d) A → IsElementaryDiagram T) ∧
    ∀ d : Bool, IsTensor (strands l) (cap d) A → IsElementaryDiagram T :=
  ⟨fun pos up₀ up₁ hA => isElementaryDiagram_of_model
      (Or.inl ⟨pos, (diagram_of_isTensor hl hr hT).1 pos up₀ up₁ hA⟩),
    fun d hA => isElementaryDiagram_of_model
      (Or.inr (Or.inl ((diagram_of_isTensor hl hr hT).2.1 d hA))),
    fun d hA => isElementaryDiagram_of_model
      (Or.inr (Or.inr ((diagram_of_isTensor hl hr hT).2.2 d hA)))⟩

/-- The generators of the braid group on three strands and their inverses are elementary tangle
diagrams: so is a tensor product `id ⊗ X±` of one straight strand and a crossing, the diagram
`X^±_{2,3}`. -/
theorem strand_tensor_crossing_isElementaryDiagram (d pos up₀ up₁ : Bool)
    (h : IsTensor (strands [d]) (crossing pos up₀ up₁) T) : IsElementaryDiagram T :=
  isElementaryDiagram_of_model (Or.inl ⟨pos, strand_tensor_crossing_isXDiagram d pos up₀ up₁ h⟩)

/-! ### Tangles that are not elementary tangle diagrams -/

/-- The words of signs and the number of crossings of an elementary tangle diagram are those of a
standard model. -/
theorem exists_model_invariants (h : IsElementaryDiagram T) :
    ∃ (k n : ℕ) (M : TangleB a c),
      ((∃ pos : Bool, IsXDiagram pos k n M) ∨ IsUDiagram k n M ∨ IsVDiagram k n M) ∧
        T.topWord = M.topWord ∧ T.botWord = M.botWord ∧
        T.crossings.encard = M.crossings.encard := by
  obtain ⟨⟨k, n, M, M', hM, ⟨f, g, hr⟩, he⟩, -⟩ := h
  have hw := DiagramEquivalent.apply_eq (fun S => (S.topWord, S.botWord))
    (fun _ _ hm => Prod.ext (words_eq_of_move hm).1 (words_eq_of_move hm).2) he
  have hx : M'.crossings.encard = T.crossings.encard :=
    he.apply_eq (fun S => S.crossings.encard) fun _ _ hm => encard_crossings_eq_of_move hm
  refine ⟨k, n, M, hM, ?_, ?_, ?_⟩
  · rw [IsRescaling.topWord_eq ⟨f, g, hr⟩]
    exact (congrArg Prod.fst hw).symm
  · rw [IsRescaling.botWord_eq ⟨f, g, hr⟩]
    exact (congrArg Prod.snd hw).symm
  · rw [← hx, hr.crossings_eq]
    exact Function.Injective.encard_image (fun p q e => Prod.ext
      (hr.diffeo_fst.strictMono.injective (congrArg Prod.fst e))
      (hr.diffeo_snd.strictMono.injective (congrArg Prod.snd e))) _

/-- An elementary tangle diagram has at most one crossing, and it has exactly one when it is one
of the diagrams `X^±_{k,n}`. -/
theorem encard_crossings_le_one (h : IsElementaryDiagram T) : T.crossings.encard ≤ 1 := by
  obtain ⟨k, n, M, hM, -, -, hx⟩ := exists_model_invariants h
  rw [hx]
  obtain ⟨pos, h⟩ | h | h := hM
  · rw [crossings_X h, Set.encard_singleton]
  · rw [crossings_U_V (Or.inl h), Set.encard_empty]
    exact zero_le_one
  · rw [crossings_U_V (Or.inr h), Set.encard_empty]
    exact zero_le_one

/-- Parallel vertical strands, with no crossing, cup or cap among them, are not an elementary
tangle diagram. -/
theorem not_isElementaryDiagram_strands (w : List Bool) : ¬ IsElementaryDiagram (strands w) := by
  intro h
  obtain ⟨k, n, M, ⟨pos, hM⟩ | hM | hM, ht, hb, hx⟩ := exists_model_invariants h
  · rw [crossings_strands, crossings_X hM, Set.encard_empty, Set.encard_singleton] at hx
    exact zero_ne_one hx
  · obtain ⟨-, -, h1, h2, -⟩ := counts_U hM
    rw [← ht, strands_topWord] at h1
    rw [← hb, strands_botWord] at h2
    omega
  · obtain ⟨-, -, h1, h2, -⟩ := counts_V hM
    rw [← ht, strands_topWord] at h1
    rw [← hb, strands_botWord] at h2
    omega

/-- Two crossings side by side are not an elementary tangle diagram: a tensor product of two
crossings has two crossings, over the points `(1, 1/2)` and `(3, 1/2)`. -/
theorem not_isElementaryDiagram_two_crossings (pos up₀ up₁ pos' up₀' up₁' : Bool)
    (hT : IsTensor (crossing pos up₀ up₁) (crossing pos' up₀' up₁') T) :
    T.crossings = {(1, 1 / 2), (3, 1 / 2)} ∧ ¬ IsElementaryDiagram T := by
  have hw : (crossing pos up₀ up₁).width = 2 := rfl
  have hc : T.crossings = {(1, 1 / 2), (3, 1 / 2)} := by
    rw [hT.crossings_eq, crossings_crossing, crossings_crossing, Set.image_singleton, hw,
      Set.singleton_union]
    congr 2
    refine Prod.ext ?_ ?_
    · show (1 : ℝ) + 2 = 3
      norm_num
    · show (1 / 2 : ℝ) + 0 = 1 / 2
      ring
  have hne : ((1 : ℝ), (1 / 2 : ℝ)) ≠ (3, 1 / 2) := fun e => by
    have := congrArg Prod.fst e
    norm_num at this
  refine ⟨hc, fun h => ?_⟩
  have h1 := encard_crossings_le_one h
  rw [hc, Set.encard_pair hne] at h1
  exact absurd h1 (by decide)

/-! ### Strips of any height -/

/-- A crossing drawn in a strip of height `s` and width `2 r` is an elementary tangle diagram.
It is none of the standard models when `s ≠ 1`: these have height `1`. -/
theorem scaleBox_crossing_isElementaryDiagram (pos up₀ up₁ : Bool) {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s) :
    IsElementaryDiagram ((crossing pos up₀ up₁).scaleBox r s hr hs) ∧
      ((crossing pos up₀ up₁).scaleBox r s hr hs).height = s ∧
      ((crossing pos up₀ up₁).scaleBox r s hr hs).width = 2 * r ∧
      (s ≠ 1 → ∀ (pos' : Bool) (k n : ℕ),
        ¬ IsXDiagram pos' k n ((crossing pos up₀ up₁).scaleBox r s hr hs)) := by
  refine ⟨isElementaryDiagram_of_model_rescaling (isRescaling_scaleBox _ r s hr hs)
    (Or.inl ⟨pos, crossing_isXDiagram pos up₀ up₁⟩), ?_, ?_, fun hs1 pos' k n h => ?_⟩
  · rw [scaleBox_height]
    exact mul_one s
  · rw [scaleBox_width]
    exact mul_comm r 2
  · have hh := (width_height_of_diagram (Or.inl ⟨pos', h⟩)).2
    rw [scaleBox_height] at hh
    exact hs1 ((mul_one s).symm.trans hh)

/-- The numbers of components and of end points of an elementary tangle diagram: with `n`
places there are `n` components and `n` end points on each line, for `X⁺_{k,n}` and `X⁻_{k,n}`,
or `n - 1` components and `n` end points on one line and `n - 2` on the other, for `U_{k,n}`
and `V_{k,n}`; there is no closed component. -/
theorem counts_of_isElementaryDiagram (h : IsElementaryDiagram T) :
    c = 0 ∧ ((T.topWord.length = a ∧ T.botWord.length = a) ∨
      (T.topWord.length = a + 1 ∧ T.botWord.length + 2 = a + 1) ∨
      (T.topWord.length + 2 = a + 1 ∧ T.botWord.length = a + 1)) := by
  obtain ⟨k, n, M, ⟨pos, hM⟩ | hM | hM, ht', hb', -⟩ := exists_model_invariants h
  · obtain ⟨ha, hc, ht, hb, -⟩ := counts_X hM
    rw [← ht'] at ht
    rw [← hb'] at hb
    exact ⟨hc, Or.inl ⟨by omega, by omega⟩⟩
  · obtain ⟨ha, hc, ht, hb, -⟩ := counts_U hM
    rw [← ht'] at ht
    rw [← hb'] at hb
    exact ⟨hc, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
  · obtain ⟨ha, hc, ht, hb, -⟩ := counts_V hM
    rw [← ht'] at ht
    rw [← hb'] at hb
    exact ⟨hc, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩

/-- The diagram of an elementary tangle diagram has at most one crossing. -/
theorem crossings_subsingleton_of_isElementaryDiagram (h : IsElementaryDiagram T) :
    T.crossings.Subsingleton :=
  Set.encard_le_one_iff_subsingleton.1 (encard_crossings_le_one h)

/-- A tangle is not at once a rescaled crossing `X⁺_{1,2}` and a rescaled crossing `X⁻_{1,2}`:
the sign of the crossing of an elementary tangle diagram does not depend on the strip. -/
theorem crossing_sign_of_isRescaling {M M' : TangleB a c} {pos pos' : Bool}
    (h : IsXDiagram pos 1 2 M) (h' : IsXDiagram pos' 1 2 M') (hr : M.IsRescaling T)
    (hr' : M'.IsRescaling T) : pos = pos' := by
  have key : ∀ {N : TangleB a c} {q : Bool}, IsXDiagram q 1 2 N →
      ∃ (u₀ u₁ : Bool) (ha : a = 2) (hc : c = 0),
        (ha ▸ hc ▸ N : TangleB 2 0).IsotopicB (crossing q u₀ u₁) := by
    rintro N q ⟨l, r, u₀, u₁, hk, hn, hb⟩
    have hl : l = [] := List.length_eq_zero_iff.1 (by omega)
    have hr : r = [] := List.length_eq_zero_iff.1 (by omega)
    subst hl hr
    obtain ⟨ha, hc, -⟩ := between_strands_invariants [] [] (crossing q u₀ u₁) rfl hb.1 hb.2.1
      hb.2.2
    have ha' : a = 2 := by simpa using ha
    subst ha' hc
    have hm := isBetweenStrands_nil (crossing q u₀ u₁) rfl
    exact ⟨u₀, u₁, rfl, rfl, (isReparam_of_orientedCarrier_eq (hb.1.trans hm.1.symm)
      (hb.2.1.trans hm.2.1.symm) (hb.2.2.trans hm.2.2.symm)).fixedEndIsotopic.isotopic⟩
  obtain ⟨u₀, u₁, rfl, rfl, hiso⟩ := key h
  obtain ⟨u₀', u₁', _, _, hiso'⟩ := key h'
  have hcc : (crossing pos u₀ u₁).IsotopicB (crossing pos' u₀' u₁') :=
    hiso.symm.trans (hr.isotopic.trans (hr'.isotopic.symm.trans hiso'))
  exact (crossing_eq_of_freeEndIsotopic hcc.freeEndIsotopic).1

/-! ### Elementary tangles -/

/-- The elementary tangle diagrams with two places, `X^±_{1,2}`, `U_{1,2}` and `V_{1,2}`, in a
strip of any height, are elementary tangles in the sense of `TangleB.IsElementary`, on the list
of the unoriented ones. -/
theorem isElementary_of_diagram {M : TangleB a c} (hr : M.IsRescaling T)
    (h : (∃ pos : Bool, IsXDiagram pos 1 2 M) ∨ IsUDiagram 1 2 M ∨ IsVDiagram 1 2 M) :
    IsElementary false T := by
  have key : ∀ {a₀ : ℕ} (P : TangleB a₀ 0), P.height = 1 → IsBetweenStrands [] P [] M →
      ∃ (ha : a = a₀) (hc : c = 0), (ha ▸ hc ▸ T : TangleB a₀ 0).IsotopicB P := by
    intro a₀ P hP hb
    obtain ⟨ha, hc, -⟩ := between_strands_invariants [] [] P hP hb.1 hb.2.1 hb.2.2
    have ha' : a = a₀ := by simpa using ha
    subst ha' hc
    have hm := isBetweenStrands_nil P hP
    exact ⟨rfl, rfl, hr.isotopic.symm.trans
      (isReparam_of_orientedCarrier_eq (hb.1.trans hm.1.symm)
        (hb.2.1.trans hm.2.1.symm) (hb.2.2.trans hm.2.2.symm)).fixedEndIsotopic.isotopic⟩
  rcases h with ⟨pos, l, r, up₀, up₁, hk, hn, hb⟩ | ⟨l, r, d, hk, hn, hb⟩ | ⟨l, r, d, hk, hn, hb⟩
  · have hl : l = [] := List.length_eq_zero_iff.1 (by omega)
    have hr : r = [] := List.length_eq_zero_iff.1 (by omega)
    subst hl hr
    obtain ⟨rfl, rfl, hiso⟩ := key _ rfl hb
    exact .cross pos up₀ up₁ (fun e => absurd e (by decide)) hiso
  · have hl : l = [] := List.length_eq_zero_iff.1 (by omega)
    have hr : r = [] := List.length_eq_zero_iff.1 (by omega)
    subst hl hr
    obtain ⟨rfl, rfl, hiso⟩ := key _ rfl hb
    exact .min d hiso
  · have hl : l = [] := List.length_eq_zero_iff.1 (by omega)
    have hr : r = [] := List.length_eq_zero_iff.1 (by omega)
    subst hl hr
    obtain ⟨rfl, rfl, hiso⟩ := key _ rfl hb
    exact .max d hiso

/-! ### The diagrams of the list are elementary tangle diagrams, with their places and signs -/

/-- The diagrams `X⁺_{k,n}` and `X⁻_{k,n}` are elementary tangle diagrams with `n` components
and exactly one crossing, over the point `(k, 1/2)` between the places `k` and `k + 1`. The
crossing of `X⁺_{k,n}` is positive exactly when the two strands that cross are directed alike,
both downwards or both upwards, and the crossing of `X⁻_{k,n}` exactly when they are directed
against each other. -/
theorem isElementaryDiagram_of_isXDiagram {pos : Bool} (h : IsXDiagram pos k n T) :
    IsElementaryDiagram T ∧ a = n ∧ T.crossings = {((k : ℝ), 1 / 2)} ∧
      (T.IsPositiveCrossing ((k : ℝ), 1 / 2) ↔
        (pos = true ↔ T.botWord[k - 1]? = T.botWord[k]?)) :=
  ⟨isElementaryDiagram_of_model (Or.inl ⟨pos, h⟩), (counts_X h).1, crossings_X h,
    isPositiveCrossing_iff h⟩

/-- The diagrams `U_{k,n}` and `V_{k,n}` are elementary tangle diagrams with `n - 1` components
and no crossing. The `k`-th component of `U_{k,n}` has its two ends at the places `k` and
`k + 1` of the upper line, directed downwards at one of them and upwards at the other, and the
lower line has the `n - 2` other places; for `V_{k,n}` the two lines are exchanged. -/
theorem isElementaryDiagram_of_isUDiagram_of_isVDiagram :
    (IsUDiagram k n T → IsElementaryDiagram T ∧ a + 1 = n ∧ T.crossings = ∅ ∧
      ∃ (l r : List Bool) (d : Bool), l.length + 1 = k ∧
        T.topWord = l ++ [d, !d] ++ r ∧ T.botWord = l ++ r) ∧
    (IsVDiagram k n T → IsElementaryDiagram T ∧ a + 1 = n ∧ T.crossings = ∅ ∧
      ∃ (l r : List Bool) (d : Bool), l.length + 1 = k ∧
        T.botWord = l ++ [!d, d] ++ r ∧ T.topWord = l ++ r) :=
  ⟨fun h => ⟨isElementaryDiagram_of_model (Or.inr (Or.inl h)), (counts_U h).1,
      crossings_U_V (Or.inl h), (counts_U h).2.2.2.2⟩,
    fun h => ⟨isElementaryDiagram_of_model (Or.inr (Or.inr h)), (counts_V h).1,
      crossings_U_V (Or.inr h), (counts_V h).2.2.2.2⟩⟩

/-- The sign of the crossing in a strip of any height: the image of a standard model of
`X⁺_{k,n}` or `X⁻_{k,n}` under a rescaling of the strip is an elementary tangle diagram with
exactly one crossing. For `X⁺_{k,n}` the crossing is positive exactly when the two strands that
cross, at the places `k` and `k + 1` of the lower line, are directed alike, and for `X⁻_{k,n}`
exactly when they are directed against each other. -/
theorem isPositiveCrossing_of_isRescaling {pos : Bool} {M : TangleB a c}
    (h : IsXDiagram pos k n M) (hr : M.IsRescaling T) :
    IsElementaryDiagram T ∧ ∃ x, T.crossings = {x} ∧
      (T.IsPositiveCrossing x ↔ (pos = true ↔ T.botWord[k - 1]? = T.botWord[k]?)) := by
  obtain ⟨f, g, hv⟩ := hr
  refine ⟨isElementaryDiagram_of_model_rescaling ⟨f, g, hv⟩ (Or.inl ⟨pos, h⟩),
    (f (k : ℝ), g (1 / 2)), ?_, ?_⟩
  · rw [hv.crossings_eq, crossings_X h, Set.image_singleton]
  · rw [hv.isPositiveCrossing_iff ((k : ℝ), 1 / 2), isPositiveCrossing_iff h,
      IsRescaling.botWord_eq ⟨f, g, hv⟩]

/-- The sign of the crossing does not depend on the shape of the diagram: a tangle whose diagram is
equivalent to a rescaled standard model of `X⁺_{k,n}` or `X⁻_{k,n}` has exactly one crossing, with
the sign of the model. -/
theorem isPositiveCrossing_of_diagramEquivalent {pos : Bool} {M M' : TangleB a c}
    (h : IsXDiagram pos k n M) (hr : M.IsRescaling M') (he : M'.DiagramEquivalent T) :
    ∃ x, T.crossings = {x} ∧
      (T.IsPositiveCrossing x ↔ (pos = true ↔ T.botWord[k - 1]? = T.botWord[k]?)) := by
  obtain ⟨-, x', hx', hp'⟩ := isPositiveCrossing_of_isRescaling h hr
  have h1 := DiagramEquivalenceSanity.encard_crossings_eq he
  rw [hx', Set.encard_singleton, eq_comm, Set.encard_eq_one] at h1
  obtain ⟨x, hx⟩ := h1
  refine ⟨x, hx, ?_⟩
  have key : ∀ {S : TangleB a c} {y : ℝ × ℝ}, S.crossings = {y} →
      (S.IsPositiveCrossing y ↔
        ((fun z : ℝ × ℝ => z.2 / S.height) '' {z | S.IsPositiveCrossing z}).Nonempty) := by
    intro S y hy
    refine ⟨fun hp => ⟨_, y, hp, rfl⟩, ?_⟩
    rintro ⟨-, z, hz, -⟩
    have hm : z ∈ S.crossings := mem_crossings_of_isPositiveCrossing hz
    rw [hy] at hm
    exact Set.mem_singleton_iff.1 hm ▸ hz
  rw [key hx, ← DiagramEquivalenceSanity.image_positive_eq he, ← key hx', hp',
    (DiagramEquivalenceSanity.words_eq he).2]

/-! ### The depths -/

/-- An elementary tangle diagram is a tangle in generic position, and it does not depend on the
depths of its points: a tangle in generic position with the same height, whose points lie over
the same points of the plane at the same parameters and with the same one of two points over a
point of the plane in front, has an equivalent diagram and is an elementary tangle diagram
too. -/
theorem diagramEquivalent_of_proj_eq {T T' : TangleB a 0} (h : IsElementaryDiagram T)
    (hT' : T'.HasGenericProjection) (hh : T'.height = T.height)
    (hp : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, proj (T'.arc i t) = proj (T.arc i t))
    (hf : ∀ i j, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (InFront (T.arc i s) (T.arc j t) ↔ InFront (T'.arc i s) (T'.arc j t))) :
    T.HasGenericProjection ∧ T.DiagramEquivalent T' ∧ IsElementaryDiagram T' := by
  obtain ⟨⟨k, n, M, M', hM, hr, he⟩, hs⟩ := h
  have hT : T.HasGenericProjection := he.hasGenericProjection.2
  have hcov : Covers (fun p => (p.1, p.2)) T T' := by
    rintro m (⟨i, s, hs, rfl⟩ | ⟨j, -, -⟩) m' (⟨i', t, ht, rfl⟩ | ⟨j', -, -⟩)
    · exact ⟨hp i s hs, hf i i' s hs t ht⟩
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
  have hmove : T.DiagramEquivalent T' :=
    DiagramEquivalent.of_move (Or.inl (isLevelMove_of_covers hT hT' hh (IsReparam.refl T') hcov))
  refine ⟨hT, hmove, ⟨k, n, M, M', hM, hr, he.trans hmove⟩, fun i hi t ht => ?_⟩
  have hx : ∀ u ∈ Set.Icc (0 : ℝ) 1, (T'.arc i u).1 = (T.arc i u).1 := fun u hu => by
    show (proj (T'.arc i u)).1 = (proj (T.arc i u)).1
    rw [hp i u hu]
  rw [hx t ht, hx 0 ⟨le_rfl, zero_le_one⟩]
  refine hs i (fun u hu => ⟨fun hc => (hi u hu).1 ?_, fun h0 => (hi u hu).2 ?_⟩) t ht
  · rw [hp i u hu, hcov.crossings_eq]
    exact ⟨_, hc, rfl⟩
  · have hd := hcov.proj_deriv_arc i hu (A := ContinuousLinearMap.id ℝ (ℝ × ℝ))
      (by exact hasFDerivAt_id _)
    have hz : ∀ S : TangleB a 0, deriv (fun s => (S.arc i s).2.2) u =
        (proj (deriv (S.arc i) u)).2 := fun S =>
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u
        (hasDerivAt_proj (((S.arc_contDiff i).differentiable (by simp) u).hasDerivAt))).deriv
    rw [hz, hd]
    rw [hz] at h0
    exact h0

/-! ### One event in a strip -/

/-- An elementary tangle diagram with as many end points on the upper line as on the lower line
has exactly one crossing: it is one of the diagrams `X^±_{k,n}`, since the diagrams `U_{k,n}` and
`V_{k,n}` have two more end points on one line than on the other. -/
theorem exists_crossings_eq_singleton_of_length_eq (h : IsElementaryDiagram T)
    (hw : T.topWord.length = T.botWord.length) : ∃ p, T.crossings = {p} := by
  obtain ⟨k, n, M, ⟨pos, hM⟩ | hM | hM, ht, hb, hx⟩ := exists_model_invariants h
  · rw [crossings_X hM, Set.encard_singleton, Set.encard_eq_one] at hx
    exact hx
  · obtain ⟨-, -, h1, h2, -⟩ := counts_U hM
    rw [← ht] at h1
    rw [← hb] at h2
    omega
  · obtain ⟨-, -, h1, h2, -⟩ := counts_V hM
    rw [← ht] at h1
    rw [← hb] at h2
    omega

/-- A tangle without a crossing that has as many end points on the upper line as on the lower
line is not an elementary tangle diagram, whatever its shape. In particular a single strand from
the upper line to the lower line whose diagram has no crossing is none, however it is bent. -/
theorem not_isElementaryDiagram_of_crossings_eq_empty
    (hw : T.topWord.length = T.botWord.length) (hx : T.crossings = ∅) :
    ¬ IsElementaryDiagram T := fun h => by
  obtain ⟨p, hp⟩ := exists_crossings_eq_singleton_of_length_eq h hw
  exact Set.singleton_ne_empty p (hp.symm.trans hx)

/-- A cup beside a cap is not an elementary tangle diagram: the strip holds a local minimum and a
local maximum of the height, two events, with two end points on each line and no crossing. -/
theorem not_isElementaryDiagram_cup_cap (d d' : Bool) (hT : IsTensor (cup d) (cap d') T) :
    T.topWord.length = 2 ∧ T.botWord.length = 2 ∧ T.crossings = ∅ ∧ ¬ IsElementaryDiagram T := by
  have ht : T.topWord.length = 2 := by
    rw [hT.topWord_eq, cup_topWord, cap_topWord]
    rfl
  have hb : T.botWord.length = 2 := by
    rw [hT.botWord_eq, cup_botWord, cap_botWord]
    rfl
  have hx : T.crossings = ∅ := by
    rw [hT.crossings_eq, (hasGenericProjection_cup d).2, (hasGenericProjection_cap d').2,
      Set.image_empty, Set.union_empty]
  exact ⟨ht, hb, hx, not_isElementaryDiagram_of_crossings_eq_empty (ht.trans hb.symm) hx⟩

/-! ### Straight strands -/

/-! ### Other shapes -/

/-- The crossing may be anywhere in the height of the strip: the crossing with the height changed
by `z ↦ z + z ^ 3` is an elementary tangle diagram in a strip of height `2`, crossing at the
height `5/8`. -/
theorem exists_isElementaryDiagram_crossing_low (pos up₀ up₁ : Bool) :
    ∃ T : TangleB 2 0, IsElementaryDiagram T ∧ T.height = 2 ∧ T.crossings = {(1, 5 / 8)} := by
  have hg : IsIncrDiffeo fun z : ℝ => z + z ^ 3 := by
    refine ⟨by fun_prop, fun z => ?_, fun y => ?_⟩
    · have hd : HasDerivAt (fun z : ℝ => z + z ^ 3) (1 + (3 : ℕ) * z ^ (3 - 1)) z :=
        (hasDerivAt_id z).add (hasDerivAt_pow 3 z)
      rw [hd.deriv]
      norm_num
      positivity
    · have hy : y ∈ Set.Icc (-|y| + (-|y|) ^ 3) (|y| + |y| ^ 3) := by
        have h0 : 0 ≤ |y| ^ 3 := by positivity
        have e : (-|y|) ^ 3 = -(|y| ^ 3) := by ring
        rw [e]
        exact ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
      obtain ⟨x, -, hx⟩ := intermediate_value_Icc (neg_le_self (abs_nonneg y))
        (f := fun z : ℝ => z + z ^ 3) (by fun_prop) hy
      exact ⟨x, hx⟩
  have hr : (crossing pos up₀ up₁).IsRescalingVia
      ((crossing pos up₀ up₁).rescale (fun x => x) (fun z => z + z ^ 3) isIncrDiffeo_id hg rfl
        (by norm_num)) (fun x => x) (fun z => z + z ^ 3) :=
    ⟨isIncrDiffeo_id, hg, rfl, rfl, by norm_num, rfl, fun _ _ => rfl, fun j => j.elim0⟩
  refine ⟨_, isElementaryDiagram_of_model_rescaling ⟨_, _, hr⟩
    (Or.inl ⟨pos, crossing_isXDiagram pos up₀ up₁⟩), ?_, ?_⟩
  · show (1 : ℝ) + 1 ^ 3 = 2
    norm_num
  · rw [hr.crossings_eq, crossings_crossing, Set.image_singleton]
    norm_num

/-- Only the combinatorics of a standard model is asked: the image of a crossing under a shear
that bends the vertical lines is an elementary tangle diagram, although its first strand is not
vertical near its ends. -/
theorem isElementaryDiagram_xShear_crossing (pos up₁ : Bool) :
    IsElementaryDiagram ((crossing pos true up₁).xShear (waveShear 2) (isXShear_waveShear le_rfl)) ∧
      (((crossing pos true up₁).xShear (waveShear 2) (isXShear_waveShear le_rfl)).arc 0 (1 / 4)).1 ≠
        (((crossing pos true up₁).xShear (waveShear 2) (isXShear_waveShear le_rfl)).arc 0 0).1 := by
  set h : IsXShear (waveShear 2) (crossing pos true up₁).width := isXShear_waveShear le_rfl
  have hg := hasGenericProjection_crossing pos true up₁
  refine ⟨⟨⟨1, 2, _, _, Or.inl ⟨pos, crossing_isXDiagram pos true up₁⟩, IsRescaling.refl _,
    diagramEquivalent_xShear hg h⟩, fun i hi => absurd ?_ (hi (1 / 2) (by norm_num)).1⟩, ?_⟩
  · rw [(covers_xShear _ h).crossings_eq, crossings_crossing]
    refine ⟨_, rfl, ?_⟩
    have key : ∀ (up : Bool) (x d e : ℝ), x + d / 2 = 1 →
        proj (Curve.directed up (Curve.crossArc x d e) (1 / 2)) = (1, 1 / 2) := by
      intro up x d e hxd
      rw [Curve.directed_half, Curve.crossArc_half]
      exact Prod.ext hxd rfl
    have harc : proj ((crossing pos true up₁).arc i (1 / 2)) = (1, 1 / 2) :=
      match i with
      | 0 => key true (1 / 2) 1 (crossSign pos) (by norm_num)
      | 1 => key up₁ (3 / 2) (-1) (-crossSign pos) (by norm_num)
    show ((waveShear 2 (1, 1 / 2), 1 / 2) : ℝ × ℝ) =
      (waveShear 2 (proj ((crossing pos true up₁).arc i (1 / 2))),
        (proj ((crossing pos true up₁).arc i (1 / 2))).2)
    rw [harc]
  · have e : ∀ t : ℝ, t ≤ 1 / 3 →
        (((crossing pos true up₁).xShear (waveShear 2) h).arc 0 t).1 = waveShear 2 (1 / 2, t) := by
      intro t ht
      show waveShear 2 (proj (Curve.crossArc (1 / 2) 1 (crossSign pos) t)) = _
      rw [Curve.crossArc_of_le _ _ _ ht]
      rfl
    have hpi : Real.pi * (1 / 2) / 2 = Real.pi / 4 := by ring
    have h1 : 0 < Real.sin (1 / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
    have h2 : 0 < Real.sin (Real.pi / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    rw [e (1 / 4) (by norm_num), e 0 (by norm_num)]
    simp only [waveShear, hpi, Real.sin_zero, mul_zero, zero_mul, add_zero]
    have h3 := mul_pos (mul_pos (show (0 : ℝ) < 1 / 2 by norm_num) h1) h2
    linarith

/-- The other strands must be straight: a straight strand beside a crossing can be bent by an
isotopy of the plane that keeps the horizontal lines, and the diagram obtained is equivalent but
is not an elementary tangle diagram. -/
theorem exists_diagramEquivalent_not_isElementaryDiagram (d pos up₀ up₁ : Bool) :
    ∃ T T' : TangleB ([d].length + 2) (0 + 0),
      IsElementaryDiagram T ∧ T.DiagramEquivalent T' ∧ ¬ IsElementaryDiagram T' := by
  have hh : (strands [d]).height = (crossing pos up₀ up₁).height := rfl
  set T := tensor (strands [d]) (crossing pos up₀ up₁) hh with hTdef
  have hten : IsTensor (strands [d]) (crossing pos up₀ up₁) T := isTensor_tensor _ _ _
  have hw : (strands [d]).width = 1 := by
    show max (1 : ℝ) ((1 : ℕ) : ℝ) = 1
    simp
  have hTw : T.width = 3 := by
    rw [hten.width_eq, hw]
    show (1 : ℝ) + 2 = 3
    norm_num
  have hT : IsElementaryDiagram T := strand_tensor_crossing_isElementaryDiagram d pos up₀ up₁ hten
  have hg : T.HasGenericProjection := hten.hasGenericProjection
    (hasGenericProjection_vertical _) (hasGenericProjection_crossing pos up₀ up₁)
  have hsh : IsXShear (waveShear 3) T.width := by
    rw [hTw]
    exact isXShear_waveShear (by norm_num)
  refine ⟨T, T.xShear (waveShear 3) hsh, hT, diagramEquivalent_xShear hg hsh, fun hel => ?_⟩
  set i : Fin ([d].length + 2) := Fin.castAdd 2 (⟨0, Nat.one_pos⟩ : Fin [d].length) with hi
  have harc : T.arc i = Curve.strand (1 / 2) 1 d := by
    rw [hTdef, hi, tensor_arc_castAdd]
    show Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 d = _
    norm_num
  have hx : T.crossings = {(2, 1 / 2)} := by
    rw [hten.crossings_eq, crossings_strands, crossings_crossing, Set.empty_union,
      Set.image_singleton, hw]
    norm_num
  have hfst : ∀ t, (T.arc i t).1 = 1 / 2 := fun t => by
    rw [harc]
    rfl
  have hv := hel.2 i (fun t ht => ⟨?_, ?_⟩)
  · obtain ⟨t, ht, hz⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1, (T.arc i t).2.2 = 0 := by
      rw [harc]
      cases d
      · exact ⟨0, by norm_num, by rw [Curve.strand_zero]; rfl⟩
      · exact ⟨1, by norm_num, by rw [Curve.strand_one]; rfl⟩
    obtain ⟨s, hs, hz'⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1, (T.arc i t).2.2 = 1 := by
      rw [harc]
      cases d
      · exact ⟨1, by norm_num, by rw [Curve.strand_one]; rfl⟩
      · exact ⟨0, by norm_num, by rw [Curve.strand_zero]; rfl⟩
    have h1 := (hv s hs).trans (hv t ht).symm
    change waveShear 3 ((T.arc i s).1, (T.arc i s).2.2) =
      waveShear 3 ((T.arc i t).1, (T.arc i t).2.2) at h1
    rw [hfst, hfst, hz, hz'] at h1
    have hpi : Real.pi * (1 / 2) / 3 = Real.pi / 6 := by ring
    simp only [waveShear, hpi, Real.sin_zero, Real.sin_pi_div_six, mul_zero, zero_mul,
      add_zero] at h1
    have h2 : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
    linarith
  · rw [(covers_xShear T hsh).crossings_eq, hx, Set.image_singleton, Set.mem_singleton_iff]
    intro e
    change ((waveShear 3 ((T.arc i t).1, (T.arc i t).2.2), (T.arc i t).2.2) : ℝ × ℝ) = _ at e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    simp only at e1 e2
    rw [hfst, e2] at e1
    have := ((isXShear_waveShear (w := 3) (by norm_num)).isIncrDiffeo _).strictMono.injective e1
    norm_num at this
  · show deriv (fun s => (T.arc i s).2.2) t ≠ 0
    rw [harc]
    have hd := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t
      (Curve.hasDerivAt_strand (1 / 2) 1 d t)
    rw [show deriv (fun s => (Curve.strand (1 / 2) 1 d s).2.2) t = _ from hd.deriv]
    cases d <;> simp

end TangleB.ElementaryDiagramSanity
