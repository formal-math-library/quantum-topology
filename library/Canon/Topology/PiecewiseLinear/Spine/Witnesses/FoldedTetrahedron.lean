/-
A special spine with one vertex.
-/
import Canon.Models.DoubledTetrahedronLink
import Canon.Topology.PiecewiseLinear.Spine.Witnesses.GluedSpine
import Canon.Topology.PiecewiseLinear.Spine.Witnesses.TorusWithDiscs

/-!
# A special spine with one vertex

One tetrahedron, folded along two opposite edges, is a 3-sphere, and its dual spine is a torus with
two discs.

This file contains lemmas and auxiliary definitions.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex TetrahedralGluing

namespace SpineModels

/-- The point of a triangle given by two weights at most one: the weights `0, b` and `b, 0` give one
point, and a weight one a point of the boundary. -/
def foldPair (a b : ℝ) : Fin 3 → ℝ :=
  ![min b (max 0 (2 * a - b)), max 0 (a - b) + max 0 (b - 2 * a), 2 * min a (max 0 (b - a))] +
    fun _ => (1 - max a b) / 3

theorem foldPair_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (b ≤ a → foldPair a b = ![b + (1 - a) / 3, a - b + (1 - a) / 3, (1 - a) / 3]) ∧
    (a ≤ b → b ≤ 2 * a →
      foldPair a b = ![2 * a - b + (1 - b) / 3, (1 - b) / 3, 2 * (b - a) + (1 - b) / 3]) ∧
    (2 * a ≤ b → foldPair a b = ![(1 - b) / 3, b - 2 * a + (1 - b) / 3, 2 * a + (1 - b) / 3]) := by
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
  · rw [foldPair, max_eq_left h, max_eq_right (by linarith : (0 : ℝ) ≤ 2 * a - b),
      min_eq_left (by linarith), max_eq_right (by linarith : (0 : ℝ) ≤ a - b),
      max_eq_left (by linarith), max_eq_left (by linarith), min_eq_right ha]
    funext i
    fin_cases i <;> simp
  · rw [foldPair, max_eq_right h, max_eq_right (by linarith : (0 : ℝ) ≤ 2 * a - b),
      min_eq_right (by linarith), max_eq_left (by linarith : a - b ≤ 0),
      max_eq_left (by linarith), max_eq_right (by linarith), min_eq_right (by linarith)]
    funext i
    fin_cases i <;> simp
  · rw [foldPair, max_eq_right (by linarith : a ≤ b), max_eq_left (by linarith : 2 * a - b ≤ 0),
      min_eq_right hb, max_eq_left (by linarith : a - b ≤ 0), max_eq_right (by linarith),
      max_eq_right (by linarith), min_eq_left (by linarith)]
    funext i
    fin_cases i <;> simp

theorem continuous_foldPair : Continuous fun p : ℝ × ℝ => foldPair p.1 p.2 := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [foldPair] <;> fun_prop

/-- The three sectors. -/
theorem foldPair_cases {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b ≤ a ∧ foldPair a b = ![b + (1 - a) / 3, a - b + (1 - a) / 3, (1 - a) / 3] ∨
    a ≤ b ∧ b ≤ 2 * a ∧
      foldPair a b = ![2 * a - b + (1 - b) / 3, (1 - b) / 3, 2 * (b - a) + (1 - b) / 3] ∨
    2 * a ≤ b ∧ foldPair a b = ![(1 - b) / 3, b - 2 * a + (1 - b) / 3, 2 * a + (1 - b) / 3] := by
  obtain ⟨h₁, h₂, h₃⟩ := foldPair_eq ha hb
  rcases le_total b a with h | h
  · exact .inl ⟨h, h₁ h⟩
  · rcases le_total b (2 * a) with h' | h'
    exacts [.inr (.inl ⟨h, h', h₂ h h'⟩), .inr (.inr ⟨h', h₃ h'⟩)]

theorem foldPair_injective {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (h : foldPair a b = foldPair a' b') :
    a = a' ∧ b = b' ∨ a = b' ∧ b = a' ∧ (a = 0 ∨ b = 0) := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  rcases foldPair_cases ha hb with ⟨i, e⟩ | ⟨i, j, e⟩ | ⟨i, e⟩ <;>
    rcases foldPair_cases ha' hb' with ⟨i', e'⟩ | ⟨i', j', e'⟩ | ⟨i', e'⟩ <;>
    simp only [e, e', Matrix.cons_val] at h0 h1 h2 <;>
    first
    | exact .inl ⟨by linarith, by linarith⟩
    | exact .inr ⟨by linarith, by linarith, .inl (by linarith)⟩
    | exact .inr ⟨by linarith, by linarith, .inr (by linarith)⟩

theorem foldPair_mem {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ 1) (hb' : b ≤ 1) :
    foldPair a b ∈ stdSimplex ℝ (Fin 3) ∧ ((∃ i, foldPair a b i = 0) ↔ a = 1 ∨ b = 1) ∧
      (foldPair a b 1 = 0 ∧ foldPair a b 2 = 0 ↔ a = 1 ∧ b = 1) := by
  have key : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x + y + z = 1 →
      (x = 0 ∨ y = 0 ∨ z = 0 → a = 1 ∨ b = 1) → (a = 1 ∨ b = 1 → x = 0 ∨ y = 0 ∨ z = 0) →
      (y = 0 → z = 0 → a = 1 ∧ b = 1) → (a = 1 → b = 1 → y = 0 ∧ z = 0) →
      foldPair a b = ![x, y, z] →
      foldPair a b ∈ stdSimplex ℝ (Fin 3) ∧ ((∃ i, foldPair a b i = 0) ↔ a = 1 ∨ b = 1) ∧
        (foldPair a b 1 = 0 ∧ foldPair a b 2 = 0 ↔ a = 1 ∧ b = 1) := by
    intro x y z hx hy hz hs h₁ h₂ h₃ h₄ e
    rw [e]
    refine ⟨⟨fun i => ?_, by simpa [Fin.sum_univ_three] using hs⟩, ?_, fun h => h₃ h.1 h.2,
      fun h => h₄ h.1 h.2⟩
    · fin_cases i
      exacts [hx, hy, hz]
    · simpa [Fin.exists_fin_succ] using ⟨h₁, h₂⟩
  rcases foldPair_cases ha hb with ⟨i, e⟩ | ⟨i, j, e⟩ | ⟨i, e⟩ <;>
    refine key _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e
  all_goals first
  | linarith
  | exact fun h h' => ⟨by linarith, by linarith⟩
  | rintro (h | h | h) <;> first | exact .inl (by linarith) | exact .inr (by linarith)
  | rintro (h | h) <;> first
    | exact .inl (by linarith)
    | exact .inr (.inl (by linarith))
    | exact .inr (.inr (by linarith))

theorem exists_foldPair {r : Fin 3 → ℝ} (hr : r ∈ stdSimplex ℝ (Fin 3)) :
    ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ a ≤ 1 ∧ b ≤ 1 ∧ foldPair a b = r := by
  obtain ⟨h, hs⟩ := hr
  rw [Fin.sum_univ_three] at hs
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have hext : ∀ x y z : ℝ, x = r 0 → y = r 1 → z = r 2 → ![x, y, z] = r := by
    rintro _ _ _ rfl rfl rfl
    funext i
    fin_cases i <;> rfl
  rcases le_total (r 0) (r 1) with h01 | h01 <;> rcases le_total (r 1) (r 2) with h12 | h12 <;>
    rcases le_total (r 0) (r 2) with h02 | h02
  all_goals first
  | refine ⟨(r 2 - r 0) / 2, 1 - 3 * r 0, by linarith, by linarith, by linarith, by linarith, ?_⟩
    rw [(foldPair_eq (by linarith) (by linarith)).2.2 (by linarith)]
    exact hext _ _ _ (by linarith) (by linarith) (by linarith)
  | refine ⟨1 - 3 * r 1 - (r 2 - r 1) / 2, 1 - 3 * r 1, by linarith, by linarith, by linarith,
      by linarith, ?_⟩
    rw [(foldPair_eq (by linarith) (by linarith)).2.1 (by linarith) (by linarith)]
    exact hext _ _ _ (by linarith) (by linarith) (by linarith)
  | refine ⟨1 - 3 * r 2, r 0 - r 2, by linarith, by linarith, by linarith, by linarith, ?_⟩
    rw [(foldPair_eq (by linarith) (by linarith)).1 (by linarith)]
    exact hext _ _ _ (by linarith) (by linarith) (by linarith)

/-- The largest weight. -/
def topWeight (y : Fin 4 → ℝ) : ℝ := max (max (y 0) (y 1)) (max (y 2) (y 3))

theorem le_topWeight (y : Fin 4 → ℝ) (i : Fin 4) : y i ≤ topWeight y := by
  fin_cases i <;> simp [topWeight]

theorem exists_topWeight (y : Fin 4 → ℝ) : ∃ i, y i = topWeight y := by
  rcases max_choice (max (y 0) (y 1)) (max (y 2) (y 3)) with h | h
  · rcases max_choice (y 0) (y 1) with h' | h'
    exacts [⟨0, (h.trans h').symm⟩, ⟨1, (h.trans h').symm⟩]
  · rcases max_choice (y 2) (y 3) with h' | h'
    exacts [⟨2, (h.trans h').symm⟩, ⟨3, (h.trans h').symm⟩]

theorem topWeight_pos (y : stdSimplex ℝ (Fin 4)) : 0 < topWeight y := by
  by_contra hn
  have := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) => (le_topWeight y k).trans (not_lt.1 hn)
  exact absurd (y.2.2.symm.le.trans this) (by norm_num)

/-- The pair of points of two triangles given by a point of the tetrahedron. -/
def foldMap (p : Σ _ : Fin 1, stdSimplex ℝ (Fin 4)) : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (foldPair (p.2 0 / topWeight p.2) (p.2 1 / topWeight p.2),
    foldPair (p.2 2 / topWeight p.2) (p.2 3 / topWeight p.2))

theorem continuous_foldMap : Continuous foldMap := continuous_sigma fun t => by
  have hc : ∀ i, Continuous fun y : stdSimplex ℝ (Fin 4) => y i / topWeight y := fun i => by
    have h : ∀ i, Continuous fun y : stdSimplex ℝ (Fin 4) => y i := fun i =>
      (continuous_apply i).comp continuous_subtype_val
    exact (h i).div (((h 0).max (h 1)).max ((h 2).max (h 3))) fun y => (topWeight_pos y).ne'
  exact (continuous_foldPair.comp ((hc 0).prodMk (hc 1))).prodMk
    (continuous_foldPair.comp ((hc 2).prodMk (hc 3)))

theorem foldPair_zero {b : ℝ} (hb : 0 ≤ b) : foldPair 0 b = foldPair b 0 := by
  rw [(foldPair_eq le_rfl hb).2.2 (by linarith), (foldPair_eq hb le_rfl).1 hb]
  funext i
  fin_cases i <;> simp

theorem foldMap_eq_of_glued {p q : Σ _ : Fin 1, stdSimplex ℝ (Fin 4)} (h : foldGluing.Glued p q) :
    foldMap p = foldMap q := by
  obtain ⟨t, x⟩ := p
  obtain ⟨t', y⟩ := q
  obtain ⟨a, ha, -, hc⟩ := h
  have e0 := hc 0
  have e1 := hc 1
  have e2 := hc 2
  have e3 := hc 3
  have hx : ∀ i, 0 ≤ x i / topWeight x := fun i => div_nonneg (x.2.1 i) (topWeight_pos x).le
  have ht : topWeight y = topWeight x := by
    fin_cases a <;> simp [foldGluing, Equiv.swap_apply_def] at e0 e1 e2 e3 <;>
      simp [topWeight, e0, e1, e2, e3, max_comm]
  fin_cases a <;> simp [foldGluing, Equiv.swap_apply_def] at ha e0 e1 e2 e3 <;>
    simp [foldMap, ht, e0, e1, e2, e3, ha, foldPair_zero (hx _)]

theorem mk_eq_of_swap {x y : stdSimplex ℝ (Fin 4)} :
    ((x 0 = 0 ∨ x 1 = 0) → (∀ c, y (Equiv.swap 0 1 c) = x c) →
      Quot.mk foldGluing.Glued ⟨0, x⟩ = Quot.mk foldGluing.Glued ⟨0, y⟩) ∧
    ((x 2 = 0 ∨ x 3 = 0) → (∀ c, y (Equiv.swap 2 3 c) = x c) →
      Quot.mk foldGluing.Glued ⟨0, x⟩ = Quot.mk foldGluing.Glued ⟨0, y⟩) :=
  ⟨fun h hc => h.elim (fun h => Quot.sound ⟨0, h, rfl, hc⟩) fun h => Quot.sound ⟨1, h, rfl, hc⟩,
    fun h hc => h.elim (fun h => Quot.sound ⟨2, h, rfl, hc⟩) fun h => Quot.sound ⟨3, h, rfl, hc⟩⟩

theorem mk_eq_of_foldMap_eq {p q : Σ _ : Fin 1, stdSimplex ℝ (Fin 4)} (h : foldMap p = foldMap q) :
    Quot.mk foldGluing.Glued p = Quot.mk foldGluing.Glued q := by
  obtain ⟨t, x⟩ := p
  obtain ⟨t', y⟩ := q
  obtain rfl := Subsingleton.elim t 0
  obtain rfl := Subsingleton.elim t' 0
  have hx : ∀ i, 0 ≤ x i / topWeight x := fun i => div_nonneg (x.2.1 i) (topWeight_pos x).le
  have hy : ∀ i, 0 ≤ y i / topWeight y := fun i => div_nonneg (y.2.1 i) (topWeight_pos y).le
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  have h₁ := foldPair_injective (hx 0) (hx 1) (hy 0) (hy 1) h₁
  have h₂ := foldPair_injective (hx 2) (hx 3) (hy 2) (hy 3) h₂
  have ht : topWeight x = topWeight y := by
    have hs : ∀ y : stdSimplex ℝ (Fin 4), 1 / topWeight y =
        y 0 / topWeight y + y 1 / topWeight y + y 2 / topWeight y + y 3 / topWeight y := fun y => by
      rw [← add_div, ← add_div, ← add_div]
      exact congrArg (· / _) (y.2.2.symm.trans (Fin.sum_univ_four _))
    have : 1 / topWeight x = 1 / topWeight y := by
      rw [hs, hs]
      rcases h₁ with ⟨e, e'⟩ | ⟨e, e', -⟩ <;> rcases h₂ with ⟨e'', e3⟩ | ⟨e'', e3, -⟩ <;> linarith
    simpa using this
  rw [ht] at h₁ h₂
  have hne := (topWeight_pos y).ne'
  simp only [div_left_inj' hne, div_eq_zero_iff, hne, or_false] at h₁ h₂
  have hext : ∀ {x y : Fin 4 → ℝ}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x 3 = y 3 → ∀ i, x i = y i :=
    fun e0 e1 e2 e3 i => by fin_cases i <;> assumption
  rcases h₁ with ⟨e0, e1⟩ | ⟨e0, e1, hz⟩ <;> rcases h₂ with ⟨e2, e3⟩ | ⟨e2, e3, hz'⟩
  · rw [show x = y from Subtype.ext (funext (hext e0 e1 e2 e3))]
  · exact mk_eq_of_swap.2 hz'
      (hext (x := fun c => y (Equiv.swap 2 3 c)) e0.symm e1.symm e2.symm e3.symm)
  · exact mk_eq_of_swap.1 hz
      (hext (x := fun c => y (Equiv.swap 0 1 c)) e0.symm e1.symm e2.symm e3.symm)
  · let z : stdSimplex ℝ (Fin 4) := ⟨fun c => x (Equiv.swap 0 1 c), fun c => x.2.1 _,
      (Equiv.sum_comp (Equiv.swap 0 1) fun c => x c).trans x.2.2⟩
    exact ((mk_eq_of_swap (y := z)).1 hz fun c => congrArg x (Equiv.swap_apply_self 0 1 c)).trans
      (mk_eq_of_swap.2 hz'
        (hext (x := fun c => y (Equiv.swap 2 3 c)) e1.symm e0.symm e2.symm e3.symm))

theorem range_margins :
    range (fun x : oneSpine.space => margins (nine x)) = foldMap '' {p | IsSpinePoint p.2} := by
  have hsum : ∀ x : Fin 17 → ℝ, (∀ i : Fin 17, 9 ≤ (i : ℕ) → x i = 0) →
      ∑ i, nine x i = ∑ i, x i := fun x hx =>
    ((Fin.sum_univ_add (a := 9) (b := 8) x).trans (add_eq_left.2 (Finset.sum_eq_zero fun i _ =>
      hx _ (Nat.le_add_right 9 i)))).symm
  ext ⟨r, s⟩
  constructor
  · rintro ⟨⟨x, hx⟩, e⟩
    obtain ⟨h0, h1, h9, hz⟩ := mem_oneSpine_iff.1 hx
    have := margins_mem (m := nine x) (fun i => h0 _) ((hsum x h9).trans h1) hz
    rw [show margins (nine x) = (r, s) from e] at this
    obtain ⟨hr, hs, h⟩ := this
    obtain ⟨a, b, ha, hb, ha1, hb1, rfl⟩ := exists_foldPair hr
    obtain ⟨c, d, hc, hd, hc1, hd1, rfl⟩ := exists_foldPair hs
    simp only [(foldPair_mem ha hb ha1 hb1).2, (foldPair_mem hc hd hc1 hd1).2] at h
    have hu : ∀ i, 0 ≤ ![a, b, c, d] i ∧ ![a, b, c, d] i ≤ 1 := fun i => by
      fin_cases i
      exacts [⟨ha, ha1⟩, ⟨hb, hb1⟩, ⟨hc, hc1⟩, ⟨hd, hd1⟩]
    obtain ⟨i, j, hij, hi, hj⟩ : ∃ i j, i ≠ j ∧ ![a, b, c, d] i = 1 ∧ ![a, b, c, d] j = 1 := by
      rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h | h, h' | h'⟩
      exacts [⟨0, 1, by decide, h, h'⟩, ⟨2, 3, by decide, h, h'⟩, ⟨0, 2, by decide, h, h'⟩,
        ⟨0, 3, by decide, h, h'⟩, ⟨1, 2, by decide, h, h'⟩, ⟨1, 3, by decide, h, h'⟩]
    generalize hv : ![a, b, c, d] = u at hu hi hj
    have hpos : 0 < ∑ k, u k :=
      Finset.sum_pos' (fun k _ => (hu k).1) ⟨i, Finset.mem_univ i, hi ▸ one_pos⟩
    let y : stdSimplex ℝ (Fin 4) := ⟨fun k => u k / ∑ k, u k, fun k => div_nonneg (hu k).1 hpos.le,
      by rw [← Finset.sum_div, div_self hpos.ne']⟩
    have hle : ∀ k, y k ≤ y i := fun k => div_le_div_of_nonneg_right ((hu k).2.trans hi.ge) hpos.le
    have htop : topWeight y = 1 / ∑ k, u k := by
      obtain ⟨k, hk⟩ := exists_topWeight y
      exact ((hk ▸ hle k : topWeight y ≤ y i).antisymm (le_topWeight y i)).trans
        (congrArg (· / _) hi)
    have hdiv : ∀ k, y k / topWeight y = u k := fun k => by
      rw [htop]
      exact (div_div_div_cancel_right₀ hpos.ne' _ _).trans (div_one _)
    refine ⟨⟨0, y⟩, ⟨i, j, hij, congrArg (· / _) (hi.trans hj.symm), hle⟩, ?_⟩
    simp only [foldMap, hdiv, ← hv]
    rfl
  · rintro ⟨⟨t, y⟩, ⟨i, j, hij, he, hle⟩, e⟩
    have htop : topWeight y = y i := by
      obtain ⟨k, hk⟩ := exists_topWeight y
      exact (hk ▸ hle k : topWeight y ≤ y i).antisymm (le_topWeight y i)
    have hpos := topWeight_pos y
    have h0 : ∀ k, 0 ≤ y k / topWeight y := fun k => div_nonneg (y.2.1 k) hpos.le
    have h1 : ∀ k, y k / topWeight y ≤ 1 := fun k => (div_le_one hpos).2 (le_topWeight y k)
    have hi : y i / topWeight y = 1 := by rw [← htop, div_self hpos.ne']
    have hj : y j / topWeight y = 1 := by rw [← he, hi]
    obtain ⟨hr, hr', hr''⟩ := foldPair_mem (h0 0) (h0 1) (h1 0) (h1 1)
    obtain ⟨hs, hs', hs''⟩ := foldPair_mem (h0 2) (h0 3) (h1 2) (h1 3)
    obtain ⟨m, hm, hz, hms⟩ := exists_margins hr hs (by
      rw [hr', hr'', hs', hs'']
      clear htop hr hr' hr'' hs hs' hs'' e he
      revert hi hj hij
      fin_cases i <;> fin_cases j <;> simp +contextual)
    let x : Fin 17 → ℝ := fun k => if h : (k : ℕ) < 9 then m ⟨k, h⟩ else 0
    have hx : nine x = m := funext fun k => dif_pos k.2
    have h9 : ∀ k : Fin 17, 9 ≤ (k : ℕ) → x k = 0 := fun k hk => dif_neg (not_lt.2 hk)
    refine ⟨⟨x, mem_oneSpine_iff.2 ⟨fun k => ?_, ?_, h9, hx.symm ▸ hz⟩⟩,
      (congrArg margins hx).trans (hms.trans e)⟩
    · obtain hk | hk := lt_or_ge (k : ℕ) 9
      exacts [(hm ⟨k, hk⟩).trans_eq (congrFun hx ⟨k, hk⟩).symm, (h9 k hk).ge]
    · rw [← hsum x h9, hx, ← sum_margins, hms]
      exact hr.2

/-- **The torus with two discs is special** and has one vertex. -/
theorem isSpecialPolyhedron_oneSpine :
    IsSpecialPolyhedron oneSpine.space ∧ (spineVertices oneSpine.space).ncard = 1 := by
  have : CompactSpace oneSpine.space := isCompact_iff_compactSpace.1
    (isCompact_space_of_finite_faces (finite_faces_realise _))
  have hc : Continuous fun x : oneSpine.space => margins (nine x) := by
    have h : ∀ i, Continuous fun x : oneSpine.space => nine x i := fun i =>
      (continuous_apply _).comp continuous_subtype_val
    refine .prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_) <;> fin_cases i <;>
      exact ((h _).add (h _)).add (h _)
  have hinj : Function.Injective fun x : oneSpine.space => margins (nine x) := fun x y h => by
    obtain ⟨h0, -, h9, hz⟩ := mem_oneSpine_iff.1 x.2
    obtain ⟨h0', -, h9', hz'⟩ := mem_oneSpine_iff.1 y.2
    have := margins_injective (fun i => h0 _) hz (fun i => h0' _) hz' h
    refine Subtype.ext (funext fun i => ?_)
    obtain hi | hi := lt_or_ge (i : ℕ) 9
    exacts [congrFun this ⟨i, hi⟩, (h9 i hi).trans (h9' i hi).symm]
  obtain ⟨e⟩ := foldGluing.nonempty_homeomorph_spineSet hc hinj continuous_foldMap
    (fun _ _ => foldMap_eq_of_glued) (fun _ _ => mk_eq_of_foldMap_eq) range_margins
  simpa using foldGluing.isSpecialPolyhedron_of_homeomorph e

end SpineModels

end
