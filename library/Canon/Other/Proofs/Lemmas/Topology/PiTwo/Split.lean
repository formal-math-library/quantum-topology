import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Cutting a square map along lines and graphs

A loop of loops which is constant on the graph of a function of one coordinate is the product of
its parts on the two sides. Hence one which is constant on the lines of a grid is the product of
the cells, and a cell constant on its diagonal is the product of two triangles, each of which is
given by a map of the standard triangle constant on the edges.

## Main definitions

* `Canon.PiTwo.IsTriangleMap`: maps of the triangle constant on the edges.
* `Canon.PiTwo.IsTriangleMap.triangleClass`: the class of such a map.
* `Canon.PiTwo.band`: the part of a square map between two consecutive lines.

## Main results

* `Canon.PiTwo.mk_eq_prod_bands`: the product over the bands of a grid.
* `Canon.PiTwo.mk_eq_mul_of_diagonal`: a cell is the product of its two triangles.
-/

open Set unitInterval
open scoped Topology Topology.Homotopy

namespace Canon.PiTwo

variable {X : Type*} [TopologicalSpace X] {x₀ : X}

/-- The class of a square map in the second homotopy group. -/
abbrev piClass (F : Ω^ (Fin 2) X x₀) : π_ 2 X x₀ :=
  Quotient.mk _ F

/-- A square map which is constant on the graph of a function of the other coordinate is the
product of its parts on the two sides. -/
theorem mk_eq_mul_of_split {F G₀ G₁ : Ω^ (Fin 2) X x₀} (i : Fin 2) {c : (Fin 2 → I) → ℝ}
    (hc : Continuous c) (hci : ∀ y z, c (Function.update y i z) = c y)
    (h₀ : ∀ y, (y i : ℝ) ≤ c y → G₀ y = F y) (h₀' : ∀ y, c y ≤ y i → G₀ y = x₀)
    (h₁ : ∀ y, c y ≤ y i → G₁ y = F y) (h₁' : ∀ y, (y i : ℝ) ≤ c y → G₁ y = x₀) :
    piClass F = piClass G₀ * piClass G₁ := by
  rw [mul_comm]
  refine Eq.trans ?_ (HomotopyGroup.mul_spec (i := i)).symm
  refine Quotient.sound ?_
  have hend : ∀ (G : Ω^ (Fin 2) X x₀) (y : Fin 2 → I) (r : ℝ), r ≤ 0 ∨ 1 ≤ r →
      G (Function.update y i (projIcc 0 1 zero_le_one r)) = x₀ := fun G y r hr ↦ by
    refine GenLoop.boundary G _ ⟨i, ?_⟩
    rw [Function.update_self]
    exact hr.imp (projIcc_of_le_left _) (projIcc_of_right_le _)
  have hin : ∀ (r : ℝ), 0 < r → r < 1 → (projIcc 0 1 zero_le_one r : ℝ) = r := fun r h₀ h₁ ↦ by
    rw [projIcc_of_mem _ ⟨h₀.le, h₁.le⟩]
  have hlow : ∀ y r, c y ≤ r → G₀ (Function.update y i (projIcc 0 1 zero_le_one r)) = x₀ :=
    fun y r hr ↦ by
      by_cases h : r ≤ 0 ∨ 1 ≤ r
      · exact hend _ y r h
      · obtain ⟨hr₀, hr₁⟩ := not_or.1 h
        refine h₀' _ ?_
        rw [hci, Function.update_self, hin r (not_le.1 hr₀) (not_le.1 hr₁)]
        exact hr
  have hhigh : ∀ y r, r ≤ c y → G₁ (Function.update y i (projIcc 0 1 zero_le_one r)) = x₀ :=
    fun y r hr ↦ by
      by_cases h : r ≤ 0 ∨ 1 ≤ r
      · exact hend _ y r h
      · obtain ⟨hr₀, hr₁⟩ := not_or.1 h
        refine h₁' _ ?_
        rw [hci, Function.update_self, hin r (not_le.1 hr₀) (not_le.1 hr₁)]
        exact hr
  let f : I × (Fin 2 → I) → X := fun p ↦ if (1 + (p.1 : ℝ)) * p.2 i ≤ c p.2
    then G₀ (Function.update p.2 i (projIcc 0 1 zero_le_one ((1 + (p.1 : ℝ)) * p.2 i)))
    else G₁ (Function.update p.2 i (projIcc 0 1 zero_le_one ((1 + (p.1 : ℝ)) * p.2 i - p.1)))
  have hf : Continuous f := by
    refine continuous_if_le (by fun_prop) (hc.comp continuous_snd) ?_ ?_ fun p hp ↦ ?_
    · exact (G₀.1.continuous.comp (continuous_snd.update i
        (continuous_projIcc.comp (by fun_prop)))).continuousOn
    · exact (G₁.1.continuous.comp (continuous_snd.update i
        (continuous_projIcc.comp (by fun_prop)))).continuousOn
    · rw [hlow _ _ hp.ge, hhigh _ _ (by linarith [p.1.2.1])]
  refine ⟨⟨⟨⟨f, hf⟩, fun y ↦ ?_, fun y ↦ ?_⟩, fun t y hy ↦ ?_⟩⟩
  · show f (0, y) = F y
    simp only [f, Icc.coe_zero, add_zero, one_mul, sub_zero, projIcc_val, Function.update_eq_self]
    split_ifs with h
    · exact h₀ y h
    · exact h₁ y (not_le.1 h).le
  · show f (1, y) = GenLoop.transAt i G₀ G₁ y
    rw [GenLoop.transAt, GenLoop.coe_copy]
    simp only [f, Icc.coe_one]
    rw [show (1 + 1 : ℝ) * y i = 2 * y i by ring]
    split_ifs with h h' h'
    · rfl
    · rw [hend _ y _ (Or.inr (by linarith [not_le.1 h'])), hhigh _ _ (by linarith)]
    · rw [hend _ y _ (Or.inl (by linarith)), hlow _ _ (not_le.1 h).le]
    · rfl
  · show f (t, y) = F y
    rw [GenLoop.boundary F y hy]
    obtain ⟨j, hj⟩ := hy
    by_cases hji : j = i
    · subst hji
      simp only [f]
      rcases hj with hj | hj <;> simp only [hj, Icc.coe_zero, Icc.coe_one, mul_zero, mul_one] <;>
        split_ifs <;> refine hend _ y _ ?_
      · exact Or.inl le_rfl
      · exact Or.inl (by linarith [t.2.1])
      · exact Or.inr (by linarith [t.2.1])
      · exact Or.inr (by linarith)
    · simp only [f]
      split_ifs <;> refine GenLoop.boundary _ _ ⟨j, ?_⟩ <;> rwa [Function.update_of_ne hji]

variable {n : ℕ}

/-- The line of the grid below a coordinate and the one above it, clamped. -/
noncomputable def clampLine (n a b : ℕ) (r : I) : I :=
  projIcc 0 1 zero_le_one (max ((a : ℝ) / n) (min ((b : ℝ) / n) r))

/-- The part of a square map between the lines `a` and `b` of the direction `i`. -/
noncomputable def band (F : Ω^ (Fin 2) X x₀) (n : ℕ) (i : Fin 2)
    (hF : ∀ y, ∀ e : ℕ, e ≤ n → (y i : ℝ) = e / n → F y = x₀) (a b : ℕ) (hab : a ≤ b)
    (hbn : b ≤ n) : Ω^ (Fin 2) X x₀ :=
  ⟨⟨fun y ↦ F (Function.update y i (clampLine n a b (y i))),
    F.1.continuous.comp (continuous_id.update i (continuous_projIcc.comp
      (continuous_const.max (continuous_const.min
        (continuous_subtype_val.comp (continuous_apply i))))))⟩, by
    rintro y ⟨j, hj⟩
    rcases eq_or_ne j i with rfl | hji
    · have ha₀ : (0 : ℝ) ≤ (a : ℝ) / n := by positivity
      have hb₁ : (b : ℝ) / n ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.2 hbn) (Nat.cast_nonneg n)
      have hab' : (a : ℝ) / n ≤ (b : ℝ) / n :=
        div_le_div_of_nonneg_right (Nat.cast_le.2 hab) (Nat.cast_nonneg n)
      have key : ∀ e : ℕ, e ≤ n → (clampLine n a b (y j) : ℝ) = e / n →
          F (Function.update y j (clampLine n a b (y j))) = x₀ := fun e he h ↦
        hF _ e he (by rw [Function.update_self]; exact h)
      rcases hj with hj | hj
      · refine key a (hab.trans hbn) ?_
        rw [clampLine, hj, Icc.coe_zero, max_eq_left (min_le_of_right_le ha₀), projIcc_of_mem _
          ⟨ha₀, hab'.trans hb₁⟩]
      · refine key b hbn ?_
        rw [clampLine, hj, Icc.coe_one, min_eq_left hb₁, max_eq_right hab', projIcc_of_mem _
          ⟨ha₀.trans hab', hb₁⟩]
    · exact GenLoop.boundary F _ ⟨j, by rwa [Function.update_of_ne hji]⟩⟩

variable {F : Ω^ (Fin 2) X x₀} {i : Fin 2}
  {hF : ∀ y, ∀ e : ℕ, e ≤ n → (y i : ℝ) = e / n → F y = x₀}

/-- The bands of a square map. -/
theorem band_apply {a b : ℕ} {hab : a ≤ b} {hbn : b ≤ n} (y : Fin 2 → I) :
    band F n i hF a b hab hbn y = F (Function.update y i (clampLine n a b (y i))) :=
  rfl

/-- A band is constant where the original map is, on lines of the other direction. -/
theorem band_eq_of_line {a b : ℕ} {hab : a ≤ b} {hbn : b ≤ n} {j : Fin 2} (hji : j ≠ i)
    (hj : ∀ y, ∀ e : ℕ, e ≤ n → (y j : ℝ) = e / n → F y = x₀) (y : Fin 2 → I) (e : ℕ) (he : e ≤ n)
    (h : (y j : ℝ) = e / n) : band F n i hF a b hab hbn y = x₀ :=
  hj _ e he (by rwa [Function.update_of_ne hji])

/-- A square map constant on the lines of the direction `i` is the product of its bands. -/
theorem mk_eq_prod_bands (hn : 0 < n) :
    piClass F =
      ∏ a : Fin n, piClass (band F n i hF a (a + 1) a.1.le_succ a.2) := by
  have key : ∀ b (hb : b ≤ n), piClass (band F n i hF 0 b b.zero_le hb) =
      ∏ a : Fin b, piClass (band F n i hF a (a + 1) a.1.le_succ (a.2.trans_le hb)) := by
    intro b
    induction b with
    | zero =>
      intro hb
      rw [Finset.univ_eq_empty, Finset.prod_empty, HomotopyGroup.one_def]
      refine congrArg (Quotient.mk _) (GenLoop.ext _ _ fun y ↦ hF _ 0 hb ?_)
      rw [Function.update_self, clampLine, Nat.cast_zero, zero_div, min_eq_left (y i).2.1,
        max_self, projIcc_left]
    | succ b ih =>
      intro hb
      rw [Fin.prod_univ_castSucc]
      have hsplit : piClass (band F n i hF 0 (b + 1) (b + 1).zero_le hb) =
          piClass (band F n i hF 0 b b.zero_le (b.le_succ.trans hb)) *
            piClass (band F n i hF b (b + 1) b.le_succ hb) := by
        have h₀ : (0 : ℝ) ≤ (b : ℝ) / n := by positivity
        have h₁ : ((b + 1 : ℕ) : ℝ) / n ≤ 1 :=
          div_le_one_of_le₀ (Nat.cast_le.2 hb) (Nat.cast_nonneg n)
        have h₂ : (b : ℝ) / n ≤ ((b + 1 : ℕ) : ℝ) / n :=
          div_le_div_of_nonneg_right (Nat.cast_le.2 b.le_succ) (Nat.cast_nonneg n)
        refine mk_eq_mul_of_split i (c := fun _ ↦ (b : ℝ) / n) continuous_const (fun _ _ ↦ rfl)
          (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun y hy ↦ ?_) fun y hy ↦ ?_
        · simp only [band_apply, clampLine, min_eq_right hy, min_eq_right (hy.trans h₂)]
        · refine hF _ b (b.le_succ.trans hb) ?_
          rw [Function.update_self, clampLine, Nat.cast_zero, zero_div, min_eq_left hy,
            max_eq_right h₀, projIcc_of_mem _ ⟨h₀, h₂.trans h₁⟩]
        · simp only [band_apply, clampLine, Nat.cast_zero, zero_div]
          rw [max_eq_right (le_min (h₀.trans h₂) (y i).2.1), max_eq_right (le_min h₂ hy)]
        · refine hF _ b (b.le_succ.trans hb) ?_
          rw [Function.update_self, clampLine, min_eq_right (hy.trans h₂), max_eq_left hy,
            projIcc_of_mem _ ⟨h₀, h₂.trans h₁⟩]
      rw [hsplit, ih]
      rfl
  refine Eq.trans (congrArg (Quotient.mk _) (GenLoop.ext _ _ fun y ↦ ?_).symm) (key n le_rfl)
  rw [band_apply, clampLine, Nat.cast_zero, zero_div,
    div_self (Nat.cast_ne_zero.2 hn.ne' : (n : ℝ) ≠ 0), min_eq_right (y i).2.2,
    max_eq_right (y i).2.1, projIcc_val, Function.update_eq_self]

/-- A map of the standard triangle, constant on the three edges. -/
structure IsTriangleMap (x₀ : X) (Φ : (Fin 3 → ℝ) → X) : Prop where
  continuousOn : ContinuousOn Φ (stdSimplex ℝ (Fin 3))
  edge : ∀ x ∈ stdSimplex ℝ (Fin 3), ∀ c, x c = 0 → Φ x = x₀

/-- The map of the square onto the triangle collapsing one side. -/
def collapse (y : Fin 2 → I) : Fin 3 → ℝ :=
  ![1 - y 0, y 0 * (1 - y 1), y 0 * y 1]

/-- The collapse lands in the standard triangle. -/
theorem collapse_mem (y : Fin 2 → I) : collapse y ∈ stdSimplex ℝ (Fin 3) := by
  have h₀ := (y 0).2
  have h₁ := (y 1).2
  refine ⟨fun c ↦ ?_, by simp [collapse, Fin.sum_univ_three]; ring⟩
  fin_cases c <;> simp [collapse] <;> nlinarith [h₀.1, h₀.2, h₁.1, h₁.2]

/-- The collapse takes the edge of the square to the edges of the triangle. -/
theorem exists_collapse_eq_zero {y : Fin 2 → I} (hy : y ∈ Cube.boundary (Fin 2)) :
    ∃ c, collapse y c = 0 := by
  obtain ⟨j, hj⟩ := hy
  fin_cases j <;> rcases hj with hj | hj <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one] at hj
  · exact ⟨1, by simp [collapse, hj]⟩
  · exact ⟨0, by simp [collapse, hj]⟩
  · exact ⟨2, by simp [collapse, hj]⟩
  · exact ⟨1, by simp [collapse, hj]⟩

variable {Φ Φ₁ Φ₂ : (Fin 3 → ℝ) → X}

/-- The square map given by a triangle map and a map of the square to the triangle taking edge to
edges. -/
noncomputable def IsTriangleMap.loop (h : IsTriangleMap x₀ Φ) (α : C(Fin 2 → I, Fin 3 → ℝ))
    (hα : ∀ y, α y ∈ stdSimplex ℝ (Fin 3)) (hαb : ∀ y ∈ Cube.boundary (Fin 2), ∃ c, α y c = 0) :
    Ω^ (Fin 2) X x₀ :=
  ⟨⟨fun y ↦ Φ (α y), h.continuousOn.comp_continuous α.continuous hα⟩, fun y hy ↦
    let ⟨c, hc⟩ := hαb y hy
    h.edge _ (hα y) c hc⟩

/-- The class of a triangle map constant on the edges. -/
noncomputable def IsTriangleMap.triangleClass (h : IsTriangleMap x₀ Φ) : π_ 2 X x₀ :=
  piClass (h.loop ⟨collapse, continuous_pi fun c ↦ by fin_cases c <;> simp [collapse] <;> fun_prop⟩
    collapse_mem fun _ ↦ exists_collapse_eq_zero)

/-- Square maps into a simplex joined by segments are homotopic. -/
theorem homotopic_of_segment {ι : Type*} [Fintype ι] {Ψ : (ι → ℝ) → X}
    (hΨ : ContinuousOn Ψ (stdSimplex ℝ ι)) {α β : (Fin 2 → I) → ι → ℝ} (hα : Continuous α)
    (hβ : Continuous β) (hαs : ∀ y, α y ∈ stdSimplex ℝ ι) (hβs : ∀ y, β y ∈ stdSimplex ℝ ι)
    {F G : Ω^ (Fin 2) X x₀} (hF : ∀ y, F y = Ψ (α y)) (hG : ∀ y, G y = Ψ (β y))
    (hbd : ∀ y ∈ Cube.boundary (Fin 2), ∀ s : I,
      Ψ ((1 - (s : ℝ)) • α y + (s : ℝ) • β y) = x₀) : GenLoop.Homotopic F G := by
  have hs : Continuous fun p : I × (Fin 2 → I) ↦ (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  refine ⟨⟨⟨⟨fun p ↦ Ψ ((1 - (p.1 : ℝ)) • α p.2 + (p.1 : ℝ) • β p.2),
    hΨ.comp_continuous (((continuous_const.sub hs).smul (hα.comp continuous_snd)).add
      (hs.smul (hβ.comp continuous_snd))) fun p ↦ convex_stdSimplex ℝ ι (hαs p.2) (hβs p.2)
        (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel _ _)⟩, fun y ↦ ?_, fun y ↦ ?_⟩,
    fun s y hy ↦ ?_⟩⟩
  · show Ψ _ = F y
    simp [hF]
  · show Ψ _ = G y
    simp [hG]
  · show Ψ _ = F y
    rw [GenLoop.boundary F y hy]
    exact hbd y hy s

/-- Relabelling two corners inverts the class of a triangle map. -/
theorem IsTriangleMap.triangleClass_swap (h : IsTriangleMap x₀ Φ₁) (h' : IsTriangleMap x₀ Φ₂)
    (hΦ : ∀ x, Φ₂ x = Φ₁ ![x 0, x 2, x 1]) : h'.triangleClass = h.triangleClass⁻¹ := by
  rw [triangleClass, triangleClass, HomotopyGroup.inv_spec (i := (1 : Fin 2))]
  refine congrArg (Quotient.mk _) (GenLoop.ext _ _ fun y ↦ ?_)
  show Φ₂ (collapse y) = GenLoop.symmAt (1 : Fin 2) _ y
  rw [GenLoop.symmAt, GenLoop.coe_copy, hΦ]
  refine congrArg Φ₁ ?_
  funext c
  fin_cases c <;> simp [collapse, coe_symm_eq]

/-- The position in a cell of the grid, clamped. -/
noncomputable def localPos (n a : ℕ) (r : I) : ℝ :=
  projIcc 0 1 zero_le_one (n * (r : ℝ) - a)

/-- A position in a cell lies between `0` and `1`. -/
theorem localPos_mem (n a : ℕ) (r : I) : localPos n a r ∈ Icc (0 : ℝ) 1 :=
  (projIcc 0 1 zero_le_one _).2

/-- The position in a cell depends continuously on the coordinate. -/
@[fun_prop]
theorem continuous_localPos (n a : ℕ) : Continuous (localPos n a) := by
  unfold localPos
  exact continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))

/-- At the start of the interval every position is `0`. -/
theorem localPos_eq_zero (n a : ℕ) {r : I} (h : r = 0) : localPos n a r = 0 := by
  rw [localPos, projIcc_of_le_left]
  simp [h]

/-- At the end of the interval every position is `1`. -/
theorem localPos_eq_one {n a : ℕ} (ha : a < n) {r : I} (h : r = 1) : localPos n a r = 1 := by
  have : (a : ℝ) + 1 ≤ n := by exact_mod_cast ha
  rw [localPos, projIcc_of_right_le]
  simp [h]
  linarith

/-- A cell constant on its diagonal is the product of its two triangles. -/
theorem mk_eq_mul_of_diagonal {a b : ℕ} (ha : a < n) (hb : b < n) (h₁ : IsTriangleMap x₀ Φ₁)
    (h₂ : IsTriangleMap x₀ Φ₂) {Φ₂' : (Fin 3 → ℝ) → X} (h₂' : IsTriangleMap x₀ Φ₂')
    (hrot : ∀ x, Φ₂' x = Φ₂ ![x 1, x 2, x 0]) {G : Ω^ (Fin 2) X x₀}
    (hlower : ∀ y, localPos n b (y 1) ≤ localPos n a (y 0) → G y = Φ₁ ![1 - localPos n a (y 0),
      localPos n a (y 0) - localPos n b (y 1), localPos n b (y 1)])
    (hupper : ∀ y, localPos n a (y 0) ≤ localPos n b (y 1) → G y = Φ₂ ![1 - localPos n b (y 1),
      localPos n a (y 0), localPos n b (y 1) - localPos n a (y 0)]) :
    piClass G = h₁.triangleClass * h₂'.triangleClass := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.zero_lt_of_lt ha)
  let A : C(Fin 2 → I, ℝ) := ⟨fun y ↦ localPos n a (y 0), by fun_prop⟩
  let B : C(Fin 2 → I, ℝ) := ⟨fun y ↦ localPos n b (y 1), by fun_prop⟩
  let α : C(Fin 2 → I, Fin 3 → ℝ) := ⟨fun y ↦ ![1 - A y, A y - min (A y) (B y), min (A y) (B y)],
    continuous_pi fun c ↦ by fin_cases c <;> simp <;> fun_prop⟩
  let β : C(Fin 2 → I, Fin 3 → ℝ) := ⟨fun y ↦ ![1 - B y, min (A y) (B y), B y - min (A y) (B y)],
    continuous_pi fun c ↦ by fin_cases c <;> simp <;> fun_prop⟩
  have hA : ∀ y, A y ∈ Icc (0 : ℝ) 1 := fun y ↦ localPos_mem _ _ _
  have hB : ∀ y, B y ∈ Icc (0 : ℝ) 1 := fun y ↦ localPos_mem _ _ _
  have hα : ∀ y, α y ∈ stdSimplex ℝ (Fin 3) := fun y ↦ by
    refine ⟨fun c ↦ ?_, by simp [α, Fin.sum_univ_three]⟩
    fin_cases c <;> simp [α, (hA y).1, (hA y).2, (hB y).1]
  have hβ : ∀ y, β y ∈ stdSimplex ℝ (Fin 3) := fun y ↦ by
    refine ⟨fun c ↦ ?_, by simp [β, Fin.sum_univ_three]⟩
    fin_cases c <;> simp [β, (hA y).1, (hB y).1, (hB y).2]
  have hbdy : ∀ y ∈ Cube.boundary (Fin 2), (∃ c, α y c = 0 ∧ collapse y c = 0) ∧
      ∃ c, β y c = 0 ∧ (![collapse y 1, collapse y 2, collapse y 0] : Fin 3 → ℝ) c = 0 := by
    rintro y ⟨j, hj⟩
    fin_cases j <;> rcases hj with hj | hj <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one] at hj
    · have h : A y = 0 := localPos_eq_zero n a hj
      exact ⟨⟨1, by simp [α, h, (hB y).1], by simp [collapse, hj]⟩,
        1, by simp [β, h, (hB y).1], by simp [collapse, hj]⟩
    · have h : A y = 1 := localPos_eq_one ha hj
      exact ⟨⟨0, by simp [α, h], by simp [collapse, hj]⟩,
        2, by simp [β, h, (hB y).2], by simp [collapse, hj]⟩
    · have h : B y = 0 := localPos_eq_zero n b hj
      exact ⟨⟨2, by simp [α, h, (hA y).1], by simp [collapse, hj]⟩,
        1, by simp [β, h, (hA y).1], by simp [collapse, hj]⟩
    · have h : B y = 1 := localPos_eq_one hb hj
      exact ⟨⟨1, by simp [α, h, (hA y).2], by simp [collapse, hj]⟩,
        0, by simp [β, h], by simp [collapse, hj]⟩
  have e₁ : piClass (h₁.loop α hα fun y hy ↦ (hbdy y hy).1.imp fun _ h ↦ h.1) =
      h₁.triangleClass := by
    refine Quotient.sound (homotopic_of_segment h₁.continuousOn α.continuous
      (β := collapse) (by unfold collapse; fun_prop) hα collapse_mem (fun _ ↦ rfl) (fun _ ↦ rfl)
      fun y hy s ↦ ?_)
    obtain ⟨c, hc, hc'⟩ := (hbdy y hy).1
    exact h₁.edge _ (convex_stdSimplex ℝ _ (hα y) (collapse_mem y) (sub_nonneg.2 s.2.2) s.2.1
      (sub_add_cancel _ _)) c (by simp [hc, hc'])
  have e₂ : piClass (h₂.loop β hβ fun y hy ↦ (hbdy y hy).2.imp fun _ h ↦ h.1) =
      h₂'.triangleClass := by
    have hmem : ∀ y, (![collapse y 1, collapse y 2, collapse y 0] : Fin 3 → ℝ) ∈
        stdSimplex ℝ (Fin 3) := fun y ↦ by
      obtain ⟨h, hsum⟩ := collapse_mem y
      refine ⟨fun c ↦ by fin_cases c <;> simp [h], ?_⟩
      simp [Fin.sum_univ_three] at hsum ⊢
      linarith
    refine Quotient.sound (homotopic_of_segment h₂.continuousOn β.continuous
      (β := fun y ↦ ![collapse y 1, collapse y 2, collapse y 0]) (by unfold collapse; fun_prop)
      hβ hmem (fun _ ↦ rfl) (fun y ↦ hrot (collapse y)) fun y hy s ↦ ?_)
    obtain ⟨c, hc, hc'⟩ := (hbdy y hy).2
    exact h₂.edge _ (convex_stdSimplex ℝ _ (hβ y) (hmem y) (sub_nonneg.2 s.2.2) s.2.1
      (sub_add_cancel _ _)) c (by rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hc, hc']; simp)
  rw [← e₁, ← e₂]
  have hmono : ∀ {u v : ℝ}, u ≤ v →
      (projIcc (0 : ℝ) 1 zero_le_one u : ℝ) ≤ projIcc (0 : ℝ) 1 zero_le_one v := fun h ↦
    monotone_projIcc _ h
  have hlow : ∀ y : Fin 2 → I, (y 1 : ℝ) ≤ y 0 + ((b : ℝ) - a) / n → B y ≤ A y := fun y hy ↦ by
    refine hmono ?_
    have := mul_le_mul_of_nonneg_left hy hn.le
    rw [mul_add, mul_div_cancel₀ _ hn.ne'] at this
    linarith
  have hhigh : ∀ y : Fin 2 → I, (y 0 : ℝ) + ((b : ℝ) - a) / n ≤ y 1 → A y ≤ B y := fun y hy ↦ by
    refine hmono ?_
    have := mul_le_mul_of_nonneg_left hy hn.le
    rw [mul_add, mul_div_cancel₀ _ hn.ne'] at this
    linarith
  refine mk_eq_mul_of_split 1 (c := fun y ↦ (y 0 : ℝ) + ((b : ℝ) - a) / n) (by fun_prop)
    (fun y z ↦ by rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]) (fun y hy ↦ ?_)
    (fun y hy ↦ ?_) (fun y hy ↦ ?_) fun y hy ↦ ?_
  · rw [hlower y (hlow y hy)]
    show Φ₁ (α y) = _
    simp [α, A, B, min_eq_right (show localPos n b (y 1) ≤ localPos n a (y 0) from hlow y hy)]
  · exact h₁.edge _ (hα y) 1 (by simp [α, min_eq_left (hhigh y hy)])
  · rw [hupper y (hhigh y hy)]
    show Φ₂ (β y) = _
    simp [β, A, B, min_eq_left (show localPos n a (y 0) ≤ localPos n b (y 1) from hhigh y hy)]
  · exact h₂.edge _ (hβ y) 2 (by simp [β, min_eq_right (hlow y hy)])

end Canon.PiTwo
