import Canon.Other.Proofs.Lemmas.Topology.PiTwo.Deformation
import Canon.Other.Proofs.Lemmas.Topology.PiTwo.Split
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# A criterion for a square map to be null homotopic

A square map which is linear on the triangles of a grid, for a family of simplices in a simply
connected space, is null homotopic when its chain of triangles is killed by every cocycle of the
family: the Hurewicz argument by hand.

## Main definitions

* `Canon.PiTwo.IsTriangleCocycle`: alternating functions on triangles vanishing on boundaries of
  tetrahedra.

## Main results

* `Canon.PiTwo.genLoop_homotopic_const`: the criterion.
-/

open Set unitInterval
open scoped Topology Topology.Homotopy

namespace Canon.PiTwo

variable {V : Type*} [DecidableEq V] {faces : Set (Finset V)}

/-- An alternating function on triangles which vanishes on the boundary of every tetrahedron of
the family. -/
structure IsTriangleCocycle (faces : Set (Finset V)) {A : Type*} [AddCommGroup A]
    (h : (Fin 3 → V) → A) : Prop where
  swap : ∀ (a : Fin 3 → V) (i j : Fin 3), i ≠ j → h (a ∘ Equiv.swap i j) = -h a
  degenerate : ∀ a : Fin 3 → V, ¬Function.Injective a → h a = 0
  boundary : ∀ b : Fin 4 → V, Finset.univ.image b ∈ faces →
    ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • h (b ∘ i.succAbove) = 0

/-- A function on triangles is a cocycle when it is odd in the last two corners, vanishes on
degenerate triangles and the two diagonals of each tetrahedron seen as a square give the same. -/
theorem isTriangleCocycle_of_quad {A : Type*} [AddCommGroup A] {h : (Fin 3 → V) → A}
    (hout : ∀ a : Fin 3 → V, Finset.univ.image a ∉ faces → h a = 0)
    (hswap : ∀ x y z, h ![x, z, y] = -h ![x, y, z])
    (hdeg : ∀ a : Fin 3 → V, ¬Function.Injective a → h a = 0)
    (hquad : ∀ b : Fin 4 → V, Finset.univ.image b ∈ faces →
      h ![b 0, b 1, b 2] + h ![b 3, b 0, b 2] + h ![b 1, b 0, b 3] + h ![b 2, b 1, b 3] = 0) :
    IsTriangleCocycle faces h := by
  have heta : ∀ a : Fin 3 → V, a = ![a 0, a 1, a 2] := fun a ↦ by
    funext i
    fin_cases i <;> rfl
  have h01 : ∀ x y z, h ![y, x, z] = -h ![x, y, z] := by
    intro x y z
    by_cases hf : Finset.univ.image ![x, y, z] ∈ faces
    · have hb : Finset.univ.image ![x, y, x, z] = Finset.univ.image ![x, y, z] := by
        ext v
        simp [Fin.exists_fin_succ, eq_comm]
        tauto
      have := hquad ![x, y, x, z] (hb ▸ hf)
      simp only [Matrix.cons_val] at this
      rw [hdeg ![x, y, x] (fun hi ↦ absurd (@hi 0 2 rfl) (by decide)),
        hdeg ![z, x, x] (fun hi ↦ absurd (@hi 1 2 rfl) (by decide))] at this
      rw [zero_add, zero_add] at this
      exact eq_neg_of_add_eq_zero_left this
    · rw [hout _ hf, hout, neg_zero]
      convert hf using 2
      ext v
      simp [Fin.exists_fin_succ, eq_comm]
      tauto
  have h02 : ∀ x y z, h ![z, y, x] = -h ![x, y, z] := fun x y z ↦ by
    rw [h01 y z x, hswap y x z, h01 x y z, neg_neg]
  refine ⟨fun a i j hij ↦ ?_, hdeg, fun b hb ↦ ?_⟩
  · rw [heta (a ∘ Equiv.swap i j), heta a]
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [Equiv.swap_apply_def, h01 (a 0) (a 1) (a 2), h02 (a 0) (a 1) (a 2),
        hswap (a 0) (a 1) (a 2)]
  · have e : ∀ i : Fin 4, b ∘ i.succAbove = ![b (i.succAbove 0), b (i.succAbove 1),
        b (i.succAbove 2)] := fun i ↦ heta _
    have := hquad b hb
    rw [h01 (b 0) (b 1) (b 3), h01 (b 1) (b 2) (b 3),
      show h ![b 3, b 0, b 2] = h ![b 0, b 2, b 3] by
        rw [hswap (b 3) (b 2) (b 0), h02 (b 0) (b 2) (b 3), neg_neg]] at this
    simp only [Fin.sum_univ_four, e]
    simp [Fin.succAbove, Fin.lt_def]
    linear_combination (norm := abel) -this

/-- Weights supported on some corners lie in the simplex on their images. -/
theorem pushWeights_mem_cell_of_support {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → V)
    {x : ι → ℝ} (hx : x ∈ stdSimplex ℝ ι) (S : Finset ι) (hS : ∀ i ∉ S, x i = 0) :
    pushWeights g x ∈ cell (S.image g) := by
  refine ⟨(pushWeights_mem_cell g hx).1, fun v hv ↦ Finset.sum_eq_zero fun i _ ↦ ?_, ?_⟩
  · split_ifs with h
    · exact hS i fun hi ↦ hv (Finset.mem_image.2 ⟨i, hi, h⟩)
    · rfl
  · unfold pushWeights
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq]
    rw [← hx.2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · rfl
    · exact (hS i fun hi ↦ h (Finset.mem_image_of_mem _ hi)).symm

universe u

variable {X : Type u} [TopologicalSpace X] {φ : (V → ℝ) → X} {x₀ : X} {v₀ : V}
  {H : (V → ℝ) × I → X}

/-- The end of the deformation is continuous on the simplices. -/
theorem IsDeformation.continuousOn_end (hH : IsDeformation faces φ x₀ v₀ 4 H) {ι : Type*}
    [Fintype ι] (hι : Fintype.card ι ≤ 4) {g : ι → V} (hg : Finset.univ.image g ∈ faces) :
    ContinuousOn (fun x ↦ H (pushWeights g x, 1)) (stdSimplex ℝ ι) :=
  (hH.continuousOn _ hg (Finset.card_image_le.trans hι)).comp
    ((continuous_pushWeights g).prodMk continuous_const).continuousOn
    fun _ hx ↦ ⟨pushWeights_mem_cell g hx, mem_univ _⟩

/-- The end of the deformation is constant on weights supported on at most two corners. -/
theorem IsDeformation.end_eq (hH : IsDeformation faces φ x₀ v₀ 4 H)
    (hdown : ∀ s ∈ faces, ∀ t ⊆ s, t.Nonempty → t ∈ faces) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : ι → V} (hg : Finset.univ.image g ∈ faces) {x : ι → ℝ} (hx : x ∈ stdSimplex ℝ ι)
    (S : Finset ι) (hcard : S.card ≤ 2) (hS : ∀ i ∉ S, x i = 0) :
    H (pushWeights g x, 1) = x₀ := by
  have hmem := pushWeights_mem_cell_of_support g hx S hS
  have hc : (S.image g).card ≤ 2 := Finset.card_image_le.trans hcard
  exact hH.finish _ (hdown _ hg _ (Finset.image_subset_image (Finset.subset_univ S))
    (nonempty_of_mem_cell hmem)) (hc.trans (by norm_num)) hc _ hmem

/-- A deformed triangle is a triangle map. -/
theorem IsDeformation.isTriangleMap (hH : IsDeformation faces φ x₀ v₀ 4 H)
    (hdown : ∀ s ∈ faces, ∀ t ⊆ s, t.Nonempty → t ∈ faces) {a : Fin 3 → V}
    (ha : Finset.univ.image a ∈ faces) :
    IsTriangleMap x₀ fun x ↦ H (pushWeights a x, 1) :=
  ⟨hH.continuousOn_end (by simp) ha, fun x hx c hc ↦
    hH.end_eq hdown ha hx (Finset.univ.erase c) (by simp) fun i hi ↦ by
      obtain rfl : i = c := by simpa using hi
      exact hc⟩

open Classical in
/-- The class of a deformed triangle, zero off the family. -/
noncomputable def triangleValue (hH : IsDeformation faces φ x₀ v₀ 4 H)
    (hdown : ∀ s ∈ faces, ∀ t ⊆ s, t.Nonempty → t ∈ faces) (a : Fin 3 → V) :
    Additive (π_ 2 X x₀) :=
  if ha : Finset.univ.image a ∈ faces then .ofMul (hH.isTriangleMap hdown ha).triangleClass else 0

/-- A piecewise linear map taking the vertices on the edge of the square to one vertex takes the
edge of the square there. -/
theorem gridMap_eq_single {n : ℕ} (hn : 0 < n) {g : GridVertex n → V} {v₀ : V}
    (hbd : ∀ p, IsBorder p → g p = v₀) {y : Fin 2 → I} (hy : y ∈ Cube.boundary (Fin 2)) :
    gridMap g y = Pi.single v₀ 1 := by
  have hw : ∀ p, gridWeight p y ≠ 0 → g p = v₀ := fun p hp ↦ by
    refine hbd p ?_
    have hlt : max (max |n * (y 0 : ℝ) - (p.1 : ℕ)| |n * (y 1 : ℝ) - (p.2 : ℕ)|)
        |(n * (y 0 : ℝ) - (p.1 : ℕ)) - (n * (y 1 : ℝ) - (p.2 : ℕ))| < 1 := by
      by_contra h
      exact hp (max_eq_left (sub_nonpos.2 (not_lt.1 h)))
    have h₀ : ∀ q : Fin (n + 1), |n * (0 : ℝ) - (q : ℕ)| < 1 → q = 0 := fun q hq ↦ by
      rw [mul_zero, zero_sub, abs_neg, Nat.abs_cast, Nat.cast_lt_one] at hq
      exact Fin.ext hq
    have h₁ : ∀ q : Fin (n + 1), |n * (1 : ℝ) - (q : ℕ)| < 1 → q = Fin.last n := fun q hq ↦ by
      rw [mul_one, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 q.is_le)), sub_lt_iff_lt_add'] at hq
      have : n < (q : ℕ) + 1 := by exact_mod_cast hq
      exact Fin.ext (le_antisymm q.is_le (Nat.lt_succ_iff.1 this))
    have hx := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hlt)
    have hy' := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hlt)
    obtain ⟨j, hj⟩ := hy
    fin_cases j <;> rcases hj with hj | hj <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one] at hj <;>
      simp only [hj, Icc.coe_zero, Icc.coe_one] at hx hy'
    · exact Or.inl (h₀ _ hx)
    · exact Or.inr (Or.inl (h₁ _ hx))
    · exact Or.inr (Or.inr (Or.inl (h₀ _ hy')))
    · exact Or.inr (Or.inr (Or.inr (h₁ _ hy')))
  obtain ⟨t, ht⟩ := exists_mem_gridRegion hn y
  have hsum : ∑ p : GridVertex n, gridWeight p y = 1 := by
    rw [gridWeight_eq_pushWeights ht]
    obtain ⟨-, hout, h⟩ :=
      pushWeights_mem_cell (gridCorner t) (triangleCoord_mem_stdSimplex ht)
    rw [← h]
    exact (Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ hout p hp).symm
  funext v
  rw [gridMap, pushWeights]
  by_cases hv : v = v₀
  · subst hv
    rw [Pi.single_eq_same, ← hsum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : gridWeight p y = 0
    · simp [hp]
    · rw [if_pos (hw p hp)]
  · rw [Pi.single_eq_of_ne hv]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hp : gridWeight p y = 0
    · simp [hp]
    · rw [if_neg fun h ↦ hv (h.symm.trans (hw p hp))]

/-- A clamped coordinate by its position in the cell. -/
theorem coe_clampLine {n : ℕ} (hn : 0 < n) (i : Fin n) (r : I) :
    (clampLine n i (i + 1) r : ℝ) = ((i : ℕ) + localPos n i r) / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  rw [clampLine, projIcc_of_mem _ ⟨le_max_of_le_left (by positivity), max_le
    ((div_le_one hn').2 (by linarith)) (min_le_of_right_le r.2.2)⟩]
  rw [eq_div_iff hn'.ne', max_mul_of_nonneg _ _ hn'.le, min_mul_of_nonneg _ _ hn'.le,
    div_mul_cancel₀ _ hn'.ne', div_mul_cancel₀ _ hn'.ne', localPos, coe_projIcc]
  push_cast
  simp only [max_def, min_def]
  split_ifs <;> linarith

variable (hH : IsDeformation faces φ x₀ v₀ 4 H)
  (hdown : ∀ s ∈ faces, ∀ t ⊆ s, t.Nonempty → t ∈ faces)

/-- The value of a triangle of the family. -/
theorem triangleValue_of_mem {a : Fin 3 → V} (ha : Finset.univ.image a ∈ faces) :
    triangleValue hH hdown a = .ofMul (hH.isTriangleMap hdown ha).triangleClass :=
  dif_pos ha

/-- The value of the square with corners a tetrahedron and given diagonal, as two triangles. -/
theorem exists_quadLoop {b : Fin 4 → V} (hb : Finset.univ.image b ∈ faces) :
    ∃ L : Ω^ (Fin 2) X x₀, (∀ y, L y = H (pushWeights b ![1 - max (y 0 : ℝ) (y 1),
        (y 0 : ℝ) - min (y 0 : ℝ) (y 1), min (y 0 : ℝ) (y 1),
        (y 1 : ℝ) - min (y 0 : ℝ) (y 1)], 1)) ∧
      Additive.ofMul (piClass L) =
        triangleValue hH hdown ![b 0, b 1, b 2] + triangleValue hH hdown ![b 3, b 0, b 2] := by
  let α : (Fin 2 → I) → Fin 4 → ℝ := fun y ↦ ![1 - max (y 0 : ℝ) (y 1),
    (y 0 : ℝ) - min (y 0 : ℝ) (y 1), min (y 0 : ℝ) (y 1), (y 1 : ℝ) - min (y 0 : ℝ) (y 1)]
  have hα : Continuous α := continuous_pi fun c ↦ by fin_cases c <;> simp [α] <;> fun_prop
  have hαs : ∀ y, α y ∈ stdSimplex ℝ (Fin 4) := fun y ↦ by
    refine ⟨fun c ↦ ?_, ?_⟩
    · fin_cases c <;> simp [α, (y 0).2.1, (y 0).2.2, (y 1).2.1, (y 1).2.2]
    · rcases le_total (y 0 : ℝ) (y 1) with h | h <;> simp [α, Fin.sum_univ_four, h]
  have hbd : ∀ y ∈ Cube.boundary (Fin 2), H (pushWeights b (α y), 1) = x₀ := by
    rintro y ⟨j, hj⟩
    fin_cases j <;> rcases hj with hj | hj <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one] at hj
    · exact hH.end_eq hdown hb (hαs y) {0, 3} (by simp) fun c hc ↦ by
        fin_cases c <;> simp [α, hj, (y 1).2.1] at hc ⊢
    · exact hH.end_eq hdown hb (hαs y) {1, 2} (by simp) fun c hc ↦ by
        fin_cases c <;> simp [α, hj, (y 1).2.2] at hc ⊢
    · exact hH.end_eq hdown hb (hαs y) {0, 1} (by simp) fun c hc ↦ by
        fin_cases c <;> simp [α, hj, (y 0).2.1] at hc ⊢
    · exact hH.end_eq hdown hb (hαs y) {2, 3} (by simp) fun c hc ↦ by
        fin_cases c <;> simp [α, hj, (y 0).2.2] at hc ⊢
  refine ⟨⟨⟨fun y ↦ H (pushWeights b (α y), 1),
    (hH.continuousOn_end (by simp) hb).comp_continuous hα hαs⟩, hbd⟩, fun _ ↦ rfl, ?_⟩
  have hsub : ∀ e : Fin 3 → Fin 4, Finset.univ.image (b ∘ e) ∈ faces := fun e ↦
    hdown _ hb _ (by
      intro v hv
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hv
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)) (Finset.univ_nonempty.image _)
  have hcomp : ∀ e : Fin 3 → Fin 4, b ∘ e = ![b (e 0), b (e 1), b (e 2)] := fun e ↦ by
    funext c
    fin_cases c <;> rfl
  have hpos : ∀ r : I, localPos 1 0 r = r := fun r ↦ by simp [localPos, projIcc_val]
  have := mk_eq_mul_of_diagonal (n := 1) Nat.one_pos Nat.one_pos
    (hH.isTriangleMap hdown (hsub ![0, 1, 2])) (hH.isTriangleMap hdown (hsub ![0, 2, 3]))
    (hH.isTriangleMap hdown (hsub ![3, 0, 2]))
    (fun x ↦ congrArg (fun w ↦ H (w, 1)) (by
      rw [← pushWeights_pushWeights b ![3, 0, 2], ← pushWeights_pushWeights b ![0, 2, 3]]
      refine congrArg (pushWeights b) (funext fun c ↦ ?_)
      fin_cases c <;> simp [pushWeights, Fin.sum_univ_three]))
    (G := ⟨⟨fun y ↦ H (pushWeights b (α y), 1),
      (hH.continuousOn_end (by simp) hb).comp_continuous hα hαs⟩, hbd⟩)
    (fun y h ↦ congrArg (fun w ↦ H (w, 1)) (by
      rw [hpos, hpos] at h ⊢
      rw [← pushWeights_pushWeights b ![0, 1, 2]]
      refine congrArg (pushWeights b) (funext fun c ↦ ?_)
      fin_cases c <;> simp [pushWeights, α, Fin.sum_univ_three, max_eq_left h, min_eq_right h]))
    (fun y h ↦ congrArg (fun w ↦ H (w, 1)) (by
      rw [hpos, hpos] at h ⊢
      rw [← pushWeights_pushWeights b ![0, 2, 3]]
      refine congrArg (pushWeights b) (funext fun c ↦ ?_)
      fin_cases c <;> simp [pushWeights, α, Fin.sum_univ_three, max_eq_right h, min_eq_left h]))
  rw [this, ofMul_mul, ← triangleValue_of_mem hH hdown (hsub ![0, 1, 2]),
    ← triangleValue_of_mem hH hdown (hsub ![3, 0, 2]), hcomp, hcomp]
  rfl

/-- The classes of the deformed triangles form a cocycle. -/
theorem isTriangleCocycle_triangleValue : IsTriangleCocycle faces (triangleValue hH hdown) := by
  refine isTriangleCocycle_of_quad (fun a ha ↦ dif_neg ha) (fun x y z ↦ ?_) (fun a ha ↦ ?_)
    fun b hb ↦ ?_
  · have himg : Finset.univ.image ![x, z, y] = Finset.univ.image ![x, y, z] := by
      ext v
      simp [Fin.exists_fin_succ, eq_comm]
      tauto
    by_cases ha : Finset.univ.image ![x, y, z] ∈ faces
    · rw [triangleValue_of_mem hH hdown ha, triangleValue_of_mem hH hdown (himg.symm ▸ ha),
        ← ofMul_inv]
      refine congrArg Additive.ofMul (IsTriangleMap.triangleClass_swap _ _ fun w ↦ ?_)
      refine congrArg (fun w ↦ H (w, 1)) ?_
      have e : ![x, z, y] = ![x, y, z] ∘ ![(0 : Fin 3), 2, 1] := by
        funext c
        fin_cases c <;> rfl
      simp only [e, ← pushWeights_pushWeights ![x, y, z]]
      refine congrArg (pushWeights _) (funext fun c ↦ ?_)
      fin_cases c <;> simp [pushWeights, Fin.sum_univ_three]
    · rw [triangleValue, dif_neg (himg ▸ ha), triangleValue, dif_neg ha, neg_zero]
  · by_cases hf : Finset.univ.image a ∈ faces
    · rw [triangleValue_of_mem hH hdown hf, ← ofMul_one]
      refine congrArg Additive.ofMul ?_
      have hc : (Finset.univ.image a).card ≤ 2 := by
        have h₃ : (Finset.univ.image a).card ≤ 3 := Finset.card_image_le.trans (by simp)
        refine Nat.le_of_lt_succ (lt_of_le_of_ne h₃ fun h ↦ ha ?_)
        exact fun c c' e ↦ Finset.card_image_iff.1 (h.trans (Finset.card_fin 3).symm)
          (Finset.mem_univ c) (Finset.mem_univ c') e
      refine congrArg (Quotient.mk _) (GenLoop.ext _ _ fun y ↦ ?_)
      exact hH.finish _ hf (hc.trans (by norm_num)) hc _
        (pushWeights_mem_cell a (collapse_mem y))
    · exact dif_neg hf
  · have hb' : Finset.univ.image (b ∘ ![1, 0, 3, 2]) ∈ faces := by
      convert hb using 1
      ext v
      simp [Fin.exists_fin_succ, eq_comm]
      tauto
    obtain ⟨L, hL, hLv⟩ := exists_quadLoop hH hdown hb
    obtain ⟨L', hL', hLv'⟩ := exists_quadLoop hH hdown hb'
    have key : piClass L = (piClass L')⁻¹ := by
      refine Eq.trans ?_ (HomotopyGroup.inv_spec (i := (0 : Fin 2))).symm
      let α : (Fin 2 → I) → Fin 4 → ℝ := fun y ↦ ![1 - max (y 0 : ℝ) (y 1),
        (y 0 : ℝ) - min (y 0 : ℝ) (y 1), min (y 0 : ℝ) (y 1), (y 1 : ℝ) - min (y 0 : ℝ) (y 1)]
      let β : (Fin 2 → I) → Fin 4 → ℝ := fun y ↦
        pushWeights ![1, 0, 3, 2] (α (fun j ↦ if j = 0 then σ (y 0) else y j))
      have hα : Continuous α := continuous_pi fun c ↦ by fin_cases c <;> simp [α] <;> fun_prop
      have hαs : ∀ y, α y ∈ stdSimplex ℝ (Fin 4) := fun y ↦ by
        refine ⟨fun c ↦ ?_, ?_⟩
        · fin_cases c <;> simp [α, (y 0).2.1, (y 0).2.2, (y 1).2.1, (y 1).2.2]
        · rcases le_total (y 0 : ℝ) (y 1) with h | h <;>
            simp [α, Fin.sum_univ_four, h]
      have hβs : ∀ y, β y ∈ stdSimplex ℝ (Fin 4) := fun y ↦ by
        obtain ⟨h₀, h₁, h₂⟩ := pushWeights_mem_cell ![(1 : Fin 4), 0, 3, 2]
          (hαs fun j ↦ if j = 0 then σ (y 0) else y j)
        refine ⟨h₀, ?_⟩
        rw [show (Finset.univ.image ![(1 : Fin 4), 0, 3, 2]) = Finset.univ by decide] at h₂
        exact h₂
      have hσ : Continuous fun (y : Fin 2 → I) (j : Fin 2) ↦ if j = 0 then σ (y 0) else y j :=
        continuous_pi fun j ↦ by
          by_cases hj : j = 0 <;> simp only [hj, if_true, if_false] <;> fun_prop
      refine Quotient.sound (homotopic_of_segment (hH.continuousOn_end (by simp) hb) hα
        (β := β) ((continuous_pushWeights _).comp (hα.comp hσ)) hαs hβs hL (fun y ↦ ?_)
        fun y hy s ↦ ?_)
      · rw [GenLoop.symmAt, GenLoop.coe_copy, hL', ← pushWeights_pushWeights]
      · have hab : β y = α y := by
          obtain ⟨j, hj⟩ := hy
          fin_cases j <;> rcases hj with hj | hj <;>
            simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one] at hj <;>
            (funext c; fin_cases c) <;>
            simp [β, α, pushWeights, Fin.sum_univ_four, hj, coe_symm_eq, (y 0).2.1, (y 0).2.2,
              (y 1).2.1, (y 1).2.2]
        rw [hab, ← add_smul, sub_add_cancel, one_smul]
        exact (hL y).symm.trans (GenLoop.boundary L y hy)
    have := congrArg Additive.ofMul key
    rw [ofMul_inv, hLv, hLv'] at this
    simp only [Function.comp_apply, Matrix.cons_val] at this
    rw [this]
    abel

include hH hdown in
/-- The end of the deformation of a grid map is constant on the lines of the grid. -/
theorem end_gridMap_of_line {n : ℕ} (hn : 0 < n) {g : GridVertex n → V}
    (hg : ∀ t, Finset.univ.image (g ∘ gridCorner t) ∈ faces) (c : Fin 2) (y : Fin 2 → I) (e : ℕ)
    (hye : (y c : ℝ) = e / n) : H (gridMap g y, 1) = x₀ := by
  obtain ⟨t, ht⟩ := exists_mem_gridRegion hn y
  rw [gridMap_eq ht]
  have hmul : n * (y c : ℝ) = (e : ℝ) := by
    rw [hye, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne')]
  have hint : ∀ i : ℕ, (0 : ℝ) ≤ e - i → (e : ℝ) - i ≤ 1 →
      (e : ℝ) - i = 0 ∨ (e : ℝ) - i = 1 := fun i h₀ h₁ ↦ by
    have hle : i ≤ e := Nat.cast_le.1 (sub_nonneg.1 h₀)
    rw [← Nat.cast_sub hle] at h₁ ⊢
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.cast_le_one.1 h₁) with h | h <;> simp [h]
  obtain ⟨j, hj⟩ : ∃ j, triangleCoord t.2 (cellX t y) (cellY t y) j = 0 := by
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := ht
    fin_cases c <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one] at hmul
    · have hx := hint t.1.1 (hmul ▸ h₀) (hmul ▸ h₁)
      rw [show (e : ℝ) - (t.1.1 : ℕ) = cellX t y from by rw [cellX, hmul]] at hx
      cases hu : t.2 <;> rw [hu] at h₄ <;> simp only [cond_true, cond_false] at h₄ <;>
        rcases hx with hx | hx
      · exact ⟨1, by simp [triangleCoord]; linarith⟩
      · exact ⟨0, by simp [triangleCoord]; linarith⟩
      · exact ⟨1, by simp [triangleCoord]; linarith⟩
      · exact ⟨0, by simp [triangleCoord]; linarith⟩
    · have hx := hint t.1.2 (hmul ▸ h₂) (hmul ▸ h₃)
      rw [show (e : ℝ) - (t.1.2 : ℕ) = cellY t y from by rw [cellY, hmul]] at hx
      cases hu : t.2 <;> rw [hu] at h₄ <;> simp only [cond_true, cond_false] at h₄ <;>
        rcases hx with hx | hx
      · exact ⟨2, by simp [triangleCoord]; linarith⟩
      · exact ⟨0, by simp [triangleCoord]; linarith⟩
      · exact ⟨1, by simp [triangleCoord]; linarith⟩
      · exact ⟨0, by simp [triangleCoord]; linarith⟩
  exact hH.end_eq hdown (hg t) (triangleCoord_mem_stdSimplex ht) (Finset.univ.erase j)
    (by simp) fun i hi ↦ by
      obtain rfl : i = j := by simpa using hi
      exact hj

/-- The part of a deformed grid map in one cell is the sum of the two triangles of the cell. -/
theorem piClass_cell {n : ℕ} {g : GridVertex n → V}
    (hg : ∀ t, Finset.univ.image (g ∘ gridCorner t) ∈ faces) (F₁ : Ω^ (Fin 2) X x₀)
    (hF₁ : ∀ y, F₁ y = H (gridMap g y, 1))
    (hl : ∀ c : Fin 2, ∀ y, ∀ e : ℕ, e ≤ n → (y c : ℝ) = e / n → F₁ y = x₀) (i j : Fin n) :
    Additive.ofMul (piClass (band (band F₁ n 0 (hl 0) i (i + 1) i.1.le_succ i.2) n 1
      (band_eq_of_line (by decide) (hl 1)) j (j + 1) j.1.le_succ j.2)) =
    triangleValue hH hdown (g ∘ gridCorner ((i, j), false)) +
      triangleValue hH hdown (g ∘ gridCorner ((i, j), true)) := by
  have hrot : ∀ a : Fin 3 → V, triangleValue hH hdown ![a 2, a 0, a 1] =
      triangleValue hH hdown a := fun a ↦ by
    have hc := isTriangleCocycle_triangleValue hH hdown
    have e : ![a 2, a 0, a 1] = (a ∘ Equiv.swap 0 2) ∘ Equiv.swap (1 : Fin 3) 2 := by
      funext c
      fin_cases c <;> simp [Equiv.swap_apply_def]
    rw [e, hc.swap _ 1 2 (by decide), hc.swap _ 0 2 (by decide), neg_neg]
  let c := g ∘ gridCorner ((i, j), true)
  have hc : Finset.univ.image (c ∘ ![(2 : Fin 3), 0, 1]) ∈ faces := by
    convert hg ((i, j), true) using 1
    ext v
    simp [c, Fin.exists_fin_succ, eq_comm]
    tauto
  have hec : c ∘ ![(2 : Fin 3), 0, 1] = ![c 2, c 0, c 1] := by
    funext z
    fin_cases z <;> rfl
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos i)
  have hval : ∀ (u : Bool) (y : Fin 2 → I),
      (bif u then localPos n i (y 0) ≤ localPos n j (y 1)
        else localPos n j (y 1) ≤ localPos n i (y 0)) →
      band (band F₁ n 0 (hl 0) i (i + 1) i.1.le_succ i.2) n 1
        (band_eq_of_line (by decide) (hl 1)) j (j + 1) j.1.le_succ j.2 y =
      H (pushWeights (g ∘ gridCorner ((i, j), u))
        (triangleCoord u (localPos n i (y 0)) (localPos n j (y 1))), 1) := by
    intro u y hu
    let z : Fin 2 → I := ![clampLine n i (i + 1) (y 0), clampLine n j (j + 1) (y 1)]
    have hz₀ : cellX ((i, j), u) z = localPos n i (y 0) := by
      simp [cellX, z, coe_clampLine (Fin.pos i), mul_div_cancel₀ _ hn'.ne']
    have hz₁ : cellY ((i, j), u) z = localPos n j (y 1) := by
      simp [cellY, z, coe_clampLine (Fin.pos i), mul_div_cancel₀ _ hn'.ne']
    have hz : z ∈ gridRegion ((i, j), u) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hz₀, hz₁]
      exacts [(localPos_mem _ _ _).1, (localPos_mem _ _ _).2, (localPos_mem _ _ _).1,
        (localPos_mem _ _ _).2, hu]
    rw [band_apply, band_apply]
    rw [hF₁]
    rw [show Function.update (Function.update y 1 (clampLine n j (j + 1) (y 1))) 0
      (clampLine n i (i + 1) (Function.update y 1 (clampLine n j (j + 1) (y 1)) 0)) = z by
      funext c
      fin_cases c <;> simp [z, Function.update_of_ne], gridMap_eq hz, hz₀, hz₁]
  rw [mk_eq_mul_of_diagonal i.2 j.2 (hH.isTriangleMap hdown (hg ((i, j), false)))
    (hH.isTriangleMap hdown (hg ((i, j), true))) (hH.isTriangleMap hdown hc)
    (fun x ↦ congrArg (fun w ↦ H (w, 1)) ?_) (hval false) (hval true), ofMul_mul,
    ← triangleValue_of_mem hH hdown (hg ((i, j), false)),
    ← triangleValue_of_mem hH hdown hc, hec, hrot c]
  rw [← pushWeights_pushWeights c ![(2 : Fin 3), 0, 1]]
  refine congrArg (pushWeights c) (funext fun z ↦ ?_)
  fin_cases z <;> simp [pushWeights, Fin.sum_univ_three]

/-- A square map, linear on the triangles of a grid for a family of simplices in a simply connected
space, is null homotopic if every cocycle of the family kills its chain of triangles. -/
theorem genLoop_homotopic_const [SimplyConnectedSpace X]
    (hdown : ∀ s ∈ faces, ∀ t ⊆ s, t.Nonempty → t ∈ faces)
    (hφ : ∀ s ∈ faces, s.card ≤ 4 → ContinuousOn φ (cell s)) {n : ℕ} (hn : 0 < n)
    {g : GridVertex n → V} (hg : ∀ t, Finset.univ.image (g ∘ gridCorner t) ∈ faces)
    (hv₀ : φ (Pi.single v₀ 1) = x₀) (hbd : ∀ p, IsBorder p → g p = v₀)
    (F : Ω^ (Fin 2) X x₀) (hF : ∀ y, F y = φ (gridMap g y))
    (hh : ∀ (A : Type u) [AddCommGroup A] (h : (Fin 3 → V) → A),
      IsTriangleCocycle faces h → ∑ t, h (g ∘ gridCorner t) = 0) :
    GenLoop.Homotopic F GenLoop.const := by
  obtain ⟨H, hH⟩ := exists_deformation hdown hφ hv₀
  have hcard : ∀ t : GridTriangle n, (Finset.univ.image (g ∘ gridCorner t)).card ≤ 4 := fun t ↦
    (Finset.card_image_le).trans (by simp)
  have hH₀ : ∀ y, H (gridMap g y, 0) = F y := fun y ↦ by
    obtain ⟨t, ht⟩ := exists_mem_gridRegion hn y
    rw [hF, hH.start _ (hg t) (hcard t) _ (gridMap_mem_cell ht)]
  have hcont : Continuous fun p : I × (Fin 2 → I) ↦ H (gridMap g p.2, p.1) := by
    refine (locallyFinite_of_finite fun t : GridTriangle n ↦
      (univ : Set I) ×ˢ gridRegion t).continuous ?_ (fun t ↦ isClosed_univ.prod
        (isClosed_gridRegion t)) fun t ↦ ?_
    · refine iUnion_eq_univ_iff.2 fun p ↦ ?_
      obtain ⟨t, ht⟩ := exists_mem_gridRegion hn p.2
      exact ⟨t, trivial, ht⟩
    · exact (hH.continuousOn _ (hg t) (hcard t)).comp
        (((continuous_gridMap g).comp continuous_snd).prodMk continuous_fst).continuousOn
        fun p hp ↦ ⟨gridMap_mem_cell hp.2, mem_univ _⟩
  have hgb : ∀ y ∈ Cube.boundary (Fin 2), gridMap g y = Pi.single v₀ 1 := fun y hy ↦
    gridMap_eq_single hn hbd hy
  let F₁ : Ω^ (Fin 2) X x₀ := ⟨⟨fun y ↦ H (gridMap g y, 1),
    hcont.comp (g := fun p : I × (Fin 2 → I) ↦ H (gridMap g p.2, p.1))
      (f := fun y : Fin 2 → I ↦ ((1 : I), y)) (Continuous.prodMk_right (1 : I))⟩, fun y hy ↦ by
      show H (gridMap g y, 1) = x₀
      rw [hgb y hy, hH.base]⟩
  let f : C(I × (Fin 2 → I), X) := ⟨fun p ↦ H (gridMap g p.2, p.1), hcont⟩
  have hf₁ : ∀ y, f (1, y) = F₁ y := fun y ↦ rfl
  have hfb : ∀ (t : I) y, y ∈ Cube.boundary (Fin 2) → f (t, y) = F y := fun t y hy ↦ by
    show H (gridMap g y, t) = F y
    rw [hgb y hy, hH.base, GenLoop.boundary F y hy]
  have hFF : GenLoop.Homotopic F F₁ := ⟨⟨⟨f, hH₀, hf₁⟩, hfb⟩⟩
  have hline : ∀ c : Fin 2, ∀ y, ∀ e : ℕ, e ≤ n → (y c : ℝ) = e / n → F₁ y = x₀ :=
    fun c y e _ hye ↦ end_gridMap_of_line hH hdown hn hg c y e hye
  refine hFF.trans (Quotient.exact (?_ : piClass F₁ = piClass GenLoop.const))
  have hsum := hh (Additive (π_ 2 X x₀)) _ (isTriangleCocycle_triangleValue hH hdown)
  apply Additive.ofMul.injective
  rw [mk_eq_prod_bands (hF := hline 0) hn, ofMul_prod]
  have hinner : ∀ i : Fin n, Additive.ofMul (piClass (band F₁ n 0 (hline 0) i (i + 1)
      i.1.le_succ i.2)) = ∑ j : Fin n, (triangleValue hH hdown (g ∘ gridCorner ((i, j), false)) +
        triangleValue hH hdown (g ∘ gridCorner ((i, j), true))) := fun i ↦ by
    rw [mk_eq_prod_bands (i := 1) (hF := band_eq_of_line (by decide) (hline 1)) hn, ofMul_prod]
    exact Finset.sum_congr rfl fun j _ ↦ piClass_cell hH hdown hg F₁ (fun _ ↦ rfl) hline i j
  rw [Finset.sum_congr rfl fun i _ ↦ hinner i]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hsum
  simp only [Finset.sum_add_distrib] at hsum ⊢
  rw [add_comm] at hsum
  exact hsum

end Canon.PiTwo
