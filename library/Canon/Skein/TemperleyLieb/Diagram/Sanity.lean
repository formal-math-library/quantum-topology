import Canon.Skein.TemperleyLieb.Diagram
import Canon.Skein.Spider.TemperleyLieb
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section

open Finset TemperleyLieb

namespace TemperleyLiebDiagramSanity

/-- `β = q + q⁻¹` is unchanged under `q ↦ q⁻¹`.
Catalogue: qt-not-temperley-lieb-loop-weight-parametrised-by-q. -/
theorem loopWeight_inv {R : Type*} [CommRing R] (q : Rˣ) : loopWeight q⁻¹ = loopWeight q := by
  simp [loopWeight, add_comm]

/-- `β(1) = 2` over `ℤ`.
Catalogue: qt-not-temperley-lieb-loop-weight-parametrised-by-q. -/
theorem loopWeight_one : loopWeight (1 : ℤˣ) = 2 := by
  norm_num [loopWeight]

/-- At `q = −A²` the loop weight is the Kauffman loop value `−A² − A⁻²`.
Catalogue: qt-not-temperley-lieb-loop-weight-parametrised-by-q. -/
theorem loopWeight_neg_sq {R : Type*} [CommRing R] (A : Rˣ) :
    loopWeight (-A ^ 2) = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by
  simp [loopWeight, sub_eq_add_neg]

/-- At `q = 2` over the rationals the loop weight is `5 / 2`. -/
theorem loopWeight_two : loopWeight (Units.mk0 (2 : ℚ) two_ne_zero) = 5 / 2 := by
  norm_num [loopWeight]

/-- At the fourth root of unity `q = i` the loop weight vanishes. -/
theorem loopWeight_I : loopWeight (Units.mk0 Complex.I Complex.I_ne_zero) = 0 := by
  simp [loopWeight]

/-- Every complex loop weight is `q + q⁻¹` for some nonzero complex number `q`. -/
theorem exists_loopWeight_eq (β : ℂ) : ∃ q : ℂˣ, loopWeight q = β := by
  obtain ⟨s, hs⟩ : ∃ s : ℂ, discrim 1 (-β) 1 = s * s := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (discrim 1 (-β) 1) (n := 2) two_pos
    exact ⟨s, by rw [← hs, pow_two]⟩
  obtain ⟨q, hq⟩ := exists_quadratic_eq_zero (a := (1 : ℂ)) (b := -β) (c := 1) one_ne_zero ⟨s, hs⟩
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hq
  refine ⟨Units.mk0 q hq0, ?_⟩
  simp only [loopWeight, Units.val_mk0, Units.val_inv_eq_inv_val]
  field_simp
  linear_combination hq

/-- A non-symmetric `3`-diagram: left `0–1`, left `2` to right `0`, right `1–2`. -/
def d3 : NDiagram 3 where
  pair := Sum.elim ![.inl 1, .inl 0, .inr 0] ![.inl 2, .inr 2, .inr 1]
  pair_pair := by decide
  pair_ne := by decide
  noncrossing := by decide

/-- Its mirror image: right `0–1`, right `2` to left `0`, left `1–2`. -/
def d3' : NDiagram 3 where
  pair := Sum.elim ![.inr 2, .inl 2, .inl 1] ![.inr 1, .inr 0, .inl 0]
  pair_pair := by decide
  pair_ne := by decide
  noncrossing := by decide

/-- The `4`-arch: left `0–3`, `1–2`, right `0–3`, `1–2`. -/
def arch4 : NDiagram 4 where
  pair := Sum.elim ![.inl 3, .inl 2, .inl 1, .inl 0] ![.inr 3, .inr 2, .inr 1, .inr 0]
  pair_pair := by decide
  pair_ne := by decide
  noncrossing := by decide

/-- There is exactly one `1`-diagram, the single arc joining the two points.
Catalogue: qt-def-temperley-lieb-diagram-2. -/
theorem diagram_one_unique (d : NDiagram 1) : d = NDiagram.ofGenerator 1 none := by
  have key : ∀ y : Fin 1 ⊕ Fin 1, d.pair y ≠ y → d.pair y = y.swap := by
    intro y; generalize d.pair y = z
    rcases y with a | a <;> rcases z with b | b <;> fin_cases a <;> fin_cases b <;> simp
  ext x
  exact key x (d.pair_ne x)

/-- No `2`-diagram joins left `0` to right `1`: that arc would cross the arc at left `1`.
Catalogue: qt-def-temperley-lieb-diagram-2. -/
theorem diagram_two_not_crossing (d : NDiagram 2) : d.pair (.inl 0) ≠ .inr 1 := by
  intro h
  have := d.noncrossing (.inl 0) (.inl 1)
  have h1 := d.pair_ne (.inl 1)
  rw [h] at this
  revert this h1; generalize d.pair (.inl 1) = z
  rcases z with b | b <;> fin_cases b <;> decide

/-- The four boundary points of a `2`-diagram in the boundary order: left `0`, left `1`,
right `1`, right `0`. -/
theorem position_two :
    NDiagram.position 2 (.inl 0) = 0 ∧ NDiagram.position 2 (.inl 1) = 1 ∧
      NDiagram.position 2 (.inr 1) = 2 ∧ NDiagram.position 2 (.inr 0) = 3 := by
  decide

/-- In the boundary order the points of the left line come before the points of the right line;
the left line is read downwards and the right line upwards. -/
theorem position_order {n : ℕ} (i j : Fin n) :
    NDiagram.position n (.inl i) < NDiagram.position n (.inr j) ∧
      (i < j → NDiagram.position n (.inl i) < NDiagram.position n (.inl j)) ∧
      (i < j → NDiagram.position n (.inr j) < NDiagram.position n (.inr i)) := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [NDiagram.position, Sum.elim_inl, Sum.elim_inr, Fin.lt_def]
  omega

/-- Two points on opposite lines at the same height are the two ends of the boundary order
counted from both sides: their positions add up to `2 n - 1`. -/
theorem position_inl_add_position_inr {n : ℕ} (i : Fin n) :
    NDiagram.position n (.inl i) + NDiagram.position n (.inr i) = 2 * n - 1 := by
  have hi := i.isLt
  simp only [NDiagram.position, Sum.elim_inl, Sum.elim_inr]
  omega

/-- The boundary order is an order of the `2 n` boundary points: two different points never get
the same place. -/
theorem position_injective (n : ℕ) : Function.Injective (NDiagram.position n) := by
  rintro (a | a) (b | b) h <;> simp only [NDiagram.position, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

/-- The boundary points of the strip numbered by `NDiagram.position`: left `0, …, n − 1` down,
then right `n − 1, …, 0` up. -/
def boundaryEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun := Sum.elim (fun a => ⟨a, by omega⟩) fun a => ⟨2 * n - 1 - a, by omega⟩
  invFun k := if h : (k : ℕ) < n then .inl ⟨k, h⟩ else .inr ⟨2 * n - 1 - k, by omega⟩
  left_inv := by
    rintro (a | a) <;> have := a.isLt
    · simp
    · change (if h : 2 * n - 1 - (a : ℕ) < n then (.inl ⟨2 * n - 1 - a, h⟩ : Fin n ⊕ Fin n)
        else Sum.inr ⟨2 * n - 1 - (2 * n - 1 - a), by omega⟩) = Sum.inr a
      rw [dif_neg (by omega)]; congr 1; ext; simp only; omega
  right_inv k := by
    have := k.isLt
    by_cases h : (k : ℕ) < n
    · simp [h]
    · simp only [h, ↓reduceDIte, Sum.elim_inr]; ext; simp only; omega

/-- `boundaryEquiv` numbers a point by its position. -/
theorem boundaryEquiv_val {n : ℕ} (x : Fin n ⊕ Fin n) :
    (boundaryEquiv n x : ℕ) = NDiagram.position n x := by
  rcases x with a | a <;> rfl

/-- `n`-diagrams are the crossingless matchings of the `2n` boundary points of the strip, read
in the boundary order `NDiagram.position` (Kuperberg's disc, cut open along the top and bottom).
Catalogue: qt-def-temperley-lieb-diagram-2. -/
def nDiagramEquiv (n : ℕ) : NDiagram n ≃ Spider.CrossinglessMatching (2 * n) where
  toFun d :=
    { partner := fun k => boundaryEquiv n (d.pair ((boundaryEquiv n).symm k))
      involutive := fun k => by simp [d.pair_pair]
      ne_self := fun k h => d.pair_ne ((boundaryEquiv n).symm k)
        ((boundaryEquiv n).eq_symm_apply.mpr h)
      noncrossing := by
        rintro i j ⟨h₁, h₂, h₃⟩
        have := d.noncrossing ((boundaryEquiv n).symm i) ((boundaryEquiv n).symm j)
        simp only [Fin.lt_def, ← boundaryEquiv_val, Equiv.apply_symm_apply] at this h₁ h₂ h₃
        have := this h₁ h₂
        omega }
  invFun m :=
    { pair := fun x => (boundaryEquiv n).symm (m.partner (boundaryEquiv n x))
      pair_pair := fun x => by simp [m.involutive _]
      pair_ne := fun x h => m.ne_self (boundaryEquiv n x)
        ((boundaryEquiv n).symm_apply_eq.mp h)
      noncrossing := by
        intro x y h₁ h₂
        simp only [← boundaryEquiv_val, Equiv.apply_symm_apply] at h₁ h₂ ⊢
        set i := boundaryEquiv n x
        set j := boundaryEquiv n y
        have c₁ := m.noncrossing i j
        have c₂ := m.noncrossing (m.partner j) i
        have e₁ := m.ne_self j
        have e₂ : m.partner j ≠ i := fun h => by
          rw [← h, m.involutive] at h₂; exact lt_irrefl _ h₂
        have e₃ : m.partner j ≠ m.partner i := fun h => by
          rw [m.involutive.injective h] at h₁; exact lt_irrefl _ h₁
        rw [m.involutive j] at c₂
        simp only [Fin.lt_def, ne_eq, Fin.ext_iff, not_and] at c₁ c₂ e₁ e₂ e₃ ⊢
        omega }
  left_inv d := by ext x; simp
  right_inv m := by ext k; simp

/-- The diagram of `u_{i+1}` joins left `i` to left `i + 1`.
Catalogue: qt-con-identification-of-tln-generators-with-diagrams. -/
theorem ofGenerator_some_pair (n : ℕ) (i : Fin (n - 1)) :
    (NDiagram.ofGenerator n (some i)).pair (.inl ⟨i, by omega⟩) = .inl ⟨i + 1, by omega⟩ := by
  simp [NDiagram.ofGenerator]

/-- On two points the diagrams of `1` and `u_1` differ.
Catalogue: qt-con-identification-of-tln-generators-with-diagrams. -/
theorem ofGenerator_none_ne_some :
    NDiagram.ofGenerator 2 none ≠ NDiagram.ofGenerator 2 (some ⟨0, by decide⟩) := by
  intro h
  have := congrArg (fun d : NDiagram 2 => d.pair (.inl 0)) h
  simp [NDiagram.ofGenerator] at this

/-- Every left point of the identity diagram lies on a through-line.
Catalogue: qt-def-through-line. -/
theorem isThroughLine_one (n : ℕ) (i : Fin n) :
    (NDiagram.ofGenerator n none).IsThroughLine (.inl i) := by
  simp [NDiagram.IsThroughLine, NDiagram.ofGenerator]

/-- Left point `i` of the diagram of `u_{i+1}` is not on a through-line.
Catalogue: qt-def-through-line. -/
theorem not_isThroughLine_gen (n : ℕ) (i : Fin (n - 1)) :
    ¬ (NDiagram.ofGenerator n (some i)).IsThroughLine (.inl ⟨i, by omega⟩) := by
  simp [NDiagram.IsThroughLine, NDiagram.ofGenerator]

/-- Reflection fixes the diagram of `u_1` on three points (`u_i† = u_i`).
Catalogue: qt-def-adjoint-dagger-anti-automorphism-of-tl-n. -/
theorem reflect_gen : (NDiagram.ofGenerator 3 (some ⟨0, by decide⟩)).reflect =
    NDiagram.ofGenerator 3 (some ⟨0, by decide⟩) := by
  ext x; revert x; decide

/-- Reflection exchanges the sides of a non-symmetric diagram.
Catalogue: qt-def-adjoint-dagger-anti-automorphism-of-tl-n. -/
theorem reflect_d3 : d3.reflect = d3' := by
  ext x; revert x; decide

/-- Reflection is an involution.
Catalogue: qt-def-adjoint-dagger-anti-automorphism-of-tl-n. -/
theorem reflect_reflect {n : ℕ} (d : NDiagram n) : d.reflect.reflect = d := by
  ext x; simp [NDiagram.reflect]

/-- `u_i† = u_i`.
Catalogue: qt-def-adjoint-dagger-anti-automorphism-of-tl-n. -/
theorem dagger_e {R : Type*} [CommRing R] (δ : R) (n : ℕ) (i : Fin (n - 1)) :
    dagger R δ n (e R δ n i) = MulOpposite.op (e R δ n i) := by
  simp [dagger, e]

/-- `U†† = U`: the adjoint is an involution, hence bijective.
Catalogue: qt-def-adjoint-dagger-anti-automorphism-of-tl-n. -/
theorem dagger_dagger {R : Type*} [CommRing R] (δ : R) (n : ℕ) (x : TemperleyLieb R δ n) :
    (dagger R δ n (dagger R δ n x).unop).unop = x := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel R δ n) x
  induction y using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 i => simp [dagger, e]
  | mul a b ha hb => simp only [map_mul, MulOpposite.unop_mul, ha, hb]
  | add a b ha hb => simp only [map_add, MulOpposite.unop_add, ha, hb]

/-- The cup of `u_1` on two points is a nested island with one link.
Catalogue: qt-def-nested-island. -/
theorem gen_isNestedIsland : (NDiagram.ofGenerator 2 (some ⟨0, by decide⟩)).IsNestedIsland 0 1 := by
  unfold NDiagram.IsNestedIsland; decide

/-- The whole left block of the `4`-arch is a nested island with two links.
Catalogue: qt-def-nested-island. -/
theorem arch4_isNestedIsland : arch4.IsNestedIsland 0 2 := by
  unfold NDiagram.IsNestedIsland; decide

/-- The inner cup `1–2` of the `4`-arch is not a nested island: it lies inside `0–3`.
Catalogue: qt-def-nested-island. -/
theorem arch4_not_isNestedIsland : ¬ arch4.IsNestedIsland 1 1 := by
  unfold NDiagram.IsNestedIsland; decide

/-- The identity diagram has no island.
Catalogue: qt-def-nested-island. -/
theorem one_not_isNestedIsland : ¬ (NDiagram.ofGenerator 2 none).IsNestedIsland 0 1 := by
  unfold NDiagram.IsNestedIsland; decide

/-- Reflection carries the right point `j` to the left point `j` at the same height: left `a` is
joined to left `b` in `d.reflect` exactly when right `a` is joined to right `b` in `d`.
Catalogue: qt-def-adjoint-dagger-anti-automorphism-of-tl-n. -/
theorem reflect_pair_inl_eq_inl_iff {n : ℕ} (d : NDiagram n) (a b : Fin n) :
    d.reflect.pair (.inl a) = .inl b ↔ d.pair (.inr a) = .inr b := by
  simp only [NDiagram.reflect, Sum.swap_inl]
  rcases d.pair (.inr a) with c | c <;>
    simp only [Sum.swap_inl, Sum.swap_inr, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq]

/-- Dictionary for islands on the right side: `d.reflect` has the nested island `i`, `p` exactly
when the right points `i, …, i + 2p − 1` of `d` satisfy the five clauses with `.inr` for `.inl`.
Catalogue: qt-def-nested-island. -/
theorem isNestedIsland_reflect_iff {n : ℕ} (d : NDiagram n) (i : Fin n) (p : ℕ) :
    d.reflect.IsNestedIsland i p ↔
      0 < p ∧ (i : ℕ) + 2 * p ≤ n ∧ (∀ a : Fin n, i ≤ a → (a : ℕ) < i + 2 * p →
        ∃ b : Fin n, i ≤ b ∧ (b : ℕ) < i + 2 * p ∧ d.pair (.inr a) = .inr b) ∧
      (∃ b : Fin n, (b : ℕ) = i + 2 * p - 1 ∧ d.pair (.inr i) = .inr b) ∧
      ∀ a b : Fin n, a < i → (i : ℕ) + 2 * p ≤ b → d.pair (.inr a) ≠ .inr b := by
  unfold NDiagram.IsNestedIsland
  simp only [ne_eq, reflect_pair_inl_eq_inl_iff]

/-- `u_1 u_2` on three points (left `0–1`, left `2` to right `0`, right `1–2`) has a nested island
on its right side at `1` with one link, seen by `IsNestedIsland` of its reflection, not of itself.
Catalogue: qt-def-nested-island. -/
theorem exists_right_island_u1u2 :
    ∃ d : NDiagram 3, d.pair (.inl 0) = .inl 1 ∧ d.pair (.inl 2) = .inr 0 ∧
      d.pair (.inr 1) = .inr 2 ∧ d.reflect.IsNestedIsland 1 1 ∧ ¬ d.IsNestedIsland 1 1 := by
  refine ⟨⟨Sum.elim ![.inl 1, .inl 0, .inr 0] ![.inl 2, .inr 2, .inr 1], by decide, by decide,
    by decide⟩, by decide, by decide, by decide, ?_, ?_⟩
  all_goals unfold NDiagram.IsNestedIsland; decide

/-- A right island strictly inside the side: on four points (left `0–1`, left `2` to right `0`,
left `3` to right `3`, right `1–2`) the right cup `1–2` is a nested island, seen by the reflection.
Catalogue: qt-def-nested-island. -/
theorem exists_right_island_inner :
    ∃ d : NDiagram 4, d.pair (.inl 0) = .inl 1 ∧ d.pair (.inl 2) = .inr 0 ∧
      d.pair (.inl 3) = .inr 3 ∧ d.pair (.inr 1) = .inr 2 ∧ d.reflect.IsNestedIsland 1 1 ∧
      ¬ d.IsNestedIsland 1 1 := by
  refine ⟨⟨Sum.elim ![.inl 1, .inl 0, .inr 0, .inr 3] ![.inl 2, .inr 2, .inr 1, .inl 3],
    by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide, ?_, ?_⟩
  all_goals unfold NDiagram.IsNestedIsland; decide

/-- A right island filling the whole side: on four points (left `0–1`, `2–3`, right `0–3`, `1–2`)
the right block is a nested island with two links at `0`; the left block at `0` is not one.
Catalogue: qt-def-nested-island. -/
theorem exists_right_island_whole_side :
    ∃ d : NDiagram 4, d.pair (.inl 0) = .inl 1 ∧ d.pair (.inl 2) = .inl 3 ∧
      d.pair (.inr 0) = .inr 3 ∧ d.pair (.inr 1) = .inr 2 ∧ d.reflect.IsNestedIsland 0 2 ∧
      ¬ d.IsNestedIsland 0 2 := by
  refine ⟨⟨Sum.elim ![.inl 1, .inl 0, .inl 3, .inl 2] ![.inr 3, .inr 2, .inr 1, .inr 0],
    by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide, ?_, ?_⟩
  all_goals unfold NDiagram.IsNestedIsland; decide

/-- On the left side a nested island of `d` is `IsNestedIsland d`.
Catalogue: qt-def-nested-island. -/
theorem isNestedIslandOn_true_iff {n : ℕ} (d : NDiagram n) (i : Fin n) (p : ℕ) :
    d.IsNestedIslandOn true i p ↔ d.IsNestedIsland i p :=
  Iff.rfl

/-- On the right side a nested island of `d` is `IsNestedIsland d.reflect`.
Catalogue: qt-def-nested-island. -/
theorem isNestedIslandOn_false_iff {n : ℕ} (d : NDiagram n) (i : Fin n) (p : ℕ) :
    d.IsNestedIslandOn false i p ↔ d.reflect.IsNestedIsland i p := by
  rw [isNestedIsland_reflect_iff]
  exact Iff.rfl

/-- `u_1 u_2` on three points (left `0–1`, left `2` to right `0`, right `1–2`) has a nested island
with one link at `1` on its right side and none at `1` on its left side.
Catalogue: qt-def-nested-island. -/
theorem exists_isNestedIslandOn_right_not_left :
    ∃ d : NDiagram 3, d.pair (.inl 0) = .inl 1 ∧ d.pair (.inl 2) = .inr 0 ∧
      d.pair (.inr 1) = .inr 2 ∧ d.IsNestedIslandOn false 1 1 ∧ ¬ d.IsNestedIslandOn true 1 1 := by
  refine ⟨⟨Sum.elim ![.inl 1, .inl 0, .inr 0] ![.inl 2, .inr 2, .inr 1], by decide, by decide,
    by decide⟩, by decide, by decide, by decide, ?_, ?_⟩
  all_goals unfold NDiagram.IsNestedIslandOn; decide

/-- On four points (left `0–1`, `2–3`, right `0–3`, `1–2`) the right side is one nested island
with two links at `0`; on the left side there is none with two links at `0`.
Catalogue: qt-def-nested-island. -/
theorem exists_isNestedIslandOn_whole_right_side :
    ∃ d : NDiagram 4, d.pair (.inl 0) = .inl 1 ∧ d.pair (.inl 2) = .inl 3 ∧
      d.pair (.inr 0) = .inr 3 ∧ d.pair (.inr 1) = .inr 2 ∧ d.IsNestedIslandOn false 0 2 ∧
      ¬ d.IsNestedIslandOn true 0 2 := by
  refine ⟨⟨Sum.elim ![.inl 1, .inl 0, .inl 3, .inl 2] ![.inr 3, .inr 2, .inr 1, .inr 0],
    by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide, ?_, ?_⟩
  all_goals unfold NDiagram.IsNestedIslandOn; decide

/-- The whole left block of the `4`-arch is a nested island with two links on the left side; its
inner cup `1–2` is not one.
Catalogue: qt-def-nested-island. -/
theorem arch4_isNestedIslandOn_left : arch4.IsNestedIslandOn true 0 2 ∧
    ¬ arch4.IsNestedIslandOn true 1 1 := by
  constructor <;> unfold NDiagram.IsNestedIslandOn <;> decide

/-- The half-diagram `0–3`, `1–2` on four points. -/
def archHalf : HalfDiagram 4 where
  pair := ![3, 2, 1, 0]
  pair_pair := by decide
  noncrossing := by decide
  defect_exposed := by decide

/-- The `(4, 2)`-link state `0–3`, `1–2`. -/
def archState : LinkState 4 2 := ⟨archHalf, by decide⟩

/-- A point under the link `0–2` is not a defect.
Catalogue: qt-def-half-diagram. -/
theorem defect_not_under_link (h : HalfDiagram 3) (h02 : h.pair 0 = 2) : h.pair 1 ≠ 1 :=
  h.defect_exposed 0 1 (by decide) (by rw [h02]; decide)

/-- Links `0–2` and `1–3` would cross.
Catalogue: qt-def-half-diagram. -/
theorem halfDiagram_not_crossing (h : HalfDiagram 4) (h02 : h.pair 0 = 2) : h.pair 1 ≠ 3 := by
  intro h13
  have := h.noncrossing 0 1 (by decide) (by rw [h02]; decide)
  rw [h02, h13] at this
  exact absurd this.2 (by decide)

/-- `z_1` on three points has the single defect `2`.
Catalogue: qt-def-defect-link-state. -/
theorem defects_fullyPaired_three : (fullyPaired 3 1 (by norm_num)).1.defects = {2} := by
  decide

/-- `z_0` is the link state with no links: every point is a defect.
Catalogue: qt-not-the-fully-paired-link-state-z-p. -/
theorem defects_fullyPaired_zero (n : ℕ) : (fullyPaired n 0 (by omega)).1.defects = univ := by
  ext i; simp [HalfDiagram.defects, fullyPaired]

/-- There is exactly one `(n, 0)`-link state.
Catalogue: qt-def-link-state. -/
theorem linkState_zero_subsingleton (n : ℕ) (s t : LinkState n 0) : s = t := by
  have key : ∀ s : LinkState n 0, ∀ i, s.1.pair i = i := by
    intro s i
    have h0 := s.2
    rw [card_eq_zero, filter_eq_empty_iff] at h0
    rcases lt_trichotomy i (s.1.pair i) with h | h | h
    · exact absurd h (h0 (mem_univ _))
    · exact h.symm
    · have := h0 (mem_univ (s.1.pair i))
      rw [s.1.pair_pair] at this
      exact absurd h this
  exact Subtype.ext (HalfDiagram.ext (funext fun i => (key s i).trans (key t i).symm))

/-- There is no `(1, 1)`-link state.
Catalogue: qt-def-link-state. -/
theorem linkState_one_one_empty (s : LinkState 1 1) : False := by
  obtain ⟨a, ha⟩ := card_eq_one.mp s.2
  have hmem : a ∈ univ.filter (fun i : Fin 1 => i < s.1.pair i) := by
    rw [ha]; exact mem_singleton_self a
  simp only [mem_filter, mem_univ, true_and] at hmem
  rw [Subsingleton.elim (s.1.pair a) a] at hmem
  exact lt_irrefl a hmem

/-- Every `(2, 1)`-link state is the cup `0–1`.
Catalogue: qt-def-link-state. -/
theorem linkState_two_one (s : LinkState 2 1) : s.1.pair 0 = 1 := by
  obtain ⟨a, ha⟩ := card_eq_one.mp s.2
  have hmem : a ∈ univ.filter (fun i : Fin 2 => i < s.1.pair i) := by
    rw [ha]; exact mem_singleton_self a
  simp only [mem_filter, mem_univ, true_and] at hmem
  have : ∀ a b : Fin 2, a < b → a = 0 ∧ b = 1 := by decide
  obtain ⟨rfl, hb⟩ := this _ _ hmem
  exact hb

/-- The `(2, 1)`-link state `z_1` (the single cup) has a simple link at `0`.
Catalogue: qt-def-simple-link-in-a-link-state. -/
theorem fullyPaired_two_hasSimpleLinkAt :
    (fullyPaired 2 1 (by norm_num)).HasSimpleLinkAt ⟨0, by decide⟩ := by
  unfold LinkState.HasSimpleLinkAt; decide

/-- The arch `0–3`, `1–2` has no simple link at `0` but one at `1`.
Catalogue: qt-def-simple-link-in-a-link-state. -/
theorem archState_hasSimpleLinkAt :
    ¬ archState.HasSimpleLinkAt ⟨0, by decide⟩ ∧ archState.HasSimpleLinkAt ⟨1, by decide⟩ := by
  unfold LinkState.HasSimpleLinkAt; decide

/-- `z_2` on five points has simple links at `0–1` and `2–3`, not at `1–2`.
Catalogue: qt-not-the-fully-paired-link-state-z-p. -/
theorem fullyPaired_five_two :
    (fullyPaired 5 2 (by norm_num)).HasSimpleLinkAt ⟨2, by decide⟩ ∧
      ¬ (fullyPaired 5 2 (by norm_num)).HasSimpleLinkAt ⟨1, by decide⟩ := by
  unfold LinkState.HasSimpleLinkAt; decide

/-- Whether a link is a through-line does not depend on the end from which it is seen. -/
theorem isThroughLine_pair_iff {n : ℕ} (d : NDiagram n) (x : Fin n ⊕ Fin n) :
    d.IsThroughLine (d.pair x) ↔ d.IsThroughLine x := by
  unfold NDiagram.IsThroughLine
  rw [d.pair_pair]
  exact ne_comm

/-- The link at a left point is a through-line exactly when its other end is a right point. -/
theorem isThroughLine_inl_iff {n : ℕ} (d : NDiagram n) (i : Fin n) :
    d.IsThroughLine (.inl i) ↔ ∃ j, d.pair (.inl i) = .inr j := by
  unfold NDiagram.IsThroughLine
  rcases d.pair (.inl i) with k | k <;> simp

/-- The link at a right point is a through-line exactly when its other end is a left point. -/
theorem isThroughLine_inr_iff {n : ℕ} (d : NDiagram n) (j : Fin n) :
    d.IsThroughLine (.inr j) ↔ ∃ i, d.pair (.inr j) = .inl i := by
  unfold NDiagram.IsThroughLine
  rcases d.pair (.inr j) with k | k <;> simp

/-- Every right point of the identity diagram lies on a through-line. -/
theorem isThroughLine_one_right (n : ℕ) (j : Fin n) :
    (NDiagram.ofGenerator n none).IsThroughLine (.inr j) :=
  (isThroughLine_inr_iff _ j).2 ⟨j, rfl⟩

/-- In the diagram of a generator the simple link on the right is no through-line either. -/
theorem not_isThroughLine_gen_right (n : ℕ) (i : Fin (n - 1)) :
    ¬ (NDiagram.ofGenerator n (some i)).IsThroughLine (.inr ⟨i + 1, by omega⟩) := by
  simp [NDiagram.IsThroughLine, NDiagram.ofGenerator]

/-- In the diagram of the generator at `i`, the links at the left points other than `i` and
`i + 1` are through-lines. -/
theorem isThroughLine_gen_of_ne (n : ℕ) (i : Fin (n - 1)) (a : Fin n) (h₀ : (a : ℕ) ≠ i)
    (h₁ : (a : ℕ) ≠ i + 1) : (NDiagram.ofGenerator n (some i)).IsThroughLine (.inl a) := by
  simp [NDiagram.IsThroughLine, NDiagram.ofGenerator, h₀, h₁]

/-- The diagram `d3` has exactly one through-line, joining left `2` to right `0`. -/
theorem d3_isThroughLine_iff (x : Fin 3 ⊕ Fin 3) :
    d3.IsThroughLine x ↔ x = .inl 2 ∨ x = .inr 0 := by
  unfold NDiagram.IsThroughLine
  revert x
  decide

/-- The arch on four points has no through-line. -/
theorem arch4_not_isThroughLine (x : Fin 4 ⊕ Fin 4) : ¬ arch4.IsThroughLine x := by
  unfold NDiagram.IsThroughLine
  revert x
  decide

/-- Reflection carries through-lines to through-lines. -/
theorem isThroughLine_reflect_iff {n : ℕ} (d : NDiagram n) (x : Fin n ⊕ Fin n) :
    d.reflect.IsThroughLine x ↔ d.IsThroughLine x.swap := by
  unfold NDiagram.IsThroughLine
  simp only [NDiagram.reflect]
  rcases x with a | a <;> rcases d.pair _ with b | b <;> simp

/-- A diagram has as many through-line ends on the left border as on the right one. -/
theorem card_isThroughLine_inl_eq_inr {n : ℕ} (d : NDiagram n) :
    Nat.card {i : Fin n // d.IsThroughLine (.inl i)} =
      Nat.card {j : Fin n // d.IsThroughLine (.inr j)} := by
  refine Nat.card_congr ⟨fun i => ⟨Sum.elim id id (d.pair (.inl i.1)), ?_⟩,
    fun j => ⟨Sum.elim id id (d.pair (.inr j.1)), ?_⟩, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := (isThroughLine_inl_iff d i.1).1 i.2
    rw [hj]
    exact (isThroughLine_inr_iff d j).2 ⟨i.1, by rw [← hj, d.pair_pair]⟩
  · obtain ⟨i, hi⟩ := (isThroughLine_inr_iff d j.1).1 j.2
    rw [hi]
    exact (isThroughLine_inl_iff d i).2 ⟨j.1, by rw [← hi, d.pair_pair]⟩
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := (isThroughLine_inl_iff d i).1 hi
    have hji : d.pair (.inr j) = .inl i := by rw [← hj, d.pair_pair]
    apply Subtype.ext
    simp only [hj, Sum.elim_inr, id_eq, hji, Sum.elim_inl]
  · rintro ⟨j, hj⟩
    obtain ⟨i, hi⟩ := (isThroughLine_inr_iff d j).1 hj
    have hij : d.pair (.inl i) = .inr j := by rw [← hi, d.pair_pair]
    apply Subtype.ext
    simp only [hi, Sum.elim_inl, id_eq, hij, Sum.elim_inr]

/-- In a diagram on an odd number of points some link is a through-line: the links with both
ends on the left border pair up an even number of the left points. -/
theorem exists_isThroughLine_of_three (d : NDiagram 3) :
    ∃ i : Fin 3, d.IsThroughLine (.inl i) := by
  by_contra hc
  have key : ∀ i : Fin 3, ∃ j : Fin 3, d.pair (.inl i) = .inl j := by
    intro i
    by_contra hi
    refine hc ⟨i, (isThroughLine_inl_iff d i).2 ?_⟩
    rcases e : d.pair (.inl i) with k | k
    · exact absurd ⟨k, e⟩ hi
    · exact ⟨k, rfl⟩
  obtain ⟨a, ha⟩ := key 0
  obtain ⟨b, hb⟩ := key 1
  obtain ⟨c, hc'⟩ := key 2
  have h0 := d.pair_ne (.inl 0)
  have h1 := d.pair_ne (.inl 1)
  have h2 := d.pair_ne (.inl 2)
  have p0 := d.pair_pair (.inl 0)
  have p1 := d.pair_pair (.inl 1)
  have p2 := d.pair_pair (.inl 2)
  rw [ha] at h0 p0
  rw [hb] at h1 p1
  rw [hc'] at h2 p2
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

/-- The unit goes to the diagram joining each left point to the right point across. -/
theorem ofGenerator_none_pair (n : ℕ) (a : Fin n) :
    (NDiagram.ofGenerator n none).pair (.inl a) = .inr a :=
  rfl

/-- The diagram of the generator `u_i` joins the right points `i` and `i + 1` as well. -/
theorem ofGenerator_some_pair_right (n : ℕ) (i : Fin (n - 1)) :
    (NDiagram.ofGenerator n (some i)).pair (.inr ⟨i, by omega⟩) = .inr ⟨i + 1, by omega⟩ := by
  simp [NDiagram.ofGenerator]

/-- Away from the points `i` and `i + 1` the diagram of the generator `u_i` joins each left point
to the right point across. -/
theorem ofGenerator_some_pair_of_ne (n : ℕ) (i : Fin (n - 1)) (a : Fin n) (h₀ : (a : ℕ) ≠ i)
    (h₁ : (a : ℕ) ≠ i + 1) : (NDiagram.ofGenerator n (some i)).pair (.inl a) = .inr a := by
  simp [NDiagram.ofGenerator, h₀, h₁]

/-- The diagrams of distinct generators differ. -/
theorem ofGenerator_injective (n : ℕ) : Function.Injective (NDiagram.ofGenerator n) := by
  rintro (_ | i) (_ | j) h
  · rfl
  · have := congrArg (fun d : NDiagram n => d.pair (.inl ⟨j, by omega⟩)) h
    simp [NDiagram.ofGenerator] at this
  · have := congrArg (fun d : NDiagram n => d.pair (.inl ⟨i, by omega⟩)) h
    simp [NDiagram.ofGenerator] at this
  · have := congrArg (fun d : NDiagram n => d.pair (.inl ⟨i, by omega⟩)) h
    simp only [ofGenerator_some_pair] at this
    by_cases hij : (i : ℕ) = j
    · exact congrArg some (Fin.ext hij)
    · exfalso
      by_cases hij' : (i : ℕ) = j + 1
      · have h2 : (NDiagram.ofGenerator n (some j)).pair (.inl ⟨i, by omega⟩) =
            .inl ⟨j, by omega⟩ := by
          simp [NDiagram.ofGenerator, hij']
        rw [h2] at this
        simp only [Sum.inl.injEq, Fin.mk.injEq] at this
        omega
      · rw [ofGenerator_some_pair_of_ne n j ⟨i, by omega⟩ hij hij'] at this
        simp at this

/-- The conditions on the pairing of a diagram, for a permutation of the `2n` points. -/
def IsPairing (n : ℕ) (f : Equiv.Perm (Fin n ⊕ Fin n)) : Prop :=
  (∀ x, f (f x) = x) ∧ (∀ x, f x ≠ x) ∧
    ∀ x y, NDiagram.position n x < NDiagram.position n y →
      NDiagram.position n y < NDiagram.position n (f x) →
      NDiagram.position n x < NDiagram.position n (f y) ∧
        NDiagram.position n (f y) < NDiagram.position n (f x)

instance (n : ℕ) : DecidablePred (IsPairing n) := fun _ => by
  unfold IsPairing NDiagram.position; infer_instance

/-- An `n`-diagram is a permutation of its `2n` points, its pairing, with these conditions. -/
def nDiagramEquivPerm (n : ℕ) : NDiagram n ≃ {f : Equiv.Perm (Fin n ⊕ Fin n) // IsPairing n f} where
  toFun d := ⟨Function.Involutive.toPerm _ d.pair_pair, d.pair_pair, d.pair_ne, d.noncrossing⟩
  invFun f := ⟨f.1, f.2.1, f.2.2.1, f.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Equiv.ext fun _ => rfl)

/-- There are two `2`-diagrams, the Catalan number `C₂` (of the three pairings of four points one
has a crossing). -/
theorem card_nDiagram_two : Nat.card (NDiagram 2) = 2 := by
  rw [Nat.card_congr (nDiagramEquivPerm 2), Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

/-- There are five `3`-diagrams, the Catalan number `C₃` (of the fifteen pairings of six points ten
have a crossing). -/
theorem card_nDiagram_three : Nat.card (NDiagram 3) = 5 := by
  rw [Nat.card_congr (nDiagramEquivPerm 3), Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

/-- A half-diagram with `p` links has `n - 2p` defects: the defects and the `2p` ends of the links
are all the `n` points. -/
theorem card_defects_add_two_mul {n p : ℕ} (s : LinkState n p) :
    s.1.defects.card + 2 * p = n := by
  obtain ⟨h, rfl⟩ := s
  have h₁ : (univ.filter fun i => h.pair i < i).card = (univ.filter fun i => i < h.pair i).card :=
    card_bij (fun i _ => h.pair i)
      (fun i hi => by simpa only [mem_filter, mem_univ, true_and, h.pair_pair] using hi)
      (fun i _ j _ e => by simpa only [h.pair_pair] using congrArg h.pair e)
      (fun j hj => ⟨h.pair j, by simpa only [mem_filter, mem_univ, true_and, h.pair_pair] using hj,
        h.pair_pair j⟩)
  have h₂ : (univ.filter fun i => h.pair i ≠ i) =
      (univ.filter fun i => i < h.pair i) ∪ univ.filter fun i => h.pair i < i := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_union]
    exact ⟨fun hi => (lt_or_gt_of_ne hi).symm, fun hi => hi.elim (fun hi => hi.ne') fun hi => hi.ne⟩
  have h₃ : Disjoint (univ.filter fun i => i < h.pair i) (univ.filter fun i => h.pair i < i) := by
    rw [disjoint_filter]
    exact fun i _ hi hi' => lt_asymm hi hi'
  have h₄ := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i => h.pair i = i)
  rw [h₂, card_union_of_disjoint h₃, h₁, card_univ, Fintype.card_fin] at h₄
  simp only [HalfDiagram.defects]
  omega

/-- The conditions on the pairing of a half-diagram, for a permutation of the `n` points. -/
def IsHalfPairing (n : ℕ) (f : Equiv.Perm (Fin n)) : Prop :=
  (∀ i, f (f i) = i) ∧ (∀ i j, i < j → j < f i → i < f j ∧ f j < f i) ∧
    ∀ i j, i < j → j < f i → f j ≠ j

instance (n : ℕ) : DecidablePred (IsHalfPairing n) := fun _ => by
  unfold IsHalfPairing; infer_instance

/-- A half-diagram on `n` points is a permutation of the points, its pairing, with these
conditions. -/
def halfDiagramEquivPerm (n : ℕ) :
    HalfDiagram n ≃ {f : Equiv.Perm (Fin n) // IsHalfPairing n f} where
  toFun h :=
    ⟨Function.Involutive.toPerm _ h.pair_pair, h.pair_pair, h.noncrossing, h.defect_exposed⟩
  invFun f := ⟨f.1, f.2.1, f.2.2.1, f.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Equiv.ext fun _ => rfl)

/-- There are three half-diagrams on three points: no link, the link `0–1` and the link `1–2`;
the link `0–2` would cover the defect `1`. -/
theorem card_halfDiagram_three : Nat.card (HalfDiagram 3) = 3 := by
  rw [Nat.card_congr (halfDiagramEquivPerm 3), Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

/-- There are six half-diagrams on four points: one without links, three with one link and two
with two links. -/
theorem card_halfDiagram_four : Nat.card (HalfDiagram 4) = 6 := by
  rw [Nat.card_congr (halfDiagramEquivPerm 4), Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

/-- A link state is a permutation with the conditions of a half-diagram and `p` links. -/
def linkStateEquivPerm (n p : ℕ) : LinkState n p ≃
    {f : Equiv.Perm (Fin n) // IsHalfPairing n f ∧ (univ.filter fun i => i < f i).card = p} where
  toFun s := ⟨Function.Involutive.toPerm _ s.1.pair_pair,
    ⟨s.1.pair_pair, s.1.noncrossing, s.1.defect_exposed⟩, s.2⟩
  invFun f := ⟨⟨f.1, f.2.1.1, f.2.1.2.1, f.2.1.2.2⟩, f.2.2⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Equiv.ext fun _ => rfl)

/-- There are three `(4, 1)`-link states and two `(4, 2)`-link states: the numbers
`C(4, 1) - C(4, 0)` and `C(4, 2) - C(4, 1)`. -/
theorem card_linkState_four : Nat.card (LinkState 4 1) = 3 ∧ Nat.card (LinkState 4 2) = 2 := by
  constructor
  · rw [Nat.card_congr (linkStateEquivPerm 4 1), Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  · rw [Nat.card_congr (linkStateEquivPerm 4 2), Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel

end TemperleyLiebDiagramSanity
