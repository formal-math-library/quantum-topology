import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# The octahedra of a double twist knot

The complement of the double twist knot `J(k, 2n)` is glued from two ideal octahedra, each cut into
four tetrahedra round an axis.  One end `p₁` or `p₂` of each axis is fixed by the element `v` or `w`
round a band, and the other vertices are translates of the fixed point `F` of the meridian `X`.
With `B = w ^ (-n)` and `A = v ^ m`, where `k = 2m` or `k = 2m + 1`, the pairings need only few
relations, so they are found here for every group that acts on a set.

## Main definitions

* `KashaevVolumeConjecture.DoubleTwist.EvenFrame`, `OddFrame`: the relations for an even and for an
  odd first band.
* `KashaevVolumeConjecture.DoubleTwist.evenTetrahedra`, `oddTetrahedra`: the eight tetrahedra.
* `KashaevVolumeConjecture.DoubleTwist.evenSign`, `evenPair`, `oddSign`, `oddPair`: their signs and
  the pairing of the triangles.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.EvenFrame.exists_smul`, `OddFrame.exists_smul`: the group
  glues the tetrahedra.
-/

noncomputable section

namespace KashaevVolumeConjecture.DoubleTwist

variable {G P : Type*} [Group G] [MulAction G P]

/-- It is enough to match one of the two triangles of every pair. -/
theorem exists_smul_of_involutive {ι : Type*} {pair : ι × Fin 4 → ι × Fin 4}
    (hpair : Function.Involutive pair) (h2 : ∀ f, 2 ≤ f.2 → 2 ≤ (pair f).2) (x : ι → Fin 4 → P)
    (s : List (ι × Fin 4)) (hs : ∀ f, f ∈ s ∨ pair f ∈ s)
    (h : ∀ f ∈ s, ∃ t i, pair f = (t, i) ∧ ∃ γ : G, (2 ≤ f.2 → γ = 1) ∧
      ∀ j, γ • x f.1 (f.2.succAbove j) = x t (i.succAbove j)) (f : ι × Fin 4) :
    ∃ γ : G, (2 ≤ f.2 → γ = 1) ∧
      ∀ j, γ • x f.1 (f.2.succAbove j) = x (pair f).1 ((pair f).2.succAbove j) := by
  rcases hs f with hf | hf
  · obtain ⟨t, i, hti, hγ⟩ := h f hf
    rwa [hti]
  · obtain ⟨t, i, hti, γ, hγ1, hγ⟩ := h _ hf
    rw [hpair f] at hti
    subst hti
    exact ⟨γ⁻¹, fun hi => inv_eq_one.2 (hγ1 (h2 _ hi)), fun j => inv_smul_eq_iff.2 (hγ j).symm⟩

/-- An element that moves a triangle off the axis. -/
theorem glue_triangle {γ : G} {u v : Fin 3 → P} {i : Fin 4} (hi : i < 2) (h0 : γ • u 0 = v 0)
    (h1 : γ • u 1 = v 1) (h2 : γ • u 2 = v 2) : (2 ≤ i → γ = 1) ∧ ∀ j, γ • u j = v j :=
  ⟨fun h => absurd h (not_le.2 hi), fun j => by
    fin_cases j
    exacts [h0, h1, h2]⟩

/-- Equal triangles are matched by the identity. -/
theorem exists_glue_axis {u v : Fin 3 → P} {i : Fin 4} (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (h2 : u 2 = v 2) : ∃ γ : G, (2 ≤ i → γ = 1) ∧ ∀ j, γ • u j = v j :=
  ⟨1, fun _ => rfl, fun j => by
    rw [one_smul]
    fin_cases j
    exacts [h0, h1, h2]⟩

/-! ### An even first band -/

/-- The relations between the meridian `X`, the element `v` and its power `A`, the power `B` of the
second element, the longitude `L` and the vertices, for an even first band. -/
structure EvenFrame (X v A B L : G) (F p₁ p₂ : P) : Prop where
  /-- The meridian fixes `F`. -/
  smul_X : X • F = F
  /-- The longitude fixes `F`. -/
  smul_L : L • F = F
  /-- The first end is fixed by `v`. -/
  smul_v : v • p₁ = p₁
  /-- The first end is fixed by the power of `v`. -/
  smul_A : A • p₁ = p₁
  /-- The second end is fixed by the power of the second element. -/
  smul_B : B • p₂ = p₂
  /-- Elements of the first band commute. -/
  comm : A * v = v * A
  /-- The longitude is a commutator. -/
  mul_L : A * B = B * A * L
  /-- The product of the two meridians. -/
  mul_v : v * B = X * B * X⁻¹
  /-- The second element is `(A X A⁻¹)⁻¹ X`. -/
  smul_w : A • X • A⁻¹ • p₂ = X • p₂

/-- The eight tetrahedra for an even first band. -/
def evenTetrahedra (X v A B : G) (F p₁ p₂ : P) : Fin 8 → Fin 4 → P
  | 0 => ![p₁, p₂, F, B • F]
  | 1 => ![p₁, p₂, B • F, A • B • F]
  | 2 => ![p₁, p₂, A • F, A • B • F]
  | 3 => ![p₁, p₂, F, A • F]
  | 4 => ![p₁, X • p₂, F, v • B • F]
  | 5 => ![p₁, X • p₂, v • B • F, v • A • B • F]
  | 6 => ![p₁, X • p₂, A • F, v • A • B • F]
  | 7 => ![p₁, X • p₂, F, A • F]

/-- The signs of the tetrahedra for an even first band. -/
def evenSign : Fin 8 → ℤ :=
  ![1, 1, -1, -1, -1, -1, 1, 1]

/-- The pairing of the triangles for an even first band. -/
def evenPair (f : Fin 8 × Fin 4) : Fin 8 × Fin 4 :=
  (![![(4, 0), (2, 1), (1, 3), (3, 3)], ![(3, 0), (5, 1), (2, 2), (0, 2)],
    ![(6, 0), (0, 1), (1, 2), (3, 2)], ![(1, 0), (7, 1), (2, 3), (0, 3)],
    ![(0, 0), (6, 1), (5, 3), (7, 3)], ![(7, 0), (1, 1), (6, 2), (4, 2)],
    ![(2, 0), (4, 1), (5, 2), (7, 2)], ![(5, 0), (3, 1), (6, 3), (4, 3)]] :
      Fin 8 → Fin 4 → Fin 8 × Fin 4) f.1 f.2

/-- The triangles are paired. -/
theorem evenPair_involutive : Function.Involutive evenPair := by
  show ∀ f, evenPair (evenPair f) = f
  decide

/-- Paired triangles have opposite signs. -/
theorem evenSign_evenPair (f : Fin 8 × Fin 4) :
    evenSign (evenPair f).1 * (-1) ^ ((evenPair f).2 : ℕ) = -(evenSign f.1 * (-1) ^ (f.2 : ℕ)) := by
  revert f
  decide

/-- **The group glues the tetrahedra for an even first band.** -/
theorem EvenFrame.exists_smul {X v A B L : G} {F p₁ p₂ : P} (h : EvenFrame X v A B L F p₁ p₂)
    (f : Fin 8 × Fin 4) :
    ∃ γ : G, (2 ≤ f.2 → γ = 1) ∧ ∀ j, γ • evenTetrahedra X v A B F p₁ p₂ f.1 (f.2.succAbove j) =
      evenTetrahedra X v A B F p₁ p₂ (evenPair f).1 ((evenPair f).2.succAbove j) := by
  obtain ⟨hXF, hLF, hv, hA, hB, hAv, hAB, hvB, hX⟩ := h
  have hvB' : ∀ y : P, v • B • X • y = X • B • y := fun y => by
    rw [smul_smul, hvB, mul_smul, mul_smul, inv_smul_smul]
  have hAv' : ∀ y : P, v • A • y = A • v • y := fun y => by rw [smul_smul, ← hAv, mul_smul]
  have hvBF : v • B • F = X • B • F := by rw [← hvB', hXF]
  have hABF : A • B • F = B • A • F := by rw [smul_smul, hAB, mul_smul, mul_smul, hLF]
  have e₁ : (A * X * A⁻¹) • p₂ = X • p₂ := by rw [mul_smul, mul_smul, hX]
  have e₂ : (A * X * A⁻¹) • A • F = A • F := by rw [mul_smul, mul_smul, inv_smul_smul, hXF]
  have e₃ : (A * X * A⁻¹) • A • B • F = v • A • B • F := by
    rw [mul_smul, mul_smul, inv_smul_smul, ← hvBF, hAv']
  have e₄ : (v * B) • X • p₂ = X • p₂ := by rw [mul_smul, hvB', hB]
  have e₅ : (v * B) • A • F = v • A • B • F := by rw [mul_smul, hABF]
  refine exists_smul_of_involutive evenPair_involutive (by decide) _ [(0, 0), (0, 1), (0, 2),
    (0, 3), (3, 0), (1, 1), (1, 2), (2, 0), (2, 3), (3, 1), (4, 1), (4, 2), (4, 3), (7, 0), (5, 2),
    (6, 3)] (by decide) ?_ f
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨4, 0, rfl, X, glue_triangle (by decide) rfl hXF hvBF.symm⟩,
    ⟨2, 1, rfl, A, glue_triangle (by decide) hA rfl rfl⟩, ⟨1, 3, rfl, exists_glue_axis rfl rfl rfl⟩,
    ⟨3, 3, rfl, exists_glue_axis rfl rfl rfl⟩,
    ⟨1, 0, rfl, B, glue_triangle (by decide) hB rfl hABF.symm⟩,
    ⟨5, 1, rfl, v, glue_triangle (by decide) hv rfl rfl⟩, ⟨2, 2, rfl, exists_glue_axis rfl rfl rfl⟩,
    ⟨6, 0, rfl, A * X * A⁻¹, glue_triangle (by decide) e₁ e₂ e₃⟩,
    ⟨3, 2, rfl, exists_glue_axis rfl rfl rfl⟩, ⟨7, 1, rfl, exists_glue_axis rfl rfl rfl⟩,
    ⟨6, 1, rfl, A, glue_triangle (by decide) hA rfl (hAv' _).symm⟩,
    ⟨5, 3, rfl, exists_glue_axis rfl rfl rfl⟩, ⟨7, 3, rfl, exists_glue_axis rfl rfl rfl⟩,
    ⟨5, 0, rfl, v * B, glue_triangle (by decide) e₄ (mul_smul _ _ _) e₅⟩,
    ⟨6, 2, rfl, exists_glue_axis rfl rfl rfl⟩, ⟨7, 2, rfl, exists_glue_axis rfl rfl rfl⟩⟩

/-- The vertices off the axes are different translates of `F`. -/
theorem EvenFrame.exists_smul_ne {X v A B L : G} {F p₁ p₂ : P} (h : EvenFrame X v A B L F p₁ p₂)
    (hAF : A • F ≠ F) (hBF : B • F ≠ F) (t : Fin 8) :
    ∃ γ δ : G, γ • F = evenTetrahedra X v A B F p₁ p₂ t 2 ∧
      δ • F = evenTetrahedra X v A B F p₁ p₂ t 3 ∧ γ • F ≠ δ • F := by
  have hvBF : v • B • F = X • B • F := by
    rw [smul_smul, h.mul_v, mul_smul, inv_smul_eq_iff.2 h.smul_X.symm, mul_smul]
  have hABF : A • B • F = B • A • F := by
    rw [smul_smul, h.mul_L, mul_smul, h.smul_L, mul_smul]
  have hXBF : X • B • F ≠ F := fun e => hBF (smul_left_cancel X (e.trans h.smul_X.symm))
  have hF : ∀ {σ : G} {y z : P}, y ≠ z → σ • y ≠ σ • z := fun h => (MulAction.injective _).ne h
  match t with
  | 0 => exact ⟨1, B, one_smul _ _, rfl, by rw [one_smul]; exact hBF.symm⟩
  | 1 => exact ⟨B, A * B, rfl, mul_smul _ _ _, by rw [mul_smul, hABF]; exact hF hAF.symm⟩
  | 2 => exact ⟨A, A * B, rfl, mul_smul _ _ _, by rw [mul_smul]; exact hF hBF.symm⟩
  | 3 => exact ⟨1, A, one_smul _ _, rfl, by rw [one_smul]; exact hAF.symm⟩
  | 4 => exact ⟨1, v * B, one_smul _ _, mul_smul _ _ _, by
      rw [one_smul, mul_smul, hvBF]; exact hXBF.symm⟩
  | 5 => exact ⟨v * B, v * A * B, mul_smul _ _ _, by rw [mul_smul, mul_smul]; rfl, by
      rw [mul_smul, mul_smul, mul_smul, hABF]; exact hF (hF hAF.symm)⟩
  | 6 => exact ⟨A, v * A * B, rfl, by rw [mul_smul, mul_smul]; rfl, by
      rw [← h.comm, mul_smul, mul_smul, hvBF]; exact hF hXBF.symm⟩
  | 7 => exact ⟨1, A, one_smul _ _, rfl, by rw [one_smul]; exact hAF.symm⟩

/-! ### An odd first band -/

/-- The relations between the meridian `X`, the element `v` and its power `A`, the power `B` of the
second element, the longitude `L` and the vertices, for an odd first band. -/
structure OddFrame (X v A B L : G) (F p₁ p₂ : P) : Prop where
  /-- The meridian fixes `F`. -/
  smul_X : X • F = F
  /-- The longitude fixes `F`. -/
  smul_L : L • F = F
  /-- The first end is fixed by `v`. -/
  smul_v : v • p₁ = p₁
  /-- The first end is fixed by the power of `v`. -/
  smul_A : A • p₁ = p₁
  /-- The second end is fixed by the power of the second element. -/
  smul_B : B • p₂ = p₂
  /-- Elements of the first band commute. -/
  comm : A * v = v * A
  /-- The longitude. -/
  mul_L : B⁻¹ * A * L = A * X * B
  /-- The product of the two meridians. -/
  mul_v : v * B = X * B * X⁻¹
  /-- The second element is `(v A X⁻¹ A⁻¹)⁻¹ X`. -/
  smul_w : v • A • X⁻¹ • A⁻¹ • p₂ = X • p₂

/-- The eight tetrahedra for an odd first band. -/
def oddTetrahedra (X v A B : G) (F p₁ p₂ : P) : Fin 8 → Fin 4 → P
  | 0 => ![p₁, p₂, F, B • F]
  | 1 => ![p₁, p₂, B • F, A • F]
  | 2 => ![p₁, p₂, A • F, B⁻¹ • A • F]
  | 3 => ![p₁, p₂, F, B⁻¹ • A • F]
  | 4 => ![p₁, X • p₂, F, v • B • F]
  | 5 => ![p₁, X • p₂, v • B • F, v • A • F]
  | 6 => ![p₁, X • p₂, v • A • F, B⁻¹ • A • F]
  | 7 => ![p₁, X • p₂, F, B⁻¹ • A • F]

/-- The signs of the tetrahedra for an odd first band. -/
def oddSign : Fin 8 → ℤ :=
  ![1, 1, 1, -1, -1, -1, -1, 1]

/-- The pairing of the triangles for an odd first band. -/
def oddPair (f : Fin 8 × Fin 4) : Fin 8 × Fin 4 :=
  (![![(4, 0), (6, 1), (1, 3), (3, 3)], ![(3, 0), (5, 1), (2, 3), (0, 2)],
    ![(6, 0), (4, 1), (3, 2), (1, 2)], ![(1, 0), (7, 1), (2, 2), (0, 3)],
    ![(0, 0), (2, 1), (5, 3), (7, 3)], ![(7, 0), (1, 1), (6, 3), (4, 2)],
    ![(2, 0), (0, 1), (7, 2), (5, 2)], ![(5, 0), (3, 1), (6, 2), (4, 3)]] :
      Fin 8 → Fin 4 → Fin 8 × Fin 4) f.1 f.2

/-- The triangles are paired. -/
theorem oddPair_involutive : Function.Involutive oddPair := by
  show ∀ f, oddPair (oddPair f) = f
  decide

/-- Paired triangles have opposite signs. -/
theorem oddSign_oddPair (f : Fin 8 × Fin 4) :
    oddSign (oddPair f).1 * (-1) ^ ((oddPair f).2 : ℕ) = -(oddSign f.1 * (-1) ^ (f.2 : ℕ)) := by
  revert f
  decide

/-- **The group glues the tetrahedra for an odd first band.** -/
theorem OddFrame.exists_smul {X v A B L : G} {F p₁ p₂ : P} (h : OddFrame X v A B L F p₁ p₂)
    (f : Fin 8 × Fin 4) :
    ∃ γ : G, (2 ≤ f.2 → γ = 1) ∧ ∀ j, γ • oddTetrahedra X v A B F p₁ p₂ f.1 (f.2.succAbove j) =
      oddTetrahedra X v A B F p₁ p₂ (oddPair f).1 ((oddPair f).2.succAbove j) := by
  obtain ⟨hXF, hLF, hv, hA, hB, hAv, hAB, hvB, hX⟩ := h
  have hvB' : ∀ y : P, v • B • X • y = X • B • y := fun y => by
    rw [smul_smul, hvB, mul_smul, mul_smul, inv_smul_smul]
  have hAv' : ∀ y : P, v • A • y = A • v • y := fun y => by rw [smul_smul, ← hAv, mul_smul]
  have hvBF : v • B • F = X • B • F := by rw [← hvB', hXF]
  have hABF : B⁻¹ • A • F = A • X • B • F := by
    rw [← mul_smul A, ← mul_smul (A * X), ← hAB, mul_smul, hLF, mul_smul]
  have hXF' : X⁻¹ • F = F := inv_smul_eq_iff.2 hXF.symm
  have e₁ : (v * A) • p₁ = p₁ := by rw [mul_smul, hA, hv]
  have e₂ : (v * A) • B • F = B⁻¹ • A • F := by rw [mul_smul, hAv', hvBF, hABF]
  have e₃ : (v * A * X⁻¹ * A⁻¹) • p₂ = X • p₂ := by simp only [mul_smul, hX]
  have e₄ : (v * A * X⁻¹ * A⁻¹) • A • F = v • A • F := by simp only [mul_smul, inv_smul_smul, hXF']
  have e₅ : (v * A * X⁻¹ * A⁻¹) • B⁻¹ • A • F = B⁻¹ • A • F := by
    rw [hABF]
    simp only [mul_smul, inv_smul_smul, hAv', hvBF]
  have e₆ : A • v • B • F = B⁻¹ • A • F := by rw [hvBF, hABF]
  have e₇ : (v * B) • X • p₂ = X • p₂ := by rw [mul_smul, hvB', hB]
  have e₈ : (v * B) • B⁻¹ • A • F = v • A • F := by rw [mul_smul, smul_inv_smul]
  refine exists_smul_of_involutive oddPair_involutive (by decide) _ [(0, 0), (0, 1), (0, 2),
    (0, 3), (3, 0), (1, 1), (1, 2), (2, 0), (2, 2), (3, 1), (4, 1), (4, 2), (4, 3), (7, 0), (5, 2),
    (6, 2)] (by decide) ?_ f
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨4, 0, rfl, X, glue_triangle (by decide) rfl hXF hvBF.symm⟩,
    ⟨6, 1, rfl, v * A, glue_triangle (by decide) e₁ (mul_smul _ _ _) e₂⟩,
    ⟨1, 3, rfl, exists_glue_axis rfl rfl rfl⟩, ⟨3, 3, rfl, exists_glue_axis rfl rfl rfl⟩,
    ⟨1, 0, rfl, B, glue_triangle (by decide) hB rfl (smul_inv_smul _ _)⟩,
    ⟨5, 1, rfl, v, glue_triangle (by decide) hv rfl rfl⟩, ⟨2, 3, rfl, exists_glue_axis rfl rfl rfl⟩,
    ⟨6, 0, rfl, v * A * X⁻¹ * A⁻¹, glue_triangle (by decide) e₃ e₄ e₅⟩,
    ⟨3, 2, rfl, exists_glue_axis rfl rfl rfl⟩, ⟨7, 1, rfl, exists_glue_axis rfl rfl rfl⟩,
    ⟨2, 1, rfl, A, glue_triangle (by decide) hA rfl e₆⟩, ⟨5, 3, rfl, exists_glue_axis rfl rfl rfl⟩,
    ⟨7, 3, rfl, exists_glue_axis rfl rfl rfl⟩,
    ⟨5, 0, rfl, v * B, glue_triangle (by decide) e₇ (mul_smul _ _ _) e₈⟩,
    ⟨6, 3, rfl, exists_glue_axis rfl rfl rfl⟩, ⟨7, 2, rfl, exists_glue_axis rfl rfl rfl⟩⟩

/-- The vertices off the axes are different translates of `F`. -/
theorem OddFrame.exists_smul_ne {X v A B L : G} {F p₁ p₂ : P} (h : OddFrame X v A B L F p₁ p₂)
    (hABF : A • F ≠ B • F) (hBF : B • F ≠ F) (t : Fin 8) :
    ∃ γ δ : G, γ • F = oddTetrahedra X v A B F p₁ p₂ t 2 ∧
      δ • F = oddTetrahedra X v A B F p₁ p₂ t 3 ∧ γ • F ≠ δ • F := by
  have hvBF : v • B • F = X • B • F := by
    rw [smul_smul, h.mul_v, mul_smul, inv_smul_eq_iff.2 h.smul_X.symm, mul_smul]
  have hABF' : B⁻¹ • A • F = A • X • B • F := by
    rw [← mul_smul A, ← mul_smul (A * X), ← h.mul_L, mul_smul, h.smul_L, mul_smul]
  have hXBF : X • B • F ≠ F := fun e => hBF (smul_left_cancel X (e.trans h.smul_X.symm))
  have hF : ∀ {σ : G} {y z : P}, y ≠ z → σ • y ≠ σ • z := fun h => (MulAction.injective _).ne h
  match t with
  | 0 => exact ⟨1, B, one_smul _ _, rfl, by rw [one_smul]; exact hBF.symm⟩
  | 1 => exact ⟨B, A, rfl, rfl, hABF.symm⟩
  | 2 => exact ⟨A, B⁻¹ * A, rfl, mul_smul _ _ _, by
      rw [mul_smul, hABF']; exact hF hXBF.symm⟩
  | 3 => exact ⟨1, B⁻¹ * A, one_smul _ _, mul_smul _ _ _, by
      rw [one_smul, mul_smul]; exact fun h => hABF (inv_smul_eq_iff.1 h.symm)⟩
  | 4 => exact ⟨1, v * B, one_smul _ _, mul_smul _ _ _, by
      rw [one_smul, mul_smul, hvBF]; exact hXBF.symm⟩
  | 5 => exact ⟨v * B, v * A, mul_smul _ _ _, mul_smul _ _ _, by
      rw [mul_smul, mul_smul]; exact hF hABF.symm⟩
  | 6 => exact ⟨v * A, B⁻¹ * A, mul_smul _ _ _, mul_smul _ _ _, by
      rw [← h.comm, mul_smul, mul_smul, hABF', ← hvBF]; exact hF (hF hBF.symm)⟩
  | 7 => exact ⟨1, B⁻¹ * A, one_smul _ _, mul_smul _ _ _, by
      rw [one_smul, mul_smul]; exact fun h => hABF (inv_smul_eq_iff.1 h.symm)⟩

end KashaevVolumeConjecture.DoubleTwist

end
