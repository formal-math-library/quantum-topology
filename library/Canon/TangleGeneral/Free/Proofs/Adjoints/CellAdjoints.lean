import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarContractible
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarStepCells
import Canon.TangleGeneral.Free.Proofs.Adjoints.NormalExists
import Canon.TangleGeneral.Free.Proofs.Adjoints.PlanarTangles

/-!
# Adjoints from maps out of the planar grids

The steep steps among the types of planar grids have adjoints. So do their images in an
injectively fibrant space, when the directions of the grids are read as those of tangles. As every
cell of tangles is joined to a normal member and a normal member is reached by both steep steps,
the image of every cell of labelled tangles has both adjoints.

## Main results

* `TangleGeneral.Free.holdsAt_map_bandStep`: properties of the steep step pass to its image.
* `TangleGeneral.Free.hasAdjointsAt_map_of_bandSteps`: adjoints of the image of a cell of tangles
  which both steep steps reach.
* `TangleGeneral.Free.hasAdjointsAt_map_labelDiagram`: all cells.
-/

open CategoryTheory Opposite Simplicial Canon Canon.Bordism Canon.MultiSimplicialSpace
open TangleGeneral.Continuous
open TangleGeneral.Labels (labelModel)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Free

/-- A property of the steep step among the types of planar grids passes to its image under a map
of the grids with the directions read across. -/
theorem holdsAt_map_bandStep
    {P : ∀ {m : ℕ} {X : MultiSimplicialSpace.{0} (m + 2)} {x y : X.Object},
      (Hom x y).Object → Prop}
    (hP : IsPairStable P) {j r N : ℕ} (h : r + 2 + j = N) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hs : HoldsAt P (j + 1) (planarTypes j r) (stepCell j r e he))
    {R : MultiSimplicialSpace.{0} N} (hR : IsInjectivelyFibrant R)
    (Φ : (planarIndex h).op ⋙ planarGrids j r ⟶ R)
    (hk : ∀ i : Fin (r + 2 + j), (i : ℕ) ≤ j →
      ((planarIndex h).obj (MultiSimplex.cell (j + 1) N) i).len ≠ 0) :
    HoldsAt P (j + 1) R ((Φ.app (op (MultiSimplex.cell (j + 1) N))).app _
      (bandStep j r hk e he)) := by
  subst h
  exact HoldsAt.of_rectification hP (isHomotopyDiscrete_planarGrids j r) hR Φ
    (w := bandStep j r hk e he) hs

/-- The image of the falling steep step has a right adjoint and that of the rising one a left
adjoint, so a cell in the components of both images has both. -/
theorem hasAdjointsAt_of_bandStep {j r N : ℕ} (h : r + 2 + j = N)
    {R : MultiSimplicialSpace.{0} N} (hR : IsInjectivelyFibrant R)
    (Φ Ψ : (planarIndex h).op ⋙ planarGrids j r ⟶ R)
    (hk : ∀ i : Fin (r + 2 + j), (i : ℕ) ≤ j →
      ((planarIndex h).obj (MultiSimplex.cell (j + 1) N) i).len ≠ 0)
    {x : (R.obj (op (MultiSimplex.cell (j + 1) N))) _⦋0⦌}
    (hΦ : SSet.π₀.mk ((Φ.app (op (MultiSimplex.cell (j + 1) N))).app _
      (bandStep j r hk (-1) (Or.inr rfl))) = SSet.π₀.mk x)
    (hΨ : SSet.π₀.mk ((Ψ.app (op (MultiSimplex.cell (j + 1) N))).app _
      (bandStep j r hk 1 (Or.inl rfl))) = SSet.π₀.mk x) :
    HasAdjointsAt (j + 1) R x :=
  ⟨(holdsAt_map_bandStep isPairStable_right h (Or.inr rfl) (hasRightAdjointAt_stepCell j r)
      hR Φ hk).congr hΦ,
    (holdsAt_map_bandStep isPairStable_left h (Or.inl rfl) (hasLeftAdjointAt_stepCell j r)
      hR Ψ hk).congr hΨ⟩

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}

/-- A point of a level of labelled tangles is one member. -/
theorem eq_vertex {K : Fin (k + n) → ℕ} (c : ((labelModel π).level K) _⦋0⦌) :
    ∃ μ : TangMember π K, ∃ hμ : IsMember μ, c = vertex μ hμ := by
  let s₀ : TopologicalSimplex 0 := (default : stdSimplex ℝ (Fin 1))
  have e : c.1 = fun _ ↦ c.1 s₀ :=
    funext fun s ↦ congrArg c.1 (Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) s s₀)
  exact ⟨c.1 s₀, e ▸ c.2, Subtype.ext e⟩

/-- A cell of tangles that both steep steps reach, by maps from the planar grids, has both
adjoints in every injectively fibrant space to which the tangles map. -/
theorem hasAdjointsAt_map_of_bandSteps {j r : ℕ} (h : r + 2 + j = k + n)
    {R : MultiSimplicialSpace.{0} (k + n)} (hR : IsInjectivelyFibrant R)
    (Φ : (labelModel π).diagram ⟶ R)
    (c : ((labelModel π).diagram.obj (op (MultiSimplex.cell (j + 1) (k + n)))) _⦋0⦌)
    (hk : ∀ i : Fin (r + 2 + j), (i : ℕ) ≤ j →
      ((planarIndex h).obj (MultiSimplex.cell (j + 1) (k + n)) i).len ≠ 0)
    (Θ : ∀ ε : ℝ, ε * ε = 1 → ((planarIndex h).op ⋙ planarGrids j r ⟶ (labelModel π).diagram))
    (hΘ : ∀ (e : ℝ) (he : e = 1 ∨ e = -1) (hε : -e * -e = 1),
      SSet.π₀.mk (((Θ (-e) hε).app (op (MultiSimplex.cell (j + 1) (k + n)))).app _
        (bandStep j r hk e he)) = SSet.π₀.mk c) :
    HasAdjointsAt (j + 1) R ((Φ.app (op (MultiSimplex.cell (j + 1) (k + n)))).app _ c) := by
  have key (e : ℝ) (he : e = 1 ∨ e = -1) (hε : -e * -e = 1) :
      SSet.π₀.mk (((Θ (-e) hε ≫ Φ).app (op (MultiSimplex.cell (j + 1) (k + n)))).app _
          (bandStep j r hk e he)) =
        SSet.π₀.mk ((Φ.app (op (MultiSimplex.cell (j + 1) (k + n)))).app _ c) :=
    (SSet.mapπ₀_mk (Φ.app _) _).symm.trans
      ((congrArg (SSet.mapπ₀ (Φ.app _)) (hΘ e he hε)).trans (SSet.mapπ₀_mk (Φ.app _) c))
  exact hasAdjointsAt_of_bandStep h hR (Θ (- -1) (by norm_num) ≫ Φ) (Θ (-1) (by norm_num) ≫ Φ)
    hk (key (-1) (Or.inr rfl) (by norm_num)) (key 1 (Or.inl rfl) (by norm_num))

/-- In an injectively fibrant space the image of every `j`-cell of labelled tangles has both
adjoints, for `1 ≤ j < k + n`. -/
theorem hasAdjointsAt_map_labelDiagram {j : ℕ} (hj : 1 ≤ j) (hjn : j < k + n)
    {R : MultiSimplicialSpace.{0} (k + n)} (hR : IsInjectivelyFibrant R)
    (Φ : (labelModel π).diagram ⟶ R)
    (c : ((labelModel π).diagram.obj (op (MultiSimplex.cell j (k + n)))) _⦋0⦌) :
    HasAdjointsAt j R ((Φ.app (op (MultiSimplex.cell j (k + n)))).app _ c) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨r, h⟩ : ∃ r, r + 2 + i = k + n := ⟨k + n - 2 - i, by omega⟩
  obtain ⟨μ, hμ, rfl⟩ := eq_vertex c
  obtain ⟨τ, hτ, e⟩ := exists_isNormalMember (L := i + 1)
    (fun m ↦ by simp only [MultiSimplex.cell_len]; split_ifs <;> omega)
    (fun m hm ↦ by simp only [MultiSimplex.cell_len]; rw [if_neg (by omega)]) hμ
  have hk : ∀ m : Fin (r + 2 + i), (m : ℕ) ≤ i →
      ((planarIndex h).obj (MultiSimplex.cell (i + 1) (k + n)) m).len ≠ 0 := fun m hm ↦ by
    simp [planarIndex, MultiSimplex.cell_len, Nat.lt_succ_of_le hm]
  exact hasAdjointsAt_map_of_bandSteps h hR Φ _ hk (fun ε hε ↦ planarTangles h ε hε hτ)
    fun _ he hε ↦ (π₀_mk_planarTangles_bandStep h hτ hk he hε).trans e

end TangleGeneral.Free
