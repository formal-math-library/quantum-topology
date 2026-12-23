import Canon.TangleGeneral.Higher.Proofs.Members.MovingMarks
import Canon.TangleGeneral.Higher.Proofs.Morse.BirthTangle
import Canon.TangleGeneral.Higher.Proofs.Pairs.Flattened

/-!
# Marks of birth members over planes through the axes of the rows

Below the top axis the rows read every coordinate up to the axis, so a mark whose covectors are
the directions of the rows reads a flat birth member in each of its aligned bases.  When marks
moving with the parameter read, at each parameter, some aligned flat basis of the plane, the
tangle of the member has the data of its profile; so it does with a constant mark reading the
rows.

## Main definitions

* `TangleGeneral.Higher.ReadsRows p v`: the marks reading the rows.
* `TangleGeneral.Higher.ReadsBasis p v D`: the marks reading an aligned flat basis of a plane.
* `TangleGeneral.Higher.rowCovectors p`: their covectors.

## Main results

* `TangleGeneral.Higher.Member.IsFlatBirth.tangle_movingMark_mem_of_reads`: the class of the
  profile.
* `TangleGeneral.Higher.Member.IsFlatBirth.tangle_movingMark_mem_filtration`,
  `tangle_constMark_mem_filtration`: the steps.
-/

open CategoryTheory Opposite Set Canon.Bordism HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Continuous
open TangleGeneral.Labels (baseMap ofTang)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- The covectors of a mark up to the axis `p` read the last `p + 1` horizontal directions in their
order.  Below the top axis these are the directions of their rows; at the top axis the first of them
is the direction before the rows, so that `ReadsRows.readsSquares` holds there too. -/
def ReadsRows (p : Fin (n + 2)) (v : Mark k (n + 1)) : Prop :=
  ∀ a : Fin (n + 2), a ≤ p → ∀ r : Fin (k + (n + 1)), (r : ℕ) + p + 1 = k + (n + 1) + a →
    ∀ w, v.1 a ⬝ᵥ horizontalIncl k (n + 1) w = w r

/-- The covectors of the directions of the rows. -/
def rowCovectors (p : Fin (n + 2)) (a : Fin (n + 2)) : Fin (k + (n + 2)) → ℝ :=
  fun i ↦ if (i : ℕ) + p + 1 = k + (n + 1) + a then 1 else 0

/-- **A mark with these covectors reads the rows.** -/
theorem readsRows_rowCovectors (p : Fin (n + 2)) (G : InnerProduct (k + (n + 2)))
    (u : Fin (k + (n + 2)) → ℝ) :
    ReadsRows p (rowCovectors (k := k) p, G, u) := by
  intro a _ r hr w
  show ∑ i : Fin (k + (n + 1) + 1), rowCovectors p a i * horizontalIncl k (n + 1) w i = w r
  rw [Finset.sum_eq_single r.castSucc (fun i _ hi ↦ ?_) (by simp)]
  · simp [rowCovectors, hr, horizontalIncl]
  · have hne : ¬ (i : ℕ) + p + 1 = k + (n + 1) + a := fun e ↦
      hi (Fin.ext (by simp; omega))
    simp [rowCovectors, hne]

/-- A mark reads a basis of a plane with coordinates read in the rows, orthogonal and scaled in
the others, in the coordinates up to the axis. -/
def ReadsBasis (p : Fin (n + 2)) (v : Mark k (n + 1))
    (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) : Prop :=
  ∃ A : (Fin (n + 2) → ℝ) ≃L[ℝ] (Fin (n + 2) → ℝ),
    (∀ τ r, IsRow p r → D (A τ) r = τ (rowCoord p r)) ∧
    (∀ τ, (∑ r, if IsRow p r then 0 else 3 * ((n : ℝ) + 2) * D (A τ) r ^ 2) =
      ∑ a, if HasRow p a then 0 else τ a ^ 2) ∧
    ∀ a, a ≤ p → ∀ τ, v.1 a ⬝ᵥ horizontalIncl k (n + 1) (D (A τ)) = τ a

namespace Member.IsFlatBirth

/-- **A mark reading a basis at a parameter reads an aligned flat member there.** -/
theorem exists_aligned_read {l : ℕ} {M : Member k (n + 1) l} {p : Fin (n + 2)}
    {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ} (h : M.IsFlatBirth p μ) (hμ : ContDiff ℝ ∞ μ)
    {v : Mark k (n + 1)} {s : ExtSimplex l} (hv : ReadsBasis p v (M.dir s.1)) :
    ∃ (M' : Member k (n + 1) l) (A : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)),
      Function.Surjective A ∧ M'.IsAligned p ∧ M'.IsFlat p ∧ M'.height = birthHeight p μ ∧
        (∀ τ, M.sheet.path (A τ, s.1) = M'.sheet.path (τ, s.1)) ∧
        ∀ (s' : ExtSimplex l) a, a ≤ p → ∀ τ,
          v.1 a ⬝ᵥ horizontalIncl k (n + 1) (M'.dir s'.1 τ) = τ a := by
  obtain ⟨A, hrow, hsum, hread⟩ := hv
  obtain ⟨M', hp, hf, hh, hdir, hpath⟩ := h.exists_aligned_of_basis hμ s A hrow hsum
  exact ⟨M', A, A.surjective, hp, hf, hh, hpath, fun s' a ha τ ↦ hdir s'.1 τ ▸ hread a ha τ⟩

/-- **Below the top axis a mark reading the rows reads a basis at every parameter.** -/
theorem readsBasis_of_readsRows {l : ℕ} {M : Member k (n + 1) l} {p : Fin (n + 2)}
    {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ} (h : M.IsFlatBirth p μ) (hp : (p : ℕ) ≤ n)
    {v : Mark k (n + 1)} (hv : ReadsRows p v) (s : ExtSimplex l) :
    ReadsBasis p v (M.dir s.1) := by
  obtain ⟨A, hrow, hsum⟩ := exists_basis_of_hasRowAxes
    (injective_of_horizontalIncl (M.turn_zero s ▸ M.injective_turn (s, 0))) (h.hasRowAxes s)
  refine ⟨A, hrow, hsum, fun a ha τ ↦ ?_⟩
  have := Fin.le_def.1 ha
  rw [hv a ha (coordRow p a ha) (by simp; omega), hrow τ _ ⟨by simp; omega, by simp; omega⟩]
  exact congrArg τ (Fin.ext (by simp; omega))

variable {d : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  {M : Member k (n + 1) L.unop.len} {p : Fin (n + 2)} {μ : ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {I : ∀ i, IntSimplex (d.unop i).len L.unop.len} (h : M.IsFlatBirth p μ) (hμ : ContDiff ℝ ∞ μ)
  (hP : IsPairPlaced (j := k + n) I μ)

include h hμ hP

/-- **With marks reading a basis at each parameter the tangle of a flat birth member has the data
of its profile.** -/
theorem tangle_movingMark_mem_of_reads (hI : M.sheet.IsPlaced I)
    (g : C(ExtSimplex L.unop.len, Mark k (n + 1)))
    (hg : ∀ s, ReadsBasis p (g s) (M.dir s.1))
    {Q : CriticalData (n + 2) → Prop} {hQ : IsScaleInvariant Q}
    (hQs : ∀ (s : ExtSimplex L.unop.len) X, deriv (fun t ↦ μ (t, s.1)) X = 0 →
      Generation.GraphInBox (m := k + n) I s X (μ (X, s.1)) → ∀ J : CriticalData (n + 2),
        (deriv (deriv fun t ↦ μ (t, s.1)) X < 0 → J.IsMorse ((p : ℕ) + 1)) →
        (0 < deriv (deriv fun t ↦ μ (t, s.1)) X → J.IsMorse p) →
        (deriv (deriv fun t ↦ μ (t, s.1)) X = 0 → 0 < iteratedDeriv 3 (fun t ↦ μ (t, s.1)) X →
          J.IsBirth p) → Q J) :
    (markedSub (classCondition k Q hQ) (baseMap 0 k (n + 2))).Mem (K := d) (l := L)
      (movingValue g (((ofTang 0 k (n + 2)).app d).app L (M.sheet.tangle hI))) :=
  tangle_movingMark_mem_of_bases hI g fun s ↦ by
    obtain ⟨M', A, hA, halign, hflat, hheight, hpath, hread⟩ := h.exists_aligned_read hμ (hg s)
    have hI' := (hP.isBirthPlaced halign hflat hheight).isPlaced_sheet hμ halign hheight
    refine ⟨M', A, hI', hA, hpath, Member.tangle_constMark_mem_of_axis hI' hμ hheight
      hread fun s' X hd hbox J ↦ ?_⟩
    have hs := (M'.slope_eq_zero_iff_axis hμ hheight (Pi.single p X) s'.1).2
      ⟨by simp, by simpa using hd⟩
    obtain ⟨-, -, hgraph⟩ := M'.graphInBox_of_slope_eq_zero (I := I) hμ halign hflat hheight
      (τ := Pi.single p X) hbox hs
    rw [Pi.single_eq_same] at hgraph
    exact hQs s' X hd hgraph J

/-- **The steps of the filtration with marks reading a basis at each parameter.** -/
theorem tangle_movingMark_mem_filtration (hI : M.sheet.IsPlaced I)
    (g : C(ExtSimplex L.unop.len, Mark k (n + 1)))
    (hg : ∀ s, ReadsBasis p (g s) (M.dir s.1)) {i : ℕ}
    (hi : ∀ (s : ExtSimplex L.unop.len) X, deriv (fun t ↦ μ (t, s.1)) X = 0 →
      Generation.GraphInBox (m := k + n) I s X (μ (X, s.1)) →
        (deriv (deriv fun t ↦ μ (t, s.1)) X < 0 ∧ (p : ℕ) + 2 ≤ i) ∨
        (0 < deriv (deriv fun t ↦ μ (t, s.1)) X ∧ (p : ℕ) + 1 ≤ i) ∨
        (deriv (deriv fun t ↦ μ (t, s.1)) X = 0 ∧
          0 < iteratedDeriv 3 (fun t ↦ μ (t, s.1)) X ∧ (p : ℕ) + 2 ≤ i)) :
    (markedSub (filtrationCondition k (n + 1) i) (baseMap 0 k (n + 2))).Mem (K := d) (l := L)
      (movingValue g (((ofTang 0 k (n + 2)).app d).app L (M.sheet.tangle hI))) := by
  refine tangle_movingMark_mem_of_reads h hμ hP hI g hg fun s X hd hbox J hneg hpos hflat ↦ ?_
  rcases hi s X hd hbox with ⟨hm, hi⟩ | ⟨hm, hi⟩ | ⟨hm, h3, hi⟩ <;>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
  · exact J.isInFiltration_succ.2 (Or.inl ⟨_, by omega, hneg hm⟩)
  · exact J.isInFiltration_succ.2 (Or.inl ⟨_, by omega, hpos hm⟩)
  · exact J.isInFiltration_succ.2 (Or.inr ⟨_, by omega, hflat hm h3⟩)

variable (hp : (p : ℕ) ≤ n) {v : Mark k (n + 1)} (hv : ReadsRows p v) (hI : M.sheet.IsPlaced I)

include hp hv

/-- **The steps of the filtration at a flat birth member.** -/
theorem tangle_constMark_mem_filtration {i : ℕ}
    (hi : ∀ (s : ExtSimplex L.unop.len) X, deriv (fun t ↦ μ (t, s.1)) X = 0 →
      Generation.GraphInBox (m := k + n) I s X (μ (X, s.1)) →
        (deriv (deriv fun t ↦ μ (t, s.1)) X < 0 ∧ (p : ℕ) + 2 ≤ i) ∨
        (0 < deriv (deriv fun t ↦ μ (t, s.1)) X ∧ (p : ℕ) + 1 ≤ i) ∨
        (deriv (deriv fun t ↦ μ (t, s.1)) X = 0 ∧
          0 < iteratedDeriv 3 (fun t ↦ μ (t, s.1)) X ∧ (p : ℕ) + 2 ≤ i)) :
    (markedSub (filtrationCondition k (n + 1) i) (baseMap 0 k (n + 2))).Mem
      (((constMark k (n + 2) v).app d).app L (M.sheet.tangle hI)) :=
  tangle_movingMark_mem_filtration h hμ hP hI (ContinuousMap.const _ v)
    (fun s ↦ h.readsBasis_of_readsRows hp hv s) hi

end Member.IsFlatBirth

end TangleGeneral.Higher
