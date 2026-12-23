/-
A path of the surface and its copy are not homotopic when it joins two sides of the boundary.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Double.Fold
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UrysohnsLemma

/-!
# Crossing the seam of the double

Let the boundary be split into two closed parts.  A function which is one half on the first part
and zero on the second makes a map of the double to the circle, on one copy with one sign and on
the other with the opposite sign.  It tells a path between the parts from its copy.

* `NormalSurfaces.Conjugacy.not_homotopic_copy`: such a path and its copy are not homotopic.
-/

open Set Topology TopManifold
open scoped unitInterval

namespace NormalSurfaces.Conjugacy

variable {F D : Type*} [TopologicalSpace F] [TopologicalSpace D] {j₁ j₂ : F → D}

/-- A path between the parts of a split boundary is not homotopic, ends fixed, to its copy. -/
theorem not_homotopic_copy [NormalSpace F] (hj : IsGluedDouble 2 j₁ j₂) {A B : Set F}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) (hcov : boundary 2 F = A ∪ B)
    {x y : F} (γ : Path x y) (hx : x ∈ A) (hy : y ∈ B) :
    ¬ (γ.map hj.1.continuous).Homotopic
      ((γ.map hj.2.1.continuous).cast (eq_of_mem_boundary hj (hcov ▸ Or.inl hx))
        (eq_of_mem_boundary hj (hcov ▸ Or.inr hy))) := by
  obtain ⟨u, hu0, hu1, -⟩ := exists_continuous_zero_one_of_isClosed hB hA hAB.symm
  let p : ℝ → AddCircle (1 : ℝ) := (↑)
  let a : C(F, AddCircle (1 : ℝ)) := ⟨fun z => p (u z / 2),
    (AddCircle.continuous_mk' 1).comp (u.continuous.div_const 2)⟩
  let b : C(F, AddCircle (1 : ℝ)) := ⟨fun z => p (1 - u z / 2),
    (AddCircle.continuous_mk' 1).comp (continuous_const.sub (u.continuous.div_const 2))⟩
  have hone : ∀ t : ℝ, p (t + 1) = p t := fun t => AddCircle.coe_add_period 1 t
  obtain ⟨q, hq₁, hq₂⟩ := exists_map_of_double hj a b fun z hz => by
    show p (u z / 2) = p (1 - u z / 2)
    rcases (hcov ▸ hz : z ∈ A ∪ B) with h | h
    · rw [hu1 h]; norm_num
    · rw [hu0 h]
      simpa using (hone 0).symm
  intro H
  let L₁ : C(I, ℝ) := ⟨fun t => u (γ t) / 2, (u.continuous.comp γ.continuous).div_const 2⟩
  let L₂ : C(I, ℝ) := ⟨fun t => 1 - u (γ t) / 2,
    continuous_const.sub ((u.continuous.comp γ.continuous).div_const 2)⟩
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let e : ℝ := u x / 2
  have he : e = 1 - u x / 2 := by simp only [e, hu1 hx]; norm_num
  have h1 : ((γ.map hj.1.continuous).map q.continuous : C(I, AddCircle (1 : ℝ))) 0 = p e := by
    show q (j₁ (γ 0)) = p e
    rw [γ.source]
    exact hq₁ x
  have h2 : (((γ.map hj.2.1.continuous).cast (eq_of_mem_boundary hj (hcov ▸ Or.inl hx))
      (eq_of_mem_boundary hj (hcov ▸ Or.inr hy))).map q.continuous :
        C(I, AddCircle (1 : ℝ))) 0 = p e := by
    show q (j₂ (γ 0)) = p e
    rw [γ.source, he]
    exact hq₂ x
  have hl1 : L₁ = cov.liftPath _ e h1 := (cov.eq_liftPath_iff' (γ_0 := h1)).2
    ⟨funext fun t => by exact (hq₁ (γ t)).symm, by simp [L₁, e]⟩
  have hl2 : L₂ = cov.liftPath _ e h2 := (cov.eq_liftPath_iff' (γ_0 := h2)).2
    ⟨funext fun t => by exact (hq₂ (γ t)).symm, by simp [L₂, he]⟩
  have key : L₁ 1 = L₂ 1 := by
    rw [hl1, hl2]
    exact cov.liftPath_apply_one_eq_of_homotopicRel (H.map q) e h1 h2
  simp [L₁, L₂, hu0 hy] at key

end NormalSurfaces.Conjugacy
