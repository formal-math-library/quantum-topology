import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Subpath
import Mathlib.Topology.UnitInterval

/-!
# The fundamental group of a union of two open sets

When two path connected open sets cover a space and meet in a path connected set, the loops in
one set or in the other generate the fundamental group.
-/

noncomputable section

open Set
open scoped unitInterval
open Path.Homotopic.Quotient (mk)

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- A subgroup that contains every loop lying in one of two open sets as above is everything. -/
theorem mem_subgroup_of_two_open {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hcov : ∀ x, x ∈ A ∨ x ∈ B) (hAc : IsPathConnected A) (hBc : IsPathConnected B)
    (hAB : IsPathConnected (A ∩ B)) {x₀ : X} (hx₀ : x₀ ∈ A ∩ B)
    (S : Subgroup (FundamentalGroup X x₀))
    (hS : ∀ p : Path x₀ x₀, range p ⊆ A ∨ range p ⊆ B → FundamentalGroup.fromPath (mk p) ∈ S)
    (γ : FundamentalGroup X x₀) : γ ∈ S := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ => ?_
  have hq : ∀ a, ∃ q : Path x₀ a, (a ∈ A → range q ⊆ A) ∧ (a ∈ B → range q ⊆ B) := fun a => by
    by_cases ha : a ∈ A <;> by_cases hb : a ∈ B
    · have hj := hAB.joinedIn x₀ hx₀ a ⟨ha, hb⟩
      exact ⟨hj.somePath, fun _ => range_subset_iff.2 fun t => (hj.somePath_mem t).1,
        fun _ => range_subset_iff.2 fun t => (hj.somePath_mem t).2⟩
    · exact ⟨(hAc.joinedIn x₀ hx₀.1 a ha).somePath,
        fun _ => range_subset_iff.2 (JoinedIn.somePath_mem _), fun h => absurd h hb⟩
    · exact ⟨(hBc.joinedIn x₀ hx₀.2 a hb).somePath, fun h => absurd h ha,
        fun _ => range_subset_iff.2 (JoinedIn.somePath_mem _)⟩
    · exact absurd (hcov a) (by simp [ha, hb])
  choose q hqA hqB using hq
  have hseg : ∀ {a b : X} (p : Path a b), range p ⊆ A ∨ range p ⊆ B →
      FundamentalGroup.fromPath (((mk (q a)).trans (mk p)).trans (mk (q b)).symm) ∈ S := by
    intro a b p hp
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_trans]
    refine hS _ (hp.imp (fun h => ?_) fun h => ?_) <;>
      rw [Path.trans_range, Path.trans_range, Path.symm_range, union_subset_iff, union_subset_iff]
    · exact ⟨⟨hqA a (h ⟨0, p.source⟩), h⟩, hqA b (h ⟨1, p.target⟩)⟩
    · exact ⟨⟨hqB a (h ⟨0, p.source⟩), h⟩, hqB b (h ⟨1, p.target⟩)⟩
  obtain ⟨t, ht0, htmono, ⟨n, hn⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i : Bool => γ ⁻¹' (if i then A else B))
    (fun i => by cases i <;> simp <;> exact IsOpen.preimage γ.continuous ‹_›)
    (fun s _ => (hcov (γ s)).elim (fun h => mem_iUnion.2 ⟨true, h⟩)
      fun h => mem_iUnion.2 ⟨false, h⟩)
  let F : I → FundamentalGroup X x₀ := fun s => FundamentalGroup.fromPath
    ((((mk (q x₀)).trans (mk ((γ.subpath 0 s).cast γ.source.symm rfl))).trans (mk (q (γ s))).symm))
  have hstep : ∀ k, F (t k) ∈ S := fun k => by
    induction k with
    | zero =>
      rw [ht0]
      refine hseg _ ?_
      rw [Path.cast_coe, Path.range_subpath, uIcc_self, image_singleton, γ.source]
      exact Or.inl (singleton_subset_iff.2 hx₀.1)
    | succ k ih =>
      obtain ⟨i, hi⟩ := hsub k
      have hr : range (γ.subpath (t k) (t (k + 1))) ⊆ if i then A else B := by
        rw [Path.range_subpath, uIcc_of_le (htmono k.le_succ)]
        exact image_subset_iff.2 hi
      have h := S.mul_mem (hseg (γ.subpath (t k) (t (k + 1))) (by
        cases i
        · exact Or.inr hr
        · exact Or.inl hr)) ih
      rw [FundamentalGroup.mul_def] at h
      have hsplit : mk ((γ.subpath 0 (t (k + 1))).cast γ.source.symm rfl) =
          (mk ((γ.subpath 0 (t k)).cast γ.source.symm rfl)).trans
            (mk (γ.subpath (t k) (t (k + 1)))) := by
        rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
        exact ⟨((Path.Homotopy.subpathTransSubpath γ 0 (t k) (t (k + 1))).symm).pathCast
          γ.source.symm rfl⟩
      convert h using 1
      simp only [F, hsplit, Path.Homotopic.Quotient.trans_assoc]
      simp only [← Path.Homotopic.Quotient.trans_assoc]
      simp [Path.Homotopic.Quotient.trans_assoc]
  have hF : ∀ u : I, u = 1 → F u = FundamentalGroup.fromPath
      (((mk (q x₀)).trans (mk γ)).trans (mk (q x₀)).symm) := by
    rintro u rfl
    have key : ∀ (y : X) (h : y = x₀) (δ : Path x₀ y),
        ((mk (q x₀)).trans (mk δ)).trans (mk (q y)).symm =
          (((mk (q x₀)).trans (mk (δ.cast rfl h.symm))).trans (mk (q x₀)).symm) := by
      rintro y rfl δ
      rfl
    refine (congrArg FundamentalGroup.fromPath (key _ γ.target _)).trans ?_
    rw [Path.subpath_zero_one]
    rfl
  have h1 := hstep n
  rw [hF _ (hn n le_rfl)] at h1
  have h2 := hS (q x₀) (Or.inl (hqA x₀ hx₀.1))
  have h := S.mul_mem (S.mul_mem h2 h1) (S.inv_mem h2)
  rw [FundamentalGroup.inv_def, FundamentalGroup.mul_def, FundamentalGroup.mul_def] at h
  convert h using 1
  simp only [Path.Homotopic.Quotient.trans_assoc]
  simp only [← Path.Homotopic.Quotient.trans_assoc]
  simp [Path.Homotopic.Quotient.trans_assoc]

end Canon

end
