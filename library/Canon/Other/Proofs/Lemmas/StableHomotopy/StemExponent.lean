import Canon.Other.Proofs.Lemmas.Algebra.Homology.CocycleExponent
import Canon.Other.Proofs.Lemmas.StableHomotopy.AttachingExponent
import Canon.Other.Proofs.Lemmas.StableHomotopy.LoopStageHomotopy
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CellChain
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ConeKernel

/-!
# The stems of positive degree are killed by an exponent

A class of degree `j + 1` is the class of a loop of a sphere of large dimension `N`. In the stage
`j` of cones on all loops this loop attaches a cell, whose chain less a filling in the sphere is a
cycle; a multiple of it bounds two stages later, as the homology of that stage is that of the
chains on cocycles, and is so a combination of loops of the stage between. The boundary of their
classes is that multiple of the sphere of the cell, and the lower stems take care of the descent.

## Main statements

* `Canon.StableHomotopy.exists_nsmul_stem_eq_zero`
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Spectrum Topology.Homotopy
open LinkHomology CubeLoop

/-- A cell whose attaching chain bounds has its attaching loop killed by every number that kills
the cycles one dimension up in a further cone. -/
theorem nsmul_attachingLoop_eq_zero
    {q : ℕ} (hq : 0 < q) {R S : Type} {Y : TopCat.{0}} {y₀ : Y} {φ : C(sphereWedge q R, Y)}
    (hφ : φ SphereWedge.base = y₀) (α : R)
    (hd : ∃ d, singularBoundary Y q d = MappingCone.attachChain φ y₀ α)
    {ψ : C(sphereWedge (q + 1) S, coneSpace φ SphereWedge.base y₀)}
    (hψ : ψ SphereWedge.base = coneBase φ SphereWedge.base y₀) {e : ℕ}
    (hkill : ∀ c, singularBoundary
        (coneSpace ψ SphereWedge.base (coneBase φ SphereWedge.base y₀)) q c = 0 →
      ∃ w, singularBoundary _ (q + 1) w = e • c) :
    e • suspensionClass (k := (q : ℤ)) (⟨φ.comp (wedgeCellLoop α).1,
      fun y hy => (congrArg φ ((wedgeCellLoop α).2 y hy)).trans hφ⟩ : Ω^ (Fin q) Y y₀) rfl = 0 := by
  obtain ⟨M, rfl⟩ : ∃ M, q = M + 1 := ⟨q - 1, by omega⟩
  obtain ⟨d, hd⟩ := hd
  let ι := MappingCone.ofTarget φ SphereWedge.base y₀
  let c := MappingCone.cellChain φ y₀ α - pushChain ι (M + 2) d
  have hc : singularBoundary _ (M + 1) c = 0 := by
    rw [map_sub, MappingCone.singularBoundary_cellChain, ← pushChain_singularBoundary, hd, sub_self]
  obtain ⟨w, hw⟩ := hkill (pushChain (MappingCone.ofTarget ψ SphereWedge.base _) (M + 2) c)
    (by rw [← pushChain_singularBoundary, hc, map_zero])
  obtain ⟨u, hu⟩ := MappingCone.exists_sub_boundary_mem_attachingChains hψ
    (c := e • c) ⟨w, hw.trans (map_nsmul _ e c).symm⟩
  let L := Finsupp.liftAddHom fun s : S => zmultiplesHom _
    (pushChain (extend (MappingCone.attachingLoop hψ s)) (M + 2) (cubeChain (M + 2)))
  obtain ⟨a, ha⟩ := (AddSubgroup.closure_le (K := L.range)).2
    (Set.range_subset_iff.2 fun s => ⟨Finsupp.single s 1, by simp [L]⟩) hu
  let H : AddSubgroup (singularChains (SphereWedge (M + 2) Unit) (M + 2)) :=
    { carrier := {z | IsNullAway {centre (M + 2)} z}
      zero_mem' := isNullAway_of_mem (zero_mem _)
      add_mem' := IsNullAway.add
      neg_mem' := IsNullAway.neg }
  let cls := QuotientAddGroup.mk' H
  let A := fun r : R => cls.comp (pushChain (MappingCone.cellCollapse φ y₀ r) (M + 2))
  have hA : ∀ r, (∑ s ∈ a.support, a s •
      cls (loopChain (MappingCone.cellCollapseLoop φ y₀ r (MappingCone.attachingLoop hψ s)))) =
        e • A r (MappingCone.cellChain φ y₀ α) := fun r => by
    have h0 := congrArg (A r) ha
    rw [Finsupp.liftAddHom_apply, Finsupp.sum, map_sum, map_sub, map_nsmul, map_sub,
      show A r (pushChain ι (M + 2) d) = 0 from
        (QuotientAddGroup.eq_zero_iff _).2 (MappingCone.isNullAway_cellCollapse_target r d),
      show A r (singularBoundary _ (M + 2) u) = 0 from
        (QuotientAddGroup.eq_zero_iff _).2 ⟨pushChain (MappingCone.cellCollapse φ y₀ r) (M + 3) u,
          by
          rw [pushChain_singularBoundary, sub_self]; exact zero_mem _⟩, sub_zero, sub_zero] at h0
    refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) h0
    rw [zmultiplesHom_apply, map_zsmul]
    exact congrArg (a s • cls ·) (MappingCone.pushChain_cellCollapse_extend r _).symm
  rw [← natCast_zsmul]
  refine zsmul_attaching_eq_zero_of_degrees hφ α e a.support a (MappingCone.attachingLoop hψ)
    (QuotientAddGroup.eq_iff_sub_mem.1 (?_ : cls _ = cls _)) fun r hr =>
      (QuotientAddGroup.eq_zero_iff _).1 (?_ : cls _ = 0)
  · rw [map_sum, map_zsmul, natCast_zsmul,
      ← MappingCone.pushChain_cellCollapse_cellChain (g := φ) (x₀ := y₀) α]
    simp only [map_zsmul]
    exact hA α
  · rw [map_sum]
    simp only [map_zsmul]
    refine (hA r).trans ?_
    rw [show A r (MappingCone.cellChain φ y₀ α) = 0 from (QuotientAddGroup.eq_zero_iff _).2
      (MappingCone.isNullAway_cellCollapse_cellChain (Ne.symm hr)), nsmul_zero]

/-- The attaching chain of a loop of a sphere in a stage bounds above the dimension of the
sphere. -/
theorem exists_boundary_eq_attachChain_stage {N i : ℕ}
    (f : Ω^ (Fin (N + 1 + i)) (sphereWedge N Unit) SphereWedge.base) :
    ∃ d, singularBoundary (loopStage N i).1 (N + 1 + i) d =
      MappingCone.attachChain (stageAttach N i) (loopStage N i).2 (stageLoop i f) := by
  have key : ∀ q, N < q → ∀ g : Ω^ (Fin q) (SphereWedge N Unit) SphereWedge.base,
      ∃ d, singularBoundary (SphereWedge N Unit) q d =
        pushChain (extend (GenLoop.const : Ω^ (Fin q) (SphereWedge N Unit) SphereWedge.base)) q
          (cubeChain q) - pushChain (extend g) q (cubeChain q) := fun q hq g => by
    obtain ⟨M, rfl⟩ : ∃ M, q = M + 1 := ⟨q - 1, by omega⟩
    exact exists_boundary_eq_of_sphereWedge hq (by
      rw [map_sub, singularBoundary_pushChain_extend, singularBoundary_pushChain_extend, sub_zero])
  obtain ⟨d, hd⟩ := key _ (by omega) f
  refine ⟨pushChain (stageInclusion N i) _ d, ?_⟩
  rw [← pushChain_singularBoundary, hd, map_sub, ← pushChain_comp, ← pushChain_comp]
  exact congrArg₂ (· - ·)
    (congrArg (fun F : C(Fin (N + 1 + i) → ℝ, (loopStage N i).1) => pushChain F _ (cubeChain _))
      (ContinuousMap.ext fun _ => stageInclusion_base N i)) rfl

/-- Every stem of positive degree is killed by a positive number. -/
theorem exists_nsmul_stem_eq_zero {k : ℤ} (hk : 0 < k) :
    ∃ e, 0 < e ∧ ∀ c : sphereSpectrum.StableHomotopyGroup k, e • c = 0 := by
  suffices h : ∀ (j : ℕ) (k : ℤ), k = j + 1 →
      ∃ e, 0 < e ∧ ∀ c : sphereSpectrum.StableHomotopyGroup k, e • c = 0 from
    h (k - 1).toNat k (by omega)
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro k hk
    have hlow : ∀ p, ∃ e, 0 < e ∧ (p < j → ∀ k', k' = ((j - p : ℕ) : ℤ) →
        ∀ c : sphereSpectrum.StableHomotopyGroup k', e • c = 0) := fun p => by
      by_cases hp : p < j
      · obtain ⟨e, he, h⟩ := ih (j - p - 1) (by omega) ((j - p : ℕ) : ℤ) (by omega)
        exact ⟨e, he, fun _ k' hk' => hk' ▸ h⟩
      · exact ⟨1, one_pos, fun h => absurd h hp⟩
    choose ε hε₀ hε using hlow
    obtain ⟨e₀, he₀, hK⟩ := exists_nsmul_eq_cocycleBoundary (j + 1)
    refine ⟨(∏ p ∈ Finset.range j, ε p) * e₀,
      Nat.mul_pos (Finset.prod_pos fun p _ => hε₀ p) he₀, fun c => ?_⟩
    obtain ⟨N, hN, f, hf⟩ := exists_sphereLoop_class hk c (j + 3)
    refine hf _ (exists_nsmul_eq_zero_of_stage N ((N + 1 + j : ℕ) : ℤ) j
      (fun p hp => hε p hp _ (by omega)) ?_)
    have hK' : ∀ m, m = N + (j + 1) → ∀ z : simplexCocycles N (m + 1) →₀ ℤ,
        cocycleBoundary N m z = 0 → ∃ w, cocycleBoundary N (m + 1) w = e₀ • z := by
      rintro m rfl
      exact hK N (by omega)
    have h := nsmul_attachingLoop_eq_zero (show 0 < N + 1 + j by omega)
      (φ := stageAttach N j) (y₀ := (loopStage N j).2) rfl (stageLoop j f)
      (exists_boundary_eq_attachChain_stage f) (ψ := stageAttach N (j + 1)) rfl fun c hc =>
        exists_boundary_eq_nsmul_loopStage (N := N) (i := j + 2) (by omega) (by omega)
          (hK' (N + 1 + j) (by omega)) hc
    exact h

end StableHomotopy

end Canon

end
