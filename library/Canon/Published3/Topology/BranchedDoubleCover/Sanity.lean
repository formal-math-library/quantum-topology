/-
Tests of branched double covers.
-/
import Canon.Lemmas.Links3.Topology.BranchedDoubleCover
import Canon.Manifold.BranchedDoubleCoverBall
import Canon.Published3.Topology.BranchedDoubleCover

/-!
# Tests of branched double covers

* The squaring map `(y, z) ↦ (y, z²)`, and the double covers of 3-dimensional spaces and of the
  4-ball that are given by charts, are branched double covers.
* Over a point of the branch set there is one point, over the others there are two.  So the map
  determines the branch set.  A branched double cover of a connected space is connected.
* The covering of the complement of the branch set determines the branched double cover.
* The trivial double cover, the map that folds the line and two planes with a common point are
  branched nowhere.
-/

namespace Published3.BranchedDoubleCoverSanity

open Set Topology Metric BranchedDoubleCover

/-- The map `(y, z) ↦ (y, z²)` is a double cover branched along the set of the points `(y, 0)`. -/
theorem isBranchedDoubleCover_sq (Y : Type*) [TopologicalSpace Y] [T2Space Y] :
    IsBranchedDoubleCover (fun q : Y × ℂ => (q.1, q.2 ^ 2)) {q | q.2 = 0} :=
  prod_sq Y

open scoped Manifold in
/-- The smooth double covers of the 4-ball branched along properly embedded surfaces are branched
double covers of the ball. -/
theorem isBranchedDoubleCover_ball {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 4) N] [IsManifold (𝓡∂ 4) 1 N]
    {o : Manifold.Orientation (𝓡∂ 4) N} {π : N → EuclideanSpace ℝ (Fin 4)}
    {F : Set (EuclideanSpace ℝ (Fin 4))} (h : Manifold.IsBranchedDoubleCoverOfBall o π F) :
    IsBranchedDoubleCover ((closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).restrictPreimage π)
      {x | (x : EuclideanSpace ℝ (Fin 4)) ∈ F} :=
  of_isBranchedDoubleCoverOfBall h

section General

variable {M M' X : Type*} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace X]
  {p : M → X} {p' : M' → X} {B : Set X}

/-- The double covers of 3-dimensional spaces branched along curves that are given by charts are
branched double covers. -/
theorem isBranchedDoubleCover_of_charts (h : Manifold3.IsDoubleBranchedCover p B) :
    IsBranchedDoubleCover p B :=
  of_isDoubleBranchedCover h

/-- The number of points over a point of the branch set is one, over other points it is two. -/
theorem natCard_fibre (h : IsBranchedDoubleCover p B) (x : X) [Decidable (x ∈ B)] :
    Nat.card (p ⁻¹' {x}) = if x ∈ B then 1 else 2 := by
  split_ifs with hx
  · obtain ⟨y, hy, hu⟩ := (h.2.2 x hx).1
    have : Unique (p ⁻¹' {x}) :=
      { default := ⟨y, hy⟩
        uniq := fun w => Subtype.ext (hu w w.2) }
    exact Nat.card_unique
  · simpa using (h.2.1 x hx).natCard_fiber

/-- The covering has no section over the complement of the branch set, unless it is unbranched. -/
theorem not_exists_section_compl (h : IsBranchedDoubleCover p B) (hB : B.Nonempty) :
    ¬ ∃ s : X → M, ContinuousOn s Bᶜ ∧ ∀ x ∈ Bᶜ, p (s x) = x := by
  obtain ⟨b, hb⟩ := hB
  simpa only [compl_eq_univ_sdiff] using (h.2.2 b hb).2 univ Filter.univ_mem

/-- A branched double cover of a connected space is connected, unless it is unbranched. -/
theorem connectedSpace [ConnectedSpace X] (h : IsBranchedDoubleCover p B) (hB : B.Nonempty) :
    ConnectedSpace M := by
  obtain ⟨b, hb⟩ := hB
  obtain ⟨y₀, hy₀, hu⟩ := (h.2.2 b hb).1
  have : Nonempty M := ⟨y₀⟩
  refine connectedSpace_iff_clopen.2 ⟨this, fun S hS => ?_⟩
  -- a clopen set that does not contain the point over `b` is empty
  have key (T : Set M) (hT : IsClopen T) (h0 : y₀ ∉ T) : T = ∅ := by
    have h1 : IsClopen (p '' T) := ⟨h.1.isClosedMap _ hT.1, isOpenMap h _ hT.2⟩
    rcases isClopen_iff.1 h1 with h2 | h2
    · exact image_eq_empty.1 h2
    · obtain ⟨y, hy, e⟩ := h2.symm.subset (mem_univ b)
      exact absurd (hu y e ▸ hy) h0
  by_cases h0 : y₀ ∈ S
  · exact Or.inr (compl_empty_iff.1 (key _ hS.compl fun h => h h0))
  · exact Or.inl (key S hS h0)

/-- The covering of the complement of the branch set determines the branched double cover. -/
theorem exists_homeomorph (h : IsBranchedDoubleCover p B) (h' : IsBranchedDoubleCover p' B)
    (φ : (p ⁻¹' Bᶜ) ≃ₜ (p' ⁻¹' Bᶜ)) (hφ : ∀ y, p' (φ y) = p y) :
    ∃ ψ : M ≃ₜ M', (∀ y, p' (ψ y) = p y) ∧ ∀ y : p ⁻¹' Bᶜ, ψ y = φ y := by
  obtain ⟨F, hF, hFp, hFφ⟩ := exists_extension h h' φ.continuous hφ
  obtain ⟨G, hG, hGp, hGφ⟩ := exists_extension h' h φ.symm.continuous
    fun y => by rw [← hφ, φ.apply_symm_apply]
  refine ⟨⟨⟨F, G, fun y => ?_, fun y => ?_⟩, hF, hG⟩, hFp, hFφ⟩
  · by_cases hy : p y ∈ B
    · exact (h.2.2 _ hy).1.unique (by rw [hGp, hFp]) rfl
    · rw [hFφ ⟨y, hy⟩, hGφ, φ.symm_apply_apply]
  · by_cases hy : p' y ∈ B
    · exact (h'.2.2 _ hy).1.unique (by rw [hFp, hGp]) rfl
    · rw [hGφ ⟨y, hy⟩, hFφ, φ.apply_symm_apply]

/-- The trivial double cover is branched nowhere. -/
theorem isBranchedDoubleCover_fst_iff :
    IsBranchedDoubleCover (Prod.fst : X × Fin 2 → X) B ↔ B = ∅ := by
  constructor
  · refine fun h => eq_empty_of_forall_notMem fun b hb => ?_
    have h1 := (h.2.2 b hb).1.unique (y₁ := (b, 0)) (y₂ := (b, 1)) rfl rfl
    exact zero_ne_one (congrArg Prod.snd h1)
  · rintro rfl
    exact ⟨isProperMap_fst_of_compactSpace, fun x _ => ⟨inferInstance, univ, mem_univ x,
      isOpen_univ, isOpen_univ.preimage continuous_fst, (Homeomorph.Set.univ _).trans
        ((Homeomorph.Set.univ X).symm.prodCongr (Homeomorph.refl _)), fun _ => rfl⟩,
      fun b hb => absurd hb (notMem_empty b)⟩

end General

/-- The map `x ↦ |x|` that folds the line onto the half-line is not branched along the end point. -/
theorem not_isBranchedDoubleCover_fold :
    ¬ IsBranchedDoubleCover (fun x : ℝ => ‖x‖₊) {0} := fun h =>
  (h.2.2 0 rfl).2 univ Filter.univ_mem ⟨fun x => x, by fun_prop, fun x _ => NNReal.nnnorm_eq x⟩

/-- Two planes with a common point, mapped to one plane, are not branched at that point. -/
theorem not_isBranchedDoubleCover_planes :
    ¬ IsBranchedDoubleCover (fun q : {q : ℂ × ℂ // q.1 * q.2 = 0} => q.1.1 + q.1.2) {0} := fun h =>
  (h.2.2 0 rfl).2 univ Filter.univ_mem ⟨fun z => ⟨(z, 0), mul_zero z⟩, by fun_prop, fun z _ =>
    add_zero z⟩

end Published3.BranchedDoubleCoverSanity
