/-
Curves moved to where the surface of handles is seen from above.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.TransverseIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.DiscShrink
import Canon.Trisection.Proofs.Flat.Charts
import Canon.Trisection.Proofs.Flat.FarCap
import Canon.Trisection.Proofs.Flat.HandleDisc

/-!
# Curves seen from above

The far cap and, in every handle, the part over the rectangle lie in closed discs of embedded
planes, those of the handles in disjoint windows.  So finitely many disjoint curves are moved by
an isotopy to where the surface is seen from above, transversely to given curves.

## Main definitions

* `HandleCalculus.Flat.visibleSet`: the part of the surface seen from above.

## Main results

* `HandleCalculus.Flat.exists_visible_isTransverse`: the isotopy.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Flat

open Canon Canon.SurgeryDiagram
open Canon.RegularFunction (incl)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F]

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- Maps isotopic to the identity inside disjoint sets together make one. -/
theorem exists_isIsotopicToIdIn_iUnion {ι : Type*} [Finite ι] {U : ι → Set F}
    (hU : Pairwise (Disjoint on U)) {h : ι → F → F}
    (hh : ∀ i, IsIsotopicToIdIn (𝓡 2) (U i) (h i)) :
    ∃ g, IsIsotopicToIdIn (𝓡 2) (⋃ i, U i) g ∧ ∀ i, EqOn g (h i) (U i) := by
  classical
  have := Fintype.ofFinite ι
  suffices key : ∀ s : Finset ι, ∃ g, IsIsotopicToIdIn (𝓡 2) (⋃ i ∈ s, U i) g ∧
      ∀ i ∈ s, EqOn g (h i) (U i) by
    obtain ⟨g, hg, he⟩ := key Finset.univ
    exact ⟨g, hg.mono (iUnion₂_subset fun i _ => subset_iUnion U i),
      fun i => he i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id, IsIsotopicToIdIn.id, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert a s ha ih =>
    obtain ⟨g, hg, he⟩ := ih
    refine ⟨h a ∘ g, ((hh a).mono ?_).comp (hg.mono ?_), fun i hi x hx => ?_⟩
    · exact subset_iUnion₂ (s := fun i _ => U i) a (Finset.mem_insert_self a s)
    · exact biUnion_subset_biUnion_left fun i hi => Finset.mem_insert_of_mem hi
    rw [comp_apply]
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [hg.apply_of_notMem fun hm => ?_]
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hm
      exact disjoint_left.1 (hU fun e : i = j => ha (e ▸ hj)) hx hxj
    · rw [he i hi hx]
      exact (hh a).apply_of_notMem fun hm =>
        disjoint_left.1 (hU fun e : i = a => ha (e ▸ hi)) ((hh i).mapsTo hx) hm

/-- In an embedded plane a disc is pushed off finitely many curves within the plane. -/
theorem exists_push_off {π : E2 → F} (hπ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ π) (hi : Injective π)
    (r : ℝ) {ι : Type*} [Finite ι] (γ : ι → SimpleClosedCurve (𝓡 2) F) :
    ∃ g, IsIsotopicToIdIn (𝓡 2) (range π) g ∧
      ∀ i, Disjoint (g '' (π '' closedBall 0 r)) (γ i).range := by
  have hopen : IsOpen (range π) := hπ.isLocalHomeomorph.isOpenMap.isOpen_range
  set O := range π \ ⋃ i, (γ i).range
  have hO : IsOpen O :=
    hopen.sdiff (isClosed_iUnion_of_finite fun i => (γ i).isCompact_range.isClosed)
  obtain ⟨_, ⟨q, rfl⟩, hp⟩ : O.Nonempty := sdiff_nonempty.2 fun hsub => by
    have hint := interior_eq_empty_of_subset_curves (I := 𝓡 2) (γ := fun i => (γ i).toFun)
      (s := fun _ => univ) (by simp) (fun i t _ => ((γ i).contMDiff_toFun t).of_le (by simp))
      (K := ⋃ i, (γ i).range) fun z hz => by
        obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
        exact mem_iUnion.2 ⟨i, t, trivial, rfl⟩
    exact hint.le (interior_maximal hsub hopen (mem_range_self 0))
  obtain ⟨g₁, hg₁, hg₁0⟩ := exists_isIsotopicToIdIn_apply_eq (n := 2) hopen
    (isPreconnected_range hπ.contMDiff.continuous) (mem_range_self (0 : E2)) (mem_range_self q)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ((hO.preimage hg₁.contMDiff.continuous).preimage
    hπ.contMDiff.continuous) 0 (show g₁ (π 0) ∈ O by rw [hg₁0]; exact ⟨mem_range_self q, hp⟩)
  obtain ⟨G, hG, hGr⟩ := exists_isSupportedDiffeotopic_shrink (n := 2) r hε
  refine ⟨g₁ ∘ extendById π G,
    hg₁.comp (isIsotopicToIdIn_extendById_of_supported hπ hi subset_rfl hG), fun i => ?_⟩
  refine disjoint_left.2 ?_
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ hm
  rw [comp_apply, extendById_apply hi] at hm
  exact (hball (hGr hz)).2 (mem_iUnion.2 ⟨i, hm⟩)

variable {n : ℕ} (w : BraidWord (n + 1))

/-- The part of the surface seen from above. -/
def visibleSet : Set (surfaceFunction w).ZeroSet := {p | IsVisible w (incl p)}

theorem mem_visibleSet_iff (p : (surfaceFunction w).ZeroSet) :
    p ∈ visibleSet w ↔
      ‖incl p‖ ^ 2 < 2 ∧ ∀ k, p ∉ incl ⁻¹' (handlePoint w k '' hiddenBox) := by
  constructor
  · rintro ⟨-, h2, h⟩
    refine ⟨h2, fun k ⟨q, ⟨he, hx, hy⟩, hq⟩ => h k q hx hy he hq.symm⟩
  · rintro ⟨h2, h⟩
    exact ⟨RegularFunction.toFun_incl p, h2,
      fun k q hx hy he hq => h k ⟨q, ⟨he, hx, hy⟩, hq.symm⟩⟩

theorem isOpen_visibleSet : IsOpen (visibleSet w) := by
  have hc := RegularFunction.isEmbedding_incl (f := surfaceFunction w) |>.continuous
  have h : IsOpen ({p : (surfaceFunction w).ZeroSet | ‖incl p‖ ^ 2 < 2} ∩
      ⋂ k, (incl ⁻¹' (handlePoint w k '' hiddenBox))ᶜ) :=
    (isOpen_lt ((continuous_norm.comp hc).pow 2) continuous_const).inter
      (isOpen_iInter_of_finite fun k =>
        ((isCompact_hiddenBox.image (contDiff_handlePoint w k).continuous).isClosed.preimage
          hc).isOpen_compl)
  convert h using 1
  ext p
  simp [mem_visibleSet_iff w p]

/-- Finitely many curves are moved by an isotopy to where the surface is seen from above. -/
theorem exists_visible {ι : Type*} [Finite ι]
    (γ : ι → SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet) :
    ∃ φ : (surfaceFunction w).ZeroSet ≃ₘ⟮𝓡 2, 𝓡 2⟯ (surfaceFunction w).ZeroSet,
      IsIsotopicToIdIn (𝓡 2) univ φ ∧ ∀ i, ((γ i).mapDiffeomorph φ).range ⊆ visibleSet w := by
  -- off the far cap
  obtain ⟨π₀, hπ₀, hi₀, r₀, hr₀⟩ := exists_capPlane w
  obtain ⟨g₀, hg₀, hd₀⟩ := exists_push_off hπ₀ hi₀ r₀ γ
  obtain ⟨h₀, hh₀, -, hright₀⟩ := hg₀.exists_inverse
  obtain ⟨φ₀, rfl⟩ := hh₀.exists_diffeomorph
  -- off the discs under the arches, inside the windows
  choose c hc hci hcw rc hrc using exists_handlePlane w
  choose g hg hd using fun k => exists_push_off (hc k) (hci k) (rc k)
    fun i => (γ i).mapDiffeomorph φ₀
  choose h hh hleft hright using fun k => (hg k).exists_inverse
  have hdisj : Pairwise (Disjoint on fun k => range (c k)) := fun j k hjk =>
    ((disjoint_handleWindow w j hjk).preimage incl).mono (hcw j) (hcw k)
  obtain ⟨f, hf, hfe⟩ := exists_isIsotopicToIdIn_iUnion hdisj hh
  obtain ⟨φ₁, rfl⟩ := hf.exists_diffeomorph
  refine ⟨φ₀.trans φ₁, (hf.mono (subset_univ _)).comp (hh₀.mono (subset_univ _)), fun i => ?_⟩
  rintro _ ⟨t, rfl⟩
  show φ₁ (φ₀ (γ i t)) ∈ visibleSet w
  set x := φ₀ (γ i t)
  have hfar : ‖incl x‖ ^ 2 < 2 := not_le.1 fun hx =>
    disjoint_left.1 (hd₀ i) ⟨x, hr₀ hx, hright₀ (γ i t)⟩ ⟨t, rfl⟩
  rw [mem_visibleSet_iff]
  by_cases hk : ∃ k, x ∈ range (c k)
  · obtain ⟨k, hk⟩ := hk
    rw [hfe k hk]
    have hmem : h k x ∈ range (c k) := (hh k).mapsTo hk
    have hnorm := norm_sq_lt_of_mem_handleWindow w (hcw k hmem)
    refine ⟨hnorm, fun j hj => ?_⟩
    obtain ⟨z, hz, hzx⟩ := hrc j hj
    obtain rfl : j = k := by_contra fun hne =>
      disjoint_left.1 (hdisj hne) ⟨z, hzx⟩ hmem
    exact disjoint_left.1 (hd j i) ⟨_, ⟨z, hz, rfl⟩, by rw [hzx]; exact hright j x⟩ ⟨t, rfl⟩
  · push Not at hk
    rw [hf.apply_of_notMem fun hm => (mem_iUnion.1 hm).elim hk]
    refine ⟨hfar, fun j hj => ?_⟩
    obtain ⟨z, hz, hzx⟩ := hrc j hj
    exact hk j ⟨z, hzx⟩

/-- Finitely many disjoint curves are moved by an isotopy to where the surface is seen from
above, transversely to finitely many given curves. -/
theorem exists_visible_isTransverse (o : ManifoldOrientation (𝓡 2) (surfaceFunction w).ZeroSet)
    {g : ℕ} {ι : Type*} [Finite ι]
    (c : ι → SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet)
    (γ : Fin g → SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet)
    (hγ : Pairwise fun i j => Disjoint (γ i).range (γ j).range) :
    ∃ φ : (surfaceFunction w).ZeroSet ≃ₘ⟮𝓡 2, 𝓡 2⟯ (surfaceFunction w).ZeroSet,
      IsCompactlyIsotopicToId (𝓡 2) φ ∧
      (∀ i, ((γ i).mapDiffeomorph φ).range ⊆ visibleSet w) ∧
      ∀ l i, (c l).IsTransverse ((γ i).mapDiffeomorph φ) := by
  obtain ⟨φ, hφ, hvis⟩ := exists_visible w γ
  obtain ⟨χ, hχ, ht⟩ := exists_isIsotopicToIdIn_isTransverse o c
    (fun i => (γ i).mapDiffeomorph φ) (fun i j hij => by
      simp only [SimpleClosedCurve.range_mapDiffeomorph]
      exact (disjoint_image_iff φ.injective).2 (hγ hij)) (isOpen_visibleSet w) hvis
  refine ⟨φ.trans χ, ((hχ.mono (subset_univ _)).comp hφ).isCompactlyIsotopicToId,
    fun i => ?_, fun l i => ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact hχ.mapsTo (hvis i ⟨t, rfl⟩)
  · exact ht l i

end HandleCalculus.Flat

end
