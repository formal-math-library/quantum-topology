/-
Families of curves dual to one family of curves.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Duals.Crossings
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Meaning

/-!
# Families dual to one family of curves

Families of curves dual to some of the curves of one family are carried onto one another by a
positive diffeomorphism keeping every curve of that family.

## Main results

* `HandleCalculus.Standard.exists_carriedDuals`.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Standard

open Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [ConnectedSpace F] {n : ℕ}

/-- Families dual to some of the curves of a family are carried onto one another by a positive
diffeomorphism which keeps every curve of it. -/
theorem exists_carriedDuals (o : ManifoldOrientation (𝓡 2) F)
    {y x x' : Fin n → SimpleClosedCurve (𝓡 2) F}
    (hy : Pairwise fun i j => Disjoint (y i).range (y j).range) {s : Finset (Fin n)}
    (hx : ∀ i ∈ s, (x i).MeetsOnce (y i))
    (hxd : ∀ i ∈ s, ∀ j, j ≠ i → Disjoint (x i).range (y j).range)
    (hxx : (s : Set (Fin n)).Pairwise fun i j => Disjoint (x i).range (x j).range)
    (hx' : ∀ i ∈ s, (x' i).MeetsOnce (y i))
    (hx'd : ∀ i ∈ s, ∀ j, j ≠ i → Disjoint (x' i).range (y j).range)
    (hx'x' : (s : Set (Fin n)).Pairwise fun i j => Disjoint (x' i).range (x' j).range) :
    ∃ ψ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, IsOrientationPreserving o o ψ ∧
      (∀ i, ψ '' (y i).range = (y i).range) ∧ ∀ i ∈ s, ψ '' (x i).range = (x' i).range := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Diffeomorph.refl _ F ∞, isOrientationPreserving_id o, fun i => image_id _, by simp⟩
  | @insert a s has ih =>
    obtain ⟨ψ, hψ, hψy, hψx⟩ := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
      (fun i hi => hxd i (Finset.mem_insert_of_mem hi))
      (hxx.mono (Finset.coe_subset.2 (Finset.subset_insert a s)))
      (fun i hi => hx' i (Finset.mem_insert_of_mem hi))
      (fun i hi => hx'd i (Finset.mem_insert_of_mem hi))
      (hx'x'.mono (Finset.coe_subset.2 (Finset.subset_insert a s)))
    have ha : a ∈ insert a s := Finset.mem_insert_self a s
    have hne : ∀ i ∈ s, i ≠ a := fun i hi e => has (e ▸ hi)
    -- the complement of what is to be kept
    set Z : Set F := (⋃ i ∈ {i | i ≠ a}, (y i).range) ∪ ⋃ i ∈ s, (x' i).range
    have hZ : IsClosed Z := ((toFinite _).isClosed_biUnion fun i _ =>
      (y i).isCompact_range.isClosed).union (s.finite_toSet.isClosed_biUnion fun i _ =>
        (x' i).isCompact_range.isClosed)
    have hoff : ∀ S : Set F, (∀ i, i ≠ a → Disjoint S (y i).range) →
        (∀ i ∈ s, Disjoint S (x' i).range) → S ⊆ Zᶜ := fun S h₁ h₂ =>
      subset_compl_iff_disjoint_right.2 (disjoint_union_right.2
        ⟨disjoint_iUnion₂_right.2 h₁, disjoint_iUnion₂_right.2 h₂⟩)
    set γ := (x a).mapDiffeomorph ψ
    have hγ : γ.range = ψ '' (x a).range := SimpleClosedCurve.range_mapDiffeomorph _ _
    have hγy : γ.MeetsOnce (y a) := by
      refine ⟨((hx a ha).1.mapDiffeomorph ψ).of_range_eq rfl
        ((hψy a).symm.trans (SimpleClosedCurve.range_mapDiffeomorph _ _).symm), ?_⟩
      have hinj : Injective ψ := ψ.injective
      have h : γ.range ∩ (y a).range = ψ '' ((x a).range ∩ (y a).range) := by
        rw [image_inter hinj, hψy, hγ]
      rw [h, ncard_image_of_injective _ hinj, (hx a ha).2]
    obtain ⟨u, hu, g, hg, hgy, hgx⟩ := CarriedKeeping.of_meetsOnce o hZ.isOpen_compl (a := γ)
      (b := x' a) (y := y a)
      (hoff _ (fun i hi => hy hi.symm) fun i hi =>
        (hx'd i (Finset.mem_insert_of_mem hi) a (hne i hi).symm).symm)
      (hoff _ (fun i hi => by
          rw [hγ, ← hψy i]
          exact disjoint_image_of_injective ψ.injective (hxd a ha i hi))
        fun i hi => by
          rw [hγ, ← hψx i hi]
          exact disjoint_image_of_injective ψ.injective
            (hxx ha (Finset.mem_insert_of_mem hi) (hne i hi).symm))
      (hoff _ (fun i hi => hx'd a ha i hi)
        fun i hi => hx'x' ha (Finset.mem_insert_of_mem hi) (hne i hi).symm)
      hγy (hx' a ha)
    obtain ⟨hfix, hTy⟩ := toDiffeomorph_keeps hu
    obtain ⟨k, rfl⟩ := hg.exists_diffeomorph
    set T := TwistWord.toDiffeomorph u
    have hkept : ∀ S ⊆ Z, k '' (T '' S) = S := fun S hS => by
      rw [(image_congr fun p hp => hfix (not_not.2 (hS hp))).trans (image_id' _)]
      exact (image_congr fun p hp => hg.apply_of_notMem (not_not.2 (hS hp))).trans (image_id' _)
    have himage : ∀ S : Set F, ((ψ.trans T).trans k) '' S = k '' (T '' (ψ '' S)) := fun S => by
      rw [image_image, image_image]
      rfl
    refine ⟨(ψ.trans T).trans k, hg.isCompactlyIsotopicToId.isOrientationPreserving.comp
      ((TwistWord.isOrientationPreserving_toDiffeomorph o u).comp hψ
        (T.mdifferentiable (by simp)) (ψ.mdifferentiable (by simp)))
      (k.mdifferentiable (by simp)) ((ψ.trans T).mdifferentiable (by simp)), fun i => ?_,
      fun i hi => ?_⟩
    · rw [himage, hψy]
      rcases eq_or_ne i a with rfl | hi
      · rw [hTy, hgy]
      · exact hkept _ (subset_union_of_subset_left
          (subset_biUnion_of_mem (u := fun i => (y i).range) (show i ∈ {i | i ≠ a} from hi)) _)
    · rw [himage]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [← hγ, hgx]
      · rw [hψx i hi]
        exact hkept _ (subset_union_of_subset_right
          (subset_biUnion_of_mem (u := fun i => (x' i).range) (show i ∈ (s : Set _) from hi)) _)

end HandleCalculus.Standard

end
