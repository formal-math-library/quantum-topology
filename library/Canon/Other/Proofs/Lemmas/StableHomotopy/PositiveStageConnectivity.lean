import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreComposite
import Canon.Other.Proofs.Lemmas.StableHomotopy.PlainNormalMap
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereCofibre
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereSourceGroups
import Canon.Other.Proofs.StableHomotopy.SymmetryType.TimeReversal

/-!
# The connectivity of the stabilisation of bordism spectra

Adding one coordinate to `m` coordinates changes the stable homotopy of the bordism spectrum only
in degrees `m` and above, as the homotopy fibre is the family of spheres in the `m + 1` coordinates.
Hence the same holds for the inclusion in `MTH`. From no coordinate to one the spheres are `S⁰`,
and some element has to exchange their two points: this is time reversal.

## Main results

* `Canon.StableHomotopy.StableSymmetryType.bijective_toStable_range`,
  `surjective_toStable_range`: the inclusion of `m` coordinates in `MTH`.
* `Canon.StableHomotopy.StableSymmetryType.Splitting.bijective_toStable_stage`,
  `surjective_toStable_stage`: the positive part of the stabilisation of a span of theories.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory Topology

/-- The quotient map from the stabiliser of one coordinate to the whole group of a family of
spheres is one to one below the degree of the spheres and onto up to it. -/
theorem ThomDatum.SphereFibration.stableHomotopyMap_widen {ι : Type} [Fintype ι]
    [DecidableEq ι] {D : ThomDatum ι} (S : D.SphereFibration)
    {N' : Subgroup D.K} (hN' : IsClosed (N' : Set D.K)) (hle : S.group ≤ N') (hge : N' ≤ S.group)
    (hD : D.N ≤ N') (k : ℤ) :
    (k < (Fintype.card ι : ℤ) - 1 → Function.Injective (Spectrum.stableHomotopyMap
      (ThomDatum.SphereFibration.widen (D := D) N' hN' hD) k)) ∧
    (k ≤ (Fintype.card ι : ℤ) - 1 → Function.Surjective (Spectrum.stableHomotopyMap
      (ThomDatum.SphereFibration.widen (D := D) N' hN' hD) k)) := by
  have h : ∀ l : ℤ, l < (Fintype.card ι : ℤ) - 1 → Subsingleton
      ((Spectrum.homotopyFibre
        (ThomDatum.SphereFibration.widen (D := D) N' hN' hD)).StableHomotopyGroup l) :=
    fun l hl => by
    have := S.subsingleton_sphereSource hl
    exact (ThomDatum.SphereFibration.stableEquivalences_sphereLift (hN' := hN') hle hD hge
      l).2.subsingleton
  refine ⟨fun hk => Spectrum.injective_of_subsingleton_homotopyFibre _ (h k hk), fun hk => ?_⟩
  have := Spectrum.surjective_of_subsingleton_homotopyFibre _ (h (k - 1) (by omega))
  rwa [sub_add_cancel] at this

namespace StableSymmetryType

variable (P : StableSymmetryType)

/-- Adding one coordinate `c`, if there is another one or an element that reverses `c`. -/
theorem stableHomotopyMap_bordismMap_insert {S T : Finset ℕ} (h : S ⊆ T) {c : T}
    (hc : ∀ x : T, (x : ℕ) ∉ S ↔ x = c)
    (hrow : S.Nonempty ∨ ∃ u, (P.pullbackRho T u).1 c c = -1) (k : ℤ) :
    (k < (T.card : ℤ) - 1 →
        Function.Injective (Spectrum.stableHomotopyMap (P.bordismMap h) k)) ∧
      (k ≤ (T.card : ℤ) - 1 →
        Function.Surjective (Spectrum.stableHomotopyMap (P.bordismMap h) k)) := by
  have hT : Disjoint T (auxiliary (bound T)) := Finset.disjoint_left.2 fun i hi hi' => by
    have := lt_bound hi
    simp only [auxiliary, Finset.mem_insert, Finset.mem_singleton] at hi'
    omega
  let D := P.plainNormalDatum T c
  let F : D.SphereFibration :=
    { last := c
      group := ⊤
      isClosed_group := isClosed_univ
      mem_N := fun g => ⟨fun hg => ⟨trivial, hg⟩, And.right⟩
      exists_row := fun u hu => by
        by_cases hne : S.Nonempty
        · obtain ⟨s, hs⟩ := hne
          have hcs : c ≠ ⟨s, h hs⟩ := fun e => (hc c).2 rfl (by rw [e]; exact hs)
          exact (P.exists_pullback_row_of_ne hcs u hu).imp fun g hg => ⟨trivial, hg⟩
        · have hone : ∀ x : T, x = c := fun x => (hc x).1 fun hx => hne ⟨x, hx⟩
          obtain ⟨t, ht⟩ := hrow.resolve_left hne
          rw [Finset.sum_eq_single c (fun b _ hb => absurd (hone b) hb)
            (fun hb => absurd (Finset.mem_univ c) hb), sq_eq_one_iff] at hu
          obtain hu | hu := hu
          · refine ⟨1, trivial, fun j => ?_⟩
            rw [hone j, hu]
            simp [D]
          · refine ⟨t, trivial, fun j => ?_⟩
            rw [hone j, hu]
            exact ht }
  let ν := (P.plainNormalMap h ((hc c).2 rfl)).spectrumMap
  let W := ThomDatum.SphereFibration.widen (D := D) ⊤ isClosed_univ le_top
  have hν : stableEquivalences ν := P.stableEquivalences_plainNormalMap hT h hc hrow
  have w : P.bordismMap h = ν ≫ W := by
    refine Spectrum.Hom.ext (funext fun q => ContinuousMap.ext fun x => ?_)
    induction x using Quotient.inductionOn with
    | _ b => rfl
  have hW := F.stableHomotopyMap_widen (N' := ⊤) isClosed_univ le_rfl le_rfl le_top k
  rw [Fintype.card_coe] at hW
  rw [show Spectrum.stableHomotopyMap (P.bordismMap h) k =
      Spectrum.stableHomotopyMap W k ∘ Spectrum.stableHomotopyMap ν k from
    (congrArg (fun l => Spectrum.stableHomotopyMap l k) w).trans
      (Spectrum.stableHomotopyMap_comp ν W k)]
  exact ⟨fun hk => (hW.1 hk).comp (hν k).1, fun hk => (hW.2 hk).comp (hν k).2⟩

variable {m : ℕ} (hP : m = 0 → P.HasTimeReversal) {k : ℤ}

include hP

/-- Adding one coordinate to `j ≥ m` coordinates. -/
theorem stableHomotopyMap_bordismSequence_succ {j : ℕ} (hj : m ≤ j) :
    (k < (j : ℤ) → Function.Injective (Spectrum.stableHomotopyMap
      (P.bordismSequence.map (homOfLE (Nat.le_succ j))) k)) ∧
    (k ≤ (j : ℤ) → Function.Surjective (Spectrum.stableHomotopyMap
      (P.bordismSequence.map (homOfLE (Nat.le_succ j))) k)) := by
  let c : Finset.range (j + 1) := ⟨j, Finset.mem_range.2 (Nat.lt_succ_self j)⟩
  have hrow : (Finset.range j).Nonempty ∨
      ∃ u, (P.pullbackRho (Finset.range (j + 1)) u).1 c c = -1 := by
    rcases Nat.eq_zero_or_pos j with rfl | hj'
    · obtain ⟨g, hg⟩ := hP (Nat.le_zero.1 hj) ⟨-1, by simp [Matrix.mem_orthogonalGroup_iff]⟩
      refine Or.inr ⟨⟨g, fun i j hij => ?_⟩, ?_⟩
      · exact absurd i.2 fun hi => hij.elim
          (fun h => h (Finset.mem_coe.2 (Finset.mem_range.2 hi)))
          fun h => h (Finset.mem_coe.2 (Finset.mem_range.2 j.2))
      · change (P.ρ 1 g).1 0 0 = -1
        rw [hg]
        simp
    · exact Or.inl ⟨0, Finset.mem_range.2 hj'⟩
  have := P.stableHomotopyMap_bordismMap_insert (Finset.range_mono (Nat.le_succ j)) (c := c)
    (fun x => by
      have := Finset.mem_range.1 x.2
      simp only [Finset.mem_range, Subtype.ext_iff, c]
      omega) hrow k
  rw [Finset.card_range, show ((j.succ : ℕ) : ℤ) - 1 = j by omega] at this
  exact this

/-- Adding coordinates to `m` coordinates. -/
theorem stableHomotopyMap_bordismSequence {j : ℕ} (hj : m ≤ j) :
    (k < (m : ℤ) → Function.Injective (Spectrum.stableHomotopyMap
      (P.bordismSequence.map (homOfLE hj)) k)) ∧
    (k ≤ (m : ℤ) → Function.Surjective (Spectrum.stableHomotopyMap
      (P.bordismSequence.map (homOfLE hj)) k)) := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [show homOfLE (le_refl m) = 𝟙 _ from rfl, P.bordismSequence.map_id,
      Spectrum.stableHomotopyMap_id]
    exact ⟨fun _ => Function.injective_id, fun _ => Function.surjective_id⟩
  | succ j hj ih =>
    have hs := P.stableHomotopyMap_bordismSequence_succ hP (k := k) hj
    rw [← homOfLE_comp hj (Nat.le_succ j), Functor.map_comp, Spectrum.stableHomotopyMap_comp]
    exact ⟨fun hk => (hs.1 (by omega)).comp (ih.1 hk), fun hk => (hs.2 (by omega)).comp (ih.2 hk)⟩

omit hP in
theorem toStable_range :
    P.toStable (Finset.range m) = Spectrum.colimitInclusion P.bordismSequence m := by
  have hm : m ≤ bound (Finset.range m) := Finset.range_subset_range.1 (subset_range_bound _)
  rw [toStable, ← Spectrum.map_comp_colimitInclusion (E := P.bordismSequence) hm]
  rfl

/-- The inclusion of `m` coordinates in `MTH` is onto in degrees at most `m`. -/
theorem surjective_toStable_range (hk : k ≤ (m : ℤ)) :
    Function.Surjective (Spectrum.stableHomotopyMap (P.toStable (Finset.range m)) k) := fun d => by
  obtain ⟨i, a, rfl⟩ := Spectrum.exists_stableHomotopyMap_colimitInclusion
    P.isClosedEmbedding_bordismSequence d
  obtain ⟨b, hb⟩ := (P.stableHomotopyMap_bordismSequence hP (le_max_left m i)).2 hk
    (Spectrum.stableHomotopyMap (P.bordismSequence.map (homOfLE (le_max_right m i))) k a)
  refine ⟨b, ?_⟩
  rw [toStable_range]
  exact (Spectrum.stableHomotopyMap_colimitInclusion_eq_iff
    P.isClosedEmbedding_bordismSequence b a).2 ⟨_, le_max_left m i, le_max_right m i, hb⟩

/-- The inclusion of `m` coordinates in `MTH` is bijective in degrees below `m`. -/
theorem bijective_toStable_range (hk : k < (m : ℤ)) :
    Function.Bijective (Spectrum.stableHomotopyMap (P.toStable (Finset.range m)) k) := by
  refine ⟨fun a b e => ?_, P.surjective_toStable_range hP hk.le⟩
  rw [toStable_range] at e
  obtain ⟨j, h, _, e⟩ := (Spectrum.stableHomotopyMap_colimitInclusion_eq_iff
    P.isClosedEmbedding_bordismSequence a b).1 e
  exact (P.stableHomotopyMap_bordismSequence hP h).1 hk e

omit hP

theorem range_erase_last (n : ℕ) : (Finset.range n).erase (n - 1) = Finset.range (n - 1) := by
  ext i
  simp only [Finset.mem_erase, Finset.mem_range]
  omega

namespace Splitting

variable {P} {n : ℕ} {hn : 0 < n} (σ : P.Splitting (n - 1) n (disjoint_last_auxiliary hn))

variable (h₁ : n = 1 → P.HasTimeReversal)

include h₁

/-- The positive part of the stabilisation is bijective in degrees below `n - 1`. -/
theorem bijective_toStable_stage {k : ℤ} (hk : k < (n : ℤ) - 1) :
    Function.Bijective (Spectrum.stableHomotopyMap (σ.stabilisation hn).positive k) := by
  change Function.Bijective
    (Spectrum.stableHomotopyMap (P.toStable ((Finset.range n).erase (n - 1))) k)
  rw [range_erase_last]
  exact P.bijective_toStable_range (fun h => h₁ (by omega)) (by omega)

/-- The positive part of the stabilisation is onto in degrees below `n`. -/
theorem surjective_toStable_stage {k : ℤ} (hk : k < (n : ℤ)) :
    Function.Surjective (Spectrum.stableHomotopyMap (σ.stabilisation hn).positive k) := by
  change Function.Surjective
    (Spectrum.stableHomotopyMap (P.toStable ((Finset.range n).erase (n - 1))) k)
  rw [range_erase_last]
  exact P.surjective_toStable_range (fun h => h₁ (by omega)) (by omega)

end Splitting

end StableSymmetryType

end StableHomotopy

end Canon

end
