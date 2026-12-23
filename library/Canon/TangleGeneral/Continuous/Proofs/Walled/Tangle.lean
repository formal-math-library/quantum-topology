import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.MovedFraming
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TotalTangent
import Canon.TangleGeneral.Continuous.Proofs.Walled
import Canon.TangleGeneral.FramedFunctions.Proofs.PathFrame

/-!
# Families of tangles as walled families of bordisms

Families of `n`-dimensional submanifolds in `e + n` directions without further coordinates are
families of tangles.  By dimension they avoid the intervals of the first `e` directions, and with
these read as coordinates of space they are families of `n`-bordisms walled by the first `e`
intervals, and every such family is read from one of tangles.

## Main definitions

* `TangleGeneral.Continuous.toWalled σ`: the walled family of a family of tangles.
* `TangleGeneral.Continuous.ofWalled I σ`: the family of tangles of a walled family.

## Main results

* `TangleGeneral.Continuous.isWalled_toWalled`
* `TangleGeneral.Continuous.zero_ofWalled`: the family of tangles has no further coordinates.
-/

open CategoryTheory Set Canon Canon.Bordism

noncomputable section

namespace TangleGeneral.Continuous

variable {e n m l : ℕ} {K : Fin (e + n) → ℕ} {b : SimplexCategory}

/-- The first grids, those of space. -/
abbrev spaceGrid (I : IntervalGrid K l) : IntervalGrid (fun i : Fin e ↦ K (Fin.castAdd n i)) l :=
  fun i ↦ I (Fin.castAdd n i)

/-- The last grids, those of time. -/
abbrev timeGrid (I : IntervalGrid K l) : IntervalGrid (fun i : Fin n ↦ K (Fin.natAdd e i)) l :=
  fun i ↦ I (Fin.natAdd e i)

/-- The times are the tail of all directions. -/
theorem isTailOf_timeGrid (I : IntervalGrid K l) : (timeGrid I).IsTailOf I :=
  fun _ ↦ ⟨rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩

/-- Submanifolds of dimension `n` cannot cut an interval of one of more than `n` directions. -/
theorem avoidsFirst_of_dimension {I : IntervalGrid K l} {M : Set (Point (e + n) l)}
    (hM : IsBordismFamilyOfDim n I M) (p : Point (e + n) l) (hp : p ∈ M) (i : Fin e)
    (t : Fin (K (Fin.castAdd n i) + 1)) :
    p.1.2 (Fin.castAdd n i) ∉
      Icc ((I (Fin.castAdd n i)).lo t p.2) ((I (Fin.castAdd n i)).hi t p.2) := by
  intro ht
  obtain ⟨N, hN, hfam⟩ := hM.exists_chart
  obtain ⟨hrank, hfin⟩ := finrank_verticalTangent_of_isFibrewiseSubmanifold hN hfam hp
  let P : verticalTangent M p →ₗ[ℝ] Fin (n + 1) → ℝ :=
    LinearMap.pi fun a ↦ (LinearMap.proj
      (Fin.cases (Fin.castAdd n i) (fun c ↦ Fin.natAdd e c) a : Fin (e + n))).comp
        ((LinearMap.snd ℝ (ℕ → ℝ) (Fin (e + n) → ℝ)).comp (verticalTangent M p).subtype)
  have hsurj : Function.Surjective P := fun w ↦ by
    obtain ⟨v, hv, hvw⟩ := hM.submersive p hp (Fin.castAdd n i) t ht
      (Fin.append (fun _ ↦ w 0) fun c ↦ w c.succ)
    refine ⟨⟨v, hv⟩, funext fun a ↦ ?_⟩
    change v.2 _ = w a
    refine Fin.cases ?_ (fun c ↦ ?_) a
    · simp [hvw _ le_rfl]
    · have h : Fin.castAdd n i ≤ Fin.natAdd e c := by
        have := i.isLt
        change (i : ℕ) ≤ e + c
        omega
      simp [hvw _ h]
  have h := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [hrank, Module.finrank_fin_fun] at h
  omega

variable (σ : BordismFamilyOfDim n (e + n) m K b.len)

/-- The walled family of a family of tangles: the first directions are read as space. -/
def toWalled : BordismFamily n m (fun i ↦ K (Fin.natAdd e i)) b.len where
  intervals := timeGrid σ.intervals
  part β := prependTimesHomeomorph e n b.len '' σ.part β
  isBordismFamily β :=
    have h := (σ.isBordismFamily β).image_prependTimes
      (avoidsFirst_of_dimension (σ.isBordismFamily β))
    ⟨h.mem_box, h.exists_chart, h.isClosed, h.proper, h.bounded, h.submersive⟩
  disjoint _ _ h := (disjoint_image_iff (prependTimesHomeomorph e n b.len).injective).2
    (σ.disjoint h)

/-- The points of the walled family. -/
theorem total_toWalled :
    (toWalled σ).total = prependTimesHomeomorph e n b.len '' σ.total :=
  (image_iUnion (f := prependTimesHomeomorph e n b.len) (s := σ.part)).symm

/-- The walled family of a family of tangles is walled by the intervals of space. -/
theorem isWalled_toWalled (hzero : ∀ p ∈ σ.total, p.1.1 = 0) :
    IsWalled (spaceGrid σ.intervals) (toWalled σ) := by
  refine .of_zero (fun q hq i hi ↦ ?_) fun q hq ↦ ?_
  · rw [total_toWalled] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    change (prependTimesEquiv e n p.1).1 i = 0
    rw [prependTimesEquiv_fst, dif_neg (by omega), hzero p hp]
    rfl
  · rw [total_toWalled] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    have hs : spacePoint e (prependTimesHomeomorph e n b.len p) =
        (fun a ↦ p.1.2 (Fin.castAdd n a), p.2) :=
      Prod.ext (funext fun a ↦ (prependTimesEquiv_fst p.1 a).trans (dif_pos a.isLt)) rfl
    change spacePoint e (prependTimesHomeomorph e n b.len p) ∈ gapRegion (spaceGrid σ.intervals)
    rw [hs]
    exact ⟨fun a ↦ (σ.isBordismFamily β).mem_box p hβ _,
      fun a t ↦ avoidsFirst_of_dimension (σ.isBordismFamily β) p hβ a t⟩

variable {σ}

/-- The family of tangles of a walled family. -/
def ofWalled (I : IntervalGrid K b.len) (τ : BordismFamily n m (fun i ↦ K (Fin.natAdd e i)) b.len)
    (hI : τ.intervals = timeGrid I) (hτ : IsWalled (spaceGrid I) τ) :
    BordismFamilyOfDim n (e + n) m K b.len where
  intervals := I
  part β := {p | timeParam p ∈ I.box ∧ prependTimesHomeomorph e n b.len p ∈ τ.part β}
  isBordismFamily β :=
    ((τ.toOfDim.isBordismFamily β).preimage_prependTimes
      (hI ▸ isTailOf_timeGrid I : τ.intervals.IsTailOf I) fun _ hq a t ↦
        (hτ.spacePoint_mem (mem_iUnion.2 ⟨β, hq⟩)).2 a t)
  disjoint _ _ h := disjoint_left.2 fun _ hp hp' ↦ disjoint_left.1 (τ.disjoint h) hp.2 hp'.2

section OfWalled

variable {I : IntervalGrid K b.len} {τ : BordismFamily n m (fun i ↦ K (Fin.natAdd e i)) b.len}
  {hI : τ.intervals = timeGrid I} (hτ : IsWalled (spaceGrid I) τ)

/-- Every point of a walled family gives a point of the family of tangles. -/
theorem mem_part_ofWalled_iff {β : Fin m} {p : Point (e + n) b.len} :
    p ∈ (ofWalled I τ hI hτ).part β ↔ prependTimesHomeomorph e n b.len p ∈ τ.part β := by
  refine and_iff_right_of_imp fun hp ↦ ?_
  refine (isTailOf_timeGrid I).mem_box_iff.2 ⟨fun a ↦ ?_, hI ▸ (τ.isBordismFamily β).mem_box _ hp⟩
  have h := (hτ.spacePoint_mem (mem_iUnion.2 ⟨β, hp⟩)).1 a
  rw [show (spacePoint e (prependTimesHomeomorph e n b.len p)).1 a = p.1.2 (Fin.castAdd n a) from
    (prependTimesEquiv_fst p.1 a).trans (dif_pos a.isLt)] at h
  exact h

/-- The families of tangles of walled families have no further coordinates. -/
theorem zero_ofWalled : ∀ p ∈ (ofWalled I τ hI hτ).total, p.1.1 = 0 := by
  intro p hp
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
  funext i
  have h : (prependTimesEquiv e n p.1).1 (i + e) = 0 :=
    hτ.zero _ (mem_iUnion.2 ⟨β, (mem_part_ofWalled_iff hτ).1 hβ⟩) (i + e) (Nat.le_add_left e i)
  rwa [prependTimesEquiv_fst, dif_neg (by omega), Nat.add_sub_cancel] at h

end OfWalled

end TangleGeneral.Continuous
