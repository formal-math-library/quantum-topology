import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.SubBox
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.Smoothing
import Canon.Other.Proofs.Skein.SkeinModule.Lift

/-!
# Resolving all crossings of disjoint small boxes

A link that holds the model crossing in each of finitely many disjoint boxes inside a box is the
sum over the states of the crossings of its smoothed links, weighted by powers of the parameter.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space framed)

variable {ι : Type*} [DecidableEq ι]

/-- The vertically framed points of a subset of space. -/
def verticalSet (S : Set Space) : Set (Space × Space) := (fun p => (p, vertical)) '' S

/-- The smoothing model of a crossing in the state that smooths those of `t` by `A`. -/
def stateModel (t : Finset ι) (j : ι) : Set Space :=
  if j ∈ t then smoothingModelA else smoothingModelB

/-- The framed points left when the crossings of the boxes in `s` are smoothed, those of `t` by
`A` and the others by `B`. -/
def stateSet (ψ : ι → Space → Space) (Q : Set (Space × Space)) (s t : Finset ι) :
    Set (Space × Space) :=
  {q ∈ Q | ∀ j ∈ s, q.1 ∉ ψ j '' modelBox} ∪
    ⋃ j ∈ s, chartPush (ψ j) (verticalSet (stateModel t j))

variable {ψ : ι → Space → Space} {Q : Set (Space × Space)}

lemma stateSet_inter (hd : Pairwise fun i j => Disjoint (ψ i '' modelBox) (ψ j '' modelBox))
    {s : Finset ι} {j : ι} (hj : j ∉ s) (t : Finset ι) :
    {q ∈ stateSet ψ Q s t | q.1 ∈ ψ j '' modelBox} = {q ∈ Q | q.1 ∈ ψ j '' modelBox} := by
  ext q
  simp only [stateSet, mem_union, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hq, -⟩ | ⟨i, hi, hq⟩, hU⟩
    · exact ⟨hq, hU⟩
    · exact absurd hU
          ((hd fun (h : i = j) => hj (h ▸ hi)).notMem_of_mem_left (fst_mem_of_mem_chartPush hq))
  · exact fun ⟨hq, hU⟩ => ⟨.inl ⟨hq, fun i hi hUi =>
      (hd fun (h : i = j) => hj (h ▸ hi)).notMem_of_mem_left hUi hU⟩, hU⟩

lemma stateSet_insert (hd : Pairwise fun i j => Disjoint (ψ i '' modelBox) (ψ j '' modelBox))
    {s : Finset ι} {j : ι} (hj : j ∉ s) {t t' : Finset ι} (ht : ∀ i ∈ s, i ∈ t' ↔ i ∈ t) :
    stateSet ψ Q (insert j s) t' = {q ∈ stateSet ψ Q s t | q.1 ∉ ψ j '' modelBox} ∪
      chartPush (ψ j) (verticalSet (stateModel t' j)) := by
  have hm : ∀ i ∈ s, stateModel t' i = stateModel t i := fun i hi => by
    simp only [stateModel, ht i hi]
  ext q
  simp only [stateSet, Finset.mem_insert, forall_eq_or_imp, mem_union, mem_iUnion, mem_ofPred_eq,
    exists_prop, exists_eq_or_imp]
  constructor
  · rintro (⟨hq, h, hs⟩ | hq | ⟨i, hi, hq⟩)
    · exact .inl ⟨.inl ⟨hq, hs⟩, h⟩
    · exact .inr hq
    · exact .inl ⟨.inr ⟨i, hi, hm i hi ▸ hq⟩, (hd fun (h : i = j) => hj (h ▸ hi)).notMem_of_mem_left
        (fst_mem_of_mem_chartPush hq)⟩
  · rintro (⟨⟨hq, hs⟩ | ⟨i, hi, hq⟩, h⟩ | hq)
    · exact .inl ⟨hq, h, hs⟩
    · exact .inr (.inr ⟨i, hi, (hm i hi).symm ▸ hq⟩)
    · exact .inr (.inl hq)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : ManifoldOrientation I M} {φ : Space → M}
  {C : Set (TangentBundle I M)} {L : FramedLink I M} {R : Type*} [CommRing R]

/-- **The state sum of crossings in disjoint boxes.** A link holding the model crossing in each of
the boxes is the sum over their states of the smoothed links, each weighted by the parameter to
the number of `A`-smoothings minus that of `B`-smoothings. -/
theorem exists_crossingSum (hφ : IsPositiveEmbedding o φ) (A : Rˣ)
    (hψ : ∀ j, IsPositiveEmbedding (standardOrientation 3) (ψ j))
    (hsub : ∀ j, ψ j '' modelBox ⊆ modelBox)
    (hd : Pairwise fun i j => Disjoint (ψ i '' modelBox) (ψ j '' modelBox))
    (hQ : ∀ j, chartPush (ψ j) (verticalSet crossingModel) = {q ∈ Q | q.1 ∈ ψ j '' modelBox})
    (h : HoldsInBox φ C Q L) (s : Finset ι) :
    ∃ L' : Finset ι → FramedLink I M,
      (∀ t ⊆ s, HoldsInBox φ C (stateSet ψ Q s t) (L' t)) ∧
      SkeinModule.mk o R A L = ∑ t ∈ s.powerset,
        ((A ^ (2 * (t.card : ℤ) - s.card) : Rˣ) : R) • SkeinModule.mk o R A (L' t) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => L, fun t _ => h.congr (by simp [stateSet]), by simp⟩
  | insert j s hj ih =>
    obtain ⟨L', hL', hsum⟩ := ih
    have hψs : ∀ i, ContDiff ℝ ∞ (ψ i) := fun i => contMDiff_iff_contDiff.1 (hψ i).2.1
    have hpos : IsPositiveEmbedding o (φ ∘ ψ j) :=
      (hψ j).comp hφ.2.1 hφ.1.injective hφ.isOrientationPreserving
    have step : ∀ t ⊆ s, ∃ LA LB : FramedLink I M,
        HoldsInBox φ C (stateSet ψ Q (insert j s) (insert j t)) LA ∧
        HoldsInBox φ C (stateSet ψ Q (insert j s) t) LB ∧
        SkeinModule.mk o R A (L' t) =
          (A : R) • SkeinModule.mk o R A LA + ((A⁻¹ : Rˣ) : R) • SkeinModule.mk o R A LB := by
      intro t ht
      have hX := (hL' t ht).pullback hφ.2.1 hφ.1.injective (hψs j) (hsub j)
        (Q' := verticalSet crossingModel) (by rw [hQ j, stateSet_inter hd hj t])
      obtain ⟨LA, LB, hA, hB⟩ := exists_kauffmanTriple hpos (agreesWith_iff_holdsInBox.2 hX)
      refine ⟨LA, LB, ?_, ?_, SkeinModule.mk_kauffmanTriple
        ⟨_, _, hpos, agreesWith_iff_holdsInBox.2 hX, hA, hB⟩⟩
      · have e : stateModel (insert j t) j = smoothingModelA := by simp [stateModel]
        rw [stateSet_insert hd hj (t := t) fun i hi => by
          simp [show i ≠ j from fun h => hj (h ▸ hi)], e]
        exact (hL' t ht).pushforward hφ.2.1 (hψs j) (hsub j) (agreesWith_iff_holdsInBox.1 hA)
      · have e : stateModel t j = smoothingModelB :=
            by simp [stateModel, show j ∉ t from fun h => hj (ht h)]
        rw [stateSet_insert hd hj (t := t) fun i _ => Iff.rfl, e]
        exact (hL' t ht).pushforward hφ.2.1 (hψs j) (hsub j) (agreesWith_iff_holdsInBox.1 hB)
    have : Nonempty (FramedLink I M) := ⟨L⟩
    choose! LA LB hA hB hmk using step
    refine ⟨fun t => if j ∈ t then LA (t.erase j) else LB t, fun t ht => ?_, ?_⟩
    · by_cases hjt : j ∈ t
      · simp only [hjt, if_true]
        conv => arg 3; rw [← Finset.insert_erase hjt]
        exact hA _ (Finset.subset_insert_iff.1 ht)
      · simp only [hjt, if_false]
        exact hB _ ((Finset.subset_insert_iff_of_notMem hjt).1 ht)
    · rw [hsum, Finset.sum_powerset_insert hj, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_powerset] at ht
      have hjt : j ∉ t := fun h => hj (ht h)
      simp only [hjt, Finset.mem_insert_self, if_true, if_false, Finset.erase_insert hjt,
        Finset.card_insert_of_notMem hjt, Finset.card_insert_of_notMem hj]
      rw [hmk t ht, smul_add, smul_smul, smul_smul, add_comm, ← Units.val_mul, ← Units.val_mul]
      congr 3
      · rw [← zpow_sub_one]; push_cast; ring_nf
      · rw [← zpow_add_one]; push_cast; ring_nf

end Canon.Skein.Encircling

end
