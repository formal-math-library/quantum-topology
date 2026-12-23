import Canon.CobordismLow.Structured.Proofs.Cuts.InsertField
import Canon.TangleGeneral.Excision.Proofs.Pieces

/-!
# Families in a cut model with cuts inserted

Placed cuts in one direction which are regular on a family are made intervals of the family.  The
family with the new intervals is a piece of it from the direction of the cuts on, gives it back
when the cuts are deleted, and is natural in selecting intervals and forgetting cuts.

## Main definitions

* `TangleGeneral.Excision.CutModel.insertFamily hp hr`: the family with the cuts inserted.

## Main results

* `TangleGeneral.Excision.CutModel.isPiece_insertFamily`.
* `TangleGeneral.Excision.CutModel.select_insertFamily_delete`, `select_insertFamily_map`.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord
open CobordismLow
open CobordismLow.Cuts (CutChain)

noncomputable section

namespace TangleGeneral.Excision.CutModel

variable {n N : ℕ} {M : CutModel n N} {K K' : Fin N → ℕ} {L : SimplexCategoryᵒᵖ}
  {v : (M.level K).obj L} {i : Fin N} {S S' : CutChain}

/-- The members of a family submerse from each direction on over its intervals. -/
theorem surjectsOntoTimesFrom (v : (M.level K).obj L) {s : Canon.TopologicalSimplex L.unop.len}
    {β : Fin 1} {e : Canon.Bordism.Ambient N} (he : e ∈ (M.base (v.1 s)).part β) {j : Fin N}
    {x : Fin (K j + 1)}
    (hx : e.2 j ∈ Icc ((intervals v j).lo x s) ((intervals v j).hi x s)) :
    SurjectsOntoTimesFrom (Submodule.span ℝ (tangentConeAt ℝ ((M.base (v.1 s)).part β) e)) j := by
  obtain ⟨F, hF⟩ := M.isMemberFamily v.2
  obtain ⟨m, hm⟩ := F.isFamily β
  simp only [intervals] at hx
  simp only [← congrFun hF] at he hx ⊢
  exact hm.submersive (e, s) he j x hx

/-- Cuts in one direction placed among the intervals are placed in all directions. -/
theorem isPlacedChain_single (hp : Cuts.IsPlacedChain (intervals v i) S) (j : Fin N) :
    Cuts.IsPlacedChain (intervals v j) (Cuts.single i S j) := fun q hq ↦ by
  obtain ⟨rfl, hq'⟩ := Cuts.mem_single.1 hq
  exact hp q hq'

/-- The multi-index after inserting a chain in one direction. -/
abbrev insertLevels (v : (M.level K).obj L) (i : Fin N) (S : CutChain) : Fin N → ℕ :=
  fun j ↦ Cuts.insertCount (intervals v j) (Cuts.single i S j)

variable (hp : Cuts.IsPlacedChain (intervals v i) S)

/-- The left ends after insertion. -/
abbrev insertLo (s : Canon.TopologicalSimplex L.unop.len) :
    ∀ j, Fin (insertLevels v i S j + 1) → ℝ :=
  fun j x ↦ (Cuts.insertedFamily (isPlacedChain_single hp j)).lo x s

/-- The right ends after insertion. -/
abbrev insertHi (s : Canon.TopologicalSimplex L.unop.len) :
    ∀ j, Fin (insertLevels v i S j + 1) → ℝ :=
  fun j x ↦ (Cuts.insertedFamily (isPlacedChain_single hp j)).hi x s

/-- Insertion keeps the outer ends. -/
theorem insertEnds_eq (j : Fin N) (s : Canon.TopologicalSimplex L.unop.len) :
    insertLo hp s j 0 = (intervals v j).lo 0 s ∧
      insertHi hp s j (Fin.last _) = (intervals v j).hi (Fin.last _) s := by
  have h₀ := Cuts.isPullback_insertDelete (isPlacedChain_single hp j) 0 s
  have h₁ := Cuts.isPullback_insertDelete (isPlacedChain_single hp j) (Fin.last _) s
  rw [Cuts.insertDelete_zero] at h₀
  rw [Cuts.insertDelete_last] at h₁
  exact ⟨h₀.1.symm, h₁.2.symm⟩

/-- A family with a placed chain of regular cuts inserted in one direction. -/
def insertFamily (hr : ∀ q ∈ S.cuts, IsRegular v i q) :
    (M.level (insertLevels v i S)).obj L :=
  ⟨fun s ↦ M.regrid (insertLo hp s) (insertHi hp s) (v.1 s), M.isFamily_regrid v.2 <| by
    let I := fun j ↦ Cuts.insertedFamily (isPlacedChain_single hp j)
    refine isMemberFamily_regridMember (M.isMemberFamily v.2)
      { lo := fun j x ↦ ⟨fun s ↦ (I j).lo x s, (I j).continuous_lo x⟩
        hi := fun j x ↦ ⟨fun s ↦ (I j).hi x s, (I j).continuous_hi x⟩
        lo_lt_hi := fun j x s ↦ (I j).lo_lt_hi x s
        monotone_lo := fun j s ↦ (I j).monotone_lo s
        monotone_hi := fun j s ↦ (I j).monotone_hi s }
      (fun j s ↦ ⟨(insertEnds_eq hp j s).1.ge, (insertEnds_eq hp j s).2.le⟩)
      fun s β e he _ j x hx ↦ ?_
    rcases Cuts.insertedFamily_cases (isPlacedChain_single hp j) x with
      ⟨y, h₁, h₂⟩ | ⟨q, hq, hqs⟩
    · refine surjectsOntoTimesFrom v he (x := y) ?_
      simpa [I, h₁, h₂] using hx
    · obtain ⟨rfl, hqS⟩ := Cuts.mem_single.1 (Cuts.mem_insideCuts.1 hq).1
      obtain rfl : β = 0 := Subsingleton.elim _ _
      refine hr q hqS s e he ?_
      simpa [I, (hqs s).1, (hqs s).2] using hx⟩

variable (hr : ∀ q ∈ S.cuts, IsRegular v i q)

/-- The intervals after insertion. -/
theorem intervals_insertFamily (j : Fin N) :
    intervals (insertFamily hp hr) j = Cuts.insertedFamily (isPlacedChain_single hp j) :=
  IntervalFamily.ext
    (funext fun x ↦ funext fun _ ↦ congrArg (fun μ : FamilyMember N 1 _ ↦ μ.lo j x)
      (M.base_regrid _ _ _))
    (funext fun x ↦ funext fun _ ↦ congrArg (fun μ : FamilyMember N 1 _ ↦ μ.hi j x)
      (M.base_regrid _ _ _))

/-- The insertion is a piece of the family from the direction of the cuts on. -/
theorem isPiece_insertFamily : IsPiece i v (insertFamily hp hr) (ContinuousMap.id _) where
  eq_regrid s := by
    change M.regrid _ _ (v.1 s) = M.regrid (M.base (M.regrid _ _ (v.1 s))).lo
      (M.base (M.regrid _ _ (v.1 s))).hi (v.1 s)
    rw [M.base_regrid]
    rfl
  pullback j hj := by
    have hne : j ≠ i := fun e ↦ absurd hj (e ▸ lt_irrefl _)
    rw [intervals_insertFamily]
    have hin : ∀ q, q ∉ Cuts.insideCuts (intervals v j) (Cuts.single i S j) := fun q hq ↦
      hne (Cuts.mem_single.1 (Cuts.mem_insideCuts.1 hq).1).1
    let e := Cuts.insertEnum (intervals v j) (Cuts.single i S j)
    have he : ∀ x, ∃ y, e x = Sum.inl y := fun x ↦ by
      rcases e x with y | q
      exacts [⟨y, rfl⟩, absurd q.2 (hin q.1)]
    choose θ hθ using he
    refine ⟨⟨θ, fun x x' hx ↦ ?_⟩, fun x s ↦ ?_⟩
    · have := Cuts.slotKey_insertEnum_le.2 hx
      change Cuts.slotKey (e x) ≤ Cuts.slotKey (e x') at this
      rw [hθ, hθ] at this
      exact Cuts.slotKey_inl_le.1 this
    · change Cuts.slotLo (e x) s = (intervals v j).lo (θ x) s ∧
        Cuts.slotHi (e x) s = (intervals v j).hi (θ x) s
      rw [hθ]
      exact ⟨rfl, rfl⟩
  span j s := by
    rw [intervals_insertFamily]
    exact ⟨(insertEnds_eq hp j s).1.ge, (insertEnds_eq hp j s).2.le⟩

/-- Selecting the intervals of the family gives it back. -/
theorem select_insertFamily_delete (s : Canon.TopologicalSimplex L.unop.len) :
    M.select (fun j ↦ Cuts.insertDelete (intervals v j) (Cuts.single i S j))
      ((insertFamily hp hr).1 s) = v.1 s := by
  unfold insertFamily
  dsimp only [select]
  rw [M.base_regrid, M.regrid_regrid _ fun j ↦ ?_]
  · refine Eq.trans ?_ (M.regrid_self v.2 s)
    congr 1 <;> funext j x
    · exact (Cuts.isPullback_insertDelete (isPlacedChain_single hp j) x s).1.symm
    · exact (Cuts.isPullback_insertDelete (isPlacedChain_single hp j) x s).2.symm
  · exact ⟨(Cuts.insertedFamily (isPlacedChain_single hp j)).monotone_lo s (Fin.zero_le _),
      (Cuts.insertedFamily (isPlacedChain_single hp j)).monotone_hi s (Fin.le_last _)⟩

/-- Insertion is natural in selecting intervals and forgetting cuts. -/
theorem select_insertFamily_map {v' : (M.level K').obj L}
    (g : ∀ j, Fin (K' j + 1) →o Fin (K j + 1)) (e : ∀ s, M.select g (v.1 s) = v'.1 s)
    (hI : ∀ j, Cuts.IsPullback (intervals v j) (intervals v' j) id (g j))
    (hp' : Cuts.IsPlacedChain (intervals v' i) S') (hr' : ∀ q ∈ S'.cuts, IsRegular v' i q)
    (hS : S'.cuts ⊆ S.cuts) (s : Canon.TopologicalSimplex L.unop.len) :
    M.select (fun j ↦ Cuts.insertMap (hI j) (isPlacedChain_single hp j) (Cuts.single_subset hS j))
      ((insertFamily hp hr).1 s) = (insertFamily hp' hr').1 s := by
  unfold insertFamily
  dsimp only [select]
  rw [M.base_regrid, M.regrid_regrid _ fun j ↦ ?_, ← e, M.regrid_regrid _ fun j ↦ ?_]
  · congr 1 <;> funext j x
    · exact (Cuts.isPullback_insertMap (hI j) (isPlacedChain_single hp j)
        (isPlacedChain_single hp' j) (Cuts.single_subset hS j) x s).1.symm
    · exact (Cuts.isPullback_insertMap (hI j) (isPlacedChain_single hp j)
        (isPlacedChain_single hp' j) (Cuts.single_subset hS j) x s).2.symm
  · exact ⟨((hI j 0 s).1.symm.trans (insertEnds_eq hp' j s).1.symm).le,
      ((insertEnds_eq hp' j s).2.trans (hI j (Fin.last _) s).2).le⟩
  · exact ⟨(Cuts.insertedFamily (isPlacedChain_single hp j)).monotone_lo s (Fin.zero_le _),
      (Cuts.insertedFamily (isPlacedChain_single hp j)).monotone_hi s (Fin.le_last _)⟩

end TangleGeneral.Excision.CutModel
