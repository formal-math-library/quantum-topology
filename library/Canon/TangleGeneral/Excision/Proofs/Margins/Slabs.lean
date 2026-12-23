import Canon.TangleGeneral.Excision.Proofs.Margins.Windows

/-!
# Slabs of windows

The slab between two slots of a chain valid on a window is a window below the direction of the
chain, and so is the slab between neighbouring slots of a finer chain of narrower intervals, with
both ends strictly outside.

## Main results

* `TangleGeneral.Excision.CutModel.IsWindowAt.exists_slab`, `exists_slab_of_refines`.
-/

open CategoryTheory Opposite Set Canon.Bordism HigherBord
open CobordismLow (Cuts.CutChain Cuts.Slot Cuts.slotLo Cuts.slotHi Cuts.slotKey)
open CobordismLow.Tower (Scale pointIntervals)

noncomputable section

namespace TangleGeneral.Excision.CutModel

variable {n N : ℕ} {M : CutModel n N} {K K' : Fin N → ℕ} {L : SimplexCategoryᵒᵖ}

/-- A member submerses over each of its intervals. -/
theorem surjectsOntoTimesFrom_intervals (v : (M.level K).obj L) (i : Fin N) (y : Fin (K i + 1))
    (s : Canon.TopologicalSimplex L.unop.len) {e : Canon.Bordism.Ambient N}
    (he : e ∈ (M.base (v.1 s)).part 0)
    (hi : e.2 i ∈ Icc ((intervals v i).lo y s) ((intervals v i).hi y s)) :
    SurjectsOntoTimesFrom (Submodule.span ℝ (tangentConeAt ℝ ((M.base (v.1 s)).part 0) e)) i := by
  obtain ⟨F, hF⟩ := M.isMemberFamily v.2
  obtain ⟨D, hD⟩ := F.isFamily 0
  change e.2 i ∈ Icc ((M.base (v.1 s)).lo i y) ((M.base (v.1 s)).hi i y) at hi
  rw [← congrFun hF s] at he hi ⊢
  exact hD.submersive (e, s) he i y hi

variable {v : (M.level K).obj L} {x : Canon.TopologicalSimplex L.unop.len} {c : Scale 0}
  {Y : Local.Sub M.diagram} {S : Cuts.CutChain}

/-- The intervals of the slab between two slots of a valid chain: the slots in the direction, the
given intervals in the others; the member is regular over them. -/
theorem exists_slabIntervals {i : Fin N} {d : (Fin N → SimplexCategory)ᵒᵖ}
    {ρ : (M.diagram.obj d).obj (op (SimplexCategory.mk 0))}
    (hS : CobordismLow.Cuts.IsValid (IsRegular ρ i) (slabCondition Y i ρ) (intervals ρ i) S)
    {a b : Cuts.Slot (intervals ρ i) S} (hab : Cuts.slotKey a ≤ Cuts.slotKey b) :
    ∀ j : Fin N, ∃ (kj : ℕ) (J : IntervalFamily kj 0),
      (j = i → ∀ p, J.lo 0 p = Cuts.slotLo a p ∧ J.hi (Fin.last _) p = Cuts.slotHi b p) ∧
      (j ≠ i → (∀ p, J.lo 0 p = (intervals ρ j).lo 0 p ∧
        J.hi (Fin.last _) p = (intervals ρ j).hi (Fin.last _) p) ∧
          (∃ θ, CobordismLow.Cuts.IsPullback J (intervals ρ j) id θ) ∧
            ∃ θ, CobordismLow.Cuts.IsPullback (intervals ρ j) J id θ) ∧
      (∀ p, (intervals ρ j).lo 0 p ≤ J.lo 0 p ∧
        J.hi (Fin.last _) p ≤ (intervals ρ j).hi (Fin.last _) p) ∧
      ∀ y p, ∀ e ∈ (M.base (ρ.1 p)).part 0, e.2 j ∈ Icc (J.lo y p) (J.hi y p) →
        SurjectsOntoTimesFrom
          (Submodule.span ℝ (tangentConeAt ℝ ((M.base (ρ.1 p)).part 0) e)) j := by
  classical
  have hcont : ∀ e : Cuts.Slot (intervals ρ i) S,
      Continuous (Cuts.slotLo e) ∧ Continuous (Cuts.slotHi e) := by
    rintro (y | q)
    · exact ⟨(intervals ρ i).continuous_lo y, (intervals ρ i).continuous_hi y⟩
    · exact ⟨continuous_const, continuous_const⟩
  have hlt := fun e : Cuts.Slot (intervals ρ i) S ↦ CobordismLow.Cuts.slotLo_lt_slotHi e
  have hle := hS.placed.slot_le hab
  have hin : ∀ e p, (intervals ρ i).lo 0 p ≤ Cuts.slotLo e p ∧
      Cuts.slotHi e p ≤ (intervals ρ i).hi (Fin.last _) p := fun e p ↦
    ⟨(hS.placed.slot_le (e := .inl 0) (CobordismLow.Cuts.slotKey_inl_zero_le e) p).1,
      (hS.placed.slot_le (e' := .inl (Fin.last _))
        (CobordismLow.Cuts.slotKey_le_inl_last e) p).2⟩
  intro j
  rcases eq_or_ne j i with rfl | hji
  · have hreg : ∀ (e : Cuts.Slot (intervals ρ j) S) p, ∀ z ∈ (M.base (ρ.1 p)).part 0,
        z.2 j ∈ Icc (Cuts.slotLo e p) (Cuts.slotHi e p) → SurjectsOntoTimesFrom
          (Submodule.span ℝ (tangentConeAt ℝ ((M.base (ρ.1 p)).part 0) z)) j := by
      rintro (y | q) p z hz hzi
      · exact surjectsOntoTimesFrom_intervals ρ j y p hz hzi
      · exact hS.regular q.1 (CobordismLow.Cuts.mem_insideCuts.1 q.2).1 p z hz hzi
    let J : IntervalFamily 1 0 :=
      { lo := fun y ↦ if y = 0 then Cuts.slotLo a else Cuts.slotLo b
        hi := fun y ↦ if y = 0 then Cuts.slotHi a else Cuts.slotHi b
        continuous_lo := fun y ↦ by split_ifs; exacts [(hcont a).1, (hcont b).1]
        continuous_hi := fun y ↦ by split_ifs; exacts [(hcont a).2, (hcont b).2]
        lo_lt_hi := fun y p ↦ by split_ifs; exacts [hlt a p, hlt b p]
        monotone_lo := fun p ↦ Fin.monotone_iff_le_succ.2 fun y ↦ by
          obtain rfl := Subsingleton.elim y 0
          simpa using (hle p).1
        monotone_hi := fun p ↦ Fin.monotone_iff_le_succ.2 fun y ↦ by
          obtain rfl := Subsingleton.elim y 0
          simpa using (hle p).2 }
    refine ⟨1, J, fun _ p ↦ ⟨by simp [J], by simp [J]⟩, fun h ↦ absurd rfl h,
      fun p ↦ ⟨by simpa [J] using (hin a p).1, by simpa [J] using (hin b p).2⟩,
      fun y p z hz hzi ↦ ?_⟩
    by_cases hy : y = 0
    · exact hreg a p z hz (by simpa [J, hy] using hzi)
    · exact hreg b p z hz (by simpa [J, hy] using hzi)
  · exact ⟨_, intervals ρ j, fun h ↦ absurd h hji,
      fun _ ↦ ⟨fun _ ↦ ⟨rfl, rfl⟩, ⟨OrderHom.id, CobordismLow.Cuts.isPullback_id _⟩,
        OrderHom.id, CobordismLow.Cuts.isPullback_id _⟩,
      fun _ ↦ ⟨le_rfl, le_rfl⟩, fun y p _ hz hzi ↦
        surjectsOntoTimesFrom_intervals ρ j y p hz hzi⟩

/-- The slab between two slots of a valid chain on a window is a window below the direction,
with the span of the slots in the direction and the box of the window in the others. -/
theorem IsWindowAt.exists_slab {i : Fin N} {d : (Fin N → SimplexCategory)ᵒᵖ}
    {ρ : (M.diagram.obj d).obj (op (SimplexCategory.mk 0))}
    (hw : IsWindowAt v x c ((i : ℕ) + 1) ρ)
    (hS : CobordismLow.Cuts.IsValid (IsRegular ρ i) (slabCondition Y i ρ) (intervals ρ i) S)
    {a b : Cuts.Slot (intervals ρ i) S} (hab : Cuts.slotKey a ≤ Cuts.slotKey b)
    (hY : slabCondition Y i ρ (Cuts.slotLo a) (Cuts.slotHi b)) :
    ∃ (d' : (Fin N → SimplexCategory)ᵒᵖ)
      (ρ' : (M.diagram.obj d').obj (op (SimplexCategory.mk 0))),
      Y.Mem ρ' ∧ IsWindowAt v x c i ρ' ∧
      (∀ p, (intervals ρ' i).lo 0 p = Cuts.slotLo a p ∧
        (intervals ρ' i).hi (Fin.last _) p = Cuts.slotHi b p) ∧
      ∀ j, j ≠ i → ∀ p, (intervals ρ' j).lo 0 p = (intervals ρ j).lo 0 p ∧
        (intervals ρ' j).hi (Fin.last _) p = (intervals ρ j).hi (Fin.last _) p := by
  classical
  choose kk J hJi hJne hbox hreg using exists_slabIntervals hS hab
  let G : ParamGrid kk (Canon.TopologicalSimplex 0) :=
    { lo := fun j y ↦ ⟨(J j).lo y, (J j).continuous_lo y⟩
      hi := fun j y ↦ ⟨(J j).hi y, (J j).continuous_hi y⟩
      lo_lt_hi := fun j ↦ (J j).lo_lt_hi
      monotone_lo := fun j ↦ (J j).monotone_lo
      monotone_hi := fun j ↦ (J j).monotone_hi }
  let d' : (Fin N → SimplexCategory)ᵒᵖ := op fun j ↦ SimplexCategory.mk (kk j)
  let ρ' : (M.diagram.obj d').obj (op (SimplexCategory.mk 0)) :=
    ⟨fun p ↦ M.regrid (fun j y ↦ (J j).lo y p) (fun j y ↦ (J j).hi y p) (ρ.1 p),
      M.isFamily_regrid ρ.2 (isMemberFamily_regridMember (M.isMemberFamily ρ.2) G
        (fun j p ↦ hbox j p) fun p β e he _ j y hy ↦ by
          obtain rfl := Subsingleton.elim β 0
          exact hreg j y p e he hy)⟩
  have hlo : ∀ j y p, (intervals ρ' j).lo y p = (J j).lo y p := fun j y p ↦
    congrArg (fun μ : FamilyMember N 1 kk ↦ μ.lo j y) (M.base_regrid _ _ (ρ.1 p))
  have hhi : ∀ j y p, (intervals ρ' j).hi y p = (J j).hi y p := fun j y p ↦
    congrArg (fun μ : FamilyMember N 1 kk ↦ μ.hi j y) (M.base_regrid _ _ (ρ.1 p))
  have hpiece : IsPiece i ρ ρ' (ContinuousMap.id _) := by
    refine ⟨fun p ↦ ?_, fun j hj ↦ ?_, fun j p ↦ ⟨?_, ?_⟩⟩
    · change M.regrid _ _ _ = M.regrid (M.base (M.regrid _ _ _)).lo (M.base (M.regrid _ _ _)).hi _
      rw [M.base_regrid]
      rfl
    · have hne : j ≠ i := fun e ↦ hj.ne (congrArg Fin.val e)
      obtain ⟨θ, hθ⟩ := (hJne j hne).2.2
      exact ⟨θ, fun y p ↦ ⟨(hlo j y p).trans (hθ y p).1, (hhi j y p).trans (hθ y p).2⟩⟩
    · exact (hbox j p).1.trans (hlo j 0 p).ge
    · exact (hhi j _ p).le.trans (hbox j p).2
  refine ⟨d', ρ', hY ρ' _ hpiece fun p ↦ ⟨((hJi i rfl p).1.symm.trans (hlo i 0 p).symm).le,
      ((hhi i _ p).trans (hJi i rfl p).2).le⟩,
    ⟨fun p ↦ ?_, fun j hj ↦ ?_⟩, fun p ↦ ⟨(hlo i 0 p).trans (hJi i rfl p).1,
      (hhi i _ p).trans (hJi i rfl p).2⟩,
    fun j hj p ↦ ⟨(hlo j 0 p).trans ((hJne j hj).1 p).1,
      (hhi j _ p).trans ((hJne j hj).1 p).2⟩⟩
  · exact (hpiece.eq_regrid p).trans ((congrArg _ (hw.eq_regrid p)).trans
      (M.regrid_regrid _ fun j ↦ hpiece.span j p))
  · obtain ⟨θ, hθ⟩ := hw.exists_isPullback j (hj.trans (Nat.lt_succ_self _))
    obtain ⟨θ', hθ'⟩ := (hJne j fun e ↦ hj.ne (congrArg Fin.val e)).2.1
    exact ⟨θ'.comp θ, fun y p ↦ ⟨(hθ y p).1.trans ((hθ' _ p).1.trans (hlo j _ p).symm),
      (hθ y p).2.trans ((hθ' _ p).2.trans (hhi j _ p).symm)⟩⟩

/-- Between neighbouring slots of a chain finer than that of a window, and of narrower intervals,
lies a window of the direction below whose ends lie strictly outside. -/
theorem IsWindowAt.exists_slab_of_refines {i : Fin N} {d : (Fin N → SimplexCategory)ᵒᵖ}
    {ρ : (M.diagram.obj d).obj (op (SimplexCategory.mk 0))} {T : Cuts.CutChain}
    (hw : IsWindowAt v x c ((i : ℕ) + 1) ρ)
    (hS : CobordismLow.Cuts.IsValid (IsRegular ρ i) (slabCondition Y i ρ) (intervals ρ i) S)
    {I' : IntervalFamily (K i) 0} {s₀ : Canon.TopologicalSimplex 0}
    (hT : CobordismLow.Cuts.IsPlacedChain I' T)
    (hlo : ∀ y, (pointIntervals (intervals v) x c i).lo y s₀ < I'.lo y s₀)
    (hhi : ∀ y, I'.hi y s₀ < (pointIntervals (intervals v) x c i).hi y s₀)
    (href : ∀ c' ∈ S.cuts, ∃ q ∈ T.cuts, c'.1 < q.1 ∧ q.2 < c'.2) {a' b' : Cuts.Slot I' T}
    (hbetween : ∀ q : ↥(CobordismLow.Cuts.insideCuts I' T),
      ¬(Cuts.slotKey a' < Cuts.slotKey (Sum.inr q : Cuts.Slot I' T) ∧
        Cuts.slotKey (Sum.inr q : Cuts.Slot I' T) < Cuts.slotKey b')) :
    ∃ (d' : (Fin N → SimplexCategory)ᵒᵖ)
      (ρ' : (M.diagram.obj d').obj (op (SimplexCategory.mk 0))),
      Y.Mem ρ' ∧ IsWindowAt v x c i ρ' ∧
      ((intervals ρ' i).lo 0 s₀ < Cuts.slotLo a' s₀ ∧
        Cuts.slotHi b' s₀ < (intervals ρ' i).hi (Fin.last _) s₀) ∧
      ∀ j, j ≠ i → ∀ p, (intervals ρ' j).lo 0 p = (intervals ρ j).lo 0 p ∧
        (intervals ρ' j).hi (Fin.last _) p = (intervals ρ j).hi (Fin.last _) p := by
  classical
  obtain ⟨θ, hθ⟩ := hw.exists_isPullback i (Nat.lt_succ_self _)
  obtain ⟨a, b, hab, hbetween', hlo', hhi'⟩ := CobordismLow.Cuts.exists_slots_of_refines
    (fun q hq ↦ hθ.isPlaced (hS.placed q hq)) hT hlo hhi href hbetween
  have hsub := Finset.Subset.refl S.cuts
  let am := CobordismLow.Cuts.slotMap hθ hS.placed hsub a
  let bm := CobordismLow.Cuts.slotMap hθ hS.placed hsub b
  have ham : Cuts.slotLo am = Cuts.slotLo a :=
    funext fun s ↦ (CobordismLow.Cuts.slotLo_slotMap hθ hS.placed hsub a s).1
  have hbm : Cuts.slotHi bm = Cuts.slotHi b :=
    funext fun s ↦ (CobordismLow.Cuts.slotLo_slotMap hθ hS.placed hsub b s).2
  have hY : slabCondition Y i ρ (Cuts.slotLo am) (Cuts.slotHi bm) := by
    rw [ham, hbm]
    exact hθ.isFine (P' := slabCondition Y i ρ) (fun _ _ h ↦ h) hS.placed hS.fine a b hab hbetween'
  obtain ⟨d₁, ρ₁, hρ₁, hw₁, hspan₁, hbox₁⟩ := hw.exists_slab (i := i) hS
    (a := am) (b := bm) (CobordismLow.Cuts.slotKey_slotMap_le hθ hS.placed hsub hab) hY
  refine ⟨d₁, ρ₁, hρ₁, hw₁, ?_, hbox₁⟩
  rw [(hspan₁ _).1, (hspan₁ _).2, ham, hbm]
  exact ⟨hlo', hhi'⟩

end TangleGeneral.Excision.CutModel
