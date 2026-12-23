import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.IsolatingState

/-!
# Parallel closed strands have one colouring

Two closed strands that run through the same sides for ever stay at a fixed distance, so they close
up together and pass each corner equally often. Thus strands of colourings that differ are not
parallel.

## Main definitions

* `Canon.TriangleGluing.IsAlongStrand`

## Main results

* `Canon.TriangleGluing.iterate_eq_of_parallel`
* `Canon.TriangleGluing.weightCorner_alongStrand_eq`
-/

noncomputable section

open Finset Function

namespace Canon.TriangleGluing

variable {E F : Type*} {G : TriangleGluing E F} {c : F × Fin 3 → ℕ}
  (hc : G.IsCornerData fun k => (c k : ℤ))

/-- A spot lies along the strand of another: walking from that, one meets it or its other end. -/
def IsAlongStrand (q r : Spot c) : Prop :=
  ∃ i, (strandStep hc)^[i] q = r ∨ (strandStep hc)^[i] q = otherEnd c r

/-- Strand steps are injective. -/
theorem injective_strandStep : Injective (strandStep hc) :=
  (involutive_glueSpot hc).injective.comp (involutive_otherEnd c).injective

variable [Finite F]

/-- A walk comes back. -/
theorem exists_iterate_strandStep_eq (q : Spot c) : ∃ n, 0 < n ∧ (strandStep hc)^[n] q = q := by
  have : Finite (Spot c) := inferInstance
  obtain ⟨n, hn, hq⟩ := (injective_strandStep hc).mem_periodicPts q
  exact ⟨n, hn, hq⟩

omit [Finite F] in
/-- With a spot its other end lies along a strand. -/
theorem isAlongStrand_otherEnd_iff {p r : Spot c} :
    IsAlongStrand hc p (otherEnd c r) ↔ IsAlongStrand hc p r :=
  exists_congr fun i => by rw [involutive_otherEnd c r, or_comm]

/-- With a spot the one glued to it lies along a strand. -/
theorem isAlongStrand_glueSpot_iff {p r : Spot c} :
    IsAlongStrand hc p (glueSpot hc r) ↔ IsAlongStrand hc p r := by
  suffices ∀ r, IsAlongStrand hc p r → IsAlongStrand hc p (glueSpot hc r) from
    ⟨fun h => by simpa [involutive_glueSpot hc r] using this _ h, this r⟩
  rintro r ⟨i, h | h⟩
  · obtain ⟨P, hP, hper⟩ := exists_iterate_strandStep_eq hc p
    refine ⟨i + P - 1, .inr ?_⟩
    have : strandStep hc ((strandStep hc)^[i + P - 1] p) = r := by
      rw [← iterate_succ_apply' (strandStep hc), show (i + P - 1).succ = i + P by omega,
        iterate_add_apply, hper, h]
    rw [← this, strandStep, involutive_glueSpot hc _, involutive_otherEnd c]
  · exact ⟨i + 1, .inl (by rw [iterate_succ_apply', h, strandStep, involutive_otherEnd c])⟩

variable {p q : Spot c}
  (hint : ∀ i, ¬G.IsBoundarySide (otherEnd c ((strandStep hc)^[i] q)).1)
  (hpar : ∀ i, ((strandStep hc)^[i] p).1 = ((strandStep hc)^[i] q).1)

include hpar in
omit [Finite F] in
/-- Parallel walks leave faces over the same sides. -/
theorem otherEnd_fst_of_parallel (i : ℕ) :
    (otherEnd c ((strandStep hc)^[i] p)).1 = (otherEnd c ((strandStep hc)^[i] q)).1 := by
  have h := hpar (i + 1)
  rw [iterate_succ_apply', iterate_succ_apply', strandStep, strandStep, glueSpot_fst,
    glueSpot_fst] at h
  exact involutive_glueSide.injective h

include hint hpar in
/-- **Parallel walks close up together.** -/
theorem iterate_eq_of_parallel {P : ℕ} (hP : (strandStep hc)^[P] q = q) :
    (strandStep hc)^[P] p = p := by
  set σ := strandStep hc with hσ
  set p' := σ^[P] p
  have hside : ∀ i, (σ^[i] p').1 = (σ^[i] q).1 := fun i => by
    rw [← iterate_add_apply, hpar, iterate_add_apply, hP]
  set d := turnPlace true p' - turnPlace true p
  have hdist : ∀ i, turnPlace true (σ^[i] p') - turnPlace true (σ^[i] p) = d := fun i => by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply', iterate_succ_apply', (turnPlace_strandStep hc
        ((hside i).trans (hpar i).symm) ?_ ?_).2, ih]
      · exact (congrArg Prod.fst (shearPlace_otherEnd c (σ^[i] p'))).symm.trans
          (((otherEnd_fst_of_parallel hc hside i).trans
            (otherEnd_fst_of_parallel hc hpar i).symm).trans
          (congrArg Prod.fst (shearPlace_otherEnd c (σ^[i] p))))
      · rw [show shearExit _ = _ from (congrArg Prod.fst (shearPlace_otherEnd c (σ^[i] p))).symm]
        change ¬G.IsBoundarySide (otherEnd c _).1
        rw [otherEnd_fst_of_parallel hc hpar i]
        exact hint i
  have hmul : ∀ k : ℕ, turnPlace true (σ^[k * P] p) = turnPlace true p + k * d := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have := hdist (k * P)
      rw [Nat.succ_mul, iterate_add_apply]
      push_cast
      linear_combination this + ih
  obtain ⟨N, hN, hNp⟩ := exists_iterate_strandStep_eq hc p
  have h := hmul N
  rw [show σ^[N * P] p = p from (IsPeriodicPt.mul_const hNp P)] at h
  have hd : d = 0 := by
    have h' : (N : ℤ) * d = 0 := by linarith
    exact (mul_eq_zero.1 h').resolve_left (by omega)
  exact eq_of_turnPlace_eq (b := true) ((hside 0).trans (hpar 0).symm) (by omega)

include hint hpar in
/-- Parallel walks meet themselves together. -/
theorem iterate_eq_iterate_of_parallel {i j : ℕ}
    (h : (strandStep hc)^[i] q = (strandStep hc)^[j] q) :
    (strandStep hc)^[i] p = (strandStep hc)^[j] p := by
  wlog hij : i ≤ j generalizing i j
  · exact (this h.symm (le_of_not_ge hij)).symm
  rw [← Nat.add_sub_cancel' hij, iterate_add_apply] at h ⊢
  rw [iterate_eq_of_parallel hc hint hpar ((injective_strandStep hc).iterate i h).symm]

include hint in
/-- A closed walk off the boundary never meets the other end of one of its spots. -/
theorem iterate_ne_otherEnd_iterate (i j : ℕ) :
    (strandStep hc)^[i] q ≠ otherEnd c ((strandStep hc)^[j] q) := by
  set σ := strandStep hc with hσ
  obtain ⟨P, hP, hper⟩ := exists_iterate_strandStep_eq hc q
  have hperiod : ∀ k, σ^[k * P] q = q := fun k => IsPeriodicPt.const_mul hper k
  have hprev : ∀ n, σ^[n] q = glueSpot hc (otherEnd c (σ^[n + P - 1] q)) := fun n => by
    show _ = σ (σ^[n + P - 1] q)
    rw [← iterate_succ_apply' σ, Nat.succ_eq_add_one, show n + P - 1 + 1 = n + P by omega,
      iterate_add_apply, hper]
  intro e
  refine iterate_ne_otherEnd hc (A := fun r => ∃ n, r = σ^[n] q ∨ r = otherEnd c (σ^[n] q))
    (fun r hr => ?_) (fun r hr => ?_) (fun r hr => ?_) (i + (j + 1) * P - j) ⟨j, .inl rfl⟩ ?_
  · obtain ⟨n, rfl | rfl⟩ := hr
    · exact ⟨n + P - 1, .inr (by rw [hprev n, involutive_glueSpot hc _])⟩
    · exact ⟨n + 1, .inl (iterate_succ_apply' σ n q).symm⟩
  · obtain ⟨n, rfl | rfl⟩ := hr
    · exact ⟨n, .inr rfl⟩
    · exact ⟨n, .inl (involutive_otherEnd c _)⟩
  · obtain ⟨n, rfl | rfl⟩ := hr
    · rw [hprev n, glueSpot_fst]
      exact fun hb => not_isBoundarySide_of_side_eq (side_glueSide _)
        (fun e' => hint _ (glueSide_eq_self_iff.1 e')) hb
    · exact hint n
  · rw [← hσ, ← iterate_add_apply,
      Nat.sub_add_cancel ((Nat.le_mul_of_pos_right _ hP).trans' (by omega) |>.trans
        (Nat.le_add_left _ i)), iterate_add_apply, hperiod, e]

open scoped Classical in
include hint hpar in
/-- A walk passes each corner at most as often as a parallel one. -/
theorem weightCorner_alongStrand_le (k : F × Fin 3) :
    weightCorner (fun r => if IsAlongStrand hc p r then 1 else 0) k ≤
      weightCorner (fun r => if IsAlongStrand hc q r then 1 else 0) k := by
  set σ := strandStep hc with hσ
  simp only [weightCorner, sum_boole, Nat.cast_le]
  have hex : ∀ j : Fin (c k), IsAlongStrand hc p (strandEnd c (⟨k, j⟩, true)) →
      ∃ (j' : Fin (c k)) (i : ℕ) (b : Bool), σ^[i] p = strandEnd c (⟨k, j⟩, b) ∧
        σ^[i] q = strandEnd c (⟨k, j'⟩, b) := fun j hj => by
    obtain ⟨i, b, hb⟩ : ∃ i b, σ^[i] p = strandEnd c (⟨k, j⟩, b) := by
      obtain ⟨i, h | h⟩ := hj
      · exact ⟨i, true, h⟩
      · exact ⟨i, false, by simpa [otherEnd_strandEnd] using h⟩
    obtain ⟨⟨⟨k', j'⟩, b'⟩, hb'⟩ := (bijective_strandEnd c).2 (σ^[i] q)
    have h₁ := hpar i
    have h₂ := otherEnd_fst_of_parallel hc hpar i
    rw [hb, ← hb'] at h₁ h₂
    rw [otherEnd_strandEnd, otherEnd_strandEnd] at h₂
    have hne : ∀ x : F × Fin 3, nextSide (nextSide x) ≠ x := fun x => by
      simp [nextSide, Prod.ext_iff, add_assoc]
    obtain ⟨rfl, rfl⟩ : k' = k ∧ b' = b := by
      cases b <;> cases b' <;>
        simp only [strandEnd, Bool.not_false, Bool.not_true, cond_true, cond_false] at h₁ h₂
      · exact ⟨h₁.symm, rfl⟩
      · exact absurd (by rw [h₂, ← h₁]) (hne k)
      · exact absurd (by rw [h₁, ← h₂]) (hne k)
      · exact ⟨h₂.symm, rfl⟩
    exact ⟨j', i, b', hb, hb'.symm⟩
  choose! φ i b hφ hψ using hex
  refine card_le_card_of_injOn φ (fun j hj => ?_) fun j hj j' hj' e => ?_
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj ⊢
    refine ⟨i j, ?_⟩
    have := hψ j hj
    revert this
    cases b j <;> intro this
    · exact .inr (by rw [otherEnd_strandEnd]; exact this)
    · exact .inl this
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj hj'
    rcases eq_or_ne (b j) (b j') with hb | hb
    · have h := iterate_eq_iterate_of_parallel hc hint hpar (i := i j) (j := i j')
        (by rw [← hσ, hψ j hj, hψ j' hj', hb, e])
      rw [← hσ, hφ j hj, hφ j' hj', hb] at h
      exact eq_of_heq (Sigma.mk.inj (congrArg Prod.fst ((bijective_strandEnd c).1 h))).2
    · refine absurd ?_ (iterate_ne_otherEnd_iterate hc hint (i j) (i j'))
      rw [← hσ, hψ j hj, hψ j' hj', otherEnd_strandEnd, e, Bool.eq_not.2 hb]

open scoped Classical in
include hint hpar in
/-- **Parallel closed strands have one colouring.** -/
theorem weightCorner_alongStrand_eq :
    weightCorner (fun r => if IsAlongStrand hc p r then (1 : ℤ) else 0) =
      weightCorner (fun r => if IsAlongStrand hc q r then 1 else 0) :=
  funext fun k => le_antisymm (weightCorner_alongStrand_le hc hint hpar k)
    (weightCorner_alongStrand_le hc
      (fun i => by rw [otherEnd_fst_of_parallel hc hpar i]; exact hint i)
      (fun i => (hpar i).symm) k)

end Canon.TriangleGluing

end
