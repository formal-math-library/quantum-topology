import Canon.Other.Proofs.Lemmas.StableHomotopy.StageCompression

/-!
# Stable homotopy of Madsen–Tillmann spectra from one stage

Every class has a representative over a finite stage of Milnor's join. If the part of each next
stage with last height zero reaches its stable homotopy up to the degree of its connectivity, then
in degree `k` every stage `L ≥ k` already gives all classes.

## Main results

* `Canon.StableHomotopy.ThomDatum.surjective_stageHom`
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory OnePoint Topology Topology.Homotopy
open scoped unitInterval

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : ThomDatum ι) (L : ℕ) {k : ℤ}

namespace ThomDatum

/-- A class with a representative over the stage `L`. -/
def IsStageClass (c : D.madsenTillmann.StableHomotopyGroup k) : Prop :=
  ∃ (n m : ℕ) (h : (m : ℤ) = n + k)
    (f : Ω^ (Fin m) (D.madsenTillmann.space n) (D.madsenTillmann.base n)),
    (∀ y, f y ∈ D.stageSet L 0 n) ∧ Spectrum.StableHomotopyGroup.mk ⟨n, m, h, f⟩ = c

theorem exists_isStageClass (c : D.madsenTillmann.StableHomotopyGroup k) :
    ∃ L, D.IsStageClass L c := by
  induction c using Quot.ind with
  | mk a =>
    obtain ⟨n, m, h, f⟩ := a
    obtain ⟨L, g, hg, hL⟩ := D.exists_homotopic_stage f
    exact ⟨L, n, m, h, g, hL, (Quot.sound (Spectrum.Step.homotopic h hg)).symm⟩

/-- A tuple as one of the next stage, the new height zero. -/
def stageSucc (x : JoinStage D.K L) : JoinStage D.K (L + 1) :=
  ⟨Fin.snoc x.1 (Cone.mk 0 1), by simpa [Fin.sum_univ_castSucc] using x.2⟩

theorem toUniversal_stageSucc (x : JoinStage D.K L) :
    (D.stageSucc L x).toUniversal = x.toUniversal := by
  refine Subtype.ext (funext fun i => ?_)
  simp only [JoinStage.toUniversal, stageSucc]
  by_cases h : i < L + 1
  · rw [dif_pos h, dif_pos (h.trans (Nat.lt_succ_self _))]
    exact Fin.snoc_castSucc (α := fun _ => Cone D.K) (Cone.mk 0 1) x.1 ⟨i, h⟩
  · rw [dif_neg h]
    split_ifs with h'
    · obtain rfl : i = L + 1 := by omega
      exact Fin.snoc_last (α := fun _ => Cone D.K) (Cone.mk 0 1) x.1
    · rfl

theorem stageSet_succ_subset (n : ℕ) : D.stageSet L 0 n ⊆ D.stageSet (L + 1) 0 n :=
  Set.image_mono fun _ ha => ha.imp id fun ⟨⟨x, hx⟩, hz⟩ =>
    ⟨⟨D.stageSucc L x, hx.trans (D.toUniversal_stageSucc L x).symm⟩, hz⟩

variable {L} in
theorem IsStageClass.mono {L' : ℕ} {c : D.madsenTillmann.StableHomotopyGroup k}
    (hc : D.IsStageClass L c) (h : L ≤ L') : D.IsStageClass L' c := by
  induction L', h using Nat.le_induction with
  | base => exact hc
  | succ L' _ ih =>
    obtain ⟨n, m, hm, f, hf, e⟩ := ih
    exact ⟨n, m, hm, f, fun y => D.stageSet_succ_subset L' n (hf y), e⟩

/-- The bottom of the next stage lies over the stage. -/
theorem stageLevel_mem_stageSet {z : D.StageThom (L + 1)} (hz : z ∈ D.stageBottom L) :
    D.stageLevel (L + 1) z ∈ D.stageSet L 0 ((L + 1) * Fintype.card ι) := by
  obtain ⟨⟨⟨x, v⟩, ha⟩, hv, rfl⟩ := hz
  refine ⟨D.stagePoint (L + 1) ⟨(x, v), ha⟩, ?_, rfl⟩
  rcases hv with rfl | hlast
  · exact Or.inl rfl
  refine Or.inr ⟨⟨⟨fun i => x.1 i.castSucc, ?_⟩, ?_⟩, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
  · have h := x.2
    rw [Fin.sum_univ_castSucc] at h
    simpa [show Cone.height (x.1 (Fin.last (L + 1))) = 0 from hlast] using h
  · refine Subtype.ext (funext fun i => ?_)
    simp only [stagePoint, JoinStage.toUniversal]
    by_cases h : i < L + 1
    · rw [dif_pos h, dif_pos (h.trans (Nat.lt_succ_self _))]
      rfl
    · rw [dif_neg h]
      split_ifs with h'
      · obtain rfl : i = L + 1 := by omega
        change x.1 (Fin.last (L + 1)) = Cone.mk 0 1
        have hlast' : Cone.height (x.1 (Fin.last (L + 1))) = 0 := hlast
        generalize x.1 (Fin.last (L + 1)) = w at hlast'
        induction w using Quotient.inductionOn with
        | _ a =>
          obtain ⟨t, g⟩ := a
          obtain rfl : t = 0 := hlast'
          exact Cone.mk_zero _ _
      · rfl

theorem cubeSuspend_mem_stageSet {n : ℕ} {x : D.ThomSpace n} (hx : x ∈ D.stageSet L 0 n) :
    ∀ (j : ℕ) (y : Fin j → I),
      D.madsenTillmann.cubeSuspend n j (y, x) ∈ D.stageSet L 0 (n + j)
  | 0, _ => hx
  | j + 1, y => by
    obtain ⟨a, ha, e⟩ := cubeSuspend_mem_stageSet hx j (Fin.tail y)
    refine ⟨D.suspendPoint (y 0, a), ha.imp
      (fun h => D.suspendPoint_infty (Or.inr (Or.inr h)))
      (fun hh => ⟨hh.1, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩), ?_⟩
    exact (congrArg (fun c => D.suspendClass (y 0, c)) e :)

variable {L}

/-- The image of a based map into the bottom of the next stage is over the stage. -/
theorem isStageClass_stageHom_suspensionMap {Z : TopCat.{0}} {z₀ : Z}
    (j : C(Z, D.StageThom (L + 1))) (hj : j z₀ = D.stageBase (L + 1))
    (hrange : ∀ z, j z ∈ D.stageBottom L) {K : ℤ}
    (c : (suspensionSpectrum Z z₀).StableHomotopyGroup K) :
    D.IsStageClass L
      (D.stageHom (L + 1) K (Spectrum.stableHomotopyMap (suspensionMap j hj) K c)) := by
  induction c using Quot.ind with
  | mk a =>
    refine ⟨_, _, _, _, fun y => ?_, rfl⟩
    induction hy : a.loop y using Quot.ind with
    | mk b =>
      have e : D.madsenTillmann.cubeSuspend _ a.index (b.1, D.stageLevel (L + 1) (j b.2)) =
          (D.stageMap (L + 1)).app a.index ((suspensionMap j hj).app a.index (a.loop y)) := by
        rw [hy]
        rfl
      exact e ▸ D.cubeSuspend_mem_stageSet L
        (D.stageLevel_mem_stageSet L (hrange b.2)) a.index b.1

/-- In degree `k ≤ L` all classes come from the stage `L`, if the bottom of every next stage
reaches its classes of degree at most `d (L + 1) + L`. -/
theorem surjective_stageHom
    (hbottom : ∀ (L : ℕ) (K : ℤ), K ≤ ((L + 1) * Fintype.card ι : ℕ) + (L : ℤ) →
      ∃ (Z : TopCat.{0}) (z₀ : Z) (j : C(Z, D.StageThom (L + 1)))
        (hj : j z₀ = D.stageBase (L + 1)), (∀ z, j z ∈ D.stageBottom L) ∧
          Function.Surjective (Spectrum.stableHomotopyMap (suspensionMap j hj) K))
    {K : ℤ} (hK : K - ((L * Fintype.card ι : ℕ) : ℤ) ≤ L) :
    Function.Surjective (D.stageHom L K) := by
  have down : ∀ (L' : ℕ) (k : ℤ) (c : D.madsenTillmann.StableHomotopyGroup k), k ≤ L' →
      D.IsStageClass (L' + 1) c → D.IsStageClass L' c := by
    rintro L' k c hk ⟨n, m, h, f, hf, rfl⟩
    obtain ⟨K', rfl⟩ : ∃ K' : ℤ, k = K' - (((L' + 1) * Fintype.card ι : ℕ) : ℤ) :=
      ⟨k + (((L' + 1) * Fintype.card ι : ℕ) : ℤ), by ring⟩
    obtain ⟨e, he⟩ := D.mk_mem_range_stageHom (L' + 1) K' h f hf
    obtain ⟨Z, z₀, j, hj, hrange, hsurj⟩ := hbottom L' K' (by omega)
    obtain ⟨e', rfl⟩ := hsurj e
    rw [← he]
    exact D.isStageClass_stageHom_suspensionMap j hj hrange e'
  intro c
  obtain ⟨L₀, hc⟩ := D.exists_isStageClass c
  have hall : ∀ i, D.IsStageClass (L + i) c → D.IsStageClass L c := by
    intro i
    induction i with
    | zero => exact id
    | succ i ih => exact fun h => ih (down (L + i) _ c (by push_cast; omega) h)
  obtain ⟨n, m, h, f, hf, rfl⟩ : D.IsStageClass L c :=
    hall L₀ (IsStageClass.mono D hc (Nat.le_add_left _ _))
  exact D.mk_mem_range_stageHom L K h f hf

end ThomDatum

end StableHomotopy

end Canon

end
