import Canon.Other.Proofs.Lemmas.StableHomotopy.JoinStageThom
import Canon.Other.Proofs.Lemmas.StableHomotopy.PlaneRotation
import Canon.Other.Proofs.Lemmas.StableHomotopy.SuspensionAdjoint
import Canon.Other.Proofs.Lemmas.StableHomotopy.ThomHausdorff

/-!
# The Thom space of a stage in the Madsen–Tillmann spectrum

The coordinates of the stage `L` are those of the level `L * d`, `d` the number of coordinates of
the datum, so the Thom space of the stage maps to that level and its suspension spectrum to the
shift. The map is one to one at every level, and its image consists of the classes over the stage
whose frame is the frame of the stage with the new coordinates zero.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory OnePoint Topology
open scoped unitInterval

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}

omit [Fintype ι] [DecidableEq ι] in
/-- A suspended point with finite vector determines the coordinate and the vector. -/
theorem suspendVector_eq_coe {t : I} {v : OnePoint (Ambient ι q)} {w : Ambient ι (q + 1)}
    (h : suspendVector q (t, v) = (w : OnePoint (Ambient ι (q + 1)))) :
    suspensionChart q w = (t, v) := by
  unfold suspendVector collapseMap at h
  by_cases he : ∃ y, suspensionChart q y = (t, v)
  · obtain ⟨y, hy⟩ := he
    rw [← hy, (isOpenEmbedding_suspensionChart q).injective.extend_apply] at h
    rwa [← OnePoint.coe_injective h]
  · rw [Function.extend_apply' _ _ _ he] at h
    exact absurd h.symm (coe_ne_infty w)

omit [Fintype ι] [DecidableEq ι] in
/-- A suspended point is at infinity only at the ends or over infinity. -/
theorem suspendVector_eq_infty {t : I} {v : OnePoint (Ambient ι q)}
    (h : suspendVector q (t, v) = ∞) : t = 0 ∨ t = 1 ∨ v = ∞ := by
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨v', rfl⟩ := OnePoint.ne_infty_iff_exists.1 hne.2.2
  obtain rfl | rfl | ⟨x, rfl⟩ := intervalChart_cases t
  · exact hne.1 rfl
  · exact hne.2.1 rfl
  · rw [show (intervalChart x, (v' : OnePoint (Ambient ι q))) =
        suspensionChart q ((splitFirst q).symm (x, v')) by simp [suspensionChart]] at h
    simp only [suspendVector, collapseMap,
      (isOpenEmbedding_suspensionChart q).injective.extend_apply] at h
    exact coe_ne_infty _ h

namespace Frame

/-- The new first coordinate beside an inclusion of coordinates. -/
def raiseCoord (ι : Type) (q : ℕ) : ι ⊕ Fin q ↪ ι ⊕ Fin (q + 1) :=
  (Function.Embedding.refl ι).sumMap ⟨Fin.succ, Fin.succ_injective q⟩

omit [Fintype ι] [DecidableEq ι] in
theorem raiseVector_extend {α : Type} (κ : α ↪ ι ⊕ Fin q) (u : α → ℝ) :
    raiseVector (Function.extend κ u 0) =
      Function.extend (κ.trans (raiseCoord ι q)) u 0 := by
  funext k
  by_cases h : ∃ a, κ.trans (raiseCoord ι q) a = k
  · obtain ⟨a, rfl⟩ := h
    rw [(κ.trans (raiseCoord ι q)).injective.extend_apply]
    have := κ.injective.extend_apply u 0 a
    rcases hk : κ a with i | i <;> rw [hk] at this <;>
      simpa [raiseVector, raiseCoord, hk] using this
  · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply]
    rcases k with i | i
    · simp only [raiseVector, Sum.elim_inl, Function.comp_apply]
      exact Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => h ⟨a, by simp [raiseCoord, ha]⟩
    · induction i using Fin.cases with
      | zero => simp [raiseVector]
      | succ i =>
        simp only [raiseVector, Sum.elim_inr, Fin.cons_succ, Function.comp_apply]
        exact Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => h ⟨a, by simp [raiseCoord, ha]⟩

end Frame

namespace ThomDatum

variable (D : ThomDatum ι) (L : ℕ)

/-- The frame of a stage placed along an inclusion of its coordinates. -/
def placeFrame (κ : Fin (L + 1) × ι ↪ ι ⊕ Fin q) (x : JoinStage D.K L) : Frame ι q :=
  ⟨fun j => Function.extend κ (D.stageFrame L x j) 0, fun a b => by
    refine (Fintype.sum_of_injective κ κ.injective _ _ (fun k hk => ?_) fun c => ?_).symm.trans
      (D.stageFrame_orthonormal L x a b)
    · dsimp only
      rw [Function.extend_apply' _ _ _ fun ⟨c, hc⟩ => hk ⟨c, hc⟩]
      simp
    · simp [κ.injective.extend_apply]⟩

theorem placeFrame_smul (κ : Fin (L + 1) × ι ↪ ι ⊕ Fin q) (g : D.K) (x : JoinStage D.K L) :
    D.placeFrame L κ (g • x) = D.ρ g • D.placeFrame L κ x := by
  refine Subtype.ext (funext fun j => funext fun k => ?_)
  simp only [Frame.smul_coe, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, placeFrame]
  by_cases h : ∃ c, κ c = k
  · obtain ⟨c, rfl⟩ := h
    simp [κ.injective.extend_apply, stageFrame_smul]
  · simp [Function.extend_apply' _ _ _ h]

theorem continuous_placeFrame (κ : Fin (L + 1) × ι ↪ ι ⊕ Fin q) :
    Continuous (D.placeFrame L κ) := by
  refine Continuous.subtype_mk (continuous_pi fun j => continuous_pi fun k => ?_) _
  by_cases h : ∃ c, κ c = k
  · obtain ⟨c, rfl⟩ := h
    simpa [κ.injective.extend_apply] using D.continuous_stageFrame L j c
  · simpa [Function.extend_apply' _ _ _ h] using continuous_const

theorem raise_placeFrame (κ : Fin (L + 1) × ι ↪ ι ⊕ Fin q) (x : JoinStage D.K L) :
    (D.placeFrame L κ x).raise = D.placeFrame L (κ.trans (Frame.raiseCoord ι q)) x :=
  Subtype.ext (funext fun j => Frame.raiseVector_extend κ (D.stageFrame L x j))

/-- The coordinates of a stage as those of the level `L * d`: the first block the coordinates of
the datum. -/
def stageCoord (ι : Type) [Fintype ι] (L : ℕ) :
    Fin (L + 1) × ι ≃ ι ⊕ Fin (L * Fintype.card ι) :=
  ((finSuccEquiv L).trans (Equiv.optionEquivSumPUnit.{0} _)).prodCongr (Equiv.refl ι) |>.trans <|
    (Equiv.sumProdDistrib _ _ _).trans <| (Equiv.sumComm _ _).trans <|
      (Equiv.punitProd ι).sumCongr
        (((Equiv.refl (Fin L)).prodCongr (Fintype.equivFin ι)).trans finProdFinEquiv)

/-- The coordinates of a stage in the levels after `L * d`, the new ones zero. -/
def stageRaised (ι : Type) [Fintype ι] (L : ℕ) :
    ∀ j, Fin (L + 1) × ι ↪ ι ⊕ Fin (L * Fintype.card ι + j)
  | 0 => (stageCoord ι L).toEmbedding
  | j + 1 => (stageRaised ι L j).trans (Frame.raiseCoord ι _)

omit [DecidableEq ι] in
/-- The new coordinates are the first ones. -/
theorem le_of_stageRaised_eq_inr {j : ℕ} {c : Fin (L + 1) × ι}
    {k : Fin (L * Fintype.card ι + j)} (h : stageRaised ι L j c = Sum.inr k) : j ≤ k := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    simp only [stageRaised, Function.Embedding.trans_apply] at h
    rcases hc : stageRaised ι L j c with i | i
    · simp [hc, Frame.raiseCoord] at h
    · simp only [hc, Frame.raiseCoord, Function.Embedding.coe_sumMap, Sum.map_inr,
        Function.Embedding.coeFn_mk, Sum.inr.injEq] at h
      subst h
      exact Nat.succ_le_succ (ih hc)

/-- The vectors of a stage as the vectors of the level `L * d`. -/
def stageVectorHomeo : StageVector ι L ≃ₜ Ambient ι (L * Fintype.card ι) :=
  Homeomorph.piCongrLeft (Y := fun _ => ℝ) (stageCoord ι L)

omit [DecidableEq ι] in
theorem stageVectorHomeo_apply (w : StageVector ι L) (c : Fin (L + 1) × ι) :
    stageVectorHomeo L w (stageCoord ι L c) = w c := by
  exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) (stageCoord ι L) w c

theorem sum_placeFrame_stageCoord (x : JoinStage D.K L) (w : StageVector ι L) (j : ι) :
    ∑ k, (D.placeFrame L (stageCoord ι L).toEmbedding x).1 j k * stageVectorHomeo L w k =
      ∑ c, D.stageFrame L x j c * w c := by
  refine (Fintype.sum_equiv (stageCoord ι L) _ _ fun c => ?_).symm
  rw [stageVectorHomeo_apply]
  congr 1
  exact ((stageCoord ι L).toEmbedding.injective.extend_apply _ _ c).symm

/-- A point of a stage as a point of the level `L * d`. -/
def stagePoint (a : D.StagePoint L) : D.Point (L * Fintype.card ι) :=
  ⟨(a.1.1.toUniversal, D.placeFrame L (stageCoord ι L).toEmbedding a.1.1,
      (stageVectorHomeo L).onePointCongr a.1.2), fun w hw j => by
    obtain ⟨⟨x, v⟩, ha⟩ := a
    induction v using OnePoint.rec with
    | infty => exact absurd hw.symm (coe_ne_infty w)
    | coe v =>
      obtain rfl : stageVectorHomeo L v = w := OnePoint.coe_injective hw
      exact (D.sum_placeFrame_stageCoord L x v j).trans (ha v rfl j)⟩

/-- The Thom space of a stage in the level `L * d`. -/
def stageLevel : C(D.StageThom L, D.madsenTillmann.space (L * Fintype.card ι)) where
  toFun := Quotient.map (D.stagePoint L) fun a b h => by
    rcases h with ⟨ha, hb⟩ | ⟨g, hg, rfl⟩
    · exact Or.inl ⟨by simp [stagePoint, ha], by simp [stagePoint, hb]⟩
    · exact Or.inr ⟨g, hg, Subtype.ext (Prod.ext (JoinStage.toUniversal_smul g a.1.1).symm
        (Prod.ext (D.placeFrame_smul L _ g a.1.1).symm rfl))⟩
  continuous_toFun := (Continuous.subtype_mk
    ((JoinStage.continuous_toUniversal.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (((D.continuous_placeFrame L _).comp (continuous_fst.comp continuous_subtype_val)).prodMk
        ((stageVectorHomeo L).onePointCongr.continuous.comp
          (continuous_snd.comp continuous_subtype_val)))) _).quotient_map' _

theorem stageLevel_base : D.stageLevel L (D.stageBase L) =
    D.madsenTillmann.base (L * Fintype.card ι) :=
  Quotient.sound (Or.inl ⟨rfl, rfl⟩)

/-- The suspension spectrum of the Thom space of a stage in the shift of the spectrum. -/
def stageMap : suspensionSpectrum (D.StageThom L) (D.stageBase L) ⟶
    D.madsenTillmann.shift (L * Fintype.card ι : ℕ) :=
  Spectrum.fromSuspension (D.stageLevel L) (D.stageLevel_base L)

/-- Equal points of the universal space over a stage come from equal points of the stage. -/
theorem toUniversal_injective :
    Function.Injective (JoinStage.toUniversal : JoinStage D.K L → UniversalSpace D.K) := by
  intro x y h
  refine Subtype.ext (funext fun i => ?_)
  simpa [JoinStage.toUniversal, Fin.is_le] using congrFun (congrArg Subtype.val h) i

theorem stageLevel_injective : Function.Injective (D.stageLevel L) := by
  intro p p' h
  induction p using Quotient.inductionOn with
  | _ a =>
    induction p' using Quotient.inductionOn with
    | _ b =>
      refine Quotient.sound ?_
      rcases Quotient.exact (s := D.thomSetoid _) h with ⟨ha, hb⟩ | ⟨g, hg, e⟩
      · exact Or.inl ⟨(stageVectorHomeo L).onePointCongr.injective ha,
          (stageVectorHomeo L).onePointCongr.injective hb⟩
      · refine Or.inr ⟨g, hg, Subtype.ext (Prod.ext (D.toUniversal_injective L ?_)
          ((stageVectorHomeo L).onePointCongr.injective
            (congrArg (fun c : D.Point _ => c.1.2.2) e)))⟩
        exact (JoinStage.toUniversal_smul g a.1.1).trans
          (congrArg (fun c : D.Point _ => c.1.1) e)

/-- Suspension is one to one off the base point. -/
theorem suspendClass_injective (a b : I × D.ThomSpace q)
    (h : D.suspendClass a = D.suspendClass b) (ha : D.suspendClass a ≠ D.basePoint (q + 1)) :
    a = b := by
  obtain ⟨t, x⟩ := a
  obtain ⟨s, y⟩ := b
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      rcases Quotient.exact (s := D.thomSetoid _) h with ⟨h₁, -⟩ | ⟨g, hg, e⟩
      · exact absurd (Quotient.sound (s := D.thomSetoid _) (Or.inl ⟨h₁, rfl⟩)) ha
      · obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1
          (fun e' => ha (Quotient.sound (s := D.thomSetoid _) (Or.inl ⟨e', rfl⟩)) :
            (D.suspendPoint (t, x)).1.2.2 ≠ ∞)
        have hv : suspendVector q (t, x.1.2.2) = suspendVector q (s, y.1.2.2) :=
          congrArg (fun c : D.Point _ => c.1.2.2) e
        obtain ⟨rfl, e'⟩ := Prod.ext_iff.1 ((suspendVector_eq_coe hw.symm).symm.trans
          (suspendVector_eq_coe (hv.symm.trans hw.symm)))
        refine congrArg (Prod.mk t) (Quotient.sound (Or.inr ⟨g, hg, Subtype.ext (Prod.ext
          (congrArg (fun c : D.Point (q + 1) => c.1.1) e) (Prod.ext ?_ e'))⟩))
        refine Subtype.ext (funext fun j => funext fun k => ?_)
        have hf := congrArg (fun c : D.Point (q + 1) => c.1.2.1.1 j (k.map id Fin.succ))
          ((D.smul_suspendPoint g t x).trans e)
        rcases k with i | i <;> simpa [suspendPoint, Frame.raise] using hf

/-- Every class over a point whose frame has the new coordinate zero is a suspension. -/
theorem exists_suspendClass_eq (a : D.Point (q + 1)) (f : Frame ι q) (hf : a.1.2.1 = f.raise) :
    ∃ (t : I) (b : D.Point q), b.1.1 = a.1.1 ∧ b.1.2.1 = f ∧
      D.suspendClass (t, Quotient.mk _ b) = Quotient.mk _ a := by
  obtain ⟨⟨x, f', v⟩, ha⟩ := a
  obtain rfl : f' = f.raise := hf
  induction v using OnePoint.rec with
  | infty =>
    exact ⟨0, ⟨(x, f, ∞), fun w hw => absurd hw.symm (coe_ne_infty w)⟩, rfl, rfl,
      Quotient.sound (Or.inl ⟨D.suspendPoint_infty (Or.inl rfl), rfl⟩)⟩
  | coe w =>
    refine ⟨intervalChart (splitFirst q w).1, ⟨(x, f, ((splitFirst q w).2 : OnePoint _)),
      fun u hu j => ?_⟩, rfl, rfl, congrArg (Quotient.mk _) (Subtype.ext (Prod.ext rfl
        (Prod.ext rfl ?_)))⟩
    · obtain rfl := OnePoint.coe_injective hu.symm
      refine Eq.trans ?_ (ha w rfl j)
      simp [Frame.raise, splitFirst, Fintype.sum_sum_type, Fin.sum_univ_succ]
    · change suspendVector q (suspensionChart q w) = (w : OnePoint _)
      simp only [suspendVector, collapseMap,
        (isOpenEmbedding_suspensionChart q).injective.extend_apply]

/-- A class over the stage with the raised frame of the stage comes from the stage. -/
theorem mem_range_stageMap {j : ℕ} (x : JoinStage D.K L)
    (a : D.Point (L * Fintype.card ι + j)) (hx : a.1.1 = x.toUniversal)
    (hf : a.1.2.1 = D.placeFrame L (stageRaised ι L j) x) :
    ∃ y z, D.madsenTillmann.cubeSuspend (L * Fintype.card ι) j (y, D.stageLevel L z) =
      Quotient.mk _ a := by
  induction j with
  | zero =>
    obtain ⟨⟨x', f, v⟩, ha⟩ := a
    obtain rfl : x' = x.toUniversal := hx
    obtain rfl : f = D.placeFrame L (stageCoord ι L).toEmbedding x := hf
    refine ⟨fun i => i.elim0, Quotient.mk _ ⟨(x, (stageVectorHomeo L).onePointCongr.symm v),
      fun w hw j => ?_⟩, ?_⟩
    · rw [← D.sum_placeFrame_stageCoord L x w j]
      exact ha _ (((stageVectorHomeo L).onePointCongr.apply_symm_apply v).symm.trans
        (congrArg (stageVectorHomeo L).onePointCongr hw)) j
    · exact congrArg (Quotient.mk _) (Subtype.ext (Prod.ext rfl (Prod.ext rfl
        ((stageVectorHomeo L).onePointCongr.apply_symm_apply v))))
  | succ j ih =>
    obtain ⟨t, b, hb₁, hb₂, hb₃⟩ := D.exists_suspendClass_eq a _
      (hf.trans (D.raise_placeFrame L _ x).symm)
    obtain ⟨y, z, hz⟩ := ih b (hb₁.trans hx) hb₂
    refine ⟨Fin.cons t y, z, Eq.trans ?_ hb₃⟩
    rw [Spectrum.cubeSuspend_succ, Fin.cons_zero, Fin.tail_cons, hz]
    rfl

/-- The map from the stage is one to one at every level. -/
theorem stageMap_injective (j : ℕ) : Function.Injective ((D.stageMap L).app j) := by
  refine Spectrum.fromSuspensionLevel_injective _ (D.stageLevel_base L) (D.stageLevel_injective L)
    (fun q a b h ha => D.suspendClass_injective a b h ha) (fun q a h => ?_) j
  obtain ⟨t, x⟩ := a
  induction x using Quotient.inductionOn with
  | _ x =>
    have hinf : (D.suspendPoint (t, x)).1.2.2 = ∞ := by
      rcases Quotient.exact (s := D.thomSetoid _) h with ⟨h₁, -⟩ | ⟨g, -, e⟩
      · exact h₁
      · exact congrArg (fun c : D.Point _ => c.1.2.2) e
    exact (suspendVector_eq_infty hinf).imp id (.imp id fun hv =>
      Quotient.sound (Or.inl ⟨hv, rfl⟩))

end ThomDatum

end StableHomotopy

end Canon

end
