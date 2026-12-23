import Canon.Other.Proofs.Lemmas.StableHomotopy.FrameTurn
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereThom
import Canon.Other.Proofs.Lemmas.StableHomotopy.StagePlacement
import Canon.Other.Proofs.Lemmas.StableHomotopy.TwistEquiv

/-!
# Classes over a stage in normal form

A loop whose points lie over the stage `L` is, after suspensions, homotopic to one whose frames
are the frame of the stage: two rotations carry the frame into fresh coordinates and from there to
that of the stage, transporting the orthogonal vector. So its class comes from the suspension
spectrum of the Thom space of the stage.

## Main results

* `Canon.StableHomotopy.ThomDatum.mk_mem_range_stageHom`
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory OnePoint Topology Topology.Homotopy Matrix
open scoped unitInterval

/-- A homotopy on a compact space over part of a Hausdorff space moves every loop in that part. -/
theorem exists_homotopic_of_family {C X : Type} [TopologicalSpace C] [CompactSpace C]
    [TopologicalSpace X] [T2Space X] {x₀ : X} (π : C(C, X)) (H : C(I × C, X))
    (h₀ : ∀ a, H (0, a) = π a) (hH : ∀ s a b, π a = π b → H (s, a) = H (s, b))
    (hbase : ∀ s a, π a = x₀ → H (s, a) = x₀) {m : ℕ} (f : Ω^ (Fin m) X x₀)
    (hf : ∀ y, f y ∈ Set.range π) :
    ∃ g : Ω^ (Fin m) X x₀, GenLoop.Homotopic f g ∧ ∀ y, ∃ a, π a = f y ∧ g y = H (1, a) := by
  let p : I × C → I × Set.range π := fun a => (a.1, ⟨π a.2, a.2, rfl⟩)
  have hp : Continuous p :=
    continuous_fst.prodMk ((π.continuous.comp continuous_snd).subtype_mk _)
  have hs : Function.Surjective p := by
    rintro ⟨s, _, a, rfl⟩
    exact ⟨(s, a), rfl⟩
  have : CompactSpace (I × C) := inferInstance
  have hq : IsQuotientMap p := hp.isClosedMap.isQuotientMap hp hs
  let F : I × Set.range π → X := fun z => H (z.1, z.2.2.choose)
  have hF : ∀ a, F (p a) = H a := fun a =>
    hH a.1 _ a.2 (⟨a.2, rfl⟩ : ∃ b, π b = π a.2).choose_spec
  have hFc : Continuous F := hq.continuous_iff.2 (H.continuous.congr fun a => (hF a).symm)
  have hsection : ∀ z : Set.range π, π z.2.choose = z.1 := fun z => z.2.choose_spec
  let K : C(I × (Fin m → I), X) := ⟨fun z => F (z.1, ⟨f z.2, hf z.2⟩),
    hFc.comp (continuous_fst.prodMk
      (((map_continuous f.1).comp continuous_snd).subtype_mk _))⟩
  have hK : ∀ s y, y ∈ Cube.boundary (Fin m) → K (s, y) = x₀ := fun s y hy =>
    hbase s _ ((hsection ⟨f y, hf y⟩).trans (f.2 y hy))
  refine ⟨⟨⟨fun y => K (1, y), K.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun y hy => hK 1 y hy⟩,
    ⟨⟨⟨K, fun y => ?_, fun y => rfl⟩, fun s y hy => (hK s y hy).trans (f.2 y hy).symm⟩⟩,
    fun y => ⟨_, hsection ⟨f y, hf y⟩, rfl⟩⟩
  exact (h₀ _).trans (hsection ⟨f y, hf y⟩)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : ThomDatum ι) (L : ℕ) {q : ℕ}

namespace ThomDatum

/-- The classes over the stage `L` whose frames have the first `j` new coordinates zero. -/
def stageSet (j q : ℕ) : Set (D.ThomSpace q) :=
  Quotient.mk _ '' {a : D.Point q | a.1.2.2 = ∞ ∨ (∃ x : JoinStage D.K L, a.1.1 = x.toUniversal) ∧
    ∀ (i : ι) (k : Fin q), (k : ℕ) < j → a.1.2.1.1 i (Sum.inr k) = 0}

theorem suspendLoop_mem_stageSet {j m : ℕ}
    {f : Ω^ (Fin m) (D.madsenTillmann.space q) (D.madsenTillmann.base q)}
    (hf : ∀ y, f y ∈ D.stageSet L j q) (y : Fin (m + 1) → I) :
    D.madsenTillmann.suspendLoop f y ∈ D.stageSet L (j + 1) (q + 1) := by
  obtain ⟨a, ha, e⟩ := hf (Fin.tail y)
  refine ⟨D.suspendPoint (y 0, a), ?_, (congrArg (fun c => D.suspendClass (y 0, c)) e :)⟩
  refine ha.imp (fun h => D.suspendPoint_infty (Or.inr (Or.inr h))) fun ⟨hx, hz⟩ => ⟨hx, ?_⟩
  intro i k hk
  induction k using Fin.cases with
  | zero => simp [suspendPoint, Frame.raise]
  | succ k => simpa [suspendPoint, Frame.raise] using hz i k (by simpa using hk)

theorem suspendIter_mem_stageSet {k : ℤ} (a : D.madsenTillmann.Representative k)
    (ha : ∀ y, a.loop y ∈ D.stageSet L 0 a.index) :
    ∀ (j : ℕ) (y : Fin (a.suspendIter j).dim → I),
      (a.suspendIter j).loop y ∈ D.stageSet L j (a.suspendIter j).index
  | 0, y => ha y
  | j + 1, y => D.suspendLoop_mem_stageSet L (suspendIter_mem_stageSet a ha j) y

/-- Classes of the suspension spectrum of a stage as classes of the spectrum of the datum. -/
def stageHom (K : ℤ) :
    (suspensionSpectrum (D.StageThom L) (D.stageBase L)).StableHomotopyGroup K →+
      D.madsenTillmann.StableHomotopyGroup (K - ((L * Fintype.card ι : ℕ) : ℤ)) :=
  AddMonoidHom.mk' (fun c => D.madsenTillmann.ofShift (L * Fintype.card ι) K
      (Spectrum.stableHomotopyMap (D.stageMap L) K c))
    fun a b => by rw [Spectrum.stableHomotopyMap_add, Spectrum.ofShift_add]

variable {Q : ℕ}

/-- The coordinates of a stage as the first auxiliary coordinates of a level. -/
def freshCoord (h : Fintype.card (Fin (L + 1) × ι) ≤ Q) : Fin (L + 1) × ι ↪ ι ⊕ Fin Q :=
  (Fintype.equivFin _).toEmbedding.trans ((Fin.castLEEmb h).trans Function.Embedding.inr)

/-- The points over a stage with a frame that avoids given coordinates. -/
abbrev TurnPoint (κ : Fin (L + 1) × ι ↪ ι ⊕ Fin Q) :=
  {p : JoinStage D.K L × Frame ι Q × OnePoint (Ambient ι Q) //
    (∀ w : Ambient ι Q, p.2.2 = (w : OnePoint (Ambient ι Q)) → ∀ i, ∑ k, p.2.1.1 i k * w k = 0) ∧
      ∀ i c, p.2.1.1 i (κ c) = 0}

variable (κ κ' : Fin (L + 1) × ι ↪ ι ⊕ Fin Q)

instance : CompactSpace (D.TurnPoint L κ) := by
  refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
  refine IsClosed.inter (isClosed_orthogonal.preimage continuous_snd) ?_
  change IsClosed {p : JoinStage D.K L × Frame ι Q × OnePoint (Ambient ι Q) |
    ∀ i c, p.2.1.1 i (κ c) = 0}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun c => isClosed_eq
    ((Frame.continuous_coord i (κ c)).comp (continuous_fst.comp continuous_snd)) continuous_const

/-- The matrix of the rows of a frame. -/
abbrev frameMatrix (f : Frame ι Q) : Matrix ι (ι ⊕ Fin Q) ℝ := Matrix.of f.1

/-- The two rotations, from a frame to the fresh coordinates and from these to the stage. -/
def turnMatrix (s : ℝ) (x : JoinStage D.K L) (f : Frame ι Q) :
    Matrix (ι ⊕ Fin Q) (ι ⊕ Fin Q) ℝ :=
  frameTurn (Real.cos s) (Real.sin s) (frameMatrix (D.placeFrame L κ x))
      (frameMatrix (D.placeFrame L κ' x)) *
    frameTurn (Real.cos s) (Real.sin s) (frameMatrix f) (frameMatrix (D.placeFrame L κ x))

theorem frameMatrix_mul_transpose (f : Frame ι Q) : frameMatrix f * (frameMatrix f)ᵀ = 1 :=
  Matrix.ext fun i j => (f.2 i j).trans (Matrix.one_apply).symm

theorem frameMatrix_smul (A : Matrix.orthogonalGroup ι ℝ) (f : Frame ι Q) :
    frameMatrix (A • f) = (A : Matrix ι ι ℝ) * frameMatrix f :=
  Matrix.ext fun i k => by
    simp [Frame.smul_coe, Matrix.mul_apply, Finset.sum_apply]

theorem turnMatrix_smul (s : ℝ) (g : D.K) (x : JoinStage D.K L) (f : Frame ι Q) :
    D.turnMatrix L κ κ' s (g • x) (D.ρ g • f) = D.turnMatrix L κ κ' s x f := by
  have hg := (Matrix.mem_orthogonalGroup_iff' ι ℝ).1 (D.ρ g).2
  simp only [turnMatrix, placeFrame_smul, frameMatrix_smul]
  rw [frameTurn_mul _ _ hg, frameTurn_mul _ _ hg]

variable (hκ : ∀ c c', κ c ≠ κ' c')

include hκ in
/-- Frames placed in disjoint coordinates are orthogonal. -/
theorem frameMatrix_place_mul (x : JoinStage D.K L) :
    frameMatrix (D.placeFrame L κ x) * (frameMatrix (D.placeFrame L κ' x))ᵀ = 0 :=
  Matrix.ext fun i j => Finset.sum_eq_zero fun k _ => by
    by_cases h : ∃ c, κ c = k
    · obtain ⟨c, rfl⟩ := h
      simp [placeFrame, Function.extend_apply' _ _ (κ c) fun ⟨c', hc⟩ => hκ c c' hc.symm]
    · simp [placeFrame, Function.extend_apply' _ _ k h]

/-- A frame that avoids the coordinates is orthogonal to a frame placed in them. -/
theorem frameMatrix_mul_place (a : D.TurnPoint L κ) :
    frameMatrix a.1.2.1 * (frameMatrix (D.placeFrame L κ a.1.1))ᵀ = 0 :=
  Matrix.ext fun i j => Finset.sum_eq_zero fun k _ => by
    by_cases h : ∃ c, κ c = k
    · obtain ⟨c, rfl⟩ := h
      simp [a.2.2 i c]
    · simp [placeFrame, Function.extend_apply' _ _ k h]

include hκ in
theorem turnMatrix_orthogonal (s : ℝ) (a : D.TurnPoint L κ) :
    (D.turnMatrix L κ κ' s a.1.1 a.1.2.1)ᵀ * D.turnMatrix L κ κ' s a.1.1 a.1.2.1 = 1 := by
  have h₂ := transpose_frameTurn_mul (frameMatrix_mul_transpose (D.placeFrame L κ a.1.1))
    (frameMatrix_mul_transpose (D.placeFrame L κ' a.1.1))
    (D.frameMatrix_place_mul L κ κ' hκ _) (Real.cos_sq_add_sin_sq s)
  rw [turnMatrix, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (frameTurn _ _ (frameMatrix (D.placeFrame L κ a.1.1)) _)ᵀ, h₂,
    Matrix.one_mul]
  exact transpose_frameTurn_mul (frameMatrix_mul_transpose _) (frameMatrix_mul_transpose _)
    (D.frameMatrix_mul_place L κ a) (Real.cos_sq_add_sin_sq s)

include hκ in
/-- After a quarter turn the frame is that of the stage. -/
theorem frameMatrix_mul_turnMatrix (a : D.TurnPoint L κ) :
    frameMatrix a.1.2.1 * (D.turnMatrix L κ κ' (Real.pi / 2) a.1.1 a.1.2.1)ᵀ =
      frameMatrix (D.placeFrame L κ' a.1.1) := by
  simp only [turnMatrix, transpose_mul, Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [← Matrix.mul_assoc, mul_transpose_frameTurn (frameMatrix_mul_transpose _)
    (D.frameMatrix_mul_place L κ a), zero_smul, zero_add, one_smul,
    mul_transpose_frameTurn (frameMatrix_mul_transpose _) (D.frameMatrix_place_mul L κ κ' hκ _),
    zero_smul, zero_add, one_smul]

/-- A point over the stage, its frame and vector rotated. -/
def turnPoint (p : I × D.TurnPoint L κ) : D.Point Q :=
  let M := D.turnMatrix L κ κ' (Real.pi / 2 * p.1) p.2.1.1 p.2.1.2.1
  ⟨(p.2.1.1.toUniversal,
      ⟨fun i => (frameMatrix p.2.1.2.1 * Mᵀ) i, fun i j => by
        have e : frameMatrix p.2.1.2.1 * Mᵀ * (frameMatrix p.2.1.2.1 * Mᵀ)ᵀ = 1 := by
          rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ,
            D.turnMatrix_orthogonal L κ κ' hκ, Matrix.one_mul, frameMatrix_mul_transpose]
        exact (congrFun (congrFun e i) j).trans Matrix.one_apply⟩,
      OnePoint.map (M *ᵥ ·) p.2.1.2.2), fun w hw i => by
    induction hv : p.2.1.2.2 using OnePoint.rec with
    | infty => simp [hv] at hw
    | coe v =>
      simp only [hv, OnePoint.map_some, OnePoint.coe_eq_coe] at hw
      subst hw
      change ((frameMatrix p.2.1.2.1 * Mᵀ) *ᵥ (M *ᵥ v)) i = 0
      rw [mulVec_mulVec, Matrix.mul_assoc, D.turnMatrix_orthogonal L κ κ' hκ, Matrix.mul_one]
      exact p.2.2.1 v hv i⟩

theorem continuous_turnPoint : Continuous (D.turnPoint L κ κ' hκ) := by
  have hf : Continuous fun p : I × D.TurnPoint L κ => frameMatrix p.2.1.2.1 :=
    continuous_pi fun i => continuous_pi fun k => (Frame.continuous_coord i k).comp
      (continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
  have hp : ∀ κ₀ : Fin (L + 1) × ι ↪ ι ⊕ Fin Q, Continuous fun p : I × D.TurnPoint L κ =>
      frameMatrix (D.placeFrame L κ₀ p.2.1.1) := fun κ₀ =>
    continuous_pi fun i => continuous_pi fun k => (Frame.continuous_coord i k).comp
      ((D.continuous_placeFrame L κ₀).comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
  have hM : Continuous fun p : I × D.TurnPoint L κ =>
      D.turnMatrix L κ κ' (Real.pi / 2 * p.1) p.2.1.1 p.2.1.2.1 := by
    have h1 := hp κ
    have h2 := hp κ'
    unfold turnMatrix frameTurn
    fun_prop
  refine Continuous.subtype_mk (Continuous.prodMk (JoinStage.continuous_toUniversal.comp
    (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
    (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_)) _
  · exact hf.matrix_mul hM.matrix_transpose
  · have horth := fun p : I × D.TurnPoint L κ =>
      D.turnMatrix_orthogonal L κ κ' hκ (Real.pi / 2 * p.1) p.2
    generalize hMdef : (fun p : I × D.TurnPoint L κ =>
      D.turnMatrix L κ κ' (Real.pi / 2 * p.1) p.2.1.1 p.2.1.2.1) = M at hM
    replace horth : ∀ p, (M p)ᵀ * M p = 1 := fun p => hMdef ▸ horth p
    have hv : Continuous fun p : I × D.TurnPoint L κ => p.2.1.2.2 :=
      continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
    have hc : Continuous fun z : (I × D.TurnPoint L κ) × OnePoint (Ambient ι Q) =>
        OnePoint.map (M z.1 *ᵥ ·) z.2 :=
      continuous_onePointMap_of_dotProduct (F := fun p (v : Ambient ι Q) => M p *ᵥ v)
        (show Continuous fun z : (I × D.TurnPoint L κ) × Ambient ι Q => M z.1 *ᵥ z.2 from
          (hM.comp continuous_fst).matrix_mulVec continuous_snd) fun p v => by
            rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, horth, one_mulVec]
    have hpair : Continuous fun p : I × D.TurnPoint L κ => (p, p.2.1.2.2) :=
      continuous_id.prodMk hv
    have h : Continuous fun p : I × D.TurnPoint L κ => OnePoint.map (M p *ᵥ ·) p.2.1.2.2 :=
      hc.comp hpair
    rw [← hMdef] at h
    exact h

include hκ in
/-- A loop over the stage whose frames avoid the coordinates is homotopic to one with the frame of
the stage. -/
theorem exists_homotopic_placeFrame {m : ℕ}
    (f : Ω^ (Fin m) (D.madsenTillmann.space Q) (D.madsenTillmann.base Q))
    (hf : ∀ y, ∃ a : D.Point Q, Quotient.mk _ a = f y ∧ (a.1.2.2 = ∞ ∨
      (∃ x : JoinStage D.K L, a.1.1 = x.toUniversal) ∧ ∀ i c, a.1.2.1.1 i (κ c) = 0)) :
    ∃ g : Ω^ (Fin m) (D.madsenTillmann.space Q) (D.madsenTillmann.base Q),
      GenLoop.Homotopic f g ∧ ∀ y, ∃ (x : JoinStage D.K L) (a : D.Point Q),
        Quotient.mk _ a = g y ∧ a.1.1 = x.toUniversal ∧ a.1.2.1 = D.placeFrame L κ' x := by
  let π : C(D.TurnPoint L κ, D.ThomSpace Q) :=
    ⟨fun a => Quotient.mk _ ⟨(a.1.1.toUniversal, a.1.2), a.2.1⟩,
      continuous_quotient_mk'.comp (Continuous.subtype_mk ((JoinStage.continuous_toUniversal.comp
        (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)) _)⟩
  let H : C(I × D.TurnPoint L κ, D.ThomSpace Q) :=
    ⟨fun p => Quotient.mk _ (D.turnPoint L κ κ' hκ p),
      continuous_quotient_mk'.comp (D.continuous_turnPoint L κ κ' hκ)⟩
  have hinf : ∀ (s : I) (a : D.TurnPoint L κ), a.1.2.2 = ∞ →
      H (s, a) = D.basePoint Q := fun s a h => Quotient.sound (Or.inl ⟨by simp [turnPoint, h], rfl⟩)
  refine Exists.imp (fun g hg => ⟨hg.1, fun y => ?_⟩) (exists_homotopic_of_family
    (x₀ := D.basePoint Q) π H (fun a => ?_) (fun s a b h => ?_) (fun s a h => ?_) f fun y => ?_)
  · obtain ⟨a, -, ha⟩ := hg.2 y
    refine ⟨a.1.1, D.turnPoint L κ κ' hκ (1, a), ha.symm, rfl,
      Subtype.ext (funext fun i => ?_)⟩
    change (frameMatrix a.1.2.1 * (D.turnMatrix L κ κ' (Real.pi / 2 * ((1 : I) : ℝ))
      a.1.1 a.1.2.1)ᵀ) i = _
    rw [Set.Icc.coe_one, mul_one, D.frameMatrix_mul_turnMatrix L κ κ' hκ]
    rfl
  · have e : D.turnMatrix L κ κ' (Real.pi / 2 * ((0 : I) : ℝ)) a.1.1 a.1.2.1 = 1 := by
      simp [turnMatrix, frameTurn_one_zero]
    refine congrArg (Quotient.mk _) (Subtype.ext (Prod.ext rfl (Prod.ext (Subtype.ext ?_) ?_)))
    · funext i
      change (frameMatrix a.1.2.1 * (D.turnMatrix L κ κ' (Real.pi / 2 * ((0 : I) : ℝ))
        a.1.1 a.1.2.1)ᵀ) i = _
      rw [e, transpose_one, Matrix.mul_one]
      rfl
    · change OnePoint.map (D.turnMatrix L κ κ' (Real.pi / 2 * ((0 : I) : ℝ)) a.1.1 a.1.2.1 *ᵥ ·)
        a.1.2.2 = a.1.2.2
      rw [e]
      induction a.1.2.2 using OnePoint.rec <;> simp
  · rcases Quotient.exact (s := D.thomSetoid Q) h with ⟨ha, hb⟩ | ⟨g, hg, e⟩
    · exact (hinf s a ha).trans (hinf s b hb).symm
    · have e₁ : g • a.1.1 = b.1.1 := D.toUniversal_injective L
        ((JoinStage.toUniversal_smul g a.1.1).trans (congrArg (fun c : D.Point Q => c.1.1) e))
      have e₂ : D.ρ g • a.1.2.1 = b.1.2.1 := congrArg (fun c : D.Point Q => c.1.2.1) e
      have e₃ : a.1.2.2 = b.1.2.2 := congrArg (fun c : D.Point Q => c.1.2.2) e
      have eM : D.turnMatrix L κ κ' (Real.pi / 2 * s) b.1.1 b.1.2.1 =
          D.turnMatrix L κ κ' (Real.pi / 2 * s) a.1.1 a.1.2.1 := by
        rw [← e₁, ← e₂, turnMatrix_smul]
      refine Quotient.sound (Or.inr ⟨g, hg, Subtype.ext (Prod.ext
        ((JoinStage.toUniversal_smul g a.1.1).symm.trans (congrArg _ e₁))
        (Prod.ext (Subtype.ext (funext fun i => ?_)) ?_))⟩)
      · have := frameMatrix_smul (D.ρ g) (D.turnPoint L κ κ' hκ (s, a)).1.2.1
        refine (congrFun this i).trans ?_
        change ((D.ρ g : Matrix ι ι ℝ) * (frameMatrix a.1.2.1 *
          (D.turnMatrix L κ κ' (Real.pi / 2 * s) a.1.1 a.1.2.1)ᵀ)) i =
          (frameMatrix b.1.2.1 * (D.turnMatrix L κ κ' (Real.pi / 2 * s) b.1.1 b.1.2.1)ᵀ) i
        rw [eM, ← e₂, frameMatrix_smul, Matrix.mul_assoc]
      · change OnePoint.map _ a.1.2.2 = OnePoint.map _ b.1.2.2
        rw [eM, e₃]
  · refine hinf s a ?_
    rcases Quotient.exact (s := D.thomSetoid Q) h with ⟨ha, -⟩ | ⟨g, -, e⟩
    · exact ha
    · exact congrArg (fun c : D.Point Q => c.1.2.2) e
  · obtain ⟨a, ha, ha'⟩ := hf y
    rcases ha' with ha' | ⟨⟨x, hx⟩, hz⟩
    · let x : JoinStage D.K L := JoinStage.point
      refine ⟨⟨(x, D.placeFrame L κ' x, ∞), fun w hw => absurd hw.symm (coe_ne_infty w),
        fun i c => Function.extend_apply' _ _ _ fun ⟨c', hc⟩ => hκ c c' hc.symm⟩, ?_⟩
      exact (Quotient.sound (s := D.thomSetoid Q) (Or.inl ⟨rfl, ha'⟩)).trans ha
    · refine ⟨⟨(x, a.1.2), a.2, hz⟩, Eq.trans ?_ ha⟩
      refine congrArg (Quotient.mk (D.thomSetoid Q)) (Subtype.ext ?_)
      exact Prod.ext hx.symm rfl

/-- The class of a loop over the stage comes from the stage. -/
theorem mk_mem_range_stageHom (K : ℤ) {n m : ℕ}
    (h : (m : ℤ) = n + (K - ((L * Fintype.card ι : ℕ) : ℤ)))
    (f : Ω^ (Fin m) (D.madsenTillmann.space n) (D.madsenTillmann.base n))
    (hf : ∀ y, f y ∈ D.stageSet L 0 n) :
    Spectrum.StableHomotopyGroup.mk ⟨n, m, h, f⟩ ∈ (D.stageHom L K).range := by
  let a : D.madsenTillmann.Representative (K - ((L * Fintype.card ι : ℕ) : ℤ)) := ⟨n, m, h, f⟩
  let B := Fintype.card (Fin (L + 1) × ι)
  have e := Spectrum.StableHomotopyGroup.mk_suspendIter (L * Fintype.card ι + B) a
  have hidx := Spectrum.Representative.index_suspendIter (L * Fintype.card ι + B) a
  have hb := D.suspendIter_mem_stageSet L a hf (L * Fintype.card ι + B)
  rw [← e]
  generalize a.suspendIter (L * Fintype.card ι + B) = b at hidx hb
  obtain ⟨n', m', h', f'⟩ := b
  obtain rfl : n' = L * Fintype.card ι + (n + B) := by
    change n' = n + _ at hidx
    omega
  let κ := freshCoord L (ι := ι) (Q := L * Fintype.card ι + (n + B)) (by omega)
  let κ' := stageRaised ι L (n + B)
  have hκ : ∀ c c', κ c ≠ κ' c' := fun c c' hc => by
    have h₁ := le_of_stageRaised_eq_inr L (ι := ι) (c := c') hc.symm
    have h₂ : ((Fintype.equivFin _ c : Fin B) : ℕ) < B := Fin.isLt _
    simp only [Fin.coe_castLEEmb, Fin.val_castLE] at h₁
    omega
  obtain ⟨g, hg, hgy⟩ := D.exists_homotopic_placeFrame L κ κ' hκ f' fun y => by
    obtain ⟨p, hp, hp'⟩ := hb y
    exact ⟨p, hp', hp.imp id fun hh => ⟨hh.1, fun i c => hh.2 i _
      ((Fin.isLt (Fintype.equivFin _ c)).trans_le (Nat.le_add_left _ _))⟩⟩
  have : CompactSpace (D.StageThom L) := Quotient.compactSpace
  let Θ : C(SuspensionSpace (D.StageThom L) (D.stageBase L) (n + B),
      D.ThomSpace (L * Fintype.card ι + (n + B))) := (D.stageMap L).app (n + B)
  have : CompactSpace (SuspensionSpace (D.StageThom L) (D.stageBase L) (n + B)) :=
    Quot.compactSpace
  have hΘ : IsClosedEmbedding
      (Θ : SuspensionSpace (D.StageThom L) (D.stageBase L) (n + B) →
        D.ThomSpace (L * Fintype.card ι + (n + B))) :=
    (map_continuous Θ).isClosedEmbedding (D.stageMap_injective L _)
  have hlift : ∀ y, ∃ c : SuspensionSpace (D.StageThom L) (D.stageBase L) (n + B),
      Θ c = g y := fun y => by
    obtain ⟨x, p, hp, hx, hF⟩ := hgy y
    obtain ⟨t, z, hz⟩ := D.mem_range_stageMap L x p hx hF
    exact ⟨Quot.mk _ (t, z), hz.trans hp⟩
  choose G hG using hlift
  let l : Ω^ (Fin m') ((suspensionSpectrum (D.StageThom L) (D.stageBase L)).space (n + B))
      ((suspensionSpectrum (D.StageThom L) (D.stageBase L)).base (n + B)) :=
    ⟨⟨G, hΘ.isInducing.continuous_iff.2 ((map_continuous g.1).congr fun y => (hG y).symm)⟩,
      fun y hy => hΘ.injective ((hG y).trans ((g.2 y hy).trans
        ((D.stageMap L).map_base (n + B)).symm))⟩
  refine ⟨Spectrum.StableHomotopyGroup.mk ⟨n + B, m', by push_cast at h'; omega, l⟩, ?_⟩
  refine Eq.trans ?_ (Quot.sound (Spectrum.Step.homotopic h' hg)).symm
  exact congrArg (fun r => Spectrum.StableHomotopyGroup.mk
    (⟨L * Fintype.card ι + (n + B), m', h', r⟩ : D.madsenTillmann.Representative _))
      (GenLoop.ext _ _ hG)

end ThomDatum

end StableHomotopy

end Canon

end
