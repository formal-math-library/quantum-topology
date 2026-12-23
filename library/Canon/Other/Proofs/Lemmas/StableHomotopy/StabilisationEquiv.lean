import Canon.Other.Proofs.Lemmas.StableHomotopy.AuxiliaryCoordinates
import Canon.Other.Proofs.Lemmas.StableHomotopy.ContractionEquiv
import Canon.Other.Proofs.Lemmas.StableHomotopy.QuarterTurn

/-!
# Adding a coordinate that the group fixes is a stable equivalence

If a map of data adds one coordinate and a contraction of that coordinate with a section undoes it
on groups, then followed by the contraction the map adds a last auxiliary coordinate. Up to a
permutation of the auxiliary coordinates this is the suspension.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory OnePoint Topology Matrix
open scoped unitInterval Topology
open Topology.Homotopy

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {D : ThomDatum ι} {D' : ThomDatum ι'}

/-- The coordinate that each auxiliary coordinate comes from when the first becomes the last. -/
def stepCycle (q : ℕ) : Fin (1 + q) ≃ Fin (q + 1) :=
  (finCongr (Nat.add_comm 1 q)).trans (finRotate (q + 1))

theorem stepCycle_of_lt {q : ℕ} (k : Fin (1 + q)) (h : (k : ℕ) < q) :
    stepCycle q k = (⟨k, h⟩ : Fin q).succ := by
  refine Fin.ext ?_
  simp only [stepCycle, Equiv.trans_apply, finCongr_apply, Fin.val_succ]
  exact coe_finRotate_of_ne_last fun e => absurd (congrArg Fin.val e) (by simp; omega)

theorem stepCycle_of_not_lt {q : ℕ} (k : Fin (1 + q)) (h : ¬(k : ℕ) < q) :
    stepCycle q k = 0 := by
  have : Fin.cast (Nat.add_comm 1 q) k = Fin.last q :=
    Fin.ext (show (k : ℕ) = q by omega)
  simp [stepCycle, this]

/-- The matrix moving the first auxiliary coordinate to the last place. -/
def cycleMatrix (q : ℕ) : Matrix (Fin (1 + q)) (Fin (q + 1)) ℝ :=
  (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).submatrix (stepCycle q) id

theorem transpose_cycleMatrix_mul (q : ℕ) : (cycleMatrix q)ᵀ * cycleMatrix q = 1 := by
  rw [cycleMatrix, Matrix.transpose_submatrix, Matrix.transpose_one,
    Matrix.submatrix_mul_equiv _ _ _ (stepCycle q) _, Matrix.one_mul, Matrix.submatrix_id_id]

theorem cycleMatrix_mul_transpose (q : ℕ) : cycleMatrix q * (cycleMatrix q)ᵀ = 1 := by
  rw [cycleMatrix, Matrix.transpose_submatrix, Matrix.transpose_one,
    ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul,
    Matrix.submatrix_one_equiv]

theorem transpose_transpose_cycleMatrix_mul (q : ℕ) :
    ((cycleMatrix q)ᵀ)ᵀ * (cycleMatrix q)ᵀ = 1 := by
  rw [Matrix.transpose_transpose, cycleMatrix_mul_transpose]

theorem cycleMatrix_mulVec (q : ℕ) (w : Fin (q + 1) → ℝ) :
    cycleMatrix q *ᵥ w = w ∘ stepCycle q := by
  ext k
  simp [cycleMatrix, Matrix.mulVec, dotProduct, Matrix.one_apply]

namespace ThomDatum.Map

variable (F : D'.Map D) (C : D.Contraction D') (hc : ∀ i, C.coord i = F.coord i)
  (hh : ∀ g, C.hom (F.hom g) = g)

include hc

theorem pushVector_ambientFun {q : ℕ} (f : Frame ι' q) (τ : ℝ) (w : Ambient ι' q)
    (k : ι' ⊕ Fin (1 + q)) :
    pushVector F.coord w (C.ambientFun q k) +
        τ * (Frame.complete F.coord f).1 C.special (C.ambientFun q k) =
      auxVector (cycleMatrix q) ((splitFirst q).symm (τ, w)) k := by
  have hs : ¬∃ i, F.coord i = C.special := fun ⟨i, hi⟩ => C.coord_ne i ((hc i).trans hi)
  rcases k with i | j
  · simp [auxVector, splitFirst, Frame.complete, Function.extend_apply' _ _ _ hs, pushVector,
      Contraction.ambientFun, hc, F.coord.injective.extend_apply]
    exact fun e => absurd ⟨i, e.symm⟩ hs
  · by_cases hj : (j : ℕ) < q
    · simp [auxVector, splitFirst, cycleMatrix_mulVec, stepCycle_of_lt j hj, Frame.complete,
        Function.extend_apply' _ _ _ hs, pushVector, Contraction.ambientFun, hj, - Fin.succ_mk]
    · simp [auxVector, splitFirst, cycleMatrix_mulVec, stepCycle_of_not_lt j hj, Frame.complete,
        Function.extend_apply' _ _ _ hs, pushVector, Contraction.ambientFun, hj]

include hh

/-- After the contraction the map is the suspension with the new coordinate moved last. -/
theorem contraction_pointClass {q : ℕ} (t : I) (x : D'.ThomSpace q) :
    C.pointClass (F.pointClass x, t) =
      D'.auxClass (cycleMatrix q) (transpose_cycleMatrix_mul q) (D'.suspendClass (t, x)) := by
  induction x using Quotient.inductionOn with
  | _ a =>
    refine congrArg (Quotient.mk _) (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · refine (UniversalSpace.map_map F.hom C.hom a.1.1).trans (Subtype.ext (funext fun l => ?_))
      change Cone.map (C.hom ∘ F.hom) (a.1.1.1 l) = a.1.1.1 l
      induction a.1.1.1 l using Quotient.inductionOn with
      | _ b => exact congrArg (Quotient.mk _) (Prod.ext rfl (hh b.2))
    · refine Subtype.ext (funext fun i => funext fun k => ?_)
      change (Frame.complete F.coord a.1.2.1).1 (C.coord i) (C.ambientFun q k) =
        auxVector (cycleMatrix q) ((splitFirst q).symm (0, a.1.2.1.1 i)) k
      rw [← F.pushVector_ambientFun C hc a.1.2.1 0]
      simp [Frame.complete, hc, F.coord.injective.extend_apply]
    · change C.loopVector (Contraction.source (F.point a, t)) =
        OnePoint.map (auxVector (cycleMatrix q)) (suspendVector q (t, a.1.2.2))
      by_cases h : ∃ τ v, intervalChart τ = t ∧ a.1.2.2 = ((v : Ambient ι' q) : OnePoint _)
      · obtain ⟨τ, v, rfl, hv⟩ := h
        have hl : (F.point a).1.2.2 = (pushVector F.coord v : OnePoint _) := by
          simp [ThomDatum.Map.point, hv]
        let z : Contraction.Chart ι q :=
          ⟨(τ, Frame.complete F.coord a.1.2.1, pushVector F.coord v), (F.point a).2 _ hl⟩
        have hz : Contraction.chart z = Contraction.source (F.point a, intervalChart τ) :=
          Subtype.ext (Prod.ext rfl (Prod.ext rfl hl.symm))
        rw [← hz, C.loopVector_chart, hv,
          show (intervalChart τ, (v : OnePoint (Ambient ι' q))) =
            suspensionChart q ((splitFirst q).symm (τ, v)) by simp [suspensionChart],
          suspendVector, collapseMap, (isOpenEmbedding_suspensionChart _).injective.extend_apply]
        exact congrArg _ (funext fun k => F.pushVector_ambientFun C hc a.1.2.1 τ v k)
      · have hl : C.loopVector (Contraction.source (F.point a, t)) = ∞ := by
          refine C.loopVector_of_notMem ?_
          rintro ⟨x, hx⟩
          induction hv : a.1.2.2 using OnePoint.rec with
          | infty =>
            have e := congrArg (fun s : Contraction.Source ι q => s.1.2.2) hx
            simp [Contraction.chart, Contraction.source, ThomDatum.Map.point, hv] at e
          | coe v =>
            exact h ⟨_, v, congrArg (fun s : Contraction.Source ι q => s.1.1) hx, hv⟩
        have hs : suspendVector q (t, a.1.2.2) = ∞ := by
          unfold suspendVector collapseMap
          refine (Function.extend_apply' _ _ _ ?_).trans rfl
          rintro ⟨w, hw⟩
          exact h ⟨_, _, congrArg Prod.fst hw, (congrArg Prod.snd hw).symm⟩
        rw [hl, hs, OnePoint.map_infty]

omit hh
omit hc

/-- The image of a representative. -/
def mapRep {k : ℤ} (a : D'.madsenTillmann.Representative k) :
    D.madsenTillmann.Representative k :=
  ⟨a.index, a.dim, a.dim_eq, Spectrum.mapLoop F.spectrumMap a.loop⟩

theorem mapRep_suspendIter {k : ℤ} (a : D'.madsenTillmann.Representative k) :
    ∀ i, F.mapRep (a.suspendIter i) = (F.mapRep a).suspendIter i
  | 0 => rfl
  | i + 1 => by
    refine Eq.trans ?_ (congrArg Spectrum.Representative.suspend (mapRep_suspendIter a i))
    show F.mapRep (a.suspendIter i).suspend = _
    generalize a.suspendIter i = b
    obtain ⟨n, m, h, f⟩ := b
    exact congrArg (fun g => (⟨n + 1, m + 1, by push_cast; omega, g⟩ :
      D.madsenTillmann.Representative k)) (show Spectrum.mapLoop F.spectrumMap (D'.madsenTillmann.suspendLoop f) =
        D.madsenTillmann.suspendLoop (Spectrum.mapLoop F.spectrumMap f) from
        GenLoop.ext _ _ fun y => F.spectrumMap.comm n (y 0) (f (Fin.tail y)))

include hc hh

theorem homotopic_suspendLoop {q m : ℕ}
    {f f' : Ω^ (Fin m) (D'.madsenTillmann.space q) (D'.madsenTillmann.base q)}
    (H : GenLoop.Homotopic (Spectrum.mapLoop F.spectrumMap f)
      (Spectrum.mapLoop F.spectrumMap f')) :
    GenLoop.Homotopic (D'.madsenTillmann.suspendLoop f) (D'.madsenTillmann.suspendLoop f') := by
  obtain ⟨H⟩ := H
  have hM := transpose_transpose_cycleMatrix_mul q
  have key : ∀ (t : I) (x : D'.ThomSpace q),
      D'.auxClass _ hM (C.pointClass (F.pointClass x, t)) = D'.suspendClass (t, x) := fun t x => by
    rw [F.contraction_pointClass C hc hh,
      D'.auxClass_auxClass _ _ (by simp : (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)ᵀ * 1 = 1)
        (transpose_cycleMatrix_mul q),
      D'.auxClass_eq_self _ rfl]
  have hcont : Continuous fun p : I × (Fin (m + 1) → I) =>
      D'.auxClass _ hM (C.pointClass (H (p.1, Fin.tail p.2), p.2 0)) := by
    have ht : Continuous fun p : I × (Fin (m + 1) → I) => Fin.tail p.2 :=
      continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd
    exact (map_continuous _).comp (C.continuous_pointClass.comp
      (f := fun p : I × (Fin (m + 1) → I) => (H (p.1, Fin.tail p.2), p.2 0))
      (((map_continuous H).comp (continuous_fst.prodMk ht)).prodMk
        ((continuous_apply 0).comp continuous_snd)))
  refine ⟨⟨⟨⟨_, hcont⟩, fun y => ?_, fun y => ?_⟩, fun r y hy => ?_⟩⟩
  · exact (congrArg (fun z => D'.auxClass _ hM (C.pointClass (z, y 0)))
      (H.apply_zero (Fin.tail y))).trans (key _ _)
  · exact (congrArg (fun z => D'.auxClass _ hM (C.pointClass (z, y 0)))
      (H.apply_one (Fin.tail y))).trans (key _ _)
  · refine Eq.trans ?_ (key (y 0) (f (Fin.tail y)))
    obtain ⟨i, hi⟩ := hy
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact (congrArg (D'.auxClass _ hM) (C.pointClass_eq_base (H (r, Fin.tail y), y 0) hi)).trans
        (congrArg (D'.auxClass _ hM) (C.pointClass_eq_base (_, y 0) hi)).symm
    · exact congrArg (fun z => D'.auxClass _ hM (C.pointClass (z, y 0))) (H.eq_fst r ⟨j, hi⟩)

/-- Every loop one stage up comes from a suspension with the new coordinate moved last. -/
theorem exists_homotopic_contractLoop {n m : ℕ}
    (g : Ω^ (Fin m) (D'.madsenTillmann.space (1 + n)) (D'.madsenTillmann.base (1 + n))) :
    ∃ a : Ω^ (Fin m) (D'.madsenTillmann.space (n + 1)) (D'.madsenTillmann.base (n + 1)),
      GenLoop.Homotopic (C.contractLoop (Spectrum.mapLoop F.spectrumMap a))
        (D'.madsenTillmann.suspendLoop g) := by
  obtain ⟨g', hg⟩ := exists_homotopic_permLoop_suspendLoop g
  let last : Fin (1 + n + 1) := Fin.last (1 + n)
  have hne : (0 : Fin (1 + n + 1)) ≠ last := fun e => by
    have := congrArg Fin.val e
    simp [last] at this
    omega
  let turn : I → Matrix (Fin (1 + n + 1)) (Fin (1 + n + 1)) ℝ :=
    fun s => planeTurn 0 last ((s : ℝ) * (Real.pi / 2))
  have hturn : ∀ s, (turn s)ᵀ * turn s = 1 := fun s =>
    (Matrix.mem_orthogonalGroup_iff' (Fin _) ℝ).1 (planeTurn_mem hne _)
  obtain ⟨A, hAA, hA', hT⟩ := exists_succMatrix_quarterTurn hne (stepCycle (n + 1))
    ((Equiv.symm_apply_eq _).2 (stepCycle_of_not_lt (q := n + 1) last (by simp [last])).symm)
  have hMB : cycleMatrix (n + 1) * succMatrix A = turn 1 := by
    simpa [cycleMatrix, turn] using hT
  let a : Ω^ (Fin m) (D'.madsenTillmann.space (n + 1)) (D'.madsenTillmann.base (n + 1)) :=
    ⟨(D'.auxClass A hAA).comp g'.1, fun y hy =>
      (congrArg (D'.auxClass A hAA) (g'.2 y hy)).trans (D'.auxClass_basePoint A hAA)⟩
  refine ⟨a, GenLoop.Homotopic.trans ?_ hg⟩
  have e1 : ∀ y : Fin (m + 1) → I, C.contractLoop (Spectrum.mapLoop F.spectrumMap a) y =
      D'.auxClass (turn 1) (hturn 1)
        (permLoop (lastFirst m) (D'.madsenTillmann.suspendLoop g') y) := fun y => by
    change C.pointClass (F.pointClass (D'.auxClass A hAA (g' (Fin.init y))), y (Fin.last m)) =
      D'.auxClass (turn 1) (hturn 1) (D'.madsenTillmann.suspendLoop g' (y ∘ lastFirst m))
    rw [comp_lastFirst, Spectrum.suspendLoop_apply, Fin.cons_zero, Fin.tail_cons,
      F.contraction_pointClass C hc hh]
    exact (congrArg (D'.auxClass _ _)
      (D'.suspendClass_auxClass A hAA hA' (y (Fin.last m)) (g' (Fin.init y)))).trans
      (D'.auxClass_auxClass _ _ _ hMB _)
  have hP : Continuous turn := by
    have : Continuous fun θ : ℝ => planeTurn (0 : Fin (1 + n + 1)) last θ := by
      unfold planeTurn
      fun_prop
    exact this.comp (continuous_subtype_val.mul continuous_const)
  let L := permLoop (lastFirst m) (D'.madsenTillmann.suspendLoop g')
  have hcont : Continuous fun p : I × (Fin (m + 1) → I) =>
      D'.auxClass (turn (σ p.1)) (hturn _) (L p.2) :=
    (D'.continuous_auxClass (hP.comp unitInterval.continuous_symm) fun s => hturn (σ s)).comp
      (f := fun p : I × (Fin (m + 1) → I) => (p.1, L p.2))
      (continuous_fst.prodMk ((map_continuous L.1).comp continuous_snd))
  refine ⟨⟨⟨⟨_, hcont⟩, fun y => ?_, fun y => ?_⟩, fun r y hy => ?_⟩⟩
  · refine Eq.trans ?_ (e1 y).symm
    show D'.auxClass (turn (σ 0)) (hturn _) (L y) = D'.auxClass (turn 1) (hturn 1) (L y)
    congr 2; simp
  · show D'.auxClass (turn (σ 1)) (hturn _) (L y) = L y
    exact D'.auxClass_eq_self _ (by simp [turn, planeTurn_zero]) _
  · refine Eq.trans ?_ (e1 y).symm
    show D'.auxClass (turn (σ r)) (hturn _) (L y) = D'.auxClass (turn 1) (hturn 1) (L y)
    exact ((congrArg _ (L.2 y hy)).trans (D'.auxClass_basePoint _ _)).trans
      ((congrArg _ (L.2 y hy)).trans (D'.auxClass_basePoint _ _)).symm

variable {C} (J : C.Section)

include J

/-- A map that adds one coordinate, undone on groups by a contraction with a section of it, is a
stable equivalence. -/
theorem stableEquivalences_spectrumMap_of_section : stableEquivalences F.spectrumMap := by
  intro k
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · obtain ⟨a⟩ := x
    obtain ⟨b⟩ := y
    obtain ⟨i, j, n, m, hn, f, g, H, ha, hb⟩ := Spectrum.exists_areHomotopic_of_mk_eq
      (show Spectrum.StableHomotopyGroup.mk (F.mapRep a) =
        Spectrum.StableHomotopyGroup.mk (F.mapRep b) from hxy)
    rw [← F.mapRep_suspendIter] at ha hb
    change Spectrum.StableHomotopyGroup.mk a = Spectrum.StableHomotopyGroup.mk b
    rw [← Spectrum.StableHomotopyGroup.mk_suspendIter i a,
      ← Spectrum.StableHomotopyGroup.mk_suspendIter j b]
    generalize a.suspendIter i = A at ha ⊢
    generalize b.suspendIter j = B at hb ⊢
    obtain ⟨nA, mA, hA, fA⟩ := A
    obtain ⟨nB, mB, hB, fB⟩ := B
    obtain ⟨rfl, ha⟩ := Sigma.mk.inj ha
    obtain ⟨rfl, ha⟩ := Sigma.mk.inj (eq_of_heq ha)
    obtain rfl : Spectrum.mapLoop F.spectrumMap fA = f := congrArg PSigma.snd (eq_of_heq ha)
    obtain ⟨rfl, hb⟩ := Sigma.mk.inj hb
    obtain ⟨rfl, hb⟩ := Sigma.mk.inj (eq_of_heq hb)
    obtain rfl : Spectrum.mapLoop F.spectrumMap fB = g := congrArg PSigma.snd (eq_of_heq hb)
    refine (Quot.sound (Spectrum.Step.suspend _)).trans ?_
    refine Eq.trans ?_ (Quot.sound (Spectrum.Step.suspend _)).symm
    exact Quot.sound (Spectrum.Step.homotopic _ (F.homotopic_suspendLoop C hc hh H))
  · obtain ⟨c⟩ := z
    have hd : ((c.dim + 1 : ℕ) : ℤ) = (1 + c.index : ℕ) + (k + 1 - (1 : ℕ)) := by
      have := c.dim_eq; push_cast; omega
    obtain ⟨a, H⟩ := F.exists_homotopic_contractLoop C hc hh (C.contractLoop c.loop)
    refine ⟨Spectrum.StableHomotopyGroup.mk ⟨c.index + 1, c.dim + 1,
      by have := c.dim_eq; push_cast; omega, a⟩, J.injective_contractRep ?_⟩
    refine Eq.trans ?_ (Quot.sound (Spectrum.Step.suspend (C.contractRep c))).symm
    show Spectrum.StableHomotopyGroup.mk ⟨1 + (c.index + 1), c.dim + 1 + 1, _,
      C.contractLoop (Spectrum.mapLoop F.spectrumMap a)⟩ = _
    exact Quot.sound (Spectrum.Step.homotopic _ H)

end ThomDatum.Map

end StableHomotopy

end Canon

end
