import Canon.Other.Proofs.StableHomotopy.HomotopyFibre
import Canon.Other.Proofs.Lemmas.StableHomotopy.NullClass
import Canon.Other.Proofs.Lemmas.StableHomotopy.EqualClasses
import Mathlib.Topology.Algebra.Algebra

/-!
# Exactness at the homotopy fibre

A loop in the homotopy fibre whose projection is null comes from a loop of one dimension more in
the target. Hence the fibre is stably trivial in degree `k` when the source is in degree `k` and
the target is in degree `k + 1`.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace Spectrum

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

variable {E F : Spectrum}

/-- Representatives are eventually null when the stable homotopy group is a point. -/
theorem isEventuallyNull_of_subsingleton {k : ℤ} (h : Subsingleton (E.StableHomotopyGroup k))
    (a : E.Representative k) : IsEventuallyNull a := by
  have := (congrArg isNullClass (h.elim (StableHomotopyGroup.mk a)
    (StableHomotopyGroup.mk ⟨a.index, a.dim, a.dim_eq, GenLoop.const⟩))).mpr ⟨0, .refl _⟩
  exact this

/-- The loop in the homotopy fibre given by a loop of one dimension more in the target. -/
def fibreLoopOfTarget (φ : E ⟶ F) {n m : ℕ} (L : Ω^ (Fin (m + 1)) (F.space n) (F.base n)) :
    Ω^ (Fin m) ((homotopyFibre φ).space n) ((homotopyFibre φ).base n) :=
  ⟨⟨fun y => (⟨(E.base n, ⟨fun s => L (Fin.snoc y s), (map_continuous L.1).comp
      (Continuous.finSnoc continuous_const continuous_id)⟩),
      L.2 _ ⟨Fin.last m, Or.inl (Fin.snoc_last _ _)⟩,
      (L.2 _ ⟨Fin.last m, Or.inr (Fin.snoc_last _ _)⟩).trans (φ.map_base n).symm⟩ : FibreSpace φ n),
    by
      refine (continuous_const.prodMk ?_).subtype_mk _
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact (map_continuous L.1).comp (Continuous.finSnoc continuous_fst continuous_snd)⟩,
    fun y ⟨i, hi⟩ => Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ =>
      L.2 _ ⟨i.castSucc, by rwa [Fin.snoc_castSucc]⟩))⟩

theorem fibreLoopOfTarget_homotopic (φ : E ⟶ F) {n m : ℕ}
    {L L' : Ω^ (Fin (m + 1)) (F.space n) (F.base n)} (h : GenLoop.Homotopic L L') :
    GenLoop.Homotopic (fibreLoopOfTarget φ L) (fibreLoopOfTarget φ L') := by
  obtain ⟨H⟩ := h
  refine ⟨⟨⟨⟨fun q => (⟨(E.base n, ⟨fun s => H (q.1, Fin.snoc q.2 s), (map_continuous H).comp
      (continuous_const.prodMk (Continuous.finSnoc continuous_const continuous_id))⟩),
      (H.eq_fst q.1 ⟨Fin.last m, Or.inl (Fin.snoc_last _ _)⟩).trans
        (L.2 _ ⟨Fin.last m, Or.inl (Fin.snoc_last _ _)⟩),
      ((H.eq_fst q.1 ⟨Fin.last m, Or.inr (Fin.snoc_last _ _)⟩).trans
        (L.2 _ ⟨Fin.last m, Or.inr (Fin.snoc_last _ _)⟩)).trans (φ.map_base n).symm⟩ :
        FibreSpace φ n),
    by
      refine (continuous_const.prodMk ?_).subtype_mk _
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact (map_continuous H).comp ((continuous_fst.comp continuous_fst).prodMk
        (Continuous.finSnoc (continuous_snd.comp continuous_fst) continuous_snd))⟩,
    fun y => ?_, fun y => ?_⟩, fun t y hy => ?_⟩⟩
  · exact Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s => H.apply_zero _))
  · exact Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s => H.apply_one _))
  · obtain ⟨i, hi⟩ := hy
    exact Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s =>
      H.eq_fst t ⟨i.castSucc, by rwa [Fin.snoc_castSucc]⟩))

theorem suspendLoop_fibreLoopOfTarget (φ : E ⟶ F) {n m : ℕ}
    (L : Ω^ (Fin (m + 1)) (F.space n) (F.base n)) :
    (homotopyFibre φ).suspendLoop (fibreLoopOfTarget φ L) =
      fibreLoopOfTarget φ (F.suspendLoop L) := by
  refine GenLoop.ext _ _ fun y => Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun s => ?_))
  · exact E.structureMap_collapse n _ _ (Or.inr (Or.inr rfl))
  · change F.structureMap n (y 0, L (Fin.snoc (Fin.tail y) s)) =
      F.structureMap n ((Fin.snoc y s : Fin (m + 1 + 1) → I) 0,
        L (Fin.tail (Fin.snoc y s : Fin (m + 1 + 1) → I)))
    rw [show (Fin.snoc y s : Fin (m + 1 + 1) → I) 0 = y 0 from
      Fin.snoc_castSucc _ _ (0 : Fin (m + 1))]
    congr 4
    funext i
    cases i using Fin.lastCases with
    | last => rw [Fin.snoc_last, Fin.tail, Fin.succ_last, Fin.snoc_last]
    | cast j => rw [Fin.snoc_castSucc, Fin.tail, Fin.tail, Fin.succ_castSucc, Fin.snoc_castSucc]

theorem fibreLoopOfTarget_const (φ : E ⟶ F) (n m : ℕ) :
    fibreLoopOfTarget φ (GenLoop.const : Ω^ (Fin (m + 1)) (F.space n) (F.base n)) =
      GenLoop.const :=
  GenLoop.ext _ _ fun _ => Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => rfl))

/-- A loop in the fibre with null projection is homotopic to one from the target. -/
theorem exists_homotopic_fibreLoopOfTarget (φ : E ⟶ F) {n m : ℕ}
    (g : Ω^ (Fin m) ((homotopyFibre φ).space n) ((homotopyFibre φ).base n))
    (h : GenLoop.Homotopic (mapLoop (fibreProjection φ) g) GenLoop.const) :
    ∃ L, GenLoop.Homotopic g (fibreLoopOfTarget φ L) := by
  obtain ⟨H⟩ := h
  let G : (Fin m → I) → FibreSpace φ n := fun y => g y
  have hp : Continuous fun y => (G y).1.2 :=
    (continuous_snd.comp continuous_subtype_val).comp g.1.continuous
  let W : (Fin m → I) × ℝ → F.space n := fun q =>
    if q.2 ≤ 1 then (G q.1).1.2 (Set.projIcc 0 1 zero_le_one q.2)
    else φ.app n (H (Set.projIcc 0 1 zero_le_one (q.2 - 1), q.1))
  have hW : Continuous W := by
    refine Continuous.if_le ?_ ?_ continuous_snd continuous_const fun q hq => ?_
    · exact (hp.comp continuous_fst).eval (continuous_projIcc.comp continuous_snd)
    · exact (map_continuous _).comp ((map_continuous H).comp
        ((continuous_projIcc.comp (continuous_snd.sub continuous_const)).prodMk continuous_fst))
    · rw [hq, sub_self, Set.projIcc_right, Set.projIcc_left]
      exact ((G q.1).2.2).trans (congrArg (φ.app n) (H.apply_zero q.1).symm)
  have hW0 : ∀ y, W (y, 0) = F.base n := fun y => by
    simp only [W, zero_le_one, if_true, Set.projIcc_left]
    exact (G y).2.1
  have hWend : ∀ (t : I) y, W (y, (1 + t : ℝ)) = φ.app n (H (t, y)) := fun t y => by
    rcases eq_or_ne (t : ℝ) 0 with h0 | h0
    · rw [show t = 0 from Subtype.ext h0]
      simp only [W, Set.Icc.coe_zero, add_zero, le_refl, if_true, Set.projIcc_right]
      exact ((G y).2.2).trans (congrArg (φ.app n) (H.apply_zero y).symm)
    · have ht : ¬ (1 + (t : ℝ) ≤ 1) := by
        have := t.2.1
        intro h
        exact h0 (by linarith)
      simp only [W, ht, if_false, add_sub_cancel_left, Set.projIcc_val]
  have hWb : ∀ y ∈ Cube.boundary (Fin m), ∀ u, W (y, u) = F.base n := fun y hy u => by
    simp only [W]
    split_ifs
    · rw [show G y = (homotopyFibre φ).base n from g.2 y hy]; rfl
    · rw [H.eq_fst _ hy]
      change φ.app n (G y).1.1 = _
      rw [show G y = (homotopyFibre φ).base n from g.2 y hy]
      exact φ.map_base n
  let P : I × (Fin m → I) → FibreSpace φ n := fun q =>
    ⟨(H q, ⟨fun s => W (q.2, (s : ℝ) * (1 + q.1)), hW.comp
      (continuous_const.prodMk (continuous_subtype_val.mul continuous_const))⟩),
      (congrArg (fun u => W (q.2, u)) (zero_mul _)).trans (hW0 _),
      (congrArg (fun u => W (q.2, u)) (one_mul _)).trans (hWend q.1 q.2)⟩
  have hP : Continuous P := by
    refine ((map_continuous H).prodMk ?_).subtype_mk _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact hW.comp ((continuous_snd.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_snd).mul
        (continuous_const.add (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)))))
  let L : Ω^ (Fin (m + 1)) (F.space n) (F.base n) :=
    ⟨⟨fun z => W (Fin.init z, (z (Fin.last m) : ℝ) * 2), hW.comp
      ((continuous_pi fun i => continuous_apply i.castSucc).prodMk
        ((continuous_subtype_val.comp (continuous_apply _)).mul continuous_const))⟩,
      fun z ⟨i, hi⟩ => by
        change W (Fin.init z, (z (Fin.last m) : ℝ) * 2) = _
        cases i using Fin.lastCases with
        | last =>
          rcases hi with hi | hi <;> rw [hi]
          · simpa using hW0 _
          · rw [show ((1 : I) : ℝ) * 2 = 1 + ((1 : I) : ℝ) by norm_num, hWend, H.apply_one]
            exact φ.map_base n
        | cast j => exact hWb _ ⟨j, hi⟩ _⟩
  refine ⟨L, ⟨⟨⟨⟨P, hP⟩, fun y => ?_, fun y => ?_⟩, fun t y hy => ?_⟩⟩⟩
  · refine Subtype.ext (Prod.ext (H.apply_zero y) (ContinuousMap.ext fun s => ?_))
    change W (y, (s : ℝ) * (1 + ((0 : I) : ℝ))) = (G y).1.2 s
    simp only [W, Set.Icc.coe_zero, add_zero, mul_one, s.2.2, if_true, Set.projIcc_val]
  · refine Subtype.ext (Prod.ext (H.apply_one y) (ContinuousMap.ext fun s => ?_))
    change W (y, (s : ℝ) * (1 + ((1 : I) : ℝ))) =
      W (Fin.init (Fin.snoc y s : Fin (m + 1) → I),
        ((Fin.snoc y s : Fin (m + 1) → I) (Fin.last m) : ℝ) * 2)
    rw [Fin.init_snoc, Fin.snoc_last, Set.Icc.coe_one]
    norm_num
  · refine Subtype.ext (Prod.ext (H.eq_fst t hy) (ContinuousMap.ext fun s => ?_))
    change W (y, _) = (G y).1.2 s
    rw [hWb y hy, show G y = (homotopyFibre φ).base n from g.2 y hy]
    rfl

/-- The representative in the fibre of a representative one degree higher in the target agrees
with suspension. -/
theorem exists_suspendIter_fibreLoopOfTarget (φ : E ⟶ F) {k : ℤ} {n m : ℕ} (h : (m : ℤ) = n + k)
    (L : Ω^ (Fin (m + 1)) (F.space n) (F.base n)) :
    ∀ j, ∃ (n' m' : ℕ) (h' : (m' : ℤ) = n' + k) (L' : Ω^ (Fin (m' + 1)) (F.space n') (F.base n')),
      Representative.suspendIter j
          (⟨n, m, h, fibreLoopOfTarget φ L⟩ : (homotopyFibre φ).Representative k) =
        ⟨n', m', h', fibreLoopOfTarget φ L'⟩ ∧
      Representative.suspendIter j
          (⟨n, m + 1, by push_cast; omega, L⟩ : F.Representative (k + 1)) =
        ⟨n', m' + 1, by push_cast; omega, L'⟩
  | 0 => ⟨n, m, h, L, rfl, rfl⟩
  | j + 1 => by
      obtain ⟨n', m', h', L', e, e'⟩ := exists_suspendIter_fibreLoopOfTarget φ h L j
      refine ⟨n' + 1, m' + 1, by push_cast; omega, F.suspendLoop L', ?_,
        congrArg Representative.suspend e'⟩
      refine (congrArg Representative.suspend e).trans ?_
      exact congrArg (fun g => (⟨n' + 1, m' + 1, by push_cast; omega, g⟩ :
        (homotopyFibre φ).Representative k)) (suspendLoop_fibreLoopOfTarget φ L')

/-- A class of the fibre with null projection is null when the target is trivial one degree up. -/
theorem isEventuallyNull_of_projection (φ : E ⟶ F) {k : ℤ}
    (hF : Subsingleton (F.StableHomotopyGroup (k + 1))) (a : (homotopyFibre φ).Representative k)
    (ha : IsEventuallyNull (a.map (fibreProjection φ))) : IsEventuallyNull a := by
  obtain ⟨j, hj⟩ := ha
  rw [← Representative.map_suspendIter] at hj
  obtain ⟨j', hj'⟩ : IsEventuallyNull (a.suspendIter j) := by
    generalize a.suspendIter j = b at hj ⊢
    obtain ⟨n, m, h, g⟩ := b
    obtain ⟨L, hL⟩ := exists_homotopic_fibreLoopOfTarget φ g hj
    obtain ⟨i, hi⟩ := isEventuallyNull_of_subsingleton hF
      (⟨n, m + 1, by push_cast; omega, L⟩ : F.Representative (k + 1))
    obtain ⟨n', m', h', L', e, e'⟩ := exists_suspendIter_fibreLoopOfTarget φ h L i
    rw [e'] at hi
    have key : IsEventuallyNull (⟨n, m, h, fibreLoopOfTarget φ L⟩ :
        (homotopyFibre φ).Representative k) := by
      refine ⟨i, ?_⟩
      rw [e]
      exact fibreLoopOfTarget_const φ n' m' ▸ fibreLoopOfTarget_homotopic φ hi
    exact (congrArg isNullClass (Quot.sound (Step.homotopic h hL))).mpr key
  exact ⟨j + j', by rwa [Representative.suspendIter_add]⟩

/-- The fibre has trivial stable homotopy in degree `k` when the source has in degree `k` and the
target in degree `k + 1`. -/
theorem subsingleton_stableHomotopy_homotopyFibre (φ : E ⟶ F) {k : ℤ}
    (hE : Subsingleton (E.StableHomotopyGroup k))
    (hF : Subsingleton (F.StableHomotopyGroup (k + 1))) :
    Subsingleton ((homotopyFibre φ).StableHomotopyGroup k) :=
  subsingleton_stableHomotopyGroup fun a =>
    isEventuallyNull_of_projection φ hF a (isEventuallyNull_of_subsingleton hE _)

/-- A class of the source that the map sends to the class of the constant loops comes from the
fibre. -/
theorem exists_fibreProjection_eq (φ : E ⟶ F) {k : ℤ} (c : E.StableHomotopyGroup k) {n m : ℕ}
    (h : (m : ℤ) = n + k)
    (hc : stableHomotopyMap φ k c = .mk ⟨n, m, h, GenLoop.const⟩) :
    ∃ d, stableHomotopyMap (fibreProjection φ) k d = c := by
  obtain ⟨a⟩ := c
  obtain ⟨j, hj⟩ : IsEventuallyNull (a.map φ) :=
    (congrArg isNullClass hc).mpr ⟨0, .refl _⟩
  rw [← Representative.map_suspendIter] at hj
  generalize hb : a.suspendIter j = b at hj
  obtain ⟨p, q, hq, f⟩ := b
  obtain ⟨H⟩ := hj
  let g : Ω^ (Fin q) ((homotopyFibre φ).space p) ((homotopyFibre φ).base p) :=
    ⟨⟨fun y => (⟨(f y, ⟨fun s => H (unitInterval.symm s, y), (map_continuous H).comp
        (unitInterval.continuous_symm.prodMk continuous_const)⟩),
        (congrArg (fun t => H (t, y)) unitInterval.symm_zero).trans (H.apply_one y),
        (congrArg (fun t => H (t, y)) unitInterval.symm_one).trans (H.apply_zero y)⟩ :
        FibreSpace φ p),
      by
        refine ((map_continuous f.1).prodMk ?_).subtype_mk _
        refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        exact (map_continuous H).comp ((unitInterval.continuous_symm.comp continuous_snd).prodMk
          continuous_fst)⟩,
      fun y hy => Subtype.ext (Prod.ext (f.2 y hy) (ContinuousMap.ext fun s =>
        (H.eq_fst _ hy).trans ((congrArg (φ.app p) (f.2 y hy)).trans (φ.map_base p))))⟩
  refine ⟨.mk ⟨p, q, hq, g⟩, Eq.trans ?_ (StableHomotopyGroup.mk_suspendIter j a)⟩
  rw [hb]
  rfl

end Spectrum

end StableHomotopy

end Canon

end
