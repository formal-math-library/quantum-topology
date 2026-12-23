import Canon.Other.Proofs.StableHomotopy.LoopSuspension
import Canon.Other.Proofs.Lemmas.StableHomotopy.Representative

/-!
# Stable homotopy of shifts and loops

The stable homotopy of a shift or of a loop spectrum is that of the spectrum in a moved degree,
so both operations preserve stable equivalences.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace Spectrum

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

variable {E F : Spectrum}

/-- The spaces of a spectrum at equal indices, identified. -/
def levelCast (E : Spectrum) {m n : ℕ} (h : m = n) : C(E.space m, E.space n) :=
  h ▸ ContinuousMap.id _

/-- The identification of equal indices keeps the base points. -/
theorem levelCast_base (E : Spectrum) {m n : ℕ} (h : m = n) :
    E.levelCast h (E.base m) = E.base n := by
  subst h; rfl

/-- The identification of equal indices commutes with the structure maps. -/
theorem levelCast_structureMap (E : Spectrum) {m n : ℕ} (h : m = n) (h' : m + 1 = n + 1)
    (t : I) (x : E.space m) :
    E.levelCast h' (E.structureMap m (t, x)) = E.structureMap n (t, E.levelCast h x) := by
  subst h; rfl

/-- Identifying equal indices back and forth is the identity. -/
theorem levelCast_levelCast (E : Spectrum) {m n : ℕ} (h : m = n) (h' : n = m) (x : E.space m) :
    E.levelCast h' (E.levelCast h x) = x := by
  subst h; rfl

/-- A class of a shifted spectrum as a class of the spectrum. -/
def ofShift (E : Spectrum) (j : ℕ) (k : ℤ) :
    (E.shift j).StableHomotopyGroup k → E.StableHomotopyGroup (k - j) :=
  Quot.lift (fun a => StableHomotopyGroup.mk
      ⟨j + a.index, a.dim, by have := a.dim_eq; push_cast; omega, a.loop⟩) <| by
    rintro a b (⟨_, _, h, _, _, H, rfl, rfl⟩ | rfl)
    · exact Quot.sound (.homotopic _ H)
    · exact Quot.sound (Step.suspend _)

/-- A representative far enough along, read in the shifted spectrum. -/
def Representative.toShift {j : ℕ} {k : ℤ} (a : E.Representative (k - j)) (n : ℕ)
    (h : a.index = j + n) : (E.shift j).Representative k :=
  match a, h with
  | ⟨_, m, hm, f⟩, rfl => ⟨n, m, by push_cast at hm; omega, f⟩

theorem Representative.toShift_suspend {j : ℕ} {k : ℤ} (a : E.Representative (k - j)) (n : ℕ)
    (h : a.index = j + n) :
    a.suspend.toShift (n + 1) (congrArg (· + 1) h) = (a.toShift n h).suspend := by
  obtain ⟨i, m, hm, f⟩ := a
  obtain rfl : i = j + n := h
  rfl

/-- A class of the spectrum as a class of a shifted spectrum. -/
def toShiftClass (E : Spectrum) (j : ℕ) (k : ℤ) :
    E.StableHomotopyGroup (k - j) → (E.shift j).StableHomotopyGroup k :=
  Quot.lift (fun a => StableHomotopyGroup.mk ((a.suspendIter j).toShift a.index
      (by rw [Representative.index_suspendIter]; omega))) <| by
    rintro a b (⟨_, _, h, _, _, H, rfl, rfl⟩ | rfl)
    · rename_i n m f g
      obtain ⟨n', m', h', f', g', H', hf, hg⟩ := exists_suspendIter_homotopic h H j
      have hn : n' = j + n := by
        have := congrArg Representative.index hf
        rw [Representative.index_suspendIter] at this
        simp only [Representative.index] at this ⊢
        omega
      subst hn
      simp only [hf, hg]
      exact Quot.sound (.homotopic (by simp only [Representative.index] at h' ⊢; push_cast at h'; omega) H')
    · simp only [Representative.suspendIter_suspend]
      have hi : (a.suspendIter j).index = j + a.index := by
        rw [Representative.index_suspendIter]; omega
      exact (Quot.sound (Step.suspend _)).trans
        (congrArg StableHomotopyGroup.mk (Representative.toShift_suspend _ _ hi).symm)

theorem ofShift_toShiftClass (j : ℕ) (k : ℤ) (c : E.StableHomotopyGroup (k - j)) :
    E.ofShift j k (E.toShiftClass j k c) = c := by
  obtain ⟨a⟩ := c
  have hi : (a.suspendIter j).index = j + a.index := by
    rw [Representative.index_suspendIter]; omega
  refine Eq.trans ?_ (StableHomotopyGroup.mk_suspendIter j a)
  show E.ofShift j k (StableHomotopyGroup.mk ((a.suspendIter j).toShift a.index hi)) = _
  generalize a.suspendIter j = b at hi ⊢
  obtain ⟨i, m, hm, f⟩ := b
  obtain rfl : i = j + a.index := hi
  rfl

theorem toShiftClass_ofShift (j : ℕ) (k : ℤ) (c : (E.shift j).StableHomotopyGroup k) :
    E.toShiftClass j k (E.ofShift j k c) = c := by
  obtain ⟨a⟩ := c
  let b : E.Representative (k - j) :=
    ⟨j + a.index, a.dim, by have := a.dim_eq; push_cast; omega, a.loop⟩
  have key : ∀ (i : ℕ), ∃ h : (b.suspendIter i).index = j + (a.index + i),
      (b.suspendIter i).toShift (a.index + i) h = a.suspendIter i := by
    intro i
    induction i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i ih =>
      obtain ⟨h, e⟩ := ih
      exact ⟨congrArg (· + 1) h,
        (Representative.toShift_suspend _ _ h).trans (congrArg Representative.suspend e)⟩
  obtain ⟨h, e⟩ := key j
  refine Eq.trans ?_ (StableHomotopyGroup.mk_suspendIter j a)
  have e' : ∀ (n : ℕ) (hn : (b.suspendIter j).index = j + n), n = a.index + j →
      (b.suspendIter j).toShift n hn = a.suspendIter j := by
    rintro n hn rfl; exact e
  exact congrArg StableHomotopyGroup.mk (e' _ _ (by simp [b, Representative.index]; omega))

/-- The stable homotopy of a shift, with the degree moved. -/
def shiftHomotopyEquiv (E : Spectrum) (j : ℕ) (k : ℤ) :
    (E.shift j).StableHomotopyGroup k ≃ E.StableHomotopyGroup (k - j) :=
  ⟨E.ofShift j k, E.toShiftClass j k, toShiftClass_ofShift j k, ofShift_toShiftClass j k⟩

/-- A point of the loop spectrum as a path. -/
abbrev asPath {n : ℕ} (p : E.loop.space n) : Path (E.base n) (E.base n) := p

/-- The last coordinate of a loop of loops as a loop coordinate. -/
def deloop (E : Spectrum) {n m : ℕ}
    (f : Ω^ (Fin m) (E.loop.space n) (E.loop.base n)) :
    Ω^ (Fin (m + 1)) (E.space n) (E.base n) :=
  ⟨⟨fun y => asPath (f (Fin.init y)) (y (Fin.last m)), by
      have hi : Continuous (fun y : Fin (m + 1) → I => Fin.init y) :=
        continuous_pi fun i => continuous_apply i.castSucc
      exact ((show Continuous (fun y : Fin (m + 1) → I => asPath (f (Fin.init y))) from
        f.1.continuous.comp hi)).eval (continuous_apply _)⟩,
    fun y ⟨i, hi⟩ => by
      rcases Fin.eq_castSucc_or_eq_last i with ⟨l, rfl⟩ | rfl
      · have := f.2 (Fin.init y) ⟨l, hi⟩
        exact DFunLike.congr_fun (show asPath (f (Fin.init y)) = Path.refl _ from this) _
      · rcases hi with h | h
        · exact (congrArg (asPath (f (Fin.init y))) h).trans (Path.source _)
        · exact (congrArg (asPath (f (Fin.init y))) h).trans (Path.target _)⟩

/-- A loop with one more coordinate as a loop of loops in its last coordinate. -/
def reloop (E : Spectrum) {n m : ℕ}
    (g : Ω^ (Fin (m + 1)) (E.space n) (E.base n)) :
    Ω^ (Fin m) (E.loop.space n) (E.loop.base n) :=
  ⟨⟨fun x => (⟨⟨fun s => g (Fin.snoc x s), g.1.continuous.comp
        (Continuous.finSnoc continuous_const continuous_id)⟩,
      g.2 _ ⟨Fin.last m, Or.inl (by simp)⟩, g.2 _ ⟨Fin.last m, Or.inr (by simp)⟩⟩ :
      Path (E.base n) (E.base n)),
    Path.continuous_uncurry_iff.1
      (g.1.continuous.comp (Continuous.finSnoc continuous_fst continuous_snd))⟩,
    fun x ⟨i, hi⟩ => Path.ext (funext fun s =>
      g.2 _ ⟨i.castSucc, by simpa using hi⟩)⟩

theorem deloop_reloop {n m : ℕ} (g : Ω^ (Fin (m + 1)) (E.space n) (E.base n)) :
    E.deloop (E.reloop g) = g := by
  refine GenLoop.ext _ _ fun y => ?_
  exact congrArg g (Fin.snoc_init_self y)

theorem reloop_deloop {n m : ℕ} (f : Ω^ (Fin m) (E.loop.space n) (E.loop.base n)) :
    E.reloop (E.deloop f) = f := by
  refine GenLoop.ext _ _ fun x => Path.ext (funext fun s => ?_)
  show asPath (f (Fin.init (Fin.snoc x s : Fin (m + 1) → I)))
    ((Fin.snoc x s : Fin (m + 1) → I) (Fin.last m)) = asPath (f x) s
  rw [Fin.init_snoc, Fin.snoc_last]

theorem deloop_suspendLoop {n m : ℕ} (f : Ω^ (Fin m) (E.loop.space n) (E.loop.base n)) :
    E.deloop (E.loop.suspendLoop f) = E.suspendLoop (E.deloop f) := by
  refine GenLoop.ext _ _ fun y => ?_
  rfl

theorem reloop_suspendLoop {n m : ℕ} (g : Ω^ (Fin (m + 1)) (E.space n) (E.base n)) :
    E.reloop (E.suspendLoop g) = E.loop.suspendLoop (E.reloop g) := by
  rw [← reloop_deloop (E.loop.suspendLoop (E.reloop g)), deloop_suspendLoop, deloop_reloop]

theorem homotopic_deloop {n m : ℕ} {f g : Ω^ (Fin m) (E.loop.space n) (E.loop.base n)}
    (h : GenLoop.Homotopic f g) : GenLoop.Homotopic (E.deloop f) (E.deloop g) := by
  obtain ⟨H⟩ := h
  refine ⟨⟨⟨⟨fun p => asPath (H (p.1, Fin.init p.2)) (p.2 (Fin.last m)), ?_⟩,
    fun y => ?_, fun y => ?_⟩, fun t y hy => ?_⟩⟩
  · have hi : Continuous fun p : I × (Fin (m + 1) → I) => Fin.init p.2 :=
      continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_snd
    exact ((show Continuous fun p : I × (Fin (m + 1) → I) => asPath (H (p.1, Fin.init p.2)) from
        (map_continuous H).comp (continuous_fst.prodMk hi))).eval
      ((continuous_apply (Fin.last m)).comp continuous_snd)
  · exact congrArg (fun z => asPath z (y (Fin.last m))) (H.apply_zero (Fin.init y))
  · exact congrArg (fun z => asPath z (y (Fin.last m))) (H.apply_one (Fin.init y))
  · obtain ⟨i, hi⟩ := hy
    rcases Fin.eq_castSucc_or_eq_last i with ⟨l, rfl⟩ | rfl
    · exact congrArg (fun z => asPath z (y (Fin.last m)))
        (H.eq_fst t (x := Fin.init y) ⟨l, hi⟩)
    · refine ((show ∀ p : Path (E.base n) (E.base n), p (y (Fin.last m)) = E.base n from
        fun p => ?_) _).trans ((E.deloop f).2 y ⟨_, hi⟩).symm
      rcases hi with h | h
      · exact (congrArg p h).trans p.source
      · exact (congrArg p h).trans p.target

theorem homotopic_reloop {n m : ℕ} {f g : Ω^ (Fin (m + 1)) (E.space n) (E.base n)}
    (h : GenLoop.Homotopic f g) : GenLoop.Homotopic (E.reloop f) (E.reloop g) := by
  obtain ⟨H⟩ := h
  refine ⟨⟨⟨⟨fun p => (⟨⟨fun s => H (p.1, Fin.snoc p.2 s), (map_continuous H).comp
      (continuous_const.prodMk (Continuous.finSnoc continuous_const continuous_id))⟩,
      (H.eq_fst p.1 ⟨Fin.last m, Or.inl (by simp)⟩).trans (f.2 _ ⟨Fin.last m, Or.inl (by simp)⟩),
      (H.eq_fst p.1 ⟨Fin.last m, Or.inr (by simp)⟩).trans (f.2 _ ⟨Fin.last m, Or.inr (by simp)⟩)⟩ :
      Path (E.base n) (E.base n)), ?_⟩, fun y => ?_, fun y => ?_⟩, fun t y hy => ?_⟩⟩
  · exact Path.continuous_uncurry_iff.1 ((map_continuous H).comp
      ((continuous_fst.comp continuous_fst).prodMk
        (Continuous.finSnoc (continuous_snd.comp continuous_fst) continuous_snd)))
  · exact Path.ext (funext fun s => H.apply_zero _)
  · exact Path.ext (funext fun s => H.apply_one _)
  · obtain ⟨i, hi⟩ := hy
    exact Path.ext (funext fun s => H.eq_fst t ⟨i.castSucc, by simpa using hi⟩)

/-- A class of the loop spectrum as a class of the spectrum. -/
def ofLoop (E : Spectrum) (k : ℤ) :
    E.loop.StableHomotopyGroup k → E.StableHomotopyGroup (k + 1) :=
  Quot.lift (fun a => StableHomotopyGroup.mk
      ⟨a.index, a.dim + 1, by have := a.dim_eq; push_cast; omega, E.deloop a.loop⟩) <| by
    rintro a b (⟨_, _, h, _, _, H, rfl, rfl⟩ | rfl)
    · exact Quot.sound (.homotopic _ (homotopic_deloop H))
    · refine (Quot.sound (Step.suspend _)).trans (congrArg StableHomotopyGroup.mk ?_)
      obtain ⟨n, m, h, f⟩ := a
      exact congrArg (fun g => (⟨n + 1, m + 1 + 1, by push_cast; omega, g⟩ : E.Representative (k + 1)))
        (deloop_suspendLoop f).symm

/-- A representative read in the loop spectrum, after one suspension. -/
def Representative.toLoop {k : ℤ} (a : E.Representative (k + 1)) : E.loop.Representative k :=
  ⟨a.index + 1, a.dim, by have := a.dim_eq; push_cast; omega, E.reloop (E.suspendLoop a.loop)⟩

/-- A class of the spectrum as a class of the loop spectrum. -/
def toLoopClass (E : Spectrum) (k : ℤ) :
    E.StableHomotopyGroup (k + 1) → E.loop.StableHomotopyGroup k :=
  Quot.lift (fun a => StableHomotopyGroup.mk a.toLoop) <| by
    rintro a b (⟨_, _, h, _, _, H, rfl, rfl⟩ | rfl)
    · exact Quot.sound (.homotopic _ (homotopic_reloop (homotopic_suspendLoop H)))
    · refine (Quot.sound (Step.suspend _)).trans (congrArg StableHomotopyGroup.mk ?_)
      obtain ⟨n, m, h, f⟩ := a
      exact congrArg (fun g => (⟨n + 1 + 1, m + 1, by push_cast at h ⊢; omega, g⟩ :
        E.loop.Representative k)) (reloop_suspendLoop _).symm

/-- The stable homotopy of a loop spectrum, with the degree moved. -/
def loopHomotopyEquiv (E : Spectrum) (k : ℤ) :
    E.loop.StableHomotopyGroup k ≃ E.StableHomotopyGroup (k + 1) where
  toFun := E.ofLoop k
  invFun := E.toLoopClass k
  left_inv c := by
    obtain ⟨n, m, h, f⟩ := c
    refine Eq.trans (congrArg StableHomotopyGroup.mk ?_)
      (Quot.sound (Step.suspend (⟨n, m, h, f⟩ : E.loop.Representative k))).symm
    exact congrArg (fun g => (⟨n + 1, m + 1, by push_cast at h ⊢; omega, g⟩ :
      E.loop.Representative k)) (by rw [reloop_suspendLoop, reloop_deloop])
  right_inv c := by
    obtain ⟨n, m, h, f⟩ := c
    refine Eq.trans (congrArg StableHomotopyGroup.mk ?_)
      (Quot.sound (Step.suspend (⟨n, m, h, f⟩ : E.Representative (k + 1)))).symm
    exact congrArg (fun g => (⟨n + 1, m + 1, by push_cast at h ⊢; omega, g⟩ :
      E.Representative (k + 1))) (deloop_reloop _)

/-- Shifting preserves stable equivalences. -/
theorem shiftMap_mem {φ : E ⟶ F} (h : stableEquivalences φ) (j : ℕ) :
    stableEquivalences (shiftMap φ j) := by
  intro k
  have : stableHomotopyMap φ (k - j) ∘ E.ofShift j k =
      F.ofShift j k ∘ stableHomotopyMap (shiftMap φ j) k := by
    funext c
    obtain ⟨a⟩ := c
    rfl
  have hb := (h (k - j)).comp (E.shiftHomotopyEquiv j k).bijective
  rw [show (⇑(E.shiftHomotopyEquiv j k)) = E.ofShift j k from rfl, this] at hb
  exact ((F.shiftHomotopyEquiv j k).bijective.of_comp_iff' _).1 hb

/-- Taking loops preserves stable equivalences. -/
theorem loopMap_mem {φ : E ⟶ F} (h : stableEquivalences φ) : stableEquivalences (loopMap φ) := by
  intro k
  have : stableHomotopyMap φ (k + 1) ∘ E.ofLoop k =
      F.ofLoop k ∘ stableHomotopyMap (loopMap φ) k := by
    funext c
    obtain ⟨a⟩ := c
    rfl
  have hb := (h (k + 1)).comp (E.loopHomotopyEquiv k).bijective
  rw [show (⇑(E.loopHomotopyEquiv k)) = E.ofLoop k from rfl, this] at hb
  exact ((F.loopHomotopyEquiv k).bijective.of_comp_iff' _).1 hb

end Spectrum

end StableHomotopy

end Canon

end
