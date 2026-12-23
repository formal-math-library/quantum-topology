import Canon.Other.Proofs.Lemmas.StableHomotopy.Cofibre
import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreMap

/-!
# The homotopy fibre and the loops of the cone

A point of the homotopy fibre gives a loop in the cone: the path in the target, followed by the
line of the cone. This natural map is a stable equivalence: the cone maps back to the fibre one
level later, and both composites are homotopic to suspensions by homotopies of the square formed
by the suspension coordinate and the other coordinate.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

/-! ### Paths of maps of the square that keep out of a half strip -/

namespace SquareSweep

/-- A coordinate of the square measured from the centre, sent back to the interval. -/
def clamp (a : ℝ) : I := Set.projIcc 0 1 zero_le_one (a + 1 / 2)

theorem continuous_clamp : Continuous clamp :=
  continuous_projIcc.comp (continuous_id.add continuous_const)

theorem coe_clamp (a : ℝ) : (clamp a : ℝ) = max 0 (min 1 (a + 1 / 2)) :=
  Set.coe_projIcc _ _ _ _

theorem clamp_sub (u : I) : clamp ((u : ℝ) - 1 / 2) = u :=
  Subtype.ext (by rw [coe_clamp, sub_add_cancel, min_eq_right u.2.2, max_eq_right u.2.1])

theorem clamp_of_le {a : ℝ} (h : a ≤ -(1 / 2)) : clamp a = 0 :=
  Set.projIcc_of_le_left _ (by linarith)

theorem clamp_of_ge {a : ℝ} (h : 1 / 2 ≤ a) : clamp a = 1 :=
  Set.projIcc_of_right_le _ (by linarith)

theorem clamp_end {a : ℝ} (h : 1 / 2 ≤ |a|) : clamp a = 0 ∨ clamp a = 1 :=
  (le_abs.1 h).elim (fun h => Or.inr (clamp_of_ge h)) fun h => Or.inl (clamp_of_le (by linarith))

/-- Outside the open strip over the middle of the bottom edge, upwards. -/
def OutsideUp (a b : ℝ) : Prop := 1 / 2 ≤ |a| ∨ b ≤ -(1 / 2)

/-- Outside the open strip under the middle of the top edge, downwards. -/
def OutsideDown (a b : ℝ) : Prop := 1 / 2 ≤ |a| ∨ 1 / 2 ≤ b

/-- Outside the open square. -/
def OutsideSquare (a b : ℝ) : Prop := 1 / 2 ≤ |a| ∨ 1 / 2 ≤ |b|

/-- The amount of the second value in a sweep. -/
def sweepTime (w : I) : ℝ := max 0 (min 1 (3 * w - 1))

/-- The magnification in a sweep. -/
def sweepScale (w : I) : ℝ := 1 + 15 * max 0 (min 1 (min (3 * (w : ℝ)) (3 * (1 - w))))

/-- From `a` to `b`: magnify, interpolate, and shrink. -/
def sweep (w : I) (a b : ℝ) : ℝ := sweepScale w * ((1 - sweepTime w) * a + sweepTime w * b)

theorem continuous_sweep {Z : Type*} [TopologicalSpace Z] {w : Z → I} {a b : Z → ℝ}
    (hw : Continuous w) (ha : Continuous a) (hb : Continuous b) :
    Continuous fun z => sweep (w z) (a z) (b z) := by
  unfold sweep sweepScale sweepTime
  fun_prop

@[simp]
theorem sweep_zero (a b : ℝ) : sweep 0 a b = a := by
  norm_num [sweep, sweepScale, sweepTime]

@[simp]
theorem sweep_one (a b : ℝ) : sweep 1 a b = b := by
  norm_num [sweep, sweepScale, sweepTime]

/-- A sweep stays in a region closed under magnification when its ends and its magnified
interpolations are in it. -/
theorem sweep_mem {C : ℝ → ℝ → Prop} (hC : ∀ a b k : ℝ, 1 ≤ k → C a b → C (k * a) (k * b))
    {a b a' b' : ℝ} (h₀ : C a b) (h₁ : C a' b')
    (h : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      C (16 * ((1 - τ) * a + τ * a')) (16 * ((1 - τ) * b + τ * b'))) (w : I) :
    C (sweep w a a') (sweep w b b') := by
  have hk : 1 ≤ sweepScale w := by
    unfold sweepScale
    linarith [le_max_left (0 : ℝ) (min 1 (min (3 * (w : ℝ)) (3 * (1 - w))))]
  rcases le_or_gt (w : ℝ) (1 / 3) with hw | hw
  · have : sweepTime w = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    simpa [sweep, this] using hC a b _ hk h₀
  rcases le_or_gt (2 / 3) (w : ℝ) with hw' | hw'
  · have : sweepTime w = 1 := by
      unfold sweepTime
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    simpa [sweep, this] using hC a' b' _ hk h₁
  have : sweepScale w = 16 := by
    unfold sweepScale
    rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]
    norm_num
  simpa [sweep, this] using h (sweepTime w) (le_max_left _ _)
    (max_le zero_le_one (min_le_left _ _))

theorem abs_mul_le {k a : ℝ} (hk : 1 ≤ k) (h : 1 / 2 ≤ |a|) : 1 / 2 ≤ |k * a| := by
  rw [abs_mul, abs_of_nonneg (zero_le_one.trans hk)]
  nlinarith

theorem sweep_outsideUp {a b a' b' : ℝ} (h₀ : OutsideUp a b) (h₁ : OutsideUp a' b')
    (h : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      OutsideUp (16 * ((1 - τ) * a + τ * a')) (16 * ((1 - τ) * b + τ * b'))) (w : I) :
    OutsideUp (sweep w a a') (sweep w b b') :=
  sweep_mem (C := OutsideUp) (fun _ _ _ hk => Or.imp (abs_mul_le hk) fun h => by nlinarith)
    h₀ h₁ h w

theorem sweep_outsideDown {a b a' b' : ℝ} (h₀ : OutsideDown a b) (h₁ : OutsideDown a' b')
    (h : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      OutsideDown (16 * ((1 - τ) * a + τ * a')) (16 * ((1 - τ) * b + τ * b'))) (w : I) :
    OutsideDown (sweep w a a') (sweep w b b') :=
  sweep_mem (C := OutsideDown) (fun _ _ _ hk => Or.imp (abs_mul_le hk) fun h => by nlinarith)
    h₀ h₁ h w

end SquareSweep

namespace Spectrum

open SquareSweep

variable {E F E' F' : Spectrum} (φ : E ⟶ F) {n : ℕ}

/-! ### The map -/

/-- The path of a point of the fibre, read in the target in the cone. -/
def targetLine (p : FibreSpace φ n) :
    Path (coneTarget φ n (F.base n)) (coneTarget φ n (φ.app n p.1.1)) where
  toFun u := coneTarget φ n (p.1.2 u)
  source' := congrArg (coneTarget φ n) p.2.1
  target' := congrArg (coneTarget φ n) p.2.2

/-- The line of the cone over a point of the source. -/
def coneLine (x : E.space n) :
    Path (coneTarget φ n (φ.app n x)) (coneTarget φ n (F.base n)) where
  toFun u := coneMap φ n (u, x)
  source' := coneMap_zero φ x
  target' := coneMap_one φ x

/-- The loop of the cone given by a point of the fibre. -/
def fibreCofibreLoop (p : FibreSpace φ n) :
    Path (coneTarget φ n (F.base n)) (coneTarget φ n (F.base n)) :=
  (targetLine φ p).trans (coneLine φ p.1.1)

theorem fibreCofibreLoop_apply (p : FibreSpace φ n) (u : I) :
    fibreCofibreLoop φ p u =
      if (u : ℝ) ≤ 1 / 2 then coneTarget φ n (p.1.2 (clamp (2 * u - 1 / 2)))
      else coneMap φ n (clamp (2 * u - 3 / 2), p.1.1) := by
  rw [fibreCofibreLoop, Path.trans_apply]
  split_ifs with h
  · refine congrArg (fun v => coneTarget φ n (p.1.2 v)) (Subtype.ext ?_)
    rw [coe_clamp, sub_add_cancel, min_eq_right (by linarith), max_eq_right (by linarith [u.2.1])]
  · refine congrArg (fun v => coneMap φ n (v, p.1.1)) (Subtype.ext ?_)
    rw [coe_clamp, show 2 * (u : ℝ) - 3 / 2 + 1 / 2 = 2 * u - 1 by ring,
      min_eq_right (by linarith [u.2.2]), max_eq_right (by linarith)]

theorem continuous_fibreCofibreLoop (n : ℕ) :
    Continuous (fibreCofibreLoop φ : FibreSpace φ n → _) := by
  refine Path.continuous_uncurry_iff.1 ?_
  refine Path.trans_continuous_family (fun p => targetLine φ p) ?_ (fun p => coneLine φ p.1.1) ?_
  · exact (coneTarget φ n).continuous.comp
      (((continuous_snd.comp continuous_subtype_val).comp continuous_fst).eval continuous_snd)
  · exact (coneMap φ n).continuous.comp (continuous_snd.prodMk
      ((continuous_fst.comp continuous_subtype_val).comp continuous_fst))

/-- The natural map from the homotopy fibre to the loops of the cone: the path in the target,
then the line of the cone. -/
def fibreToCofibreLoop : homotopyFibre φ ⟶ (cofibre φ).loop where
  app n := ⟨fibreCofibreLoop φ, continuous_fibreCofibreLoop φ n⟩
  map_base n := Path.ext (funext fun u => by
    show fibreCofibreLoop φ ⟨(E.base n, ContinuousMap.const I (F.base n)), fibreBase_mem φ n⟩ u =
      coneTarget φ n (F.base n)
    rw [fibreCofibreLoop_apply]
    split_ifs
    · rfl
    · exact coneMap_base φ _)
  comm n t (p : FibreSpace φ n) := Path.ext (funext fun u => by
    show fibreCofibreLoop φ (fibreStructure φ (t, p)) u =
      cofibreStructure φ n (t, fibreCofibreLoop φ p u)
    rw [fibreCofibreLoop_apply, fibreCofibreLoop_apply]
    split_ifs <;> rfl)

/-- The map to the loops of the cone is natural. -/
theorem fibreMap_comp_fibreToCofibreLoop {φ : E ⟶ F} {φ' : E' ⟶ F'} (a : E ⟶ E') (b : F ⟶ F')
    (w : φ ≫ b = a ≫ φ') :
    fibreMap a b w ≫ fibreToCofibreLoop φ' =
      fibreToCofibreLoop φ ≫ loopMap (cofibreMap a b w) := by
  refine Hom.ext (funext fun n => ContinuousMap.ext fun (p : FibreSpace φ n) =>
    Path.ext (funext fun u => ?_))
  show fibreCofibreLoop φ' ((fibreMap a b w).app n p) u =
    (cofibreMap a b w).app n (fibreCofibreLoop φ p u)
  refine (fibreCofibreLoop_apply φ' _ u).trans ?_
  rw [fibreCofibreLoop_apply]
  split_ifs <;> rfl

/-! ### The map back, one level later -/

/-- The point of the next fibre given by a point of the cone on the source. -/
def coneToFibrePoint (z : I × E.space n) : FibreSpace φ (n + 1) :=
  ⟨(E.structureMap n z, ⟨fun r => F.structureMap n (σ (r * σ z.1), φ.app n z.2),
      (map_continuous _).comp ((unitInterval.continuous_symm.comp
        (continuous_id.mul continuous_const)).prodMk continuous_const)⟩),
    F.structureMap_collapse n _ _ (Or.inr (Or.inl (by simp))),
    (congrArg (fun v => F.structureMap n (v, φ.app n z.2)) (by simp)).trans (φ.comm n z.1 z.2).symm⟩

/-- The point of the next fibre given by a point of the target. -/
def targetToFibrePoint (y : F.space n) : FibreSpace φ (n + 1) :=
  ⟨(E.base (n + 1), ⟨fun r => F.structureMap n (σ r, y),
      (map_continuous _).comp (unitInterval.continuous_symm.prodMk continuous_const)⟩),
    F.structureMap_collapse n _ _ (Or.inr (Or.inl unitInterval.symm_zero)),
    (F.structureMap_collapse n _ _ (Or.inl unitInterval.symm_one)).trans
      (φ.map_base (n + 1)).symm⟩

/-- The map from the cone to the fibre one level later. -/
def cofibreToFibre (n : ℕ) : C(CofibreSpace φ n, FibreSpace φ (n + 1)) :=
  cofibreLift
    ⟨coneToFibrePoint φ, by
      refine Continuous.subtype_mk (Continuous.prodMk (map_continuous _) ?_) _
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact (map_continuous (F.structureMap n)).comp ((unitInterval.continuous_symm.comp
        (continuous_snd.mul (unitInterval.continuous_symm.comp
          (continuous_fst.comp continuous_fst)))).prodMk
        ((φ.app n).continuous.comp (continuous_snd.comp continuous_fst)))⟩
    ⟨targetToFibrePoint φ, by
      refine Continuous.subtype_mk (Continuous.prodMk continuous_const ?_) _
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact (map_continuous (F.structureMap n)).comp
        ((unitInterval.continuous_symm.comp continuous_snd).prodMk continuous_fst)⟩
    (fun x => Subtype.ext (Prod.ext (E.structureMap_collapse n _ _ (Or.inl rfl))
      (ContinuousMap.ext fun r => by
        show F.structureMap n (σ (r * σ 0), φ.app n x) = F.structureMap n (σ r, φ.app n x)
        rw [unitInterval.symm_zero, mul_one])))
    (fun x => Subtype.ext (Prod.ext (E.structureMap_collapse n _ _ (Or.inr (Or.inl rfl)))
      (ContinuousMap.ext fun r =>
        (F.structureMap_collapse n _ _ (Or.inr (Or.inl (by simp)))).trans
          (F.structureMap_collapse n _ _ (Or.inr (Or.inr rfl))).symm)))
    (fun s => Subtype.ext (Prod.ext (E.structureMap_collapse n _ _ (Or.inr (Or.inr rfl)))
      (ContinuousMap.ext fun r =>
        (F.structureMap_collapse n _ _ (Or.inr (Or.inr (φ.map_base n)))).trans
          (F.structureMap_collapse n _ _ (Or.inr (Or.inr rfl))).symm)))

theorem cofibreToFibre_base (n : ℕ) :
    cofibreToFibre φ n ((cofibre φ).base n) = (homotopyFibre φ).base (n + 1) :=
  Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ =>
    F.structureMap_collapse n _ _ (Or.inr (Or.inr rfl))))

/-- A loop in the loops of the cone gives a loop of one more dimension in the next fibre. -/
def loopBack {m : ℕ} (g : Ω^ (Fin m) ((cofibre φ).loop.space n) ((cofibre φ).loop.base n)) :
    Ω^ (Fin (m + 1)) ((homotopyFibre φ).space (n + 1)) ((homotopyFibre φ).base (n + 1)) :=
  ⟨⟨fun y => cofibreToFibre φ n (asPath (g (Fin.tail y)) (y 0)),
      (map_continuous _).comp (Continuous.eval (F := Path ((cofibre φ).base n) ((cofibre φ).base n))
        (g.1.continuous.comp (continuous_pi fun i => continuous_apply i.succ))
        (continuous_apply 0))⟩,
    fun y ⟨i, hi⟩ => by
      refine Eq.trans (congrArg (cofibreToFibre φ n) ?_) (cofibreToFibre_base φ n)
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · rcases hi with hi | hi <;> rw [hi]
        · exact (asPath (g (Fin.tail y))).source
        · exact (asPath (g (Fin.tail y))).target
      · exact congrArg (fun p => asPath p (y 0)) (g.2 (Fin.tail y) ⟨i, hi⟩)⟩

/-- The map back takes homotopic loops to homotopic loops. -/
theorem homotopic_loopBack {m : ℕ}
    {g g' : Ω^ (Fin m) ((cofibre φ).loop.space n) ((cofibre φ).loop.base n)}
    (h : GenLoop.Homotopic g g') : GenLoop.Homotopic (loopBack φ g) (loopBack φ g') := by
  obtain ⟨H⟩ := h
  refine ⟨⟨⟨⟨fun q => cofibreToFibre φ n (asPath (H (q.1, Fin.tail q.2)) (q.2 0)),
    (map_continuous _).comp (Continuous.eval (F := Path ((cofibre φ).base n) ((cofibre φ).base n))
      ((map_continuous H).comp (continuous_fst.prodMk
        (continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd)))
      ((continuous_apply 0).comp continuous_snd))⟩,
    fun y => congrArg (fun p => cofibreToFibre φ n (asPath p (y 0))) (H.apply_zero _),
    fun y => congrArg (fun p => cofibreToFibre φ n (asPath p (y 0))) (H.apply_one _)⟩,
    fun t y hy => ?_⟩⟩
  refine Eq.trans ?_ ((loopBack φ g).2 y hy).symm
  refine Eq.trans (congrArg (cofibreToFibre φ n) ?_) (cofibreToFibre_base φ n)
  obtain ⟨i, hi⟩ := hy
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · rcases hi with hi | hi <;> (show asPath (H (t, Fin.tail y)) (y 0) = _; rw [hi])
    · exact (asPath (H (t, Fin.tail y))).source
    · exact (asPath (H (t, Fin.tail y))).target
  · exact congrArg (fun p => asPath p (y 0))
      ((H.eq_fst t (x := Fin.tail y) ⟨i, hi⟩).trans (g.2 (Fin.tail y) ⟨i, hi⟩))

/-! ### Moving points of the fibre and of the cone by maps of the square -/

variable {Z : Type} [TopologicalSpace Z] [LocallyCompactSpace Z]

/-- A point of a fibre moved by a map of the square, into the next fibre. -/
def fibreMove (f g : C(Z × I, ℝ)) (top : ∀ z, OutsideDown (f (z, 1)) (g (z, 1)))
    (bottom : ∀ z, OutsideUp (f (z, 0)) (g (z, 0))) :
    C(Z × FibreSpace φ n, FibreSpace φ (n + 1)) :=
  ⟨fun q => ⟨(E.structureMap n (clamp (f (q.1, 1)), q.2.1.1),
      ⟨fun r => F.structureMap n (clamp (f (q.1, r)), q.2.1.2 (clamp (g (q.1, r)))),
        (map_continuous _).comp ((continuous_clamp.comp ((map_continuous f).comp
          (continuous_const.prodMk continuous_id))).prodMk ((map_continuous _).comp
            (continuous_clamp.comp ((map_continuous g).comp
              (continuous_const.prodMk continuous_id)))))⟩),
      (bottom q.1).elim (fun h => F.structureMap_collapse n _ _ ((clamp_end h).imp id Or.inl))
        fun h => F.structureMap_collapse n _ _
          (Or.inr (Or.inr ((congrArg q.2.1.2 (clamp_of_le h)).trans q.2.2.1))),
      (top q.1).elim
        (fun h => (F.structureMap_collapse n _ _ ((clamp_end h).imp id Or.inl)).trans
          ((congrArg (φ.app (n + 1))
            (E.structureMap_collapse n _ _ ((clamp_end h).imp id Or.inl))).trans
              (φ.map_base (n + 1))).symm)
        fun h => (congrArg (fun v => F.structureMap n (clamp (f (q.1, 1)), v))
          ((congrArg q.2.1.2 (clamp_of_ge h)).trans q.2.2.2)).trans (φ.comm n _ _).symm⟩,
    by
      refine Continuous.subtype_mk (Continuous.prodMk ((map_continuous (E.structureMap n)).comp
        ((continuous_clamp.comp ((map_continuous f).comp
          (continuous_fst.prodMk continuous_const))).prodMk
            ((continuous_fst.comp continuous_subtype_val).comp continuous_snd))) ?_) _
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact (map_continuous (F.structureMap n)).comp
        ((continuous_clamp.comp ((map_continuous f).comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).prodMk
        (((continuous_snd.comp continuous_subtype_val).comp
          (continuous_snd.comp continuous_fst)).eval (continuous_clamp.comp ((map_continuous g).comp
            ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))))⟩

/-- A point of a cone moved by a map of the square, into the next cone. -/
def coneMove (f g : C(Z × I, ℝ)) (top : ∀ z, OutsideDown (f (z, 1)) (g (z, 1)))
    (bottom : ∀ z, OutsideUp (f (z, 0)) (g (z, 0))) :
    C(Z × CofibreSpace φ n, CofibreSpace φ (n + 1)) :=
  ⟨fun q => Quot.lift (Sum.elim
      (fun p => coneMap φ (n + 1)
        (clamp (g (q.1, p.1)), E.structureMap n (clamp (f (q.1, p.1)), p.2)))
      fun y => coneTarget φ (n + 1) (F.structureMap n (clamp (f (q.1, 0)), y))) (by
    rintro _ _ (x | x | s) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · rcases bottom q.1 with h | h
      · rw [E.structureMap_collapse n _ _ ((clamp_end h).imp id Or.inl), coneMap_base,
          F.structureMap_collapse n _ _ ((clamp_end h).imp id Or.inl)]
      · rw [clamp_of_le h, coneMap_zero, φ.comm]
    · rw [F.structureMap_collapse n _ _ (Or.inr (Or.inr rfl))]
      rcases top q.1 with h | h
      · rw [E.structureMap_collapse n _ _ ((clamp_end h).imp id Or.inl), coneMap_base]
      · rw [clamp_of_ge h, coneMap_one]
    · rw [E.structureMap_collapse n _ _ (Or.inr (Or.inr rfl)), coneMap_base,
        F.structureMap_collapse n _ _ (Or.inr (Or.inr rfl))]) q.2,
    continuous_of_cofibre
      ((coneMap φ (n + 1)).continuous.comp ((continuous_clamp.comp ((map_continuous g).comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).prodMk
        ((map_continuous (E.structureMap n)).comp ((continuous_clamp.comp ((map_continuous f).comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).prodMk
            (continuous_snd.comp continuous_snd)))))
      ((coneTarget φ (n + 1)).continuous.comp ((map_continuous (F.structureMap n)).comp
        ((continuous_clamp.comp ((map_continuous f).comp
          (continuous_fst.prodMk continuous_const))).prodMk continuous_snd)))⟩

omit Z in
/-- Going to the loops of the cone and back is homotopic to suspension. -/
theorem homotopic_loopBack_fibreToCofibreLoop {m : ℕ}
    (v : Ω^ (Fin m) ((homotopyFibre φ).space n) ((homotopyFibre φ).base n)) :
    GenLoop.Homotopic (loopBack φ (mapLoop (fibreToCofibreLoop φ) v))
      ((homotopyFibre φ).suspendLoop v) := by
  let f : C((I × I) × I, ℝ) := ⟨fun q => sweep q.1.1
      (1 / 2 - (q.2 : ℝ) * (1 - max 0 (2 * (q.1.2 : ℝ) - 1))) ((q.1.2 : ℝ) - 1 / 2),
    continuous_sweep (by fun_prop) (by fun_prop) (by fun_prop)⟩
  let g : C((I × I) × I, ℝ) := ⟨fun q => sweep q.1.1
      (min 1 (2 * (q.1.2 : ℝ)) - 1 / 2) ((q.2 : ℝ) - 1 / 2),
    continuous_sweep (by fun_prop) (by fun_prop) (by fun_prop)⟩
  have top : ∀ z, OutsideDown (f (z, 1)) (g (z, 1)) := fun ⟨w, t⟩ => by
    refine sweep_outsideDown ?_ (Or.inr (by norm_num)) (fun τ h₀ h₁ => ?_) w
    · rcases le_total (2 * (t : ℝ)) 1 with h | h
      · left; rw [max_eq_left (by linarith)]; norm_num
      · right; rw [min_eq_left h]; norm_num
    · have := t.2.1
      rcases le_or_gt 1 (2 * (t : ℝ)) with h | h
      · right; rw [min_eq_left h]; norm_num; nlinarith
      · rcases le_or_gt τ (9 / 16) with hτ | hτ
        · left
          rw [max_eq_left (by linarith), le_abs]
          right; norm_num
          nlinarith
        · right; rw [min_eq_right h.le]; norm_num; nlinarith
  have bottom : ∀ z, OutsideUp (f (z, 0)) (g (z, 0)) := fun ⟨w, t⟩ => by
    refine sweep_outsideUp (Or.inl (by norm_num)) (Or.inr (by norm_num)) (fun τ h₀ h₁ => ?_) w
    have h2 := t.2.2
    have h0 := t.2.1
    have hm : min 1 (2 * (t : ℝ)) ≤ 2 * t := min_le_right _ _
    have hm' : min 1 (2 * (t : ℝ)) ≤ 1 := min_le_left _ _
    by_cases hg : 16 * ((1 - τ) * (min 1 (2 * (t : ℝ)) - 1 / 2) + τ * ((0 : ℝ) - 1 / 2)) ≤ -(1 / 2)
    · exact Or.inr (by simpa using hg)
    · left
      push Not at hg
      have hτ : τ ≤ 17 / 32 := by
        linarith [mul_le_mul_of_nonneg_left hm' (show (0 : ℝ) ≤ 1 - τ by linarith)]
      rw [le_abs]
      left
      by_contra hf
      norm_num at hf
      have hτt : 0 ≤ τ * (t : ℝ) := mul_nonneg h₀ h0
      have hτ' : (15 / 32 : ℝ) ≤ τ := by linarith
      have ht : (t : ℝ) ≤ 2 / 15 := by
        linarith [mul_le_mul_of_nonneg_right hτ' h0]
      linarith [mul_le_mul_of_nonneg_left (show min 1 (2 * (t : ℝ)) ≤ 4 / 15 by linarith)
        (show (0 : ℝ) ≤ 1 - τ by linarith)]
  have side : ∀ w r : I, ∀ t : I, t = 0 ∨ t = 1 →
      OutsideUp (f ((w, t), r)) (g ((w, t), r)) := fun w r t ht => by
    have hr := r.2.1
    have hr' := r.2.2
    rcases ht with rfl | rfl
    · refine sweep_outsideUp (Or.inr (by norm_num)) (Or.inl (by norm_num)) (fun τ h₀ h₁ => ?_) w
      by_cases hg : 16 * ((1 - τ) * ((0 : ℝ) - 1 / 2) + τ * ((r : ℝ) - 1 / 2)) ≤ -(1 / 2)
      · exact Or.inr (by simpa using hg)
      · left
        push Not at hg
        have hp : 15 / 32 ≤ τ * (r : ℝ) := by linarith
        have hτ : (15 / 32 : ℝ) ≤ τ := hp.trans (mul_le_of_le_one_right h₀ hr')
        have hr'' : (15 / 32 : ℝ) ≤ r := hp.trans (mul_le_of_le_one_left hr h₁)
        rw [le_abs]
        right; norm_num
        nlinarith [mul_le_mul (show 1 - τ ≤ 17 / 32 by linarith)
          (show 1 - (r : ℝ) ≤ 17 / 32 by linarith) (by linarith) (by norm_num)]
    · refine sweep_outsideUp (Or.inl (by norm_num)) (Or.inl (by norm_num)) (fun τ h₀ h₁ => ?_) w
      left
      rw [le_abs]; left; norm_num
      nlinarith
  let K := fibreMove φ (n := n) f g top bottom
  refine ⟨⟨⟨⟨fun q => K ((q.1, q.2 0), v (Fin.tail q.2)), (map_continuous K).comp
    ((continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd)).prodMk
      (v.1.continuous.comp (continuous_pi fun i =>
        (continuous_apply i.succ).comp continuous_snd)))⟩, fun y => ?_, fun y => ?_⟩,
    fun w y hy => ?_⟩⟩
  · suffices ∀ (p : FibreSpace φ n) (t : I),
        K ((0, t), p) = cofibreToFibre φ n (fibreCofibreLoop φ p t) from this _ _
    intro p t
    rw [fibreCofibreLoop_apply]
    have ht := t.2.1
    have ht' := t.2.2
    split_ifs with h
    · refine Subtype.ext (Prod.ext (E.structureMap_collapse n _ _ (Or.inl ?_))
        (ContinuousMap.ext fun r => ?_))
      · refine clamp_of_le ?_
        show sweep 0 _ _ ≤ _
        rw [sweep_zero, max_eq_left (by linarith)]
        norm_num
      · show F.structureMap n (clamp (sweep 0 _ _), p.1.2 (clamp (sweep 0 _ _))) =
          F.structureMap n (σ r, p.1.2 (clamp (2 * t - 1 / 2)))
        rw [sweep_zero, sweep_zero, max_eq_left (by linarith), min_eq_right (by linarith)]
        refine congrArg (fun a => F.structureMap n (a, _)) (Subtype.ext ?_)
        rw [coe_clamp, unitInterval.coe_symm_eq,
          show 1 / 2 - (r : ℝ) * (1 - 0) + 1 / 2 = 1 - r by ring,
          min_eq_right (by linarith [r.2.1]), max_eq_right (by linarith [r.2.2])]
    · refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun r => ?_))
      · show E.structureMap n (clamp (sweep 0 _ _), p.1.1) =
          E.structureMap n (clamp (2 * t - 3 / 2), p.1.1)
        rw [sweep_zero, max_eq_right (by linarith)]
        norm_num
        ring_nf
      · show F.structureMap n (clamp (sweep 0 _ _), p.1.2 (clamp (sweep 0 _ _))) =
          F.structureMap n (σ (r * σ (clamp (2 * t - 3 / 2))), φ.app n p.1.1)
        rw [sweep_zero, sweep_zero, max_eq_right (by linarith), min_eq_left (by linarith),
          clamp_of_ge (show (1 / 2 : ℝ) ≤ 1 - 1 / 2 by norm_num), p.2.2]
        refine congrArg (fun a => F.structureMap n (a, _)) (Subtype.ext ?_)
        rw [coe_clamp, unitInterval.coe_symm_eq, Set.Icc.coe_mul, unitInterval.coe_symm_eq,
          coe_clamp, show 2 * (t : ℝ) - 3 / 2 + 1 / 2 = 2 * t - 1 by ring,
          min_eq_right (show 2 * (t : ℝ) - 1 ≤ 1 by linarith),
          max_eq_right (show (0 : ℝ) ≤ 2 * t - 1 by linarith)]
        have h₁ : 0 ≤ (r : ℝ) * (1 - (2 * t - 1)) := mul_nonneg r.2.1 (by linarith)
        have h₂ : (r : ℝ) * (1 - (2 * t - 1)) ≤ 1 := mul_le_one₀ r.2.2 (by linarith) (by linarith)
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        ring
  · suffices ∀ (p : FibreSpace φ n) (t : I),
        K ((1, t), p) = fibreStructure φ (t, p) from this _ _
    intro p t
    refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun r => ?_))
    · show E.structureMap n (clamp (sweep 1 _ ((t : ℝ) - 1 / 2)), p.1.1) =
        E.structureMap n (t, p.1.1)
      rw [sweep_one, clamp_sub]
    · show F.structureMap n (clamp (sweep 1 _ ((t : ℝ) - 1 / 2)),
          p.1.2 (clamp (sweep 1 _ ((r : ℝ) - 1 / 2)))) = F.structureMap n (t, p.1.2 r)
      rw [sweep_one, sweep_one, clamp_sub, clamp_sub]
  · refine Eq.trans ?_ ((loopBack φ (mapLoop (fibreToCofibreLoop φ) v)).2 y hy).symm
    obtain ⟨i, hi⟩ := hy
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun r => ?_))
      · refine E.structureMap_collapse n _ _ ((clamp_end ?_).imp id Or.inl)
        rcases side w 1 (y 0) hi with h | h
        · exact h
        · exact (top (w, y 0)).elim id fun h' => absurd h (by linarith)
      · exact (side w r (y 0) hi).elim
          (fun h => F.structureMap_collapse n _ _ ((clamp_end h).imp id Or.inl))
          fun h => F.structureMap_collapse n _ _ (Or.inr (Or.inr
            ((congrArg (v (Fin.tail y)).1.2 (clamp_of_le h)).trans (v (Fin.tail y)).2.1)))
    · have hv : v (Fin.tail y) = (homotopyFibre φ).base n := v.2 _ ⟨i, hi⟩
      show K ((w, y 0), v (Fin.tail y)) = _
      rw [hv]
      exact Subtype.ext (Prod.ext (E.structureMap_collapse n _ _ (Or.inr (Or.inr rfl)))
        (ContinuousMap.ext fun r => F.structureMap_collapse n _ _ (Or.inr (Or.inr rfl))))

/-- Two loops in a loop spectrum are homotopic by a homotopy of their values. -/
theorem homotopic_of_values {T : Spectrum} {N M : ℕ}
    (A B : Ω^ (Fin M) (T.loop.space N) (T.loop.base N))
    (K : C((I × (Fin M → I)) × I, T.space N))
    (h₀ : ∀ y u, K ((0, y), u) = asPath (A y) u) (h₁ : ∀ y u, K ((1, y), u) = asPath (B y) u)
    (hu : ∀ w y, ∀ u : I, u = 0 ∨ u = 1 → K ((w, y), u) = T.base N)
    (hy : ∀ w, ∀ y ∈ Cube.boundary (Fin M), ∀ u, K ((w, y), u) = T.base N) :
    GenLoop.Homotopic A B := by
  refine ⟨⟨⟨⟨fun q => (⟨⟨fun u => K (q, u), (map_continuous K).comp
      (continuous_const.prodMk continuous_id)⟩, hu _ _ 0 (Or.inl rfl), hu _ _ 1 (Or.inr rfl)⟩ :
      Path (T.base N) (T.base N)), Path.continuous_uncurry_iff.1 (map_continuous K)⟩,
    fun y => Path.ext (funext fun u => h₀ y u), fun y => Path.ext (funext fun u => h₁ y u)⟩,
    fun w y hb => Path.ext (funext fun u => ?_)⟩⟩
  exact (hy w y hb u).trans (congrArg (fun p => asPath p u) (A.2 y hb)).symm

/-- Going back to the fibre and then to the loops of the cone is homotopic to suspension. -/
theorem homotopic_fibreToCofibreLoop_loopBack {m : ℕ}
    (l : Ω^ (Fin m) ((cofibre φ).loop.space n) ((cofibre φ).loop.base n)) :
    GenLoop.Homotopic (mapLoop (fibreToCofibreLoop φ) (loopBack φ l))
      ((cofibre φ).loop.suspendLoop l) := by
  let f : C((I × I) × I, ℝ) := ⟨fun q => sweep q.1.1
      (1 / 2 - min 1 (2 * (q.1.2 : ℝ)) * (1 - (q.2 : ℝ))) (1 / 2 - (q.1.2 : ℝ)),
    continuous_sweep (by fun_prop) (by fun_prop) (by fun_prop)⟩
  let g : C((I × I) × I, ℝ) := ⟨fun q => sweep q.1.1
      (max 0 (2 * (q.1.2 : ℝ) - 1) - 1 / 2) ((q.2 : ℝ) - 1 / 2),
    continuous_sweep (by fun_prop) (by fun_prop) (by fun_prop)⟩
  have top : ∀ z, OutsideDown (f (z, 1)) (g (z, 1)) := fun ⟨w, u⟩ => by
    refine sweep_outsideDown (Or.inl (by norm_num)) (Or.inr (by norm_num)) (fun τ h₀ h₁ => ?_) w
    have h2 := u.2.2
    have h0 := u.2.1
    by_cases hf : (1 / 32 : ℝ) ≤ (1 - τ) * (1 / 2) + τ * (1 / 2 - u)
    · left; rw [le_abs]; left; norm_num; nlinarith
    · right
      push Not at hf
      have : 2 * (u : ℝ) - 1 ≤ max 0 (2 * (u : ℝ) - 1) := le_max_right _ _
      have hp : 15 / 32 ≤ τ * (u : ℝ) := by linarith
      have hs : 13 / 10 ≤ τ + (u : ℝ) := by nlinarith [sq_nonneg ((u : ℝ) - τ)]
      norm_num
      nlinarith [sq_nonneg ((u : ℝ) - τ), mul_nonneg (show (0 : ℝ) ≤ τ + u - 13 / 10 by linarith)
        (show (0 : ℝ) ≤ 2 - (τ + u) by linarith), mul_le_mul_of_nonneg_left this
        (show (0 : ℝ) ≤ 1 - τ by linarith)]
  have bottom : ∀ z, OutsideUp (f (z, 0)) (g (z, 0)) := fun ⟨w, u⟩ => by
    refine sweep_outsideUp ?_ (Or.inr (by norm_num)) (fun τ h₀ h₁ => ?_) w
    · rcases le_total (2 * (u : ℝ)) 1 with h | h
      · right; rw [max_eq_left (by linarith)]; norm_num
      · left; rw [min_eq_left h]; norm_num
    · have h2 := u.2.2
      rcases le_or_gt (2 * (u : ℝ)) 1 with h | h
      · right; rw [max_eq_left (by linarith)]; norm_num; nlinarith
      · rcases le_or_gt τ (9 / 16) with hτ | hτ
        · left
          rw [min_eq_left h.le, le_abs]
          right; norm_num
          nlinarith
        · right; rw [max_eq_right (by linarith)]; norm_num; nlinarith
  have side : ∀ w s : I, ∀ u : I, u = 0 ∨ u = 1 →
      OutsideDown (f ((w, u), s)) (g ((w, u), s)) := fun w s u hu => by
    have hs := s.2.1
    have hs' := s.2.2
    rcases hu with rfl | rfl
    · refine sweep_outsideDown (Or.inl (by norm_num)) (Or.inl (by norm_num)) (fun τ h₀ h₁ => ?_) w
      left; rw [le_abs]; left; norm_num; nlinarith
    · refine sweep_outsideDown (Or.inr (by norm_num)) (Or.inl (by norm_num)) (fun τ h₀ h₁ => ?_) w
      by_cases hg : (1 / 32 : ℝ) ≤ (1 - τ) * (1 / 2) + τ * ((s : ℝ) - 1 / 2)
      · right; norm_num; nlinarith
      · left
        push Not at hg
        have hp : 15 / 32 ≤ τ * (1 - (s : ℝ)) := by linarith
        have hτ : (15 / 32 : ℝ) ≤ τ := hp.trans (mul_le_of_le_one_right h₀ (by linarith))
        have hq : (15 / 32 : ℝ) ≤ 1 - s := hp.trans (mul_le_of_le_one_left (by linarith) h₁)
        rw [le_abs]; right; norm_num
        nlinarith [mul_le_mul (show 1 - τ ≤ 17 / 32 by linarith)
          (show (s : ℝ) ≤ 17 / 32 by linarith) hs (by norm_num)]
  let K := coneMove φ (n := n) f g top bottom
  have hK : ∀ w u, (u = 0 ∨ u = 1) → ∀ c, K ((w, u), c) = (cofibre φ).base (n + 1) :=
    fun w u hu c => by
      induction c using cofibre_induction with
      | cone s x =>
        show coneMap φ (n + 1)
            (clamp (g ((w, u), s)), E.structureMap n (clamp (f ((w, u), s)), x)) =
          coneTarget φ (n + 1) (F.base (n + 1))
        rcases side w s u hu with h | h
        · rw [E.structureMap_collapse n _ _ ((clamp_end h).imp id Or.inl), coneMap_base]
        · rw [clamp_of_ge h, coneMap_one]
      | target y =>
        refine congrArg (coneTarget φ (n + 1))
          (F.structureMap_collapse n _ _ ((clamp_end ?_).imp id Or.inl))
        rcases side w 0 u hu with h | h
        · exact h
        · exact (bottom (w, u)).elim id fun h' => absurd h (by linarith)
  have hbase : ∀ z, K (z, (cofibre φ).base n) = (cofibre φ).base (n + 1) := fun z =>
    congrArg (coneTarget φ (n + 1)) (F.structureMap_collapse n _ _ (Or.inr (Or.inr rfl)))
  -- the homotopy of the square, then a quarter turn
  let mid : Ω^ (Fin (m + 1)) ((cofibre φ).loop.space (n + 1)) ((cofibre φ).loop.base (n + 1)) :=
    ⟨⟨fun y => (⟨⟨fun u => (cofibre φ).structureMap n (σ u, asPath (l (Fin.tail y)) (y 0)),
        (map_continuous _).comp (unitInterval.continuous_symm.prodMk continuous_const)⟩,
        (cofibre φ).structureMap_collapse n _ _ (Or.inr (Or.inl unitInterval.symm_zero)),
        (cofibre φ).structureMap_collapse n _ _ (Or.inl unitInterval.symm_one)⟩ :
          Path ((cofibre φ).base (n + 1)) ((cofibre φ).base (n + 1))),
      Path.continuous_uncurry_iff.1 ((map_continuous ((cofibre φ).structureMap n)).comp
        ((unitInterval.continuous_symm.comp continuous_snd).prodMk
          (Continuous.eval (F := Path ((cofibre φ).base n) ((cofibre φ).base n))
            ((l.1.continuous.comp (continuous_pi fun i => continuous_apply i.succ)).comp
              continuous_fst)
            ((continuous_apply 0).comp continuous_fst))))⟩,
      fun y ⟨i, hi⟩ => Path.ext (funext fun u => by
        refine (cofibre φ).structureMap_collapse n _ _ (Or.inr (Or.inr ?_))
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
        · rcases hi with hi | hi <;> rw [hi]
          · exact (asPath (l (Fin.tail y))).source
          · exact (asPath (l (Fin.tail y))).target
        · exact congrArg (fun p => asPath p (y 0)) (l.2 (Fin.tail y) ⟨i, hi⟩))⟩
  have hl : Continuous fun q : (I × (Fin (m + 1) → I)) × I =>
      asPath (l (Fin.tail q.1.2)) :=
    l.1.continuous.comp (continuous_pi fun i =>
      (continuous_apply i.succ).comp (continuous_snd.comp continuous_fst))
  refine GenLoop.Homotopic.trans (g := mid) (homotopic_of_values _ _
    ⟨fun q => K ((q.1.1, q.2), asPath (l (Fin.tail q.1.2)) (q.1.2 0)), (map_continuous K).comp
      (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
        (hl.eval ((continuous_apply 0).comp (continuous_snd.comp continuous_fst))))⟩
    (fun y u => ?_) (fun y u => ?_) (fun w y u hu => hK w u hu _) fun w y hy u => ?_) ?_
  · show K ((0, u), asPath (l (Fin.tail y)) (y 0)) =
      fibreCofibreLoop φ (cofibreToFibre φ n (asPath (l (Fin.tail y)) (y 0))) u
    rw [fibreCofibreLoop_apply]
    generalize asPath (l (Fin.tail y)) (y 0) = c
    have hu := u.2.1
    have hu' := u.2.2
    induction c using cofibre_induction with
    | cone s x =>
      show coneMap φ (n + 1) (clamp (sweep 0 _ _), E.structureMap n (clamp (sweep 0 _ _), x)) = _
      rw [sweep_zero, sweep_zero]
      split_ifs with h
      · rw [max_eq_left (by linarith), min_eq_right (by linarith), clamp_of_le (by norm_num),
          coneMap_zero, φ.comm]
        refine congrArg (fun a => coneTarget φ (n + 1) (F.structureMap n (a, φ.app n x)))
          (Subtype.ext ?_)
        have h₁ : 0 ≤ 2 * (u : ℝ) * (1 - s) := mul_nonneg (by linarith) (by linarith [s.2.2])
        have h₂ : 2 * (u : ℝ) * (1 - s) ≤ 1 :=
          mul_le_one₀ (by linarith) (by linarith [s.2.2]) (by linarith [s.2.1])
        simp only [coe_clamp, unitInterval.coe_symm_eq, Set.Icc.coe_mul, sub_add_cancel]
        rw [min_eq_right (show 2 * (u : ℝ) ≤ 1 by linarith),
          max_eq_right (show (0 : ℝ) ≤ 2 * u by linarith), min_eq_right (by linarith),
          max_eq_right (by linarith)]
        ring
      · rw [max_eq_right (by linarith), min_eq_left (by linarith),
          show 1 / 2 - 1 * (1 - (s : ℝ)) = s - 1 / 2 by ring, clamp_sub,
          show 2 * (u : ℝ) - 1 - 1 / 2 = 2 * u - 3 / 2 by ring]
        rfl
    | target z =>
      show coneTarget φ (n + 1) (F.structureMap n (clamp (sweep 0 _ _), z)) = _
      rw [sweep_zero]
      split_ifs with h
      · rw [min_eq_right (by linarith)]
        refine congrArg (fun a => coneTarget φ (n + 1) (F.structureMap n (a, z))) (Subtype.ext ?_)
        rw [coe_clamp, unitInterval.coe_symm_eq, coe_clamp, sub_add_cancel]
        norm_num
        rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right (by linarith),
          max_eq_right (by linarith)]
        ring
      · rw [min_eq_left (by linarith), clamp_of_le (by norm_num),
          F.structureMap_collapse n _ _ (Or.inl rfl)]
        exact (coneMap_base φ _).symm
  · show K ((1, u), asPath (l (Fin.tail y)) (y 0)) =
      (cofibre φ).structureMap n (σ u, asPath (l (Fin.tail y)) (y 0))
    generalize asPath (l (Fin.tail y)) (y 0) = c
    have e : clamp (1 / 2 - (u : ℝ)) = σ u := by
      rw [show 1 / 2 - (u : ℝ) = ((σ u : I) : ℝ) - 1 / 2 by rw [unitInterval.coe_symm_eq]; ring,
        clamp_sub]
    induction c using cofibre_induction with
    | cone s x =>
      show coneMap φ (n + 1) (clamp (sweep 1 _ _), E.structureMap n (clamp (sweep 1 _ _), x)) = _
      rw [sweep_one, sweep_one, clamp_sub, e]
      rfl
    | target z =>
      show coneTarget φ (n + 1) (F.structureMap n (clamp (sweep 1 _ _), z)) = _
      rw [sweep_one, e]
      rfl
  · refine Eq.trans (congrArg (fun c => K ((w, u), c)) ?_) (hbase _)
    show asPath (l (Fin.tail y)) (y 0) = (cofibre φ).base n
    obtain ⟨i, hi⟩ := hy
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · rcases hi with hi | hi <;> rw [hi]
      · exact (asPath (l (Fin.tail y))).source
      · exact (asPath (l (Fin.tail y))).target
    · exact congrArg (fun p => asPath p (y 0)) (l.2 (Fin.tail y) ⟨i, hi⟩)
  -- the quarter turn
  let a : I → I → I → ℝ := fun w t u => sweep w (1 / 2 - (u : ℝ)) ((t : ℝ) - 1 / 2)
  let b : I → I → I → ℝ := fun w t u => sweep w ((t : ℝ) - 1 / 2) ((u : ℝ) - 1 / 2)
  have turn : ∀ w t u : I, (t = 0 ∨ t = 1 ∨ u = 0 ∨ u = 1) →
      OutsideSquare (a w t u) (b w t u) := fun w t u h => by
    have ht := t.2.1
    have ht' := t.2.2
    have hu := u.2.1
    have hu' := u.2.2
    refine sweep_mem (C := OutsideSquare)
      (fun _ _ _ hk => Or.imp (abs_mul_le hk) (abs_mul_le hk)) ?_ ?_ (fun τ h₀ h₁ => ?_) w
    · rcases h with rfl | rfl | rfl | rfl <;> norm_num [OutsideSquare]
    · rcases h with rfl | rfl | rfl | rfl <;> norm_num [OutsideSquare]
    · by_contra hc
      simp only [OutsideSquare, not_or, not_le, abs_lt] at hc
      obtain ⟨⟨c₁, c₂⟩, c₃, c₄⟩ := hc
      rcases h with rfl | rfl | rfl | rfl <;> simp only [Set.Icc.coe_zero, Set.Icc.coe_one] at * <;>
        nlinarith [sq_nonneg (τ - 1 / 2)]
  refine homotopic_of_values _ _
    ⟨fun q => (cofibre φ).structureMap n (clamp (a q.1.1 (q.1.2 0) q.2),
        asPath (l (Fin.tail q.1.2)) (clamp (b q.1.1 (q.1.2 0) q.2))),
      (map_continuous _).comp ((continuous_clamp.comp (continuous_sweep (by fun_prop)
        (by fun_prop) (by fun_prop))).prodMk (hl.eval (continuous_clamp.comp
          (continuous_sweep (by fun_prop) (by fun_prop) (by fun_prop)))))⟩
    (fun y u => ?_) (fun y u => ?_) (fun w y u hu => ?_) fun w y hy u => ?_
  · show (cofibre φ).structureMap n (clamp (sweep 0 _ _), asPath _ (clamp (sweep 0 _ _))) =
      (cofibre φ).structureMap n (σ u, asPath (l (Fin.tail y)) (y 0))
    rw [sweep_zero, sweep_zero, clamp_sub,
      show 1 / 2 - (u : ℝ) = ((σ u : I) : ℝ) - 1 / 2 by rw [unitInterval.coe_symm_eq]; ring,
      clamp_sub]
  · show (cofibre φ).structureMap n (clamp (sweep 1 _ _), asPath _ (clamp (sweep 1 _ _))) =
      (cofibre φ).structureMap n (y 0, asPath (l (Fin.tail y)) u)
    rw [sweep_one, sweep_one, clamp_sub, clamp_sub]
  all_goals
    show (cofibre φ).structureMap n (clamp (a w (y 0) u),
      asPath (l (Fin.tail y)) (clamp (b w (y 0) u))) = _
  · refine (turn w (y 0) u (Or.inr (Or.inr hu))).elim
      (fun h => (cofibre φ).structureMap_collapse n _ _ ((clamp_end h).imp id Or.inl))
      fun h => (cofibre φ).structureMap_collapse n _ _ (Or.inr (Or.inr ?_))
    rcases clamp_end h with h | h <;> rw [h]
    · exact (asPath (l (Fin.tail y))).source
    · exact (asPath (l (Fin.tail y))).target
  · obtain ⟨i, hi⟩ := hy
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · refine (turn w (y 0) u (hi.imp id Or.inl)).elim
        (fun h => (cofibre φ).structureMap_collapse n _ _ ((clamp_end h).imp id Or.inl))
        fun h => (cofibre φ).structureMap_collapse n _ _ (Or.inr (Or.inr ?_))
      rcases clamp_end h with h | h <;> rw [h]
      · exact (asPath (l (Fin.tail y))).source
      · exact (asPath (l (Fin.tail y))).target
    · exact (cofibre φ).structureMap_collapse n _ _ (Or.inr (Or.inr
        (congrArg (fun p => asPath p (clamp (b w (y 0) u))) (l.2 (Fin.tail y) ⟨i, hi⟩))))

/-- The map from the homotopy fibre to the loops of the cone is a stable equivalence. -/
theorem fibreToCofibreLoop_mem : stableEquivalences (fibreToCofibreLoop φ) := by
  intro k
  let p : (homotopyFibre φ).StableHomotopyGroup k →+ (cofibre φ).loop.StableHomotopyGroup k :=
    stableHomotopyHom (fibreToCofibreLoop φ) k
  refine ⟨(injective_iff_map_eq_zero p).2 fun c hc => ?_, fun c => ?_⟩
  · obtain ⟨a⟩ := c
    obtain ⟨j, hj⟩ : IsEventuallyNull (a.map (fibreToCofibreLoop φ)) :=
      (congrArg isNullClass hc).mpr ⟨0, .refl _⟩
    rw [← Representative.map_suspendIter] at hj
    show StableHomotopyGroup.mk a = _
    rw [← StableHomotopyGroup.mk_suspendIter j a]
    generalize a.suspendIter j = b at hj ⊢
    obtain ⟨N, M, h, v⟩ := b
    refine mk_eq_const (E := homotopyFibre φ) ⟨1, ?_⟩ _
    show GenLoop.Homotopic ((homotopyFibre φ).suspendLoop v) GenLoop.const
    refine (homotopic_loopBack_fibreToCofibreLoop φ v).symm.trans
      ((homotopic_loopBack φ (show GenLoop.Homotopic (mapLoop (fibreToCofibreLoop φ) v)
        GenLoop.const from hj)).trans ?_)
    exact Eq.subst (motive := GenLoop.Homotopic _)
      (GenLoop.ext _ _ fun y => cofibreToFibre_base φ N) (GenLoop.Homotopic.refl _)
  · obtain ⟨N, M, h, l⟩ := c
    refine ⟨.mk ⟨N + 1, M + 1, by push_cast; omega, loopBack φ l⟩, ?_⟩
    exact (Quot.sound (Step.homotopic _ (homotopic_fibreToCofibreLoop_loopBack φ l))).trans
      (Quot.sound (Step.suspend (⟨N, M, h, l⟩ : (cofibre φ).loop.Representative k))).symm

end Spectrum

end StableHomotopy

end Canon

end
