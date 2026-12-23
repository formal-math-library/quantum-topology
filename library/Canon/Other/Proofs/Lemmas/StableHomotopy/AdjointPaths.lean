import Canon.Other.Proofs.Lemmas.StableHomotopy.InducedMap
import Canon.Other.Proofs.Lemmas.StableHomotopy.LoopCoordinates
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereRepresents

/-!
# Mapping paths of the adjoint structure maps

The adjoint structure maps of a spectrum, with the loop coordinate reversed in the odd levels,
commute with the structure maps up to the quarter turn that exchanges two suspension coordinates.
The mapping paths of these maps form a spectrum with stable equivalences to the spectrum and to
the loops of its shift, natural in the spectrum. The first is shown here to be one.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace Spectrum

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

variable {E F : Spectrum}

/-- The time reversed `n` times. -/
def flipTime : ℕ → I → I
  | 0, t => t
  | n + 1, t => σ (flipTime n t)

theorem continuous_flipTime : ∀ n, Continuous (flipTime n)
  | 0 => continuous_id
  | n + 1 => unitInterval.continuous_symm.comp (continuous_flipTime n)

theorem flipTime_ends : ∀ (n : ℕ) {t : I}, t = 0 ∨ t = 1 → flipTime n t = 0 ∨ flipTime n t = 1
  | 0, _, h => h
  | n + 1, t, h => by
    rcases flipTime_ends n h with e | e <;> simp [flipTime, e]

theorem app_levelCast (φ : E ⟶ F) {i j : ℕ} (h : i = j) (y : E.space i) :
    φ.app j (E.levelCast h y) = F.levelCast h (φ.app i y) := by
  subst h; rfl

/-- The adjoint of a structure map, with time reversed in the odd levels. -/
def adjointApp (E : Spectrum) (n : ℕ) (x : E.space n) (t : I) : E.space (1 + n) :=
  E.levelCast (Nat.add_comm n 1) (E.structureMap n (flipTime n t, x))

/-- The quarter turn between the two composites of an adjoint structure map with a structure map. -/
def adjointTurn (E : Spectrum) (n : ℕ) (p : ((I × E.space n) × I) × I) :
    E.space (1 + n + 1) :=
  E.levelCast (congrArg (· + 1) (Nat.add_comm n 1)) (E.structureMap (n + 1)
    ((turnPair ((1 - (p.1.2 : ℝ)) * (Real.pi / 2)) (p.1.1.1, flipTime n p.2)).1,
      E.structureMap n ((turnPair ((1 - (p.1.2 : ℝ)) * (Real.pi / 2)) (p.1.1.1, flipTime n p.2)).2,
        p.1.1.2)))

theorem continuous_adjointTurn (n : ℕ) : Continuous (E.adjointTurn n) := by
  have hr : Continuous fun p : ((I × E.space n) × I) × I =>
      turnPair ((1 - (p.1.2 : ℝ)) * (Real.pi / 2)) (p.1.1.1, flipTime n p.2) :=
    continuous_turnPair.comp
      (f := fun p : ((I × E.space n) × I) × I =>
        ((1 - (p.1.2 : ℝ)) * (Real.pi / 2), (p.1.1.1, flipTime n p.2)))
      ((by fun_prop : Continuous fun p : ((I × E.space n) × I) × I =>
          (1 - (p.1.2 : ℝ)) * (Real.pi / 2)).prodMk
        ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
          ((continuous_flipTime n).comp continuous_snd)))
  exact (map_continuous _).comp ((map_continuous (E.structureMap (n + 1))).comp
    (hr.fst.prodMk ((map_continuous (E.structureMap n)).comp
      (hr.snd.prodMk (continuous_snd.comp (continuous_fst.comp continuous_fst))))))

theorem adjointTurn_collapse (n : ℕ) (s u t : I) (x : E.space n)
    (h : (s = 0 ∨ s = 1 ∨ x = E.base n) ∨ t = 0 ∨ t = 1) :
    E.adjointTurn n (((s, x), u), t) = E.base (1 + n + 1) := by
  refine (congrArg (E.levelCast _) ?_).trans (E.levelCast_base _)
  have hb : (s = 0 ∨ s = 1) ∨ flipTime n t = 0 ∨ flipTime n t = 1 ∨ x = E.base n := by
    rcases h with (h | h | h) | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inr (.inr h))
    · exact .inr ((flipTime_ends n h).imp_right .inl)
  rcases hb with h | h | h | h
  case inr.inr.inr =>
    exact E.structureMap_collapse _ _ _ (.inr (.inr (E.structureMap_collapse n _ _ (.inr (.inr h)))))
  all_goals
    rcases turnPair_boundary ((1 - (u : ℝ)) * (Real.pi / 2)) (z := (s, flipTime n t))
      (by first | exact .inl h | exact .inr (.inl h) | exact .inr (.inr h)) with (e | e) | e | e
    · exact E.structureMap_collapse _ _ _ (.inl e)
    · exact E.structureMap_collapse _ _ _ (.inr (.inl e))
    · exact E.structureMap_collapse _ _ _ (.inr (.inr (E.structureMap_collapse n _ _ (.inl e))))
    · exact E.structureMap_collapse _ _ _
        (.inr (.inr (E.structureMap_collapse n _ _ (.inr (.inl e)))))

theorem adjointTurn_zero (n : ℕ) (s t : I) (x : E.space n) :
    E.adjointTurn n (((s, x), 0), t) = E.adjointApp (n + 1) (E.structureMap n (s, x)) t := by
  simp only [adjointTurn, adjointApp, flipTime, Set.Icc.coe_zero, sub_zero, one_mul,
    turnPair_quarter]

theorem adjointTurn_one (n : ℕ) (s t : I) (x : E.space n) :
    E.adjointTurn n (((s, x), 1), t) = E.structureMap (1 + n) (s, E.adjointApp n x t) := by
  simp only [adjointTurn, adjointApp, Set.Icc.coe_one, sub_self, zero_mul, turnPair_zero]
  exact E.levelCast_structureMap _ _ _ _

/-- The mapping paths of the adjoint structure map in a level: a point and a moving loop that
starts at the adjoint of the point. -/
def AdjointPathSpace (E : Spectrum) (n : ℕ) : Type :=
  {z : E.space n × C(I × I, E.space (1 + n)) // (∀ t, z.2 (0, t) = E.adjointApp n z.1 t) ∧
    ∀ u, z.2 (u, 0) = E.base (1 + n) ∧ z.2 (u, 1) = E.base (1 + n)}

instance (E : Spectrum) (n : ℕ) : TopologicalSpace (E.AdjointPathSpace n) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

theorem adjointApp_base (n : ℕ) (t : I) : E.adjointApp n (E.base n) t = E.base (1 + n) :=
  (congrArg (E.levelCast _) (E.structureMap_collapse n _ _ (.inr (.inr rfl)))).trans
    (E.levelCast_base _)

theorem adjointApp_ends (n : ℕ) (x : E.space n) {t : I} (h : t = 0 ∨ t = 1) :
    E.adjointApp n x t = E.base (1 + n) :=
  (congrArg (E.levelCast _) (E.structureMap_collapse n _ _
    ((flipTime_ends n h).imp_right .inl))).trans (E.levelCast_base _)

theorem continuous_adjointApp (n : ℕ) :
    Continuous fun p : E.space n × I => E.adjointApp n p.1 p.2 :=
  (map_continuous _).comp ((map_continuous _).comp
    (((continuous_flipTime n).comp continuous_snd).prodMk continuous_fst))

/-- The moving loop of the image of a point of the mapping paths under a structure map: the
quarter turn, then the given loop suspended. -/
def stepPath (E : Spectrum) (n : ℕ) (p : ((I × E.AdjointPathSpace n) × I) × I) :
    E.space (1 + n + 1) :=
  if (p.1.2 : ℝ) ≤ 1 / 2 then
    E.adjointTurn n (((p.1.1.1, p.1.1.2.1.1), Set.projIcc 0 1 zero_le_one (2 * p.1.2)), p.2)
  else E.structureMap (1 + n)
    (p.1.1.1, p.1.1.2.1.2 (Set.projIcc 0 1 zero_le_one (2 * p.1.2 - 1), p.2))

theorem continuous_stepPath (n : ℕ) : Continuous (E.stepPath n) := by
  have hz : Continuous fun p : ((I × E.AdjointPathSpace n) × I) × I => p.1.1.2.1 :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))
  have hs : Continuous fun p : ((I × E.AdjointPathSpace n) × I) × I => p.1.1.1 :=
    continuous_fst.comp (continuous_fst.comp continuous_fst)
  have hu : Continuous fun p : ((I × E.AdjointPathSpace n) × I) × I => (p.1.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  refine continuous_if_le hu continuous_const ?_ ?_ fun p hp => ?_
  · exact ((E.continuous_adjointTurn n).comp (((hs.prodMk hz.fst).prodMk
      (continuous_projIcc.comp (continuous_const.mul hu))).prodMk continuous_snd)).continuousOn
  · exact ((map_continuous _).comp (hs.prodMk (hz.snd.eval
      ((continuous_projIcc.comp ((continuous_const.mul hu).sub continuous_const)).prodMk
        continuous_snd)))).continuousOn
  · rw [hp, Set.projIcc_of_right_le _ (by norm_num : (1 : ℝ) ≤ 2 * (1 / 2)),
      Set.projIcc_of_le_left _ (by norm_num : (2 : ℝ) * (1 / 2) - 1 ≤ 0)]
    exact (adjointTurn_one n _ _ _).trans
      (congrArg (fun y => E.structureMap (1 + n) (p.1.1.1, y)) (p.1.1.2.2.1 p.2).symm)

/-- The moving loop of the image of a point, as a continuous map. -/
def stepMap (E : Spectrum) (n : ℕ) (a : I × E.AdjointPathSpace n) :
    C(I × I, E.space (1 + (n + 1))) :=
  ⟨fun q => E.stepPath n ((a, q.1), q.2), (E.continuous_stepPath n).comp
    ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)⟩

theorem stepPath_collapse (n : ℕ) (s : I) (z : E.AdjointPathSpace n) (u t : I)
    (h : (s = 0 ∨ s = 1) ∨ t = 0 ∨ t = 1) :
    E.stepPath n (((s, z), u), t) = E.base (1 + n + 1) := by
  unfold stepPath
  dsimp only
  split_ifs
  · exact adjointTurn_collapse n _ _ _ _ (h.imp_left (Or.imp_right .inl))
  · rcases h with (h | h) | h | h
    · exact E.structureMap_collapse _ _ _ (.inl h)
    · exact E.structureMap_collapse _ _ _ (.inr (.inl h))
    · subst h; exact E.structureMap_collapse _ _ _ (.inr (.inr (z.2.2 _).1))
    · subst h; exact E.structureMap_collapse _ _ _ (.inr (.inr (z.2.2 _).2))

theorem stepMap_spec (n : ℕ) (a : I × E.AdjointPathSpace n) :
    (∀ t, E.stepMap n a (0, t) = E.adjointApp (n + 1) (E.structureMap n (a.1, a.2.1.1)) t) ∧
      ∀ u, E.stepMap n a (u, 0) = E.base (1 + (n + 1)) ∧
        E.stepMap n a (u, 1) = E.base (1 + (n + 1)) := by
  refine ⟨fun t => ?_, fun u => ⟨stepPath_collapse n _ _ _ _ (.inr (.inl rfl)),
    stepPath_collapse n _ _ _ _ (.inr (.inr rfl))⟩⟩
  show E.stepPath n ((a, 0), t) = _
  unfold stepPath
  dsimp only
  rw [if_pos (by norm_num), Set.Icc.coe_zero, mul_zero, Set.projIcc_left]
  exact adjointTurn_zero n _ _ _

/-- The mapping paths of the adjoint structure maps, as a spectrum. -/
def adjointPaths (E : Spectrum) : Spectrum where
  space n := TopCat.of (E.AdjointPathSpace n)
  base n := (⟨(E.base n, ContinuousMap.const _ (E.base (1 + n))),
    fun t => (adjointApp_base n t).symm, fun _ => ⟨rfl, rfl⟩⟩ : E.AdjointPathSpace n)
  structureMap n := ⟨fun a : I × E.AdjointPathSpace n =>
      (⟨(E.structureMap n (a.1, a.2.1.1), E.stepMap n a), stepMap_spec n a⟩ :
        E.AdjointPathSpace (n + 1)),
    Continuous.subtype_mk (Continuous.prodMk
      ((map_continuous _).comp (continuous_fst.prodMk
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))))
      (ContinuousMap.continuous_of_continuous_uncurry (E.stepMap n) ((E.continuous_stepPath n).comp
        ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd))))) _⟩
  structureMap_collapse n s (z : E.AdjointPathSpace n) h := Subtype.ext (Prod.ext
    (E.structureMap_collapse n _ _ (h.imp id (Or.imp id fun e => by subst e; rfl)))
    (ContinuousMap.ext fun q => by
      show E.stepPath n (((s, z), q.1), q.2) = E.base (1 + n + 1)
      rcases h with h | h | h
      · exact stepPath_collapse n _ _ _ _ (.inl (.inl h))
      · exact stepPath_collapse n _ _ _ _ (.inl (.inr h))
      · subst h
        unfold stepPath
        dsimp only
        split_ifs
        · exact adjointTurn_collapse n _ _ _ _ (.inl (.inr (.inr rfl)))
        · exact E.structureMap_collapse _ _ _ (.inr (.inr rfl))))

/-- The point of a point of the mapping paths. -/
def adjointPathsPoint (E : Spectrum) : E.adjointPaths ⟶ E where
  app n := ⟨fun z : E.AdjointPathSpace n => z.1.1, continuous_fst.comp continuous_subtype_val⟩
  map_base _ := rfl
  comm _ _ _ := rfl

/-- The loop at the end of a point of the mapping paths. -/
def adjointPathsEnd (E : Spectrum) : E.adjointPaths ⟶ (E.shift 1).loop where
  app n := ⟨fun z : E.AdjointPathSpace n => (⟨⟨fun t => z.1.2 (1, t), (map_continuous z.1.2).comp
      (continuous_const.prodMk continuous_id)⟩, (z.2.2 1).1, (z.2.2 1).2⟩ :
        Path (E.base (1 + n)) (E.base (1 + n))),
    Path.continuous_uncurry_iff.1 (Continuous.eval
      (f := fun a : E.AdjointPathSpace n × I => a.1.1.2) (g := fun a => ((1 : I), a.2))
      ((continuous_snd.comp continuous_subtype_val).comp continuous_fst)
      (continuous_const.prodMk continuous_snd))⟩
  map_base _ := Path.ext rfl
  comm n s (z : E.AdjointPathSpace n) := Path.ext (funext fun t => by
    show E.stepPath n (((s, z), 1), t) = E.structureMap (1 + n) (s, z.1.2 (1, t))
    unfold stepPath
    dsimp only
    rw [if_neg (by norm_num), Set.Icc.coe_one,
      Set.projIcc_of_right_le _ (by norm_num : (1 : ℝ) ≤ 2 * 1 - 1)]
    rfl)

theorem app_adjointApp (φ : E ⟶ F) (n : ℕ) (x : E.space n) (t : I) :
    φ.app (1 + n) (E.adjointApp n x t) = F.adjointApp n (φ.app n x) t := by
  rw [adjointApp, app_levelCast, φ.comm]
  rfl

theorem app_adjointTurn (φ : E ⟶ F) (n : ℕ) (s u t : I) (x : E.space n) :
    φ.app (1 + n + 1) (E.adjointTurn n (((s, x), u), t)) =
      F.adjointTurn n (((s, φ.app n x), u), t) := by
  rw [adjointTurn, app_levelCast, φ.comm, φ.comm]
  rfl

/-- The image of a point of the mapping paths under a map of spectra. -/
def adjointPathsApp (φ : E ⟶ F) (n : ℕ) (z : E.AdjointPathSpace n) : F.AdjointPathSpace n :=
  ⟨(φ.app n z.1.1, ((φ.app (1 + n) : C(E.space (1 + n), F.space (1 + n)))).comp z.1.2),
    fun t => (congrArg (φ.app (1 + n)) (z.2.1 t)).trans (app_adjointApp φ n _ t),
    fun u => ⟨(congrArg (φ.app (1 + n)) (z.2.2 u).1).trans (φ.map_base _),
      (congrArg (φ.app (1 + n)) (z.2.2 u).2).trans (φ.map_base _)⟩⟩

/-- The map of mapping paths induced by a map of spectra. -/
def adjointPathsMap (φ : E ⟶ F) : E.adjointPaths ⟶ F.adjointPaths where
  app n := ⟨(adjointPathsApp φ n : E.AdjointPathSpace n → F.AdjointPathSpace n),
    Continuous.subtype_mk (Continuous.prodMk
      ((map_continuous _).comp (continuous_fst.comp continuous_subtype_val))
      ((ContinuousMap.continuous_postcomp _).comp
        (continuous_snd.comp continuous_subtype_val))) _⟩
  map_base n := Subtype.ext (Prod.ext (φ.map_base n) (ContinuousMap.ext fun _ => φ.map_base _))
  comm n s (z : E.AdjointPathSpace n) := Subtype.ext (Prod.ext (φ.comm n s _)
    (ContinuousMap.ext fun q => by
      show φ.app (1 + n + 1) (E.stepPath n (((s, z), q.1), q.2)) =
        F.stepPath n (((s, adjointPathsApp φ n z), q.1), q.2)
      unfold stepPath
      dsimp only
      split_ifs
      · exact app_adjointTurn φ n _ _ _ _
      · exact φ.comm (1 + n) _ _))

/-- The mapping paths, as a functor. -/
def adjointPathsFunctor : Spectrum ⥤ Spectrum where
  obj := adjointPaths
  map := adjointPathsMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The constant path at the adjoint of a point. -/
def adjointPathsStart (E : Spectrum) (n : ℕ) : C(E.space n, E.AdjointPathSpace n) :=
  ⟨fun x => ⟨(x, ⟨fun q => E.adjointApp n x q.2, (E.continuous_adjointApp n).comp
      (continuous_const.prodMk continuous_snd)⟩), fun _ => rfl,
      fun _ => ⟨adjointApp_ends n x (.inl rfl), adjointApp_ends n x (.inr rfl)⟩⟩,
    Continuous.subtype_mk (continuous_id.prodMk (ContinuousMap.continuous_of_continuous_uncurry
      (fun x : E.space n => (⟨fun q : I × I => E.adjointApp n x q.2, (E.continuous_adjointApp n).comp
        (continuous_const.prodMk continuous_snd)⟩ : C(I × I, E.space (1 + n))))
      ((E.continuous_adjointApp n).comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))) _⟩

theorem adjointPathsStart_base (n : ℕ) :
    E.adjointPathsStart n (E.base n) = E.adjointPaths.base n :=
  Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => adjointApp_base _ _))

/-- A moving loop run only up to a time. -/
def contractPath (E : Spectrum) (n : ℕ) (a : I × E.AdjointPathSpace n) :
    C(I × I, E.space (1 + n)) :=
  ⟨fun q => a.2.1.2 (a.1 * q.1, q.2), (map_continuous _).comp
    ((continuous_const.mul continuous_fst).prodMk continuous_snd)⟩

/-- The mapping paths contract onto the constant paths. -/
def contractPaths (E : Spectrum) (n : ℕ) :
    C(I × E.AdjointPathSpace n, E.AdjointPathSpace n) :=
  ⟨fun a => ⟨(a.2.1.1, E.contractPath n a),
    fun t => by
      show a.2.1.2 (a.1 * 0, t) = _
      rw [mul_zero]
      exact a.2.2.1 t,
    fun u => a.2.2.2 _⟩,
    Continuous.subtype_mk (Continuous.prodMk
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
      (ContinuousMap.continuous_of_continuous_uncurry (E.contractPath n)
        (Continuous.eval (f := fun c : (I × E.AdjointPathSpace n) × (I × I) => c.1.2.1.2)
          (g := fun c => ((c.1.1 * c.2.1 : I), c.2.2))
          ((continuous_snd.comp continuous_subtype_val).comp (continuous_snd.comp continuous_fst))
          (((continuous_fst.comp continuous_fst).mul (continuous_fst.comp continuous_snd)).prodMk
            (continuous_snd.comp continuous_snd))))) _⟩

/-- Loops of mapping paths are homotopic when their points are. -/
theorem homotopic_of_mapLoop_point {n m : ℕ}
    {f g : Ω^ (Fin m) (E.adjointPaths.space n) (E.adjointPaths.base n)}
    (h : GenLoop.Homotopic (mapLoop E.adjointPathsPoint f) (mapLoop E.adjointPathsPoint g)) :
    GenLoop.Homotopic f g := by
  let sl : Ω^ (Fin m) (E.space n) (E.base n) →
      Ω^ (Fin m) (E.adjointPaths.space n) (E.adjointPaths.base n) := fun l =>
    ⟨(E.adjointPathsStart n).comp l.1, fun y hy =>
      (congrArg (E.adjointPathsStart n) (l.2 y hy)).trans (adjointPathsStart_base n)⟩
  have key : ∀ l : Ω^ (Fin m) (E.adjointPaths.space n) (E.adjointPaths.base n),
      GenLoop.Homotopic (sl (mapLoop E.adjointPathsPoint l)) l := fun l => by
    let l' : C(Fin m → I, E.AdjointPathSpace n) := l.1
    refine ⟨⟨⟨(E.contractPaths n).comp ((ContinuousMap.id I).prodMap l'), fun y => ?_, fun y => ?_⟩,
      fun t y hy => ?_⟩⟩
    · refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun q => ?_))
      show (l' y).1.2 (0 * q.1, q.2) = E.adjointApp n (l' y).1.1 q.2
      rw [zero_mul]
      exact (l' y).2.1 q.2
    · refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun q => ?_))
      show (l' y).1.2 (1 * q.1, q.2) = (l' y).1.2 q
      rw [one_mul]
    · refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun q => ?_))
      show (l' y).1.2 (t * q.1, q.2) = E.adjointApp n (l' y).1.1 q.2
      rw [show l' y = E.adjointPaths.base n from l.2 y hy]
      exact (adjointApp_base _ _).symm
  exact (key f).symm.trans (GenLoop.Homotopic.trans
    (Nonempty.map (fun K => K.compContinuousMap (E.adjointPathsStart n)) h) (key g))

/-- The point is a stable equivalence. -/
theorem adjointPathsPoint_mem (E : Spectrum) : stableEquivalences E.adjointPathsPoint := by
  intro k
  refine ⟨?_, ?_⟩
  · rintro ⟨a⟩ ⟨b⟩ e
    obtain ⟨i, j, h⟩ := exists_areHomotopic_of_mk_eq
      (a := a.map E.adjointPathsPoint) (b := b.map E.adjointPathsPoint) e
    rw [← Representative.map_suspendIter, ← Representative.map_suspendIter] at h
    refine ((StableHomotopyGroup.mk_suspendIter i a).symm.trans ?_).trans
      (StableHomotopyGroup.mk_suspendIter j b)
    generalize a.suspendIter i = a' at h ⊢
    generalize b.suspendIter j = b' at h ⊢
    obtain ⟨n, m, hm, f⟩ := a'
    obtain ⟨n', m', hm', g⟩ := b'
    obtain ⟨n'', m'', hm'', f'', g'', H, ea, eb⟩ := h
    obtain ⟨rfl, ea⟩ := Sigma.mk.inj ea
    obtain ⟨rfl, ea⟩ := Sigma.mk.inj (eq_of_heq ea)
    obtain rfl : mapLoop E.adjointPathsPoint f = f'' := congrArg PSigma.snd (eq_of_heq ea)
    obtain ⟨rfl, eb⟩ := Sigma.mk.inj eb
    obtain ⟨rfl, eb⟩ := Sigma.mk.inj (eq_of_heq eb)
    obtain rfl : mapLoop E.adjointPathsPoint g = g'' := congrArg PSigma.snd (eq_of_heq eb)
    exact Quot.sound (Step.homotopic hm (homotopic_of_mapLoop_point H))
  · rintro ⟨n, m, hm, f⟩
    exact ⟨.mk ⟨n, m, hm, (⟨(E.adjointPathsStart n).comp f.1, fun y hy =>
      (congrArg (E.adjointPathsStart n) (f.2 y hy)).trans (adjointPathsStart_base n)⟩ :
          Ω^ (Fin m) (E.adjointPaths.space n) (E.adjointPaths.base n))⟩, rfl⟩

end Spectrum

end StableHomotopy

end Canon

end
