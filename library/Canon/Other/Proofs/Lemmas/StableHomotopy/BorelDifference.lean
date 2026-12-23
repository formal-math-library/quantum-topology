import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelHomotopies
import Canon.Other.Proofs.Lemmas.StableHomotopy.Cofibre
import Canon.Other.Proofs.Lemmas.StableHomotopy.DifferenceFibre
import Canon.Other.Proofs.Lemmas.StableHomotopy.TwistEquiv

/-!
# Differences of classes of maps of Borel spectra

Every Borel spectrum is, in the homotopy category, the loops of another with the group acting on
the values. Two equivariant maps to such loops give a third, the concatenation of the one with the
reversal of the other. A homotopy of the two makes it trivial in the homotopy category, and a null
homotopy of it makes the two agree there: the homotopies in question are given by formulas, hence
are equivariant.

## Main statements

* `Canon.StableHomotopy.exists_iso_borelLoop`
* `Canon.StableHomotopy.Q_borelDifference_of_homotopy`
* `Canon.StableHomotopy.Q_eq_of_borelDifference_nullhomotopy`
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Spectrum
open StableSymmetryType.Splitting (trivialBorelMap)

variable {G : Type} [Group G] [Finite G] {W X Y : BorelSpectrum G}

/-- The loops of a Borel spectrum, the group acting on the values. -/
def borelLoop (X : BorelSpectrum G) : BorelSpectrum G where
  V := X.V.loop
  ρ :=
    { toFun := fun g => loopMap (show X.V ⟶ X.V from X.ρ g)
      map_one' := Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun p => Path.ext
        (funext fun s => DFunLike.congr_fun (congrArg (fun φ : X.V ⟶ X.V => φ.app n)
          (map_one X.ρ)) (asPath p s)))
      map_mul' := fun g h => Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun p => Path.ext
        (funext fun s => DFunLike.congr_fun (congrArg (fun φ : X.V ⟶ X.V => φ.app n)
          (map_mul X.ρ g h)) (asPath p s))) }

/-- The shift of a Borel spectrum by one. -/
private def borelShift (X : BorelSpectrum G) : BorelSpectrum G where
  V := X.V.shift 1
  ρ :=
    { toFun := fun g => shiftMap (show X.V ⟶ X.V from X.ρ g) 1
      map_one' := Spectrum.Hom.ext (funext fun n =>
        congrArg (fun φ : X.V ⟶ X.V => φ.app (1 + n)) (map_one X.ρ))
      map_mul' := fun g h => Spectrum.Hom.ext (funext fun n =>
        congrArg (fun φ : X.V ⟶ X.V => φ.app (1 + n)) (map_mul X.ρ g h)) }

/-- A Borel spectrum is the loops of another in the homotopy category. -/
theorem exists_iso_borelLoop (X : BorelSpectrum G) :
    ∃ Y : BorelSpectrum G,
      Nonempty ((borelEquivalences G).Q.obj X ≅ (borelEquivalences G).Q.obj (borelLoop Y)) := by
  let P : BorelSpectrum G := (adjointPathsFunctor.mapAction G).obj X
  let p : P ⟶ X := { hom := X.V.adjointPathsPoint, comm := fun _ => rfl }
  let e : P ⟶ borelLoop (borelShift X) := { hom := X.V.adjointPathsEnd, comm := fun _ => rfl }
  exact ⟨borelShift X, ⟨(Localization.Construction.wIso p X.V.adjointPathsPoint_mem).symm ≪≫
    Localization.Construction.wIso e X.V.adjointPathsEnd_mem⟩⟩

/-- An equivariant homotopy given by its values. -/
private def borelHomotopyOf (P : ∀ n, C(X.V.space n × I, Y.V.space n))
    (hb : ∀ n t, P n (X.V.base n, t) = Y.V.base n)
    (hc : ∀ n u x t, P (n + 1) (X.V.structureMap n (u, x), t) = Y.V.structureMap n (u, P n (x, t)))
    (hρ : ∀ g n x t, P n ((show X.V ⟶ X.V from X.ρ g).app n x, t) =
      (show Y.V ⟶ Y.V from Y.ρ g).app n (P n (x, t))) : X ⟶ borelPaths Y where
  hom :=
    { app := fun n => ⟨fun x => (P n).curry x, (P n).curry.continuous⟩
      map_base := fun n => ContinuousMap.ext (hb n)
      comm := fun n u x => ContinuousMap.ext (hc n u x) }
  comm g := Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x =>
    ContinuousMap.ext fun t => hρ g n x t)

variable {Z : BorelSpectrum G}

/-- The concatenation of a map to loops with the reversal of another. -/
def borelDifference (f g : X ⟶ borelLoop Z) : X ⟶ borelLoop Z where
  hom := loopConcat f.hom (g.hom ≫ Z.V.reverse)
  comm a := Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x =>
      Path.ext (funext fun s => by
    show Path.trans (asPath (f.hom.app n _)) (asPath (g.hom.app n _)).symm s =
      (show Z.V ⟶ Z.V from Z.ρ a).app n
        (Path.trans (asPath (f.hom.app n x)) (asPath (g.hom.app n x)).symm s)
    rw [borel_comm_app f a n x, borel_comm_app g a n x, Path.trans_apply, Path.trans_apply]
    split_ifs <;> rfl))

theorem comp_borelDifference (t : W ⟶ X) (f g : X ⟶ borelLoop Z) :
    t ≫ borelDifference f g = borelDifference (t ≫ f) (t ≫ g) :=
  Action.Hom.ext (Spectrum.Hom.ext rfl)

/-- A map less itself is trivial in the homotopy category. -/
private theorem Q_borelDifference_self (f : X ⟶ borelLoop Z) :
    (borelEquivalences G).Q.map (borelDifference f f) =
      (borelEquivalences G).Q.map (trivialBorelMap X (borelLoop Z)) := by
  let tri : C(I, I) := ⟨fun s => Set.projIcc 0 1 zero_le_one (min (2 * (s : ℝ)) (2 - 2 * s)),
    continuous_projIcc.comp (by fun_prop)⟩
  have htri : ∀ s : I, s = 0 ∨ s = 1 → tri s = 0 := by
    rintro s (rfl | rfl) <;>
      exact Set.projIcc_of_le_left zero_le_one (by norm_num)
  let P : ∀ n, C(X.V.space n × I, (borelLoop Z).V.space n) := fun n =>
    ⟨fun q => (⟨⟨fun s => asPath (f.hom.app n q.1) (σ q.2 * tri s : I),
        (asPath (f.hom.app n q.1)).continuous.comp
          (continuous_const.mul (map_continuous tri))⟩,
        by simp [htri 0 (.inl rfl)], by simp [htri 1 (.inr rfl)]⟩ :
          Path (Z.V.base n) (Z.V.base n)),
      Path.continuous_uncurry_iff.1 <| Continuous.eval
        (f := fun a : (X.V.space n × I) × I => asPath (f.hom.app n a.1.1))
        (g := fun a => σ a.1.2 * tri a.2)
        ((map_continuous _).comp (continuous_fst.comp continuous_fst))
        ((unitInterval.continuous_symm.comp (continuous_snd.comp continuous_fst)).mul
          ((map_continuous tri).comp continuous_snd))⟩
  let H := borelHomotopyOf P
    (fun n t => Path.ext (funext fun s =>
      congrArg (fun p : Path (Z.V.base n) (Z.V.base n) => p (σ t * tri s)) (f.hom.map_base n)))
    (fun n u x t => Path.ext (funext fun s =>
      congrArg (fun p : Path (Z.V.base (n + 1)) (Z.V.base (n + 1)) => p (σ t * tri s))
        (f.hom.comm n u x)))
    fun a n x t => Path.ext (funext fun s =>
      congrArg (fun p : Path (Z.V.base n) (Z.V.base n) => p (σ t * tri s)) (borel_comm_app f a n x))
  refine borel_Q_map_eq_of_homotopy H ?_ ?_
  · refine Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x =>
      Path.ext (funext fun s => ?_))
    show asPath (f.hom.app n x) (σ 0 * tri s) =
      Path.trans (asPath (f.hom.app n x)) (asPath (f.hom.app n x)).symm s
    rw [Path.trans_apply, unitInterval.symm_zero, one_mul]
    have := s.2.1
    have := s.2.2
    split_ifs with h
    · congr 1
      exact (congrArg (Set.projIcc 0 1 zero_le_one) (min_eq_left (by linarith))).trans
        (Set.projIcc_of_mem _ ⟨by linarith, by linarith⟩)
    · rw [Path.symm_apply]
      congr 1
      refine (congrArg (Set.projIcc 0 1 zero_le_one)
        (min_eq_right (by linarith [not_le.1 h]))).trans ?_
      refine (Set.projIcc_of_mem _ ⟨by linarith, by linarith [not_le.1 h]⟩).trans (Subtype.ext ?_)
      show (2 : ℝ) - 2 * s = 1 - (2 * s - 1)
      ring
  · refine Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x =>
      Path.ext (funext fun s => ?_))
    show asPath (f.hom.app n x) (σ 1 * tri s) = Z.V.base n
    rw [unitInterval.symm_one, zero_mul]
    exact (asPath (f.hom.app n x)).source

/-- Homotopic maps have a trivial difference in the homotopy category. -/
theorem Q_borelDifference_of_homotopy {f g : X ⟶ borelLoop Z} (K : X ⟶ borelPaths (borelLoop Z))
    (h₀ : K.hom ≫ (borelLoop Z).V.pathsEval 0 = f.hom)
    (h₁ : K.hom ≫ (borelLoop Z).V.pathsEval 1 = g.hom) :
    (borelEquivalences G).Q.map (borelDifference f g) =
      (borelEquivalences G).Q.map (trivialBorelMap X (borelLoop Z)) := by
  rw [← Q_borelDifference_self g]
  let v : ∀ n, C(X.V.space n × I, (borelLoop Z).V.space n) := fun n =>
    ⟨fun q => pathOf (K.hom.app n q.1) q.2, Continuous.eval (F := C(I, (borelLoop Z).V.space n))
      ((map_continuous _).comp continuous_fst) continuous_snd⟩
  let w : ∀ n, C(X.V.space n, (borelLoop Z).V.space n) := fun n => g.hom.app n
  let P : ∀ n, C(X.V.space n × I, (borelLoop Z).V.space n) := fun n =>
    ⟨fun q => (asPath (v n q)).trans (asPath (w n q.1)).symm,
      (map_continuous (v n)).path_trans (Path.continuous_symm.comp
        ((map_continuous (w n)).comp continuous_fst))⟩
  let H := borelHomotopyOf P
    (fun n s => by
      show (asPath (v n _)).trans (asPath (w n _)).symm = Path.refl _
      rw [show asPath (v n (X.V.base n, s)) = Path.refl _ from
          congrArg (fun p => pathOf p s) (K.hom.map_base n),
        show asPath (w n (X.V.base n)) = Path.refl _ from g.hom.map_base n, Path.refl_symm,
        Path.refl_trans_refl])
    (fun n u x s => by
      show (asPath (v (n + 1) _)).trans (asPath (w (n + 1) _)).symm =
        Z.V.structureLoop (u, (asPath (v n (x, s))).trans (asPath (w n x)).symm)
      rw [show asPath (v (n + 1) (X.V.structureMap n (u, x), s)) =
          Z.V.structureLoop (u, v n (x, s)) from
          congrArg (fun p => pathOf p s) (K.hom.comm n u x),
        show asPath (w (n + 1) (X.V.structureMap n (u, x))) = Z.V.structureLoop (u, w n x) from
          g.hom.comm n u x]
      ext r
      simp only [loop_structureMap_apply, Path.trans_apply, Path.symm_apply]
      split_ifs <;> rfl)
    fun a n x s => by
      show (asPath (v n _)).trans (asPath (w n _)).symm = loopApp (show Z.V ⟶ Z.V from Z.ρ a)
        ((asPath (v n (x, s))).trans (asPath (w n x)).symm)
      rw [show asPath (v n ((show X.V ⟶ X.V from X.ρ a).app n x, s)) =
          loopApp (show Z.V ⟶ Z.V from Z.ρ a) (v n (x, s)) from
          congrArg (fun p => pathOf p s) (borel_comm_app K a n x),
        show asPath (w n ((show X.V ⟶ X.V from X.ρ a).app n x)) =
          loopApp (show Z.V ⟶ Z.V from Z.ρ a) (w n x) from borel_comm_app g a n x]
      refine Path.ext (funext fun r => ?_)
      simp only [Path.trans_apply, Path.symm_apply]
      show _ = (show Z.V ⟶ Z.V from Z.ρ a).app n _
      rw [Path.trans_apply]
      split_ifs <;> rfl
  refine borel_Q_map_eq_of_homotopy H ?_ ?_
  · exact Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x => congrArg
      (fun p => Path.trans (asPath p) (asPath (w n x)).symm)
      (DFunLike.congr_fun (congrFun (congrArg Spectrum.Hom.app h₀) n) x))
  · exact Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x => congrArg
      (fun p => Path.trans (asPath p) (asPath (w n x)).symm)
      (DFunLike.congr_fun (congrFun (congrArg Spectrum.Hom.app h₁) n) x))

/-- The reparametrisation that turns a null homotopy of a difference into a homotopy of its two
parts. -/
private def differenceTurn : C(I × I, I × I) :=
  ⟨fun q => (Set.projIcc 0 1 zero_le_one
      ((1 - (q.2 : ℝ)) * min 1 (min (3 * (q.1 : ℝ)) (3 - 3 * q.1))),
    Set.projIcc 0 1 zero_le_one
      ((1 - (q.2 : ℝ)) * max 0 (min 1 (3 * (q.1 : ℝ) - 1)) + (q.2 : ℝ) / 2)),
    (continuous_projIcc.comp (by fun_prop)).prodMk (continuous_projIcc.comp (by fun_prop))⟩

private theorem differenceTurn_bottom (t : I) :
    (differenceTurn (t, 0)).2 = 0 ∨ (differenceTurn (t, 0)).2 = 1 ∨
      (differenceTurn (t, 0)).1 = 1 := by
  simp only [differenceTurn, ContinuousMap.coe_mk, Set.Icc.coe_zero, sub_zero, one_mul, zero_div,
    add_zero]
  rcases le_or_gt (3 * (t : ℝ)) 1 with h | h
  · exact .inl (Set.projIcc_of_le_left _
      (max_le le_rfl ((min_le_right _ _).trans (by linarith))))
  rcases le_or_gt 2 (3 * (t : ℝ)) with h' | h'
  · exact .inr (.inl (Set.projIcc_of_right_le _
      (le_max_of_le_right (le_min le_rfl (by linarith)))))
  · exact .inr (.inr (Set.projIcc_of_right_le _
      (le_min le_rfl (le_min (by linarith) (by linarith)))))

private theorem differenceTurn_top (t : I) :
    (differenceTurn (t, 1)).1 = 0 ∧ ((differenceTurn (t, 1)).2 : ℝ) = 1 / 2 := by
  simp only [differenceTurn, ContinuousMap.coe_mk, Set.Icc.coe_one, sub_self, zero_mul, zero_add,
    Set.projIcc_left]
  rw [Set.projIcc_of_mem _ (by norm_num)]
  exact ⟨rfl, rfl⟩

private theorem differenceTurn_zero (s : I) :
    (differenceTurn (0, s)).1 = 0 ∧ ((differenceTurn (0, s)).2 : ℝ) = s / 2 := by
  have := s.2.1
  have := s.2.2
  simp only [differenceTurn, ContinuousMap.coe_mk, Set.Icc.coe_zero, mul_zero, zero_sub,
    sub_zero]
  norm_num
  exact (congrArg Subtype.val (Set.projIcc_of_mem _ ⟨by linarith, by linarith⟩))

private theorem differenceTurn_one (s : I) :
    (differenceTurn (1, s)).1 = 0 ∧ ((differenceTurn (1, s)).2 : ℝ) = 1 - s / 2 := by
  have := s.2.1
  have := s.2.2
  simp only [differenceTurn, ContinuousMap.coe_mk, Set.Icc.coe_one, mul_one, sub_self]
  norm_num
  refine (congrArg Subtype.val (Set.projIcc_of_mem _ ⟨by linarith, by linarith⟩)).trans ?_
  show (1 : ℝ) - s + s / 2 = _
  ring

/-- Maps with a null-homotopic difference agree in the homotopy category. -/
theorem Q_eq_of_borelDifference_nullhomotopy {f g : X ⟶ borelLoop Z}
    (K : X ⟶ borelPaths (borelLoop Z))
    (h₀ : K.hom ≫ (borelLoop Z).V.pathsEval 0 = (borelDifference f g).hom)
    (h₁ : K.hom ≫ (borelLoop Z).V.pathsEval 1 = Spectrum.trivialMap X.V (borelLoop Z).V) :
    (borelEquivalences G).Q.map f = (borelEquivalences G).Q.map g := by
  let p : ∀ n, X.V.space n → I → Path (Z.V.base n) (Z.V.base n) := fun n x u =>
    asPath (pathOf (K.hom.app n x) u)
  have p₀ : ∀ n x, p n x 0 = (asPath (f.hom.app n x)).trans
      (asPath (g.hom.app n x)).symm :=
    fun n x => DFunLike.congr_fun (congrFun (congrArg Spectrum.Hom.app h₀) n) x
  have p₁ : ∀ n x, p n x 1 = Path.refl _ :=
    fun n x => DFunLike.congr_fun (congrFun (congrArg Spectrum.Hom.app h₁) n) x
  let P : ∀ n, C(X.V.space n × I, (borelLoop Z).V.space n) := fun n =>
    ⟨fun q => (⟨⟨fun s => p n q.1 (differenceTurn (q.2, s)).1 (differenceTurn (q.2, s)).2, by
          refine Continuous.eval
            (f := fun s => p n q.1 (differenceTurn (q.2, s)).1) ?_ ?_
          · exact (map_continuous (pathOf (K.hom.app n q.1))).comp
              (continuous_fst.comp ((map_continuous _).comp
                (continuous_const.prodMk continuous_id)))
          · exact continuous_snd.comp ((map_continuous _).comp
              (continuous_const.prodMk continuous_id))⟩,
        by
          show p n q.1 (differenceTurn (q.2, 0)).1 (differenceTurn (q.2, 0)).2 = _
          rcases differenceTurn_bottom q.2 with e | e | e <;> rw [e]
          · exact (p n q.1 _).source
          · exact (p n q.1 _).target
          · rw [p₁]; rfl,
        by
          show p n q.1 (differenceTurn (q.2, 1)).1 (differenceTurn (q.2, 1)).2 = _
          obtain ⟨e, e'⟩ := differenceTurn_top q.2
          rw [e, p₀, Path.trans_apply, dif_pos e'.le]
          exact (congrArg _ (Subtype.ext (by simp only [e']; norm_num))).trans
            (asPath _).target⟩ : Path (Z.V.base n) (Z.V.base n)),
      Path.continuous_uncurry_iff.1 <| by
        have hp : Continuous fun a : (X.V.space n × I) × I =>
            p n a.1.1 (differenceTurn (a.1.2, a.2)).1 :=
          Continuous.eval (F := C(I, (borelLoop Z).V.space n))
            (f := fun a : (X.V.space n × I) × I => pathOf (K.hom.app n a.1.1))
            (g := fun a => (differenceTurn (a.1.2, a.2)).1)
            ((map_continuous _).comp (continuous_fst.comp continuous_fst))
            (continuous_fst.comp ((map_continuous _).comp
              ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
        exact hp.eval (continuous_snd.comp ((map_continuous _).comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))⟩
  let H := borelHomotopyOf P
    (fun n s => Path.ext (funext fun r => congrArg
      (fun k => asPath (pathOf k (differenceTurn (s, r)).1) (differenceTurn (s, r)).2)
      (K.hom.map_base n)))
    (fun n u x s => Path.ext (funext fun r => congrArg
      (fun k => asPath (pathOf k (differenceTurn (s, r)).1) (differenceTurn (s, r)).2)
      (K.hom.comm n u x)))
    fun a n x s => Path.ext (funext fun r => congrArg
      (fun k => asPath (pathOf k (differenceTurn (s, r)).1) (differenceTurn (s, r)).2)
      (borel_comm_app K a n x))
  refine borel_Q_map_eq_of_homotopy H ?_ ?_
  · refine Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x =>
      Path.ext (funext fun s => ?_))
    show p n x (differenceTurn (0, s)).1 (differenceTurn (0, s)).2 = asPath (f.hom.app n x) s
    obtain ⟨e, e'⟩ := differenceTurn_zero s
    have := s.2.2
    rw [e, p₀, Path.trans_apply, dif_pos (by linarith)]
    exact congrArg _ (Subtype.ext (by simp only [e']; ring))
  · refine Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x =>
      Path.ext (funext fun s => ?_))
    show p n x (differenceTurn (1, s)).1 (differenceTurn (1, s)).2 = asPath (g.hom.app n x) s
    obtain ⟨e, e'⟩ := differenceTurn_one s
    have := s.2.2
    rw [e, p₀, Path.trans_apply]
    split_ifs with hs
    · have : s = 1 := Subtype.ext (by show (s : ℝ) = 1; linarith)
      subst this
      rw [(asPath (g.hom.app n x)).target]
      exact (congrArg _ (Subtype.ext (by simp only [e']; norm_num))).trans (asPath _).target
    · rw [Path.symm_apply]
      refine congrArg (asPath (g.hom.app n x)) (Subtype.ext ?_)
      show (1 : ℝ) - (2 * ((differenceTurn (1, s)).2 : ℝ) - 1) = s
      rw [e']
      ring

end StableHomotopy

end Canon

end
