import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreProjectionCone
import Canon.Other.Proofs.Lemmas.StableHomotopy.LoopSpan
import Canon.Other.Proofs.Lemmas.StableHomotopy.MapHomotopy

/-!
# Gluing paths in the twist

Two maps to the twist of the paths of `T` with one common start glue to a map to the twist of the
paths that runs backwards along the first and forwards along the second. Shrinking a path towards
its middle recovers both maps, and a map whose two ends are trivial comes from the twist of the
loops.

## Main definitions

* `Canon.StableHomotopy.twistGlue`: two maps to the twist of the paths glued at their start.
* `Canon.StableHomotopy.Spectrum.pathsShrink`: the shrinking of paths towards their middle.
* `Canon.StableHomotopy.twistLoopLift`: a map with trivial ends read in the twist of the loops.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory Spectrum
open scoped unitInterval

namespace Spectrum

/-- The middle of the interval. -/
def midTime : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The point at time `t` on the segment from the middle to `r`. -/
def shrinkTime (q : I × I) : I :=
  Set.projIcc 0 1 zero_le_one (1 / 2 + (q.2 : ℝ) * ((q.1 : ℝ) - 1 / 2))

/-- The point on the segment depends continuously on its end and on the time. -/
theorem continuous_shrinkTime : Continuous shrinkTime := by
  unfold shrinkTime
  fun_prop

/-- The segment starts at the middle. -/
theorem shrinkTime_zero (r : I) : shrinkTime (r, 0) = midTime := by
  refine Subtype.ext ?_
  norm_num [shrinkTime, midTime, Set.coe_projIcc]

/-- The segment ends at its end. -/
theorem shrinkTime_one (r : I) : shrinkTime (r, 1) = r := by
  simp [shrinkTime]

/-- A path restricted to the segments between its middle and its points. -/
def pathsShrink (T : Spectrum) : T.paths ⟶ T.paths.paths where
  app n := ⟨fun p => (ContinuousMap.curry ⟨fun q => pathOf p (shrinkTime q),
      (map_continuous (pathOf p)).comp continuous_shrinkTime⟩ : C(I, C(I, T.space n))),
    ContinuousMap.continuous_of_continuous_uncurry _
      (ContinuousMap.continuous_of_continuous_uncurry _
        (Continuous.eval (f := fun q : (T.paths.space n × I) × I => pathOf q.1.1)
          (continuous_fst.comp continuous_fst)
          (continuous_shrinkTime.comp
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))⟩
  map_base _ := rfl
  comm _ _ _ := rfl

/-- At time zero every shrunk path is at the middle. -/
theorem pathsShrink_zero (T : Spectrum) :
    T.pathsShrink ≫ pathsMap (T.pathsEval 0) = T.pathsEval midTime ≫ T.constPaths :=
  Hom.ext (funext fun n => ContinuousMap.ext fun p => ContinuousMap.ext fun r =>
    congrArg (pathOf (T := T) (n := n) p) (shrinkTime_zero r))

/-- At time one the shrunk paths trace the path. -/
theorem pathsShrink_one (T : Spectrum) : T.pathsShrink ≫ pathsMap (T.pathsEval 1) = 𝟙 _ :=
  Hom.ext (funext fun n => ContinuousMap.ext fun p => ContinuousMap.ext fun r =>
    congrArg (pathOf (T := T) (n := n) p) (shrinkTime_one r))

end Spectrum

variable {D : BorelSpectrum TwoGroup} {T : Spectrum}

/-- The path of a point of `D` at a time in the loop coordinate of the twist. -/
def twistValue (a : D ⟶ gammaTwistFunctor.obj T.paths) (n : ℕ) (q : D.V.space n × I) :
    C(I, T.space (1 + n)) :=
  asPath (E := T.paths.shift 1) (a.hom.app n q.1) q.2

/-- The path depends continuously on the point and the time. -/
theorem continuous_twistValue (a : D ⟶ gammaTwistFunctor.obj T.paths) (n : ℕ) :
    Continuous (twistValue a n) :=
  Continuous.eval (f := fun q : D.V.space n × I => asPath (E := T.paths.shift 1) (a.hom.app n q.1))
    ((a.hom.app n).continuous.comp continuous_fst) continuous_snd

/-- The path at the ends of the loop coordinate is constant. -/
theorem twistValue_end (a : D ⟶ gammaTwistFunctor.obj T.paths) (n : ℕ) (x : D.V.space n) {u : I}
    (hu : u = 0 ∨ u = 1) : twistValue a n (x, u) = ContinuousMap.const I (T.base (1 + n)) := by
  rcases hu with rfl | rfl
  · exact (asPath (E := T.paths.shift 1) (a.hom.app n x)).source
  · exact (asPath (E := T.paths.shift 1) (a.hom.app n x)).target

/-- The base point goes to constant paths. -/
theorem twistValue_base (a : D ⟶ gammaTwistFunctor.obj T.paths) (n : ℕ) (u : I) :
    twistValue a n (D.V.base n, u) = ContinuousMap.const I (T.base (1 + n)) :=
  congrArg (fun p => asPath (E := T.paths.shift 1) p u) (a.hom.map_base n)

/-- The path commutes with the structure maps. -/
theorem twistValue_structureMap (a : D ⟶ gammaTwistFunctor.obj T.paths) (n : ℕ) (t : I)
    (x : D.V.space n) (u r : I) :
    twistValue a (n + 1) (D.V.structureMap n (t, x), u) r =
      T.structureMap (1 + n) (t, twistValue a n (x, u) r) :=
  congrArg (fun p => pathOf (T := T) (n := 1 + (n + 1))
    (asPath (E := T.paths.shift 1) p u) r) (a.hom.comm n t x)

/-- The path of the point moved by an element, in terms of that of the point. -/
theorem twistValue_ρ (a : D ⟶ gammaTwistFunctor.obj T.paths) (g : TwoGroup) (n : ℕ)
    (x : D.V.space n) (u : I) :
    twistValue a n ((D.ρ g).app n x, u) =
      twistValue a n (x, if g.toAdd = 0 then u else unitInterval.symm u) := by
  refine (congrArg (fun p => asPath (E := T.paths.shift 1) p u) (borel_comm_app a g n x)).trans ?_
  show asPath (E := T.paths.shift 1) (((gammaTwistFunctor.obj T.paths).ρ g).app n
    (a.hom.app n x)) u = _
  rw [show (gammaTwistFunctor.obj T.paths).ρ g = reflectLoop (T.paths.shift 1) g from
    gammaTwist_trivialBorel_ρ _ g]
  unfold reflectLoop
  split_ifs <;> rfl

/-- Two maps to paths with one start, glued: backwards along the first, forwards along the
second. -/
def glueValue (a b : D ⟶ gammaTwistFunctor.obj T.paths) (n : ℕ) (q : (D.V.space n × I) × I) :
    T.space (1 + n) :=
  if (q.2 : ℝ) ≤ 1 / 2 then twistValue a n q.1 (Set.projIcc 0 1 zero_le_one (1 - 2 * q.2))
  else twistValue b n q.1 (Set.projIcc 0 1 zero_le_one (2 * q.2 - 1))

variable (a b : D ⟶ gammaTwistFunctor.obj T.paths)
  (h : a ≫ gammaTwistFunctor.map (T.pathsEval 0) = b ≫ gammaTwistFunctor.map (T.pathsEval 0))

include h in
/-- The two paths start at one point. -/
theorem twistValue_zero (n : ℕ) (q : D.V.space n × I) :
    twistValue a n q 0 = twistValue b n q 0 :=
  congrArg (fun p => asPath (E := T.shift 1) p q.2)
    (DFunLike.congr_fun (congrArg (fun f : D ⟶ gammaTwistFunctor.obj T => f.hom.app n) h) q.1)

include h in
/-- The glued paths depend continuously on the point and the times. -/
theorem continuous_glueValue (n : ℕ) : Continuous (glueValue a b n) := by
  have ht : Continuous fun q : (D.V.space n × I) × I => (q.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  refine Continuous.if_le ?_ ?_ ht continuous_const fun q hq => ?_
  · exact Continuous.eval (F := C(I, T.space (1 + n)))
      ((continuous_twistValue a n).comp continuous_fst)
      (continuous_projIcc.comp (continuous_const.sub (continuous_const.mul ht)))
  · exact Continuous.eval (F := C(I, T.space (1 + n)))
      ((continuous_twistValue b n).comp continuous_fst)
      (continuous_projIcc.comp ((continuous_const.mul ht).sub continuous_const))
  · rw [hq, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, Set.projIcc_left]
    exact twistValue_zero a b h n q.1

/-- Two maps to the twist of the paths with one start, glued there. -/
def twistGlue : D ⟶ gammaTwistFunctor.obj T.paths where
  hom :=
    { app := fun n => ⟨fun x =>
          ({ toFun := fun u => (⟨fun r => glueValue a b n ((x, u), r),
                (continuous_glueValue a b h n).comp (continuous_const.prodMk continuous_id)⟩ :
                  C(I, T.space (1 + n)))
             continuous_toFun := ContinuousMap.continuous_of_continuous_uncurry _
               ((continuous_glueValue a b h n).comp
                 ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))
             source' := ContinuousMap.ext fun r => by
               show glueValue a b n ((x, 0), r) = T.base (1 + n)
               unfold glueValue
               split_ifs <;> rw [twistValue_end _ n x (Or.inl rfl)] <;> rfl
             target' := ContinuousMap.ext fun r => by
               show glueValue a b n ((x, 1), r) = T.base (1 + n)
               unfold glueValue
               split_ifs <;> rw [twistValue_end _ n x (Or.inr rfl)] <;> rfl } :
            Path ((T.paths.shift 1).base n) ((T.paths.shift 1).base n)),
        Path.continuous_uncurry_iff.1 (ContinuousMap.continuous_of_continuous_uncurry _
          (continuous_glueValue a b h n))⟩
      map_base := fun n => Path.ext (funext fun u => ContinuousMap.ext fun r => by
        show glueValue a b n ((D.V.base n, u), r) = T.base (1 + n)
        unfold glueValue
        split_ifs <;> rw [twistValue_base] <;> rfl)
      comm := fun n t x => Path.ext (funext fun u => ContinuousMap.ext fun r => by
        show glueValue a b (n + 1) ((D.V.structureMap n (t, x), u), r) =
          T.structureMap (1 + n) (t, glueValue a b n ((x, u), r))
        unfold glueValue
        split_ifs <;> exact twistValue_structureMap _ n t x u _) }
  comm g := Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x => by
    refine Path.ext (funext fun u => ContinuousMap.ext fun r => ?_)
    show glueValue a b n (((D.ρ g).app n x, u), r) = pathOf (asPath (E := T.paths.shift 1)
      (((gammaTwistFunctor.obj T.paths).ρ g).app n _) u) r
    rw [show (gammaTwistFunctor.obj T.paths).ρ g = reflectLoop (T.paths.shift 1) g from
      gammaTwist_trivialBorel_ρ _ g]
    unfold glueValue
    rw [twistValue_ρ, twistValue_ρ]
    unfold reflectLoop
    by_cases hr : (r : ℝ) ≤ 1 / 2
    · rw [if_pos hr]
      split_ifs <;> exact (if_pos hr).symm
    · rw [if_neg hr]
      split_ifs <;> exact (if_neg hr).symm)

/-- A map to the twist of the paths is given by its paths. -/
theorem ext_twistValue {a b : D ⟶ gammaTwistFunctor.obj T.paths}
    (h : ∀ n q, twistValue a n q = twistValue b n q) : a = b :=
  Action.Hom.ext (Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x =>
    Path.ext (funext fun u => h n (x, u))))

/-- Where a map followed by an evaluation is trivial, its paths are at the base point. -/
theorem twistValue_eq_base {w : D ⟶ gammaTwistFunctor.obj T.paths} {s : I}
    (hw : w ≫ gammaTwistFunctor.map (T.pathsEval s) =
      StableSymmetryType.Splitting.trivialBorelMap D (gammaTwistFunctor.obj T))
    (n : ℕ) (q : D.V.space n × I) : twistValue w n q s = T.base (1 + n) :=
  congrArg (fun p => asPath (E := T.shift 1) p q.2)
    (DFunLike.congr_fun (congrArg (fun f : D ⟶ gammaTwistFunctor.obj T => f.hom.app n) hw) q.1)

/-- Shrinking towards the middle recovers the first map backwards from the middle. -/
theorem twistGlue_shrink_zero :
    twistGlue a b h ≫ gammaTwistFunctor.map (T.pathsShrink ≫ T.paths.pathsEval 0) = a := by
  refine ext_twistValue fun n q => ContinuousMap.ext fun t => ?_
  show glueValue a b n (q, shrinkTime (0, t)) = twistValue a n q t
  have hs : (shrinkTime (0, t) : ℝ) = 1 / 2 - t / 2 := by
    simp only [shrinkTime, Set.coe_projIcc, Set.Icc.coe_zero]
    rw [min_eq_right, max_eq_right] <;> linarith [t.2.1, t.2.2]
  refine (if_pos (by linarith [t.2.1] : ((q, shrinkTime (0, t)).2 : ℝ) ≤ 1 / 2)).trans ?_
  refine congrArg (twistValue a n q) (Subtype.ext ?_)
  rw [Set.coe_projIcc, hs, min_eq_right, max_eq_right] <;> linarith [t.2.1, t.2.2]

/-- Shrinking towards the middle recovers the second map forwards from the middle. -/
theorem twistGlue_shrink_one :
    twistGlue a b h ≫ gammaTwistFunctor.map (T.pathsShrink ≫ T.paths.pathsEval 1) = b := by
  refine ext_twistValue fun n q => ContinuousMap.ext fun t => ?_
  show glueValue a b n (q, shrinkTime (1, t)) = twistValue b n q t
  have hs : (shrinkTime (1, t) : ℝ) = 1 / 2 + t / 2 := by
    simp only [shrinkTime, Set.coe_projIcc, Set.Icc.coe_one]
    rw [min_eq_right, max_eq_right] <;> linarith [t.2.1, t.2.2]
  unfold glueValue
  split_ifs with ht
  · have ht₀ : t = 0 := Subtype.ext (le_antisymm (by
      simp only [hs] at ht
      simp only [Set.Icc.coe_zero]
      linarith) t.2.1)
    rw [ht₀] at hs ⊢
    refine Eq.trans (congrArg (twistValue a n q) (Subtype.ext ?_)) (twistValue_zero a b h n q)
    rw [Set.coe_projIcc, hs]
    norm_num
  · refine congrArg (twistValue b n q) (Subtype.ext ?_)
    rw [Set.coe_projIcc]
    simp only [hs]
    rw [min_eq_right, max_eq_right] <;> linarith [t.2.1, t.2.2]

/-- In the middle the glued paths are at the common start. -/
theorem twistGlue_midTime :
    twistGlue a b h ≫ gammaTwistFunctor.map (T.pathsEval midTime) =
      a ≫ gammaTwistFunctor.map (T.pathsEval 0) :=
  Action.Hom.ext (Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x =>
    Path.ext (funext fun u => by
      show glueValue a b n ((x, u), midTime) = twistValue a n (x, u) 0
      refine (if_pos (le_of_eq rfl)).trans (congrArg (twistValue a n (x, u)) ?_)
      refine Subtype.ext ?_
      norm_num [Set.coe_projIcc, midTime])))

/-- The glued paths start where the first map ends. -/
theorem twistGlue_zero :
    twistGlue a b h ≫ gammaTwistFunctor.map (T.pathsEval 0) =
      a ≫ gammaTwistFunctor.map (T.pathsEval 1) :=
  Action.Hom.ext (Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x =>
    Path.ext (funext fun u => by
      show glueValue a b n ((x, u), 0) = twistValue a n (x, u) 1
      refine (if_pos (by norm_num)).trans (congrArg (twistValue a n (x, u)) ?_)
      refine Subtype.ext ?_
      norm_num [Set.coe_projIcc])))

/-- The glued paths end where the second map ends. -/
theorem twistGlue_one :
    twistGlue a b h ≫ gammaTwistFunctor.map (T.pathsEval 1) =
      b ≫ gammaTwistFunctor.map (T.pathsEval 1) :=
  Action.Hom.ext (Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x =>
    Path.ext (funext fun u => by
      show glueValue a b n ((x, u), 1) = twistValue b n (x, u) 1
      refine (if_neg (by norm_num)).trans (congrArg (twistValue b n (x, u)) ?_)
      refine Subtype.ext ?_
      norm_num [Set.coe_projIcc])))

/-- A map to the twist of the paths with trivial ends, read backwards as a map to the twist of
the loops. -/
def twistLoopLift (w : D ⟶ gammaTwistFunctor.obj T.paths)
    (h₀ : ∀ n q, twistValue w n q 0 = T.base (1 + n))
    (h₁ : ∀ n q, twistValue w n q 1 = T.base (1 + n)) : D ⟶ gammaTwistFunctor.obj T.loop where
  hom :=
    { app := fun n => ⟨fun x =>
          ({ toFun := fun u =>
              ({ toFun := fun r => twistValue w n (x, u) (unitInterval.symm r)
                 continuous_toFun :=
                   (map_continuous _).comp unitInterval.continuous_symm
                 source' := (congrArg _ unitInterval.symm_zero).trans (h₁ n (x, u))
                 target' := (congrArg _ unitInterval.symm_one).trans (h₀ n (x, u)) } :
                Path (T.base (1 + n)) (T.base (1 + n)))
             continuous_toFun := Path.continuous_uncurry_iff.1 (Continuous.eval
               (f := fun q : I × I => twistValue w n (x, q.1))
               ((continuous_twistValue w n).comp (continuous_const.prodMk continuous_fst))
               (unitInterval.continuous_symm.comp continuous_snd))
             source' := Path.ext (funext fun r =>
               DFunLike.congr_fun (twistValue_end w n x (Or.inl rfl)) _)
             target' := Path.ext (funext fun r =>
               DFunLike.congr_fun (twistValue_end w n x (Or.inr rfl)) _) } :
            Path ((T.loop.shift 1).base n) ((T.loop.shift 1).base n)),
        Path.continuous_uncurry_iff.1 (Path.continuous_uncurry_iff.1 (Continuous.eval
          (f := fun q : (D.V.space n × I) × I => twistValue w n q.1)
          ((continuous_twistValue w n).comp continuous_fst)
          (unitInterval.continuous_symm.comp continuous_snd)))⟩
      map_base := fun n => Path.ext (funext fun u => Path.ext (funext fun r =>
        DFunLike.congr_fun (twistValue_base w n u) _))
      comm := fun n t x => Path.ext (funext fun u => Path.ext (funext fun r =>
        twistValue_structureMap w n t x u _)) }
  comm g := Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x => by
    refine Path.ext (funext fun u => Path.ext (funext fun r => ?_))
    show twistValue w n ((D.ρ g).app n x, u) (unitInterval.symm r) =
      asPath (E := T) (asPath (E := T.loop.shift 1)
        (((gammaTwistFunctor.obj T.loop).ρ g).app n _) u) r
    rw [show (gammaTwistFunctor.obj T.loop).ρ g = reflectLoop (T.loop.shift 1) g from
      gammaTwist_trivialBorel_ρ _ g, twistValue_ρ]
    unfold reflectLoop
    split_ifs <;> rfl)

/-- Read back as paths, the loops of such a map are the map. -/
theorem twistLoopLift_fibreNullPath (w : D ⟶ gammaTwistFunctor.obj T.paths)
    (h₀ : ∀ n q, twistValue w n q 0 = T.base (1 + n))
    (h₁ : ∀ n q, twistValue w n q 1 = T.base (1 + n)) :
    twistLoopLift w h₀ h₁ ≫
      gammaTwistFunctor.map (fibreBoundary (𝟙 T) ≫ fibreNullPath (𝟙 T)) = w :=
  ext_twistValue fun n q => ContinuousMap.ext fun r =>
    congrArg (twistValue w n q) (unitInterval.symm_symm r)

end StableHomotopy

end Canon

end
