import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelFractions

/-!
# The twist, paths and homotopy pullbacks

A path of loops gives a loop of paths, compatibly with reversal of loops and with maps. So the
paths and the homotopy pullbacks in twists map to the twists of paths and of homotopy pullbacks,
over the evaluations and the projections.

## Main definitions

* `Canon.StableHomotopy.twistPaths`, `Canon.StableHomotopy.twistPullback`.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory
open scoped unitInterval

namespace Spectrum

variable {E F G : Spectrum}

/-- A path of loops as a loop of paths. -/
def loopPaths (E : Spectrum) : E.loop.paths ⟶ E.paths.loop where
  app n :=
    ⟨fun P : C(I, Path (E.base n) (E.base n)) =>
      (⟨⟨fun t => (⟨fun s => P s t,
            (map_continuous P).eval continuous_const⟩ : C(I, E.space n)),
          ContinuousMap.continuous_of_continuous_uncurry _
            (((map_continuous P).comp continuous_snd).eval continuous_fst)⟩,
          ContinuousMap.ext fun s => (P s).source, ContinuousMap.ext fun s => (P s).target⟩ :
        Path (E.paths.base n) (E.paths.base n)),
      Path.continuous_uncurry_iff.1 <| ContinuousMap.continuous_of_continuous_uncurry _ <|
        Continuous.eval (f := fun q : (C(I, Path (E.base n) (E.base n)) × I) × I => q.1.1 q.2)
          ((continuous_fst.comp continuous_fst).eval continuous_snd)
          (continuous_snd.comp continuous_fst)⟩
  map_base _ := Path.ext rfl
  comm _ _ _ := Path.ext rfl

/-- The value of a loop at a time. -/
def loopValue (E : Spectrum) (n : ℕ) : C(E.loop.space n × I, E.space n) :=
  ⟨fun q : Path (E.base n) (E.base n) × I => q.1 q.2,
    (continuous_fst (X := Path (E.base n) (E.base n))).eval continuous_snd⟩

/-- The value at a time of a point of the homotopy pullback of the loops. -/
def loopPullbackValue (f : E ⟶ G) (s : F ⟶ G) (n : ℕ) :
    C(PullbackSpace (loopMap f) (loopMap s) n × I, PullbackSpace f s n) where
  toFun q :=
    ⟨((loopValue E n (q.1.1.1.1, q.2), loopValue F n (q.1.1.1.2, q.2)),
      ⟨fun u => loopValue G n (q.1.1.2 u, q.2),
        (map_continuous _).comp ((map_continuous q.1.1.2).prodMk continuous_const)⟩),
      congrArg (fun p => loopValue G n (p, q.2)) q.1.2.1,
      congrArg (fun p => loopValue G n (p, q.2)) q.1.2.2⟩
  continuous_toFun := by
    have h : Continuous fun q : PullbackSpace (loopMap f) (loopMap s) n × I => q.1.1 :=
      continuous_subtype_val.comp continuous_fst
    refine Continuous.subtype_mk ((Continuous.prodMk ?_ ?_).prodMk ?_) _
    · exact (map_continuous (loopValue E n)).comp
        ((continuous_fst.comp (continuous_fst.comp h)).prodMk continuous_snd)
    · exact (map_continuous (loopValue F n)).comp
        ((continuous_snd.comp (continuous_fst.comp h)).prodMk continuous_snd)
    · exact ContinuousMap.continuous_of_continuous_uncurry _
        ((map_continuous (loopValue G n)).comp
          ((((continuous_snd.comp h).comp continuous_fst).eval continuous_snd).prodMk
            (continuous_snd.comp continuous_fst)))

/-- A point of the homotopy pullback of the loops as a loop in the homotopy pullback. -/
def loopPullback (f : E ⟶ G) (s : F ⟶ G) :
    pullbackSquare (loopMap f) (loopMap s) ⟶ (pullbackSquare f s).loop where
  app n :=
    ⟨fun P : PullbackSpace (loopMap f) (loopMap s) n =>
      (⟨⟨fun t => loopPullbackValue f s n (P, t),
          (map_continuous (loopPullbackValue f s n)).comp
            (continuous_const.prodMk continuous_id)⟩,
          Subtype.ext (Prod.ext (Prod.ext (Path.source _) (Path.source _))
            (ContinuousMap.ext fun _ => Path.source _)),
          Subtype.ext (Prod.ext (Prod.ext (Path.target _) (Path.target _))
            (ContinuousMap.ext fun _ => Path.target _))⟩ :
        Path ((pullbackSquare f s).base n) ((pullbackSquare f s).base n)),
      Path.continuous_uncurry_iff.1 (map_continuous (loopPullbackValue f s n))⟩
  map_base _ := Path.ext rfl
  comm _ _ _ := Path.ext rfl

end Spectrum

variable {P Q R : Spectrum}

/-- A path in a twist gives a point of the twist of the paths. -/
def twistPaths (P : Spectrum) :
    borelPaths (gammaTwistFunctor.obj P) ⟶ gammaTwistFunctor.obj P.paths where
  hom := (P.shift 1).loopPaths
  comm g := Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun
    (p : C(I, Path ((P.shift 1).base n) ((P.shift 1).base n))) => by
    change _ = ((gammaTwist (trivialBorel TwoGroup P.paths)).ρ g).app n
      ((P.shift 1).loopPaths.app n p)
    rw [gammaTwist_trivialBorel_ρ]
    change (P.shift 1).loopPaths.app n
      ((Spectrum.pathsMap ((gammaTwist (trivialBorel TwoGroup P)).ρ g)).app n p) = _
    rw [gammaTwist_trivialBorel_ρ]
    unfold reflectLoop
    split_ifs <;> exact Path.ext rfl)

theorem twistPaths_comp_pathsEval (P : Spectrum) (s : I) :
    (twistPaths P ≫ gammaTwistFunctor.map (P.pathsEval s)).hom =
      (gammaTwistFunctor.obj P).V.pathsEval s :=
  Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext rfl)

/-- A point of the homotopy pullback of twisted maps gives one of the twisted homotopy
pullback. -/
def twistPullback (f : P ⟶ R) (s : Q ⟶ R) :
    borelPullback (gammaTwistFunctor.map f) (gammaTwistFunctor.map s) ⟶
      gammaTwistFunctor.obj (Spectrum.pullbackSquare f s) where
  hom := Spectrum.loopPullback (Spectrum.shiftMap f 1) (Spectrum.shiftMap s 1)
  comm g := Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun
    (p : Spectrum.PullbackSpace (gammaTwistFunctor.map f).hom
      (gammaTwistFunctor.map s).hom n) => by
    rcases eq_or_ne g.toAdd 0 with hg | hg
    · have k : ∀ E : Spectrum, (gammaTwistFunctor.obj E).ρ g = 𝟙 _ := fun E =>
        (gammaTwist_trivialBorel_ρ E g).trans (if_pos hg)
      rw [k (Spectrum.pullbackSquare f s)]
      refine Path.ext (funext fun t => Subtype.ext (Prod.ext (Prod.ext ?_ ?_)
        (ContinuousMap.ext fun u => ?_)))
      · exact congrArg (fun a => Spectrum.loopValue _ n (a.app n p.1.1.1, t)) (k P)
      · exact congrArg (fun a => Spectrum.loopValue _ n (a.app n p.1.1.2, t)) (k Q)
      · exact congrArg (fun a => Spectrum.loopValue _ n (a.app n (p.1.2 u), t)) (k R)
    · have k : ∀ E : Spectrum, (gammaTwistFunctor.obj E).ρ g = Spectrum.reverse _ := fun E =>
        (gammaTwist_trivialBorel_ρ E g).trans (if_neg hg)
      rw [k (Spectrum.pullbackSquare f s)]
      refine Path.ext (funext fun t => Subtype.ext (Prod.ext (Prod.ext ?_ ?_)
        (ContinuousMap.ext fun u => ?_)))
      · exact congrArg (fun a => Spectrum.loopValue _ n (a.app n p.1.1.1, t)) (k P)
      · exact congrArg (fun a => Spectrum.loopValue _ n (a.app n p.1.1.2, t)) (k Q)
      · exact congrArg (fun a => Spectrum.loopValue _ n (a.app n (p.1.2 u), t)) (k R))

theorem twistPullback_fst (f : P ⟶ R) (s : Q ⟶ R) :
    twistPullback f s ≫ gammaTwistFunctor.map (Spectrum.pullbackFst f s) =
      borelPullbackFst (gammaTwistFunctor.map f) (gammaTwistFunctor.map s) :=
  Action.Hom.ext (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext rfl))

theorem twistPullback_snd (f : P ⟶ R) (s : Q ⟶ R) :
    twistPullback f s ≫ gammaTwistFunctor.map (Spectrum.pullbackSnd f s) =
      borelPullbackSnd (gammaTwistFunctor.map f) (gammaTwistFunctor.map s) :=
  Action.Hom.ext (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext rfl))

theorem twistPullback_homotopy (f : P ⟶ R) (s : Q ⟶ R) :
    (twistPullback f s ≫ gammaTwistFunctor.map (Spectrum.pullbackHomotopy f s)).hom =
      Spectrum.pullbackHomotopy (gammaTwistFunctor.map f).hom (gammaTwistFunctor.map s).hom ≫
        (twistPaths R).hom :=
  Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext rfl)

end StableHomotopy

end Canon

end
