import Canon.Other.Proofs.Lemmas.StableHomotopy.SpanEquivalences
import Canon.Other.Proofs.Lemmas.StableHomotopy.TwistCommute
import Canon.Other.Proofs.StableHomotopy.ReflectionPositive

/-!
# Right fractions of spans over the twist

Spans have paths and homotopy pullbacks componentwise, the positive leg passing through the
comparison with the twist. So every class of a map of spans is a right fraction of honest maps.

## Main definitions

* `Canon.StableHomotopy.spanPaths`, `Canon.StableHomotopy.spanPullback`.

## Main results

* `Canon.StableHomotopy.Q_map_eq_of_spanHomotopy`, `Canon.StableHomotopy.exists_span_roof`.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory PositivitySpan

variable {G : Type} [Group G] [Finite G]

/-- The homotopy between the two composites around the equivariant homotopy pullback. -/
def borelPullbackHomotopy {X Y Z : BorelSpectrum G} (f : X ⟶ Z) (s : Y ⟶ Z) :
    borelPullback f s ⟶ borelPaths Z where
  hom := Spectrum.pullbackHomotopy f.hom s.hom
  comm _ := rfl

/-- The map of equivariant homotopy pullbacks given by a map of cospans. -/
def borelPullbackMap {X Y Z X' Y' Z' : BorelSpectrum G} {f : X ⟶ Z} {s : Y ⟶ Z} (f' : X' ⟶ Z')
    (s' : Y' ⟶ Z') (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z') (hf : a ≫ f' = f ≫ c)
    (hs : b ≫ s' = s ≫ c) : borelPullback f s ⟶ borelPullback f' s' :=
  borelPullbackLift f' s' (borelPullbackFst f s ≫ a) (borelPullbackSnd f s ≫ b)
    (borelPullbackHomotopy f s ≫ borelPathsMap c)
    ((congrArg (fun H => H ≫ c.hom) (Spectrum.pullbackHomotopy_zero f.hom s.hom)).trans
      (congrArg (fun H : X ⟶ Z' => Spectrum.pullbackFst f.hom s.hom ≫ H.hom) hf.symm))
    ((congrArg (fun H => H ≫ c.hom) (Spectrum.pullbackHomotopy_one f.hom s.hom)).trans
      (congrArg (fun H : Y ⟶ Z' => Spectrum.pullbackSnd f.hom s.hom ≫ H.hom) hs.symm))

/-- The paths in the three places of a span. -/
def spanPaths (X : RestrictionData) : RestrictionData where
  bulk := borelPaths X.bulk
  boundary := borelPaths X.boundary
  positive := X.positive.paths
  incl := borelPathsMap X.incl
  proj := borelPathsMap X.proj ≫ twistPaths X.positive

/-- The value of paths in a span at a time. -/
def spanPathsEval (X : RestrictionData) (s : unitInterval) : spanPaths X ⟶ X where
  bulk := { hom := X.bulk.V.pathsEval s, comm := fun _ => rfl }
  boundary := { hom := X.boundary.V.pathsEval s, comm := fun _ => rfl }
  positive := X.positive.pathsEval s
  incl_comm := rfl
  proj_comm := Action.Hom.ext (congrArg (fun H => Spectrum.pathsMap X.proj.hom ≫ H)
    (twistPaths_comp_pathsEval X.positive s))

/-- The constant paths in a span. -/
def spanConstPaths (X : RestrictionData) : X ⟶ spanPaths X where
  bulk :=
    { hom := X.bulk.V.constPaths
      comm := fun _ => Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => rfl) }
  boundary :=
    { hom := X.boundary.V.constPaths
      comm := fun _ => Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => rfl) }
  positive := X.positive.constPaths
  incl_comm := Action.Hom.ext (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ =>
    ContinuousMap.ext fun _ => rfl))
  proj_comm := Action.Hom.ext (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ =>
    Path.ext (funext fun _ => ContinuousMap.ext fun _ => rfl)))

/-- The two ends of a homotopy of maps of spans have one class. -/
theorem Q_map_eq_of_spanHomotopy {X Y : RestrictionData} (H : X ⟶ spanPaths Y) :
    spanEquivalences.Q.map (H ≫ spanPathsEval Y 0) =
      spanEquivalences.Q.map (H ≫ spanPathsEval Y 1) := by
  have : IsIso (spanEquivalences.Q.map (spanConstPaths Y)) := MorphismProperty.Q_inverts _ _
    ⟨Spectrum.constPaths_mem _, Spectrum.constPaths_mem _, Spectrum.constPaths_mem _⟩
  have e : spanEquivalences.Q.map (spanPathsEval Y 0) =
      spanEquivalences.Q.map (spanPathsEval Y 1) :=
    (cancel_epi (spanEquivalences.Q.map (spanConstPaths Y))).1 (by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg spanEquivalences.Q.map
        (PositivitySpan.hom_ext (Action.Hom.ext rfl) (Action.Hom.ext rfl) rfl))
  rw [Functor.map_comp, Functor.map_comp, e]

variable {X Y Z : RestrictionData} (f : X ⟶ Z) (s : Y ⟶ Z)

/-- The componentwise homotopy pullback of maps of spans. -/
def spanPullback : RestrictionData where
  bulk := borelPullback f.bulk s.bulk
  boundary := borelPullback f.boundary s.boundary
  positive := Spectrum.pullbackSquare f.positive s.positive
  incl := borelPullbackMap _ _ X.incl Y.incl Z.incl f.incl_comm s.incl_comm
  proj := borelPullbackMap _ _ X.proj Y.proj Z.proj f.proj_comm s.proj_comm ≫
    twistPullback f.positive s.positive

/-- The projection of the homotopy pullback of spans to the first factor. -/
def spanPullbackFst : spanPullback f s ⟶ X where
  bulk := borelPullbackFst _ _
  boundary := borelPullbackFst _ _
  positive := Spectrum.pullbackFst _ _
  incl_comm := Action.Hom.ext rfl
  proj_comm := (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (twistPullback_fst f.positive s.positive)).trans (Action.Hom.ext rfl))

/-- The projection of the homotopy pullback of spans to the second factor. -/
def spanPullbackSnd : spanPullback f s ⟶ Y where
  bulk := borelPullbackSnd _ _
  boundary := borelPullbackSnd _ _
  positive := Spectrum.pullbackSnd _ _
  incl_comm := Action.Hom.ext rfl
  proj_comm := (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (twistPullback_snd f.positive s.positive)).trans (Action.Hom.ext rfl))

/-- The homotopy between the two composites around the homotopy pullback of spans. -/
def spanPullbackHomotopy : spanPullback f s ⟶ spanPaths Z where
  bulk := borelPullbackHomotopy _ _
  boundary := borelPullbackHomotopy _ _
  positive := Spectrum.pullbackHomotopy _ _
  incl_comm := Action.Hom.ext rfl
  proj_comm := Action.Hom.ext ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (twistPullback_homotopy f.positive s.positive)).trans rfl))

/-- Every class of a map of spans is a right fraction of maps of spans. -/
theorem exists_span_roof {T : RestrictionData}
    (u : spanEquivalences.Q.obj X ⟶ spanEquivalences.Q.obj T) :
    ∃ (X' : RestrictionData) (t : X' ⟶ X) (g : X' ⟶ T),
      spanEquivalences t ∧ spanEquivalences.Q.map t ≫ u = spanEquivalences.Q.map g := by
  refine exists_rightFraction_of_squares spanEquivalences
    (fun ⦃A B⦄ a b => spanEquivalences.Q.map a = spanEquivalences.Q.map b) id
    (fun {A B C} a b hb => ⟨spanPullback a b, spanPullbackFst a b, spanPullbackSnd a b,
      ⟨Spectrum.pullbackFst_mem _ hb.1, Spectrum.pullbackFst_mem _ hb.2.1,
        Spectrum.pullbackFst_mem _ hb.2.2⟩, ?_⟩) u
  refine Eq.trans (congrArg spanEquivalences.Q.map ?_)
    ((Q_map_eq_of_spanHomotopy (spanPullbackHomotopy a b)).trans
      (congrArg spanEquivalences.Q.map ?_))
  · exact PositivitySpan.hom_ext (Action.Hom.ext (Spectrum.pullbackHomotopy_zero _ _).symm)
      (Action.Hom.ext (Spectrum.pullbackHomotopy_zero _ _).symm)
      (Spectrum.pullbackHomotopy_zero _ _).symm
  · exact PositivitySpan.hom_ext (Action.Hom.ext (Spectrum.pullbackHomotopy_one _ _))
      (Action.Hom.ext (Spectrum.pullbackHomotopy_one _ _))
      (Spectrum.pullbackHomotopy_one _ _)

end StableHomotopy

end Canon

end
