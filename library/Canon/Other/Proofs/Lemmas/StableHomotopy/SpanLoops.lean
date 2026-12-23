import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreProjectionCone
import Canon.Other.Proofs.Lemmas.StableHomotopy.LoopSpan
import Canon.Other.Proofs.Lemmas.StableHomotopy.SpanTrivial
import Canon.Other.Proofs.StableHomotopy.ReflectionPositive

/-!
# The classes of spans given by loops on the boundary

A class of maps from the boundary of a span to the twist of the loops of `T` gives a class of the
span in the homotopy pullback: the span collapses onto its boundary between two points, and the
loops go to the paths of `T`, a boundary between `T` and `T`. The classes so obtained from the
bulk and from the positive side are trivial, as they factor through based paths.

## Main definitions

* `Canon.StableHomotopy.loopSpanClass`: the class given by loops on the boundary.

## Main results

* `Canon.StableHomotopy.restrict_loopSpanClass`: the construction is natural in the span.
* `Canon.StableHomotopy.loopSpanClass_incl`, `Canon.StableHomotopy.loopSpanClass_proj`: the
  classes of loops that come from the bulk or from the positive side are trivial.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory Spectrum PositivitySpan
open StableSymmetryType.Splitting (trivialBorelMap)

variable {X Y : RestrictionData} {T T' : Spectrum} {A B : BorelSpectrum TwoGroup}

/-! ### Trivial classes -/

/-- On a span with trivial stable homotopy in all three places the identity is the trivial
class. -/
theorem Q_spanTrivialMap_eq_id (Z : RestrictionData)
    (hb : ∀ k, Subsingleton (Z.bulk.V.StableHomotopyGroup k))
    (hd : ∀ k, Subsingleton (Z.boundary.V.StableHomotopyGroup k))
    (hp : ∀ k, Subsingleton (Z.positive.StableHomotopyGroup k)) :
    spanEquivalences.Q.map (spanTrivialMap Z Z) = 𝟙 _ := by
  have hp' : stableEquivalences (trivialMap Z.positive Z.positive) := fun k =>
    ⟨fun a b _ => (hp k).elim a b, fun b => ⟨b, (hp k).elim _ b⟩⟩
  have : IsIso (spanEquivalences.Q.map (spanTrivialMap Z Z)) :=
    MorphismProperty.Q_inverts _ _
      ⟨mem_of_subsingleton _ hb hb, mem_of_subsingleton _ hd hd, hp'⟩
  refine (cancel_epi (spanEquivalences.Q.map (spanTrivialMap Z Z))).1 ?_
  rw [← Functor.map_comp, comp_spanTrivialMap, Category.comp_id]

/-- A class that factors through a span with trivial stable homotopy is trivial. -/
theorem Q_map_comp_eq_trivial {M Z : RestrictionData}
    (hb : ∀ k, Subsingleton (M.bulk.V.StableHomotopyGroup k))
    (hd : ∀ k, Subsingleton (M.boundary.V.StableHomotopyGroup k))
    (hp : ∀ k, Subsingleton (M.positive.StableHomotopyGroup k)) (f : X ⟶ M) (g : M ⟶ Z) :
    spanEquivalences.Q.map (f ≫ g) = spanEquivalences.Q.map (spanTrivialMap X Z) := by
  rw [← Category.comp_id f, Category.assoc, Functor.map_comp, Functor.map_comp,
    spanEquivalences.Q.map_id, ← Q_spanTrivialMap_eq_id M hb hd hp, Q_spanTrivialMap_comp,
    ← Functor.map_comp, comp_spanTrivialMap]

/-- The spaces of the one-point spectrum have trivial stable homotopy. -/
theorem subsingleton_pointTwist_group (k : ℤ) :
    Subsingleton (pointTwist.V.StableHomotopyGroup k) :=
  subsingleton_twist (fun _ => subsingleton_levelZeroSpectrum _ _ _) k

/-! ### Spans on a boundary, on a bulk and on a positive side -/

/-- A Borel spectrum as the boundary between two points. -/
def boundaryOnly : BorelSpectrum TwoGroup ⥤ RestrictionData where
  obj D :=
    { bulk := pointTwist
      boundary := D
      positive := pointSpectrum
      incl := trivialBorelMap _ _
      proj := trivialBorelMap _ _ }
  map φ :=
    { bulk := 𝟙 _
      boundary := φ
      positive := 𝟙 _
      incl_comm := (Category.comp_id _).trans (comp_trivialBorelMap φ _).symm
      proj_comm := (congrArg (_ ≫ ·) (gammaTwistFunctor.map_id _)).trans
        ((Category.comp_id _).trans (comp_trivialBorelMap φ _).symm) }
  map_id _ := PositivitySpan.hom_ext rfl rfl rfl
  map_comp _ _ := PositivitySpan.hom_ext (Category.comp_id _).symm rfl (Category.comp_id _).symm

/-- A Borel spectrum as both the bulk and the boundary, over a point. -/
def bulkOnly : BorelSpectrum TwoGroup ⥤ RestrictionData where
  obj D :=
    { bulk := D
      boundary := D
      positive := pointSpectrum
      incl := 𝟙 _
      proj := trivialBorelMap _ _ }
  map φ :=
    { bulk := φ
      boundary := φ
      positive := 𝟙 _
      incl_comm := (Category.id_comp _).trans (Category.comp_id _).symm
      proj_comm := (congrArg (_ ≫ ·) (gammaTwistFunctor.map_id _)).trans
        ((Category.comp_id _).trans (comp_trivialBorelMap φ _).symm) }
  map_id _ := PositivitySpan.hom_ext rfl rfl rfl
  map_comp _ _ := PositivitySpan.hom_ext rfl rfl (Category.comp_id _).symm

/-- A spectrum as the positive side, its twist as the boundary, over a point. -/
def positiveOnly : Spectrum ⥤ RestrictionData where
  obj P :=
    { bulk := pointTwist
      boundary := gammaTwistFunctor.obj P
      positive := P
      incl := trivialBorelMap _ _
      proj := 𝟙 _ }
  map φ :=
    { bulk := 𝟙 _
      boundary := gammaTwistFunctor.map φ
      positive := φ
      incl_comm := (Category.comp_id _).trans (comp_trivialBorelMap _ _).symm
      proj_comm := (Category.id_comp _).trans (Category.comp_id _).symm }
  map_id _ := PositivitySpan.hom_ext rfl (gammaTwistFunctor.map_id _) rfl
  map_comp _ _ := PositivitySpan.hom_ext (Category.comp_id _).symm
    (gammaTwistFunctor.map_comp _ _) rfl

/-- A boundary between two points carries weak equivalences to weak equivalences. -/
theorem boundaryOnly_map_mem {φ : A ⟶ B} (h : borelEquivalences TwoGroup φ) :
    spanEquivalences (boundaryOnly.map φ) :=
  ⟨MorphismProperty.id_mem _ _, h, MorphismProperty.id_mem _ _⟩

/-- A bulk over a point carries weak equivalences to weak equivalences. -/
theorem bulkOnly_map_mem {φ : A ⟶ B} (h : borelEquivalences TwoGroup φ) :
    spanEquivalences (bulkOnly.map φ) :=
  ⟨h, h, MorphismProperty.id_mem _ _⟩

/-- A positive side over a point carries weak equivalences to weak equivalences. -/
theorem positiveOnly_map_mem {φ : T ⟶ T'} (h : stableEquivalences φ) :
    spanEquivalences (positiveOnly.map φ) :=
  ⟨MorphismProperty.id_mem _ _, gammaTwistFunctor_map_mem h, h⟩

/-- Boundaries between two points, on homotopy categories. -/
abbrev boundaryOnlyClasses :
    BorelHomotopyCategory TwoGroup ⥤ spanEquivalences.Localization :=
  Localization.Construction.lift (boundaryOnly ⋙ spanEquivalences.Q)
    fun _ _ _ h => MorphismProperty.Q_inverts _ _ (boundaryOnly_map_mem h)

/-- Bulks over a point, on homotopy categories. -/
abbrev bulkOnlyClasses : BorelHomotopyCategory TwoGroup ⥤ spanEquivalences.Localization :=
  Localization.Construction.lift (bulkOnly ⋙ spanEquivalences.Q)
    fun _ _ _ h => MorphismProperty.Q_inverts _ _ (bulkOnly_map_mem h)

/-- Positive sides over a point, on homotopy categories. -/
abbrev positiveOnlyClasses :
    stableEquivalences.Localization ⥤ spanEquivalences.Localization :=
  Localization.Construction.lift (positiveOnly ⋙ spanEquivalences.Q)
    fun _ _ _ h => MorphismProperty.Q_inverts _ _ (positiveOnly_map_mem h)

/-- A span collapses onto its boundary between two points. -/
def toBoundaryOnly (X : RestrictionData) : X ⟶ boundaryOnly.obj X.boundary where
  bulk := trivialBorelMap _ _
  boundary := 𝟙 _
  positive := trivialMap _ _
  incl_comm := (comp_trivialBorelMap _ _).trans (Category.id_comp _).symm
  proj_comm := ((congrArg (X.proj ≫ ·) (gammaTwistFunctor_map_trivialMap _ _)).trans
    (comp_trivialBorelMap _ _)).trans (Category.id_comp _).symm

/-- The collapse is natural in the span. -/
theorem toBoundaryOnly_naturality (φ : X ⟶ Y) :
    φ ≫ toBoundaryOnly Y = toBoundaryOnly X ≫ boundaryOnly.map φ.boundary :=
  PositivitySpan.hom_ext ((comp_trivialBorelMap _ _).trans (Category.comp_id _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) rfl

/-- A span collapses onto its bulk over a point. -/
def toBulkOnly (X : RestrictionData) : X ⟶ bulkOnly.obj X.bulk where
  bulk := 𝟙 _
  boundary := X.incl
  positive := trivialMap _ _
  incl_comm := rfl
  proj_comm := ((congrArg (X.proj ≫ ·) (gammaTwistFunctor_map_trivialMap _ _)).trans
    (comp_trivialBorelMap _ _)).trans (comp_trivialBorelMap _ _).symm

/-- A span collapses onto its positive side over a point. -/
def toPositiveOnly (X : RestrictionData) : X ⟶ positiveOnly.obj X.positive where
  bulk := trivialBorelMap _ _
  boundary := X.proj
  positive := 𝟙 _
  incl_comm := (comp_trivialBorelMap _ _).trans (comp_trivialBorelMap _ _).symm
  proj_comm := congrArg (X.proj ≫ ·) (gammaTwistFunctor.map_id _)

/-! ### The class of a loop -/

/-- The span of `T`, of its paths and of `T`, with the two ends as legs. -/
def pathSpan : Spectrum ⥤ RestrictionData where
  obj T :=
    { bulk := gammaTwistFunctor.obj T
      boundary := gammaTwistFunctor.obj T.paths
      positive := T
      incl := gammaTwistFunctor.map (T.pathsEval 0)
      proj := gammaTwistFunctor.map (T.pathsEval 1) }
  map g :=
    { bulk := gammaTwistFunctor.map g
      boundary := gammaTwistFunctor.map (pathsMap g)
      positive := g
      incl_comm := (gammaTwistFunctor.map_comp _ _).symm.trans
        ((congrArg gammaTwistFunctor.map (pathsMap_comp_pathsEval g 0).symm).trans
          (gammaTwistFunctor.map_comp _ _))
      proj_comm := (gammaTwistFunctor.map_comp _ _).symm.trans
        ((congrArg gammaTwistFunctor.map (pathsMap_comp_pathsEval g 1).symm).trans
          (gammaTwistFunctor.map_comp _ _)) }
  map_id T := PositivitySpan.hom_ext (gammaTwistFunctor.map_id _)
    ((congrArg gammaTwistFunctor.map (Spectrum.Hom.ext rfl :
      pathsMap (𝟙 T) = 𝟙 T.paths)).trans (gammaTwistFunctor.map_id _)) rfl
  map_comp g g' := PositivitySpan.hom_ext (gammaTwistFunctor.map_comp _ _)
    ((congrArg gammaTwistFunctor.map (Spectrum.Hom.ext rfl :
      pathsMap (g ≫ g') = pathsMap g ≫ pathsMap g')).trans (gammaTwistFunctor.map_comp _ _)) rfl

/-- The constant span maps to the span of paths by the constant paths. -/
def constantToPathSpan (T : Spectrum) :
    PositivitySpan.constant gammaTwistFunctor T ⟶ pathSpan.obj T where
  bulk := 𝟙 _
  boundary := gammaTwistFunctor.map T.constPaths
  positive := 𝟙 _
  incl_comm := (Category.id_comp _).trans ((gammaTwistFunctor.map_id T).symm.trans
    ((congrArg gammaTwistFunctor.map (constPaths_comp_pathsEval T 0).symm).trans
      (gammaTwistFunctor.map_comp _ _)))
  proj_comm := (Category.id_comp _).trans
    ((congrArg gammaTwistFunctor.map (constPaths_comp_pathsEval T 1).symm).trans
      (gammaTwistFunctor.map_comp _ _))

/-- The constant paths make the span of paths weakly equivalent to the constant span. -/
theorem constantToPathSpan_mem (T : Spectrum) : spanEquivalences (constantToPathSpan T) :=
  ⟨MorphismProperty.id_mem _ _, gammaTwistFunctor_map_mem T.constPaths_mem,
    MorphismProperty.id_mem _ _⟩

/-- The loop, read as a path, starts at the base point. -/
theorem fibreBoundary_fibreNullPath_zero (T : Spectrum) :
    (fibreBoundary (𝟙 T) ≫ fibreNullPath (𝟙 T)) ≫ T.pathsEval 0 = trivialMap T.loop T := by
  rw [Category.assoc, fibreNullPath_zero]
  exact Spectrum.Hom.ext rfl

/-- The loop, read as a path, ends at the base point. -/
theorem fibreBoundary_fibreNullPath_one (T : Spectrum) :
    (fibreBoundary (𝟙 T) ≫ fibreNullPath (𝟙 T)) ≫ T.pathsEval 1 = trivialMap T.loop T := by
  rw [Category.assoc, fibreNullPath_one]
  exact Spectrum.Hom.ext rfl

/-- The loops of `T` between two points map to the span of paths. -/
def loopsToPathSpan (T : Spectrum) :
    boundaryOnly.obj (gammaTwistFunctor.obj T.loop) ⟶ pathSpan.obj T where
  bulk := trivialBorelMap _ _
  boundary := gammaTwistFunctor.map (fibreBoundary (𝟙 T) ≫ fibreNullPath (𝟙 T))
  positive := trivialMap _ _
  incl_comm := (comp_trivialBorelMap _ _).trans ((gammaTwistFunctor_map_trivialMap _ _).symm.trans
    ((congrArg gammaTwistFunctor.map (fibreBoundary_fibreNullPath_zero T).symm).trans
      (gammaTwistFunctor.map_comp _ _)))
  proj_comm := (congrArg (_ ≫ ·) (gammaTwistFunctor_map_trivialMap _ _)).trans
    ((comp_trivialBorelMap _ _).trans ((gammaTwistFunctor_map_trivialMap _ _).symm.trans
      ((congrArg gammaTwistFunctor.map (fibreBoundary_fibreNullPath_one T).symm).trans
        (gammaTwistFunctor.map_comp _ _))))

/-- The class in the homotopy pullback given by a class of loops on the boundary. -/
def loopSpanClass
    (h : BorelHomotopyClasses X.boundary (gammaTwistFunctor.obj T.loop)) :
    HomotopyPullbackClasses (borelEquivalences TwoGroup) stableEquivalences X T :=
  spanEquivalences.Q.map (toBoundaryOnly X) ≫ boundaryOnlyClasses.map h ≫
    spanEquivalences.Q.map (loopsToPathSpan T) ≫
      (Localization.Construction.wIso (constantToPathSpan T) (constantToPathSpan_mem T)).inv

/-- The class of loops is natural in the span. -/
theorem restrict_loopSpanClass (φ : Y ⟶ X)
    (h : BorelHomotopyClasses X.boundary (gammaTwistFunctor.obj T.loop)) :
    HomotopyPullbackClasses.restrict φ (loopSpanClass h) =
      loopSpanClass ((borelEquivalences TwoGroup).Q.map φ.boundary ≫ h) := by
  have e := congrArg spanEquivalences.Q.map (toBoundaryOnly_naturality φ)
  rw [Functor.map_comp, Functor.map_comp] at e
  unfold loopSpanClass HomotopyPullbackClasses.restrict
  rw [reassoc_of% e, Functor.map_comp boundaryOnlyClasses]
  erw [Category.assoc]
  rfl

/-- The class of loops of a class that comes from the bulk is trivial. -/
theorem loopSpanClass_incl
    (a : BorelHomotopyClasses X.bulk (gammaTwistFunctor.obj T.loop)) :
    loopSpanClass ((borelEquivalences TwoGroup).Q.map X.incl ≫ a) =
      spanEquivalences.Q.map
        (spanTrivialMap X (PositivitySpan.constant gammaTwistFunctor T)) := by
  let Q := spanEquivalences.Q
  let τ : bulkOnlyClasses ⟶ boundaryOnlyClasses :=
    Localization.Construction.natTransExtension
      { app := fun D => Q.map (toBoundaryOnly (bulkOnly.obj D))
        naturality := fun D D' φ => (Q.map_comp _ _).symm.trans
          ((congrArg Q.map (toBoundaryOnly_naturality (bulkOnly.map φ))).trans (Q.map_comp _ _)) }
  have hτ : ∀ D, τ.app ((borelEquivalences TwoGroup).Q.obj D) =
      Q.map (toBoundaryOnly (bulkOnly.obj D)) :=
    fun D => congr_app (Localization.Construction.whiskerLeft_natTransExtension _) D
  have nat := τ.naturality a
  erw [hτ, hτ] at nat
  have hX : toBoundaryOnly X ≫ boundaryOnly.map X.incl =
      toBulkOnly X ≫ toBoundaryOnly (bulkOnly.obj X.bulk) :=
    PositivitySpan.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm) rfl
  have hX' := (Q.map_comp _ _).symm.trans ((congrArg Q.map hX).trans (Q.map_comp _ _))
  let n : bulkOnly.obj (gammaTwistFunctor.obj (pathSpectrum T)) ⟶ pathSpan.obj T :=
    { bulk := gammaTwistFunctor.map (fibreProjection (𝟙 T))
      boundary := gammaTwistFunctor.map (fibreNullPath (𝟙 T))
      positive := trivialMap _ _
      incl_comm := (Category.id_comp _).trans (Eq.trans
        (congrArg gammaTwistFunctor.map (fibreNullPath_zero (𝟙 T)).symm)
        (gammaTwistFunctor.map_comp _ _))
      proj_comm := (congrArg (_ ≫ ·) (gammaTwistFunctor_map_trivialMap _ _)).trans
        ((comp_trivialBorelMap _ _).trans ((gammaTwistFunctor_map_trivialMap _ _).symm.trans
          ((congrArg gammaTwistFunctor.map (fibreNullPath_one (𝟙 T)).symm).trans
            (gammaTwistFunctor.map_comp _ _)))) }
  have hm : toBoundaryOnly (bulkOnly.obj (gammaTwistFunctor.obj T.loop)) ≫ loopsToPathSpan T =
      bulkOnly.map (gammaTwistFunctor.map (fibreBoundary (𝟙 T))) ≫ n :=
    PositivitySpan.hom_ext
      ((comp_trivialBorelMap _ _).trans ((gammaTwistFunctor_map_trivialMap _ _).symm.trans
        ((congrArg gammaTwistFunctor.map (Spectrum.Hom.ext rfl :
          trivialMap T.loop T = fibreBoundary (𝟙 T) ≫ fibreProjection (𝟙 T))).trans
            (gammaTwistFunctor.map_comp _ _))))
      ((Category.id_comp _).trans (gammaTwistFunctor.map_comp _ _))
      (Spectrum.Hom.ext rfl)
  have hn := Q_map_comp_eq_trivial (M := bulkOnly.obj (gammaTwistFunctor.obj (pathSpectrum T)))
    (subsingleton_twist (subsingleton_stableHomotopy_fibre_id T))
    (subsingleton_twist (subsingleton_stableHomotopy_fibre_id T))
    (fun _ => subsingleton_levelZeroSpectrum _ _ _)
    (bulkOnly.map (gammaTwistFunctor.map (fibreBoundary (𝟙 T)))) n
  have hm' := (Q.map_comp _ _).symm.trans ((congrArg Q.map hm).trans hn)
  have : IsIso (Q.map (constantToPathSpan T)) :=
    MorphismProperty.Q_inverts _ _ (constantToPathSpan_mem T)
  refine (cancel_mono (Q.map (constantToPathSpan T))).1 ?_
  refine Eq.trans ?_ ((congrArg Q.map (spanTrivialMap_comp _)).symm.trans (Q.map_comp _ _))
  refine Eq.trans (Eq.trans (Category.assoc _ _ _) (congrArg (Q.map (toBoundaryOnly X) ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))))))) ?_
  refine Eq.trans (congrArg (Q.map (toBoundaryOnly X) ≫ ·)
    ((congrArg (· ≫ _) (boundaryOnlyClasses.map_comp _ _)).trans (Category.assoc _ _ _))) ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hX')).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) nat.symm).trans (Category.assoc _ _ _)))).trans ?_)
  refine (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) hm').trans (comp_Q_spanTrivialMap _))).trans ?_
  exact comp_Q_spanTrivialMap _

/-- The class of loops of the twist of a class on the positive side is trivial. -/
theorem loopSpanClass_proj (b : HomotopyClasses X.positive T.loop) :
    loopSpanClass ((borelEquivalences TwoGroup).Q.map X.proj ≫ gammaTwistClasses.map b) =
      spanEquivalences.Q.map
        (spanTrivialMap X (PositivitySpan.constant gammaTwistFunctor T)) := by
  let Q := spanEquivalences.Q
  let τ : positiveOnlyClasses ⟶ gammaTwistClasses ⋙ boundaryOnlyClasses :=
    Localization.Construction.natTransExtension
      { app := fun P => Q.map (toBoundaryOnly (positiveOnly.obj P))
        naturality := fun P P' φ => (Q.map_comp _ _).symm.trans
          ((congrArg Q.map (toBoundaryOnly_naturality (positiveOnly.map φ))).trans
            (Q.map_comp _ _)) }
  have hτ : ∀ P, τ.app (stableEquivalences.Q.obj P) =
      Q.map (toBoundaryOnly (positiveOnly.obj P)) :=
    fun P => congr_app (Localization.Construction.whiskerLeft_natTransExtension _) P
  have nat := τ.naturality b
  erw [hτ, hτ] at nat
  have hX : toBoundaryOnly X ≫ boundaryOnly.map X.proj =
      toPositiveOnly X ≫ toBoundaryOnly (positiveOnly.obj X.positive) :=
    PositivitySpan.hom_ext ((Category.comp_id _).trans (comp_trivialBorelMap _ _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm) rfl
  have hX' := (Q.map_comp _ _).symm.trans ((congrArg Q.map hX).trans (Q.map_comp _ _))
  let n : positiveOnly.obj (pathSpectrum T) ⟶ pathSpan.obj T :=
    { bulk := trivialBorelMap _ _
      boundary := gammaTwistFunctor.map (fibreNullPath (𝟙 T) ≫ T.pathsSymm)
      positive := fibreProjection (𝟙 T)
      incl_comm := (comp_trivialBorelMap _ _).trans
        ((gammaTwistFunctor_map_trivialMap _ _).symm.trans
          ((congrArg gammaTwistFunctor.map (Eq.trans (fibreNullPath_one (𝟙 T)).symm
            (by rw [Category.assoc, pathsSymm_comp_pathsEval, unitInterval.symm_zero]))).trans
              (gammaTwistFunctor.map_comp _ _)))
      proj_comm := (Category.id_comp _).trans
        ((congrArg gammaTwistFunctor.map (Eq.trans (fibreNullPath_zero (𝟙 T)).symm
            (by rw [Category.assoc, pathsSymm_comp_pathsEval, unitInterval.symm_one]))).trans
              (gammaTwistFunctor.map_comp _ _)) }
  let j : T.loop ⟶ pathSpectrum T := T.reverse ≫ fibreBoundary (𝟙 T)
  have hj : fibreBoundary (𝟙 T) ≫ fibreNullPath (𝟙 T) =
      j ≫ fibreNullPath (𝟙 T) ≫ T.pathsSymm :=
    Spectrum.Hom.ext (funext fun m => ContinuousMap.ext fun (l : Path (T.base m) (T.base m)) =>
      ContinuousMap.ext fun r => congrArg (fun r' => l (unitInterval.symm r'))
        (unitInterval.symm_symm r).symm)
  have hm : toBoundaryOnly (positiveOnly.obj T.loop) ≫ loopsToPathSpan T =
      positiveOnly.map j ≫ n :=
    PositivitySpan.hom_ext ((comp_trivialBorelMap _ _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans ((congrArg gammaTwistFunctor.map hj).trans
        (gammaTwistFunctor.map_comp _ _)))
      (Spectrum.Hom.ext rfl)
  have hn := Q_map_comp_eq_trivial (M := positiveOnly.obj (pathSpectrum T))
    subsingleton_pointTwist_group
    (subsingleton_twist (subsingleton_stableHomotopy_fibre_id T))
    (subsingleton_stableHomotopy_fibre_id T) (positiveOnly.map j) n
  have hm' := (Q.map_comp _ _).symm.trans ((congrArg Q.map hm).trans hn)
  have : IsIso (Q.map (constantToPathSpan T)) :=
    MorphismProperty.Q_inverts _ _ (constantToPathSpan_mem T)
  refine (cancel_mono (Q.map (constantToPathSpan T))).1 ?_
  refine Eq.trans ?_ ((congrArg Q.map (spanTrivialMap_comp _)).symm.trans (Q.map_comp _ _))
  refine Eq.trans (Eq.trans (Category.assoc _ _ _) (congrArg (Q.map (toBoundaryOnly X) ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))))))) ?_
  refine Eq.trans (congrArg (Q.map (toBoundaryOnly X) ≫ ·)
    ((congrArg (· ≫ _) (boundaryOnlyClasses.map_comp _ _)).trans (Category.assoc _ _ _))) ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hX')).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) nat.symm).trans (Category.assoc _ _ _)))).trans ?_)
  refine (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) hm').trans (comp_Q_spanTrivialMap _))).trans ?_
  exact comp_Q_spanTrivialMap _

end StableHomotopy

end Canon

end
