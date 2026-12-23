import Canon.Other.Proofs.Lemmas.StableHomotopy.SpanFractions
import Canon.Other.Proofs.Lemmas.StableHomotopy.SpanLoops
import Canon.Other.Proofs.Lemmas.StableHomotopy.TwistGlue

/-!
# Classes of spans from null homotopies of both sides

A map of spans to a constant span, with null homotopies on the bulk and on the positive side, has
the class of a loop on the boundary: the first homotopy backwards, then the second. So has every
class with trivial bulk and trivial positive part: a span equivalent to the source carries such
homotopies strictly.

## Main results

* `Canon.StableHomotopy.Q_map_pathSpan_eval`: the two ends of a homotopy of spans have one class.
* `Canon.StableHomotopy.exists_eq_loopSpanClass_of_null`: the loop of two null homotopies.
* `Canon.StableHomotopy.exists_loopSpanClass`: classes with both parts trivial come from loops.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory Spectrum PositivitySpan
open StableSymmetryType.Splitting (trivialBorelMap)

variable {X : RestrictionData} {T : Spectrum}

/-- The constant paths make the spans of paths weakly equivalent. -/
theorem pathSpan_map_constPaths_mem (T : Spectrum) :
    spanEquivalences (pathSpan.map T.constPaths) := by
  refine ⟨gammaTwistFunctor_map_mem T.constPaths_mem, gammaTwistFunctor_map_mem fun k => ?_,
    T.constPaths_mem⟩
  have e : T.constPaths ≫ pathsMap T.constPaths = T.constPaths ≫ T.paths.constPaths :=
    Spectrum.Hom.ext rfl
  refine (Function.Bijective.of_comp_iff _ (T.constPaths_mem k)).1 ?_
  rw [← stableHomotopyMap_comp, e, stableHomotopyMap_comp]
  exact (T.paths.constPaths_mem k).comp (T.constPaths_mem k)

/-- The two ends of a homotopy of maps to the spans of paths have one class. -/
theorem Q_map_pathSpan_eval (Φ : X ⟶ pathSpan.obj T.paths) :
    spanEquivalences.Q.map (Φ ≫ pathSpan.map (T.pathsEval 0)) =
      spanEquivalences.Q.map (Φ ≫ pathSpan.map (T.pathsEval 1)) := by
  have : IsIso (spanEquivalences.Q.map (pathSpan.map T.constPaths)) :=
    MorphismProperty.Q_inverts _ _ (pathSpan_map_constPaths_mem T)
  have h : spanEquivalences.Q.map (pathSpan.map (T.pathsEval 0)) =
      spanEquivalences.Q.map (pathSpan.map (T.pathsEval 1)) := by
    refine (cancel_epi (spanEquivalences.Q.map (pathSpan.map T.constPaths))).1 ?_
    simp only [← Functor.map_comp, constPaths_comp_pathsEval]
  rw [Functor.map_comp, Functor.map_comp, h]

/-- Null homotopies of the bulk and of the positive side of a map to a constant span give a loop
on the boundary with the class of the map. -/
theorem exists_eq_loopSpanClass_of_null
    (f : X ⟶ PositivitySpan.constant gammaTwistFunctor T)
    (Hb : X.bulk ⟶ gammaTwistFunctor.obj T.paths)
    (hb₀ : Hb ≫ gammaTwistFunctor.map (T.pathsEval 0) = f.bulk)
    (hb₁ : Hb ≫ gammaTwistFunctor.map (T.pathsEval 1) = trivialBorelMap _ _)
    (Hp : X.positive ⟶ T.paths) (hp₀ : Hp ≫ T.pathsEval 0 = f.positive)
    (hp₁ : Hp ≫ T.pathsEval 1 = trivialMap _ _) :
    ∃ g : X.boundary ⟶ gammaTwistFunctor.obj T.loop,
      spanEquivalences.Q.map f = loopSpanClass ((borelEquivalences TwoGroup).Q.map g) := by
  let a := X.incl ≫ Hb
  let b := X.proj ≫ gammaTwistFunctor.map Hp
  have ha : a ≫ gammaTwistFunctor.map (T.pathsEval 0) = f.boundary :=
    (Category.assoc _ _ _).trans ((congrArg (X.incl ≫ ·) hb₀).trans
      (f.incl_comm.trans (Category.comp_id _)))
  have hb : b ≫ gammaTwistFunctor.map (T.pathsEval 0) = f.boundary :=
    (Category.assoc _ _ _).trans ((congrArg (X.proj ≫ ·)
      ((gammaTwistFunctor.map_comp _ _).symm.trans (congrArg gammaTwistFunctor.map hp₀))).trans
        (f.proj_comm.trans (Category.comp_id _)))
  have h := ha.trans hb.symm
  let w := twistGlue a b h
  have hw₀ : w ≫ gammaTwistFunctor.map (T.pathsEval 0) = trivialBorelMap _ _ :=
    (twistGlue_zero a b h).trans ((Category.assoc _ _ _).trans
      ((congrArg (X.incl ≫ ·) hb₁).trans (comp_trivialBorelMap _ _)))
  have hw₁ : w ≫ gammaTwistFunctor.map (T.pathsEval 1) = trivialBorelMap _ _ :=
    (twistGlue_one a b h).trans ((Category.assoc _ _ _).trans ((congrArg (X.proj ≫ ·)
      ((gammaTwistFunctor.map_comp _ _).symm.trans ((congrArg gammaTwistFunctor.map hp₁).trans
        (gammaTwistFunctor_map_trivialMap _ _)))).trans (comp_trivialBorelMap _ _)))
  let g := twistLoopLift w (fun n q => twistValue_eq_base hw₀ n q)
    (fun n q => twistValue_eq_base hw₁ n q)
  let Φ : X ⟶ pathSpan.obj T.paths :=
    { bulk := Hb
      boundary := w ≫ gammaTwistFunctor.map T.pathsShrink
      positive := Hp
      incl_comm := (twistGlue_shrink_zero a b h).symm.trans
        ((congrArg (w ≫ ·) (gammaTwistFunctor.map_comp _ _)).trans (Category.assoc _ _ _).symm)
      proj_comm := (twistGlue_shrink_one a b h).symm.trans
        ((congrArg (w ≫ ·) (gammaTwistFunctor.map_comp _ _)).trans (Category.assoc _ _ _).symm) }
  have e₀ : Φ ≫ pathSpan.map (T.pathsEval 0) = f ≫ constantToPathSpan T := by
    refine PositivitySpan.hom_ext (hb₀.trans (Category.comp_id _).symm) ?_
      (hp₀.trans (Category.comp_id _).symm)
    refine (Category.assoc _ _ _).trans ((congrArg (w ≫ ·)
      ((gammaTwistFunctor.map_comp _ _).symm.trans
        ((congrArg gammaTwistFunctor.map T.pathsShrink_zero).trans
          (gammaTwistFunctor.map_comp _ _)))).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ gammaTwistFunctor.map T.constPaths)
      ((twistGlue_midTime a b h).trans ha))
  have e₁ : Φ ≫ pathSpan.map (T.pathsEval 1) =
      toBoundaryOnly X ≫ boundaryOnly.map g ≫ loopsToPathSpan T := by
    refine PositivitySpan.hom_ext (hb₁.trans ?_) ?_ (hp₁.trans ?_)
    · exact ((congrArg (trivialBorelMap _ _ ≫ ·) (Category.id_comp _)).trans
        (comp_trivialBorelMap _ _)).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (w ≫ ·)
        ((gammaTwistFunctor.map_comp _ _).symm.trans
          ((congrArg gammaTwistFunctor.map T.pathsShrink_one).trans
            (gammaTwistFunctor.map_id _)))).trans ((Category.comp_id _).trans ?_))
      refine Eq.trans (twistLoopLift_fibreNullPath w (fun n q => twistValue_eq_base hw₀ n q)
        (fun n q => twistValue_eq_base hw₁ n q)).symm ?_
      exact (Category.id_comp (g ≫ (loopsToPathSpan T).boundary)).symm
    · exact Spectrum.Hom.ext rfl
  refine ⟨g, ?_⟩
  let Q := spanEquivalences.Q
  have : IsIso (Q.map (constantToPathSpan T)) :=
    MorphismProperty.Q_inverts _ _ (constantToPathSpan_mem T)
  refine (cancel_mono (Q.map (constantToPathSpan T))).1 ?_
  refine (Q.map_comp _ _).symm.trans ((congrArg Q.map e₀.symm).trans
    ((Q_map_pathSpan_eval Φ).trans ((congrArg Q.map e₁).trans ?_)))
  refine Eq.trans ?_ (Eq.trans (Category.assoc _ _ _) (congrArg (Q.map (toBoundaryOnly X) ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))))))).symm
  exact (Q.map_comp _ _).trans (congrArg (_ ≫ ·) ((Q.map_comp _ _).trans
    (congrArg (· ≫ _) (Category.id_comp _).symm)))

/-- A map to a constant span whose bulk and positive components have trivial classes gets strict
null homotopies on a weakly equivalent span. -/
theorem exists_strict_null (f : X ⟶ PositivitySpan.constant gammaTwistFunctor T)
    (hb : (borelEquivalences TwoGroup).Q.map f.bulk =
      (borelEquivalences TwoGroup).Q.map (trivialBorelMap _ _))
    (hp : stableEquivalences.Q.map f.positive = stableEquivalences.Q.map (trivialMap _ _)) :
    ∃ (Y : RestrictionData) (e : Y ⟶ X) (Hb : Y.bulk ⟶ gammaTwistFunctor.obj T.paths)
      (Hp : Y.positive ⟶ T.paths), spanEquivalences e ∧
      Hb ≫ gammaTwistFunctor.map (T.pathsEval 0) = (e ≫ f).bulk ∧
      Hb ≫ gammaTwistFunctor.map (T.pathsEval 1) = trivialBorelMap _ _ ∧
      Hp ≫ T.pathsEval 0 = (e ≫ f).positive ∧ Hp ≫ T.pathsEval 1 = trivialMap _ _ := by
  obtain ⟨B₁, tb, htb, hB⟩ := exists_homotopic_of_Q_map_eq hb
  obtain ⟨P₁, tp, htp, hP⟩ := Spectrum.exists_homotopic_of_Q_map_eq hp
  let Db := borelPullback X.incl tb
  let toBulk : Db ⟶ borelPullback (𝟙 X.bulk) tb :=
    borelPullbackMap (𝟙 X.bulk) tb X.incl (𝟙 B₁) (𝟙 X.bulk) rfl
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  let q : Db ⟶ gammaTwistFunctor.obj X.positive := borelPullbackFst X.incl tb ≫ X.proj
  let toPositive : borelPullback q (gammaTwistFunctor.map tp) ⟶
      gammaTwistFunctor.obj (pullbackSquare (𝟙 X.positive) tp) :=
    borelPullbackMap (gammaTwistFunctor.map (𝟙 X.positive)) (gammaTwistFunctor.map tp) q
      (𝟙 _) (𝟙 _) (congrArg (q ≫ ·) (gammaTwistFunctor.map_id _))
      ((Category.id_comp _).trans (Category.comp_id _).symm) ≫ twistPullback (𝟙 X.positive) tp
  let Y : RestrictionData :=
    { bulk := borelPullback (𝟙 X.bulk) tb
      boundary := borelPullback q (gammaTwistFunctor.map tp)
      positive := pullbackSquare (𝟙 X.positive) tp
      incl := borelPullbackFst q (gammaTwistFunctor.map tp) ≫ toBulk
      proj := toPositive }
  let e : Y ⟶ X :=
    { bulk := borelPullbackFst (𝟙 X.bulk) tb
      boundary := borelPullbackFst q (gammaTwistFunctor.map tp) ≫ borelPullbackFst X.incl tb
      positive := pullbackFst (𝟙 X.positive) tp
      incl_comm := Action.Hom.ext rfl
      proj_comm := (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (twistPullback_fst (𝟙 X.positive) tp)).trans (Action.Hom.ext rfl)) }
  have hbulk : AreBorelHomotopic (e ≫ f).bulk (trivialBorelMap _ _) := by
    have h₁ : AreBorelHomotopic (borelPullbackFst (𝟙 X.bulk) tb ≫ 𝟙 X.bulk)
        (borelPullbackSnd (𝟙 X.bulk) tb ≫ tb) :=
      ⟨borelPullbackHomotopy _ _, pullbackHomotopy_zero _ _, pullbackHomotopy_one _ _⟩
    have h₂ := h₁.comp_right f.bulk
    rw [Category.comp_id, Category.assoc] at h₂
    have h₃ := hB.comp_left (borelPullbackSnd (𝟙 X.bulk) tb)
    rw [comp_trivialBorelMap, comp_trivialBorelMap] at h₃
    exact h₂.trans h₃
  have hpos : AreHomotopicMaps (e ≫ f).positive (trivialMap _ _) := by
    have h₁ : AreHomotopicMaps (pullbackFst (𝟙 X.positive) tp ≫ 𝟙 X.positive)
        (pullbackSnd (𝟙 X.positive) tp ≫ tp) :=
      ⟨pullbackHomotopy _ _, pullbackHomotopy_zero _ _, pullbackHomotopy_one _ _⟩
    have h₂ := h₁.comp_right f.positive
    rw [Category.comp_id, Category.assoc] at h₂
    exact h₂.trans (hP.comp_left (pullbackSnd (𝟙 X.positive) tp))
  obtain ⟨H, H₀, H₁⟩ := hbulk
  obtain ⟨Hp, hp₀, hp₁⟩ := hpos
  refine ⟨Y, e, H ≫ twistPaths T, Hp,
    ⟨pullbackFst_mem _ htb, ?_, pullbackFst_mem _ htp⟩, ?_, ?_, hp₀, hp₁⟩
  · exact MorphismProperty.comp_mem (borelEquivalences TwoGroup) _ _
      (pullbackFst_mem _ (gammaTwistFunctor_map_mem htp)) (pullbackFst_mem _ htb)
  · exact Action.Hom.ext ((congrArg (H.hom ≫ ·) (twistPaths_comp_pathsEval T 0)).trans H₀)
  · exact Action.Hom.ext ((congrArg (H.hom ≫ ·) (twistPaths_comp_pathsEval T 1)).trans H₁)

/-- A class in the homotopy pullback whose bulk and positive parts are trivial is the class of
loops on the boundary. -/
theorem exists_loopSpanClass
    (z : HomotopyPullbackClasses (borelEquivalences TwoGroup) stableEquivalences X T)
    (hb : HomotopyPullbackClasses.toBulk z =
      (borelEquivalences TwoGroup).Q.map (trivialBorelMap _ _))
    (hp : HomotopyPullbackClasses.toPositive z = stableEquivalences.Q.map (trivialMap _ _)) :
    ∃ h : BorelHomotopyClasses X.boundary (gammaTwistFunctor.obj T.loop), z = loopSpanClass h := by
  obtain ⟨X₁, s, f, hs, hz⟩ := exists_span_roof z
  have hfb : (borelEquivalences TwoGroup).Q.map f.bulk =
      (borelEquivalences TwoGroup).Q.map (trivialBorelMap _ _) := by
    refine ((Category.id_comp _).symm.trans (congrArg
      (fun u => HomotopyPullbackClasses.bulkLift.map u) hz.symm)).trans ?_
    refine ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) (Category.id_comp _) hb)).trans ?_
    exact ((borelEquivalences TwoGroup).Q.map_comp _ _).symm.trans
      (congrArg _ (comp_trivialBorelMap _ _))
  have hfp : stableEquivalences.Q.map f.positive =
      stableEquivalences.Q.map (trivialMap _ _) := by
    refine ((Category.id_comp _).symm.trans (congrArg
      (fun u => HomotopyPullbackClasses.positiveLift.map u) hz.symm)).trans ?_
    refine ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) (Category.id_comp _) hp)).trans ?_
    exact (stableEquivalences.Q.map_comp _ _).symm.trans (congrArg _ (Spectrum.Hom.ext rfl))
  obtain ⟨Y, e, Hb, Hp, he, hb₀, hb₁, hp₀, hp₁⟩ := exists_strict_null f hfb hfp
  obtain ⟨g, hg⟩ := exists_eq_loopSpanClass_of_null (e ≫ f) Hb hb₀ hb₁ Hp hp₀ hp₁
  have : IsIso ((borelEquivalences TwoGroup).Q.map (e ≫ s).boundary) :=
    MorphismProperty.Q_inverts _ _ (MorphismProperty.comp_mem _ _ _ he.2.1 hs.2.1)
  have : IsIso (spanEquivalences.Q.map (e ≫ s)) :=
    MorphismProperty.Q_inverts _ _ ⟨MorphismProperty.comp_mem _ _ _ he.1 hs.1,
      MorphismProperty.comp_mem _ _ _ he.2.1 hs.2.1,
      MorphismProperty.comp_mem _ _ _ he.2.2 hs.2.2⟩
  refine ⟨inv ((borelEquivalences TwoGroup).Q.map (e ≫ s).boundary) ≫
    (borelEquivalences TwoGroup).Q.map g, (cancel_epi (spanEquivalences.Q.map (e ≫ s))).1 ?_⟩
  refine Eq.trans ?_ ((congrArg loopSpanClass (IsIso.hom_inv_id_assoc _ _)).symm.trans
    (restrict_loopSpanClass (e ≫ s) _).symm)
  refine ((congrArg (· ≫ z) (spanEquivalences.Q.map_comp e s)).trans
    (Category.assoc _ _ _)).trans ?_
  exact (congrArg (_ ≫ ·) hz).trans ((spanEquivalences.Q.map_comp e f).symm.trans hg)

end StableHomotopy

end Canon

end
