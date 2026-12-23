import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Lemmas.Links3.HomotopyCoherent.VogtTheorem
import Canon.Published3.HomotopyCoherent.RepresentedMorphism

/-!
# Tests of the morphisms represented by homotopy coherent natural transformations

* for a target of Kan complexes every homotopy class represents exactly one morphism and every
  morphism is represented by exactly one class;
* the class of a natural transformation represents its morphism;
* a homotopy coherent natural transformation between diagrams without natural transformations;
* a class and a morphism that it does not represent.
-/

namespace Published3.RepresentsMorphism

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat VogtTheorem

variable {D : Type} [SmallCategory D] {H : Type*} [Category* H] (L : (D ⥤ SSet.{u}) ⥤ H)
  [L.IsLocalization (levelwise D)] {F G : D ⥤ SSet.{u}}

omit [L.IsLocalization (levelwise D)] in
/-- Property. The class of a natural transformation represents its morphism. -/
theorem ofNatTrans (f : F ⟶ G) :
    RepresentsMorphism L (SSet.π₀.mk (coherentNat.ofNatTrans f)) (L.map f) := by
  refine ⟨G, 𝟙 G, f, fun d ↦ isWeakEquivalence_id _, ?_, by rw [L.map_id, Category.comp_id]⟩
  rw [coherentNat.postcomp_id, SSet.mapπ₀_id_apply]

/-- A class represents no other morphism than that of its transpose. -/
theorem eq_toMorphism {c : SSet.π₀ (coherentNat F G)} {m : L.obj F ⟶ L.obj G}
    (h : RepresentsMorphism L c m) : m = toMorphism L c := by
  obtain ⟨G', r, f, hr, hc, hm⟩ := h
  have : IsIso (L.map r) := Localization.inverts L (levelwise D) r hr
  rw [← cancel_mono (L.map r), hm, ← toMorphism_postcomp, hc, toMorphism_ofNatTrans]

/-- A class represents the morphism of its transpose. -/
theorem of_toMorphism (hG : ∀ d, SSet.KanComplex (G.obj d)) (c : SSet.π₀ (coherentNat F G)) :
    RepresentsMorphism L c (toMorphism L c) := by
  obtain ⟨Z, rfl⟩ := c.mk_surjective
  refine ⟨cobar G, cobar.unit G, cobar.transpose Z, cobar.isWeakEquivalence_unit_app G, ?_,
    toMorphism_mk_comp L Z⟩
  refine (bijective_toMorphism L fun _ ↦ coherentNat.kanComplex_of_kanComplex hG).1 ?_
  rw [toMorphism_postcomp, toMorphism_mk_comp, toMorphism_ofNatTrans]

/-- Property. For a diagram `G` of Kan complexes every homotopy class represents exactly one
morphism. -/
theorem existsUnique_morphism (hG : ∀ d, SSet.KanComplex (G.obj d))
    (c : SSet.π₀ (coherentNat F G)) : ∃! m, RepresentsMorphism L c m :=
  ⟨_, of_toMorphism L hG c, fun _ hm ↦ eq_toMorphism L hm⟩

/-- Property. For a diagram `G` of Kan complexes every morphism is represented by exactly one
homotopy class. -/
theorem existsUnique_class (hG : ∀ d, SSet.KanComplex (G.obj d)) (m : L.obj F ⟶ L.obj G) :
    ∃! c, RepresentsMorphism L c m := by
  obtain ⟨c, rfl⟩ := (bijective_toMorphism L hG).2 m
  exact ⟨c, of_toMorphism L hG c, fun c' h ↦
    (bijective_toMorphism L hG).1 (eq_toMorphism L h).symm⟩

/-- Example. The two self-maps of a set with two elements, as maps of contractible Kan complexes,
give a diagram `G` to which there is no natural transformation from the constant diagram at the
point, but a class of homotopy coherent ones that represents an isomorphism. -/
theorem exists_isIso_of_isEmpty : ∃ F G : WalkingParallelPair ⥤ SSet.{0}, IsEmpty (F ⟶ G) ∧
    ∃ (c : SSet.π₀ (coherentNat F G)) (m : (levelwise WalkingParallelPair).Q.obj F ⟶
      (levelwise WalkingParallelPair).Q.obj G),
        RepresentsMorphism (levelwise WalkingParallelPair).Q c m ∧ IsIso m := by
  let E : Type ⥤ SSet.{0} := Codiscrete.functorToCat ⋙ nerveFunctor
  let P : WalkingParallelPair ⥤ Type := parallelPair (𝟙 Bool) (↾not)
  let T : WalkingParallelPair ⥤ Type := (Functor.const _).obj PUnit
  refine ⟨T ⋙ E, P ⋙ E, ⟨fun α ↦ ?_⟩, ?_⟩
  · have h₁ := α.naturality WalkingParallelPairHom.left
    have h₂ := α.naturality WalkingParallelPairHom.right
    let x : (nerve (Codiscrete PUnit)) _⦋0⦌ := nerveEquiv.symm (Codiscrete.mk PUnit.unit)
    let v : Bool := (((α.app .zero).app (op ⦋0⦌) x).obj 0).as
    have h : v = !v :=
      congrArg (fun f ↦ Codiscrete.as ((f.app (op ⦋0⦌) x).obj 0)) (h₁.symm.trans h₂)
    exact absurd h (by simp)
  · let g : P ⟶ T := { app := fun _ ↦ ↾fun _ ↦ PUnit.unit }
    have hn : ∀ d, Nonempty (P.obj d) := by rintro (_ | _) <;> exact ⟨true⟩
    have : IsIso ((levelwise WalkingParallelPair).Q.map (Functor.whiskerRight g E)) :=
      Localization.inverts _ (levelwise WalkingParallelPair) _ fun d ↦
        isWeakEquivalence_nerveMap_functorOfFun (g.app d)
    obtain ⟨c, hc, -⟩ := existsUnique_class (levelwise WalkingParallelPair).Q
      (fun d ↦ kanComplex_nerve_codiscrete (P.obj d))
      (inv ((levelwise WalkingParallelPair).Q.map (Functor.whiskerRight g E)))
    exact ⟨c, _, hc, inferInstance⟩

/-- Example. The map to one of two points does not represent the morphism of the other map. -/
theorem exists_not_representsMorphism : ∃ (F G : Discrete PUnit ⥤ SSet.{0}) (f g : F ⟶ G),
    ¬ RepresentsMorphism (levelwise (Discrete PUnit)).Q (SSet.π₀.mk (coherentNat.ofNatTrans f))
      ((levelwise (Discrete PUnit)).Q.map g) := by
  refine ⟨(Functor.const _).obj (discrete.obj PUnit), (Functor.const _).obj (discrete.obj Bool),
    (Functor.const _).map (discrete.map (↾fun _ ↦ true)),
    (Functor.const _).map (discrete.map (↾fun _ ↦ false)), fun h ↦ ?_⟩
  have h₁ := (eq_toMorphism _ h).trans (toMorphism_ofNatTrans _ _)
  let P : (Discrete PUnit ⥤ SSet.{0}) ⥤ Type :=
    (evaluation _ _).obj (Discrete.mk PUnit.unit) ⋙ SSet.π₀Functor
  have hP : (levelwise (Discrete PUnit)).IsInvertedBy P := fun _ _ f hf ↦
    (isIso_iff_bijective _).2 (hf _).bijective_mapπ₀
  have h₂ := ConcreteCategory.congr_hom
    (AreEqualizedByLocalization.map_eq_of_isInvertedBy h₁ P hP)
    (SSet.π₀.mk (X := discrete.obj PUnit) PUnit.unit)
  exact absurd (congrArg (π₀DiscreteEquiv Bool) h₂) Bool.false_ne_true

end Published3.RepresentsMorphism
