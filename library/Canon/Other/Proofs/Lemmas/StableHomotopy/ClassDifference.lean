import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelExactness
import Canon.Other.Proofs.Lemmas.StableHomotopy.DifferenceFibre
import Canon.Other.Proofs.Lemmas.StableHomotopy.LoopShift
import Canon.Other.Proofs.Lemmas.StableHomotopy.PointSpectrum
import Canon.Other.Proofs.Lemmas.StableHomotopy.ProductLocalization
import Canon.Other.Proofs.Lemmas.StableHomotopy.SpanTrivial
import Canon.Other.Proofs.Lemmas.StableHomotopy.TwistClasses

/-!
# Differences of classes

In the stable homotopy category every object carries a difference `T × T → T`, inverse to the
concatenation of loops next to the second component. A functor from it that keeps products gives a
difference of classes, natural in the source and carried along by functors; classes with trivial
difference agree.

## Main statements

* `Canon.StableHomotopy.twistDifference`, `Canon.StableHomotopy.spanDifference`
* `Canon.StableHomotopy.eq_of_twistDifference_eq_trivial`
* `Canon.StableHomotopy.toBulk_spanDifference`
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval
open CategoryTheory Limits Spectrum

/-- A family of maps into one object that maps absorb keeps absorbing classes. -/
theorem comp_Q_map_of_absorbing {C : Type*} [Category* C] (W : MorphismProperty C) {U : C}
    (z : ∀ X, X ⟶ U) (hz : ∀ {X Y : C} (φ : X ⟶ Y), φ ≫ z Y = z X) {X Y : C}
    (u : W.Q.obj X ⟶ W.Q.obj Y) : u ≫ W.Q.map (z Y) = W.Q.map (z X) := by
  let τ : 𝟭 _ ⟶ (Functor.const W.Localization).obj (W.Q.obj U) :=
    Localization.Construction.natTransExtension
      { app := fun X => W.Q.map (z X)
        naturality := fun X Y φ => by
          change _ = _ ≫ 𝟙 _
          rw [Category.comp_id]
          exact (W.Q.map_comp _ _).symm.trans (congrArg W.Q.map (hz φ)) }
  have e : ∀ X, τ.app (W.Q.obj X) = W.Q.map (z X) := fun X =>
    congr_app (Localization.Construction.whiskerLeft_natTransExtension _) X
  have h := τ.naturality u
  erw [e, e] at h
  exact h.trans (Category.comp_id _)

/-! ### The difference in the stable homotopy category -/

namespace Spectrum

/-- Running a loop along a reparametrisation of the interval that fixes its ends. -/
theorem exists_homotopy_reparam (E : Spectrum) (τ : C(I, I)) (h₀ : τ 0 = 0) (h₁ : τ 1 = 1)
    (φ : E.loop ⟶ E.loop)
    (hφ : ∀ n (p : E.loop.space n) (s : I), asPath (φ.app n p) s = asPath p (τ s)) :
    ∃ H : E.loop ⟶ E.loop.paths,
      H ≫ E.loop.pathsEval 0 = φ ∧ H ≫ E.loop.pathsEval 1 = 𝟙 _ := by
  let ν : C(I × I, I) := ⟨fun q => Set.projIcc 0 1 zero_le_one
    ((1 - (q.1 : ℝ)) * τ q.2 + (q.1 : ℝ) * q.2), continuous_projIcc.comp (by fun_prop)⟩
  have hν₀ : ∀ t, ν (t, 0) = 0 := fun t => Set.projIcc_of_le_left zero_le_one (by simp [h₀])
  have hν₁ : ∀ t, ν (t, 1) = 1 := fun t => Set.projIcc_of_right_le zero_le_one (by simp [h₁])
  let v : ∀ n, C(E.loop.space n × I, E.loop.space n) := fun n =>
    ⟨fun q => (⟨⟨fun s => asPath q.1 (ν (q.2, s)),
        (asPath q.1).continuous.comp ((map_continuous ν).comp (continuous_const.prodMk
          continuous_id))⟩, by simp [hν₀], by simp [hν₁]⟩ : Path (E.base n) (E.base n)),
      Path.continuous_uncurry_iff.1 <| Continuous.eval
        (f := fun a : (E.loop.space n × I) × I => asPath a.1.1)
        (g := fun a => ν (a.1.2, a.2)) (continuous_fst.comp continuous_fst)
        ((map_continuous ν).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩
  refine ⟨{ app := fun n => ⟨fun p => (v n).curry p, (v n).curry.continuous⟩
            map_base := fun n => ContinuousMap.ext fun t => Path.ext (funext fun s => rfl)
            comm := fun n u p => ContinuousMap.ext fun t => Path.ext (funext fun s => rfl) },
    ?_, ?_⟩
  · refine Hom.ext (funext fun n => ContinuousMap.ext fun p => Path.ext (funext fun s => ?_))
    refine Eq.trans ?_ (hφ n p s).symm
    show asPath p (ν (0, s)) = _
    refine congrArg (asPath p) ?_
    show Set.projIcc (0 : ℝ) 1 zero_le_one _ = _
    simp
  · refine Hom.ext (funext fun n => ContinuousMap.ext fun p => Path.ext (funext fun s => ?_))
    show asPath p (ν (1, s)) = _
    refine congrArg (asPath p) ?_
    show Set.projIcc (0 : ℝ) 1 zero_le_one _ = _
    simp

/-- A loop followed by the constant one is that loop. -/
theorem Q_loopConcat_trivial (E : Spectrum) :
    stableEquivalences.Q.map (loopConcat (𝟙 E.loop) (trivialMap _ _)) = 𝟙 _ := by
  obtain ⟨H, e₀, e₁⟩ := exists_homotopy_reparam E
    ⟨fun s => Set.projIcc 0 1 zero_le_one (2 * (s : ℝ)), continuous_projIcc.comp (by fun_prop)⟩
    (Set.projIcc_of_le_left zero_le_one (by simp)) (Set.projIcc_of_right_le zero_le_one (by simp))
    (loopConcat (𝟙 E.loop) (trivialMap _ _)) fun n p s => by
      show (asPath p).trans (Path.refl _) s = asPath p _
      rw [Path.trans_apply]
      split_ifs with h
      · exact congrArg (asPath p) (Set.projIcc_of_mem zero_le_one
          ⟨by have := s.2.1; linarith, by linarith⟩).symm
      · exact ((asPath p).target).symm.trans (congrArg (asPath p)
          (Set.projIcc_of_right_le zero_le_one (by linarith [not_le.1 h])).symm)
  exact (Q_map_eq_of_homotopy H e₀ e₁).trans (stableEquivalences.Q.map_id _)

/-- A loop preceded by the constant one is that loop. -/
theorem Q_loopConcat_trivial' (E : Spectrum) :
    stableEquivalences.Q.map (loopConcat (trivialMap _ _) (𝟙 E.loop)) = 𝟙 _ := by
  obtain ⟨H, e₀, e₁⟩ := exists_homotopy_reparam E
    ⟨fun s => Set.projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1), continuous_projIcc.comp (by fun_prop)⟩
    (Set.projIcc_of_le_left zero_le_one (by simp))
    (Set.projIcc_of_right_le zero_le_one (by norm_num))
    (loopConcat (trivialMap _ _) (𝟙 E.loop)) fun n p s => by
      show (Path.refl _).trans (asPath p) s = asPath p _
      rw [Path.trans_apply]
      split_ifs with h
      · exact ((asPath p).source).symm.trans (congrArg (asPath p)
          (Set.projIcc_of_le_left zero_le_one (by linarith)).symm)
      · exact congrArg (asPath p) (Set.projIcc_of_mem zero_le_one
          ⟨by linarith [not_le.1 h], by have := s.2.2; linarith⟩).symm
  exact (Q_map_eq_of_homotopy H e₀ e₁).trans (stableEquivalences.Q.map_id _)

/-- Composing any class with a trivial one gives a trivial class. -/
theorem Q_comp_trivialMap {A B C : Spectrum} (u : HomotopyClasses A B) :
    u ≫ stableEquivalences.Q.map (trivialMap B C) = stableEquivalences.Q.map (trivialMap A C) :=
  comp_Q_map_of_absorbing stableEquivalences (fun X => trivialMap X C)
    (fun _ => Hom.ext (funext fun _ => ContinuousMap.ext fun _ => rfl)) u

/-- The classes of maps to a product are pairs of classes. -/
def classPair (T : Spectrum) :
    IsLimit (BinaryFan.mk (stableEquivalences.Q.map (prodFst T T))
      (stableEquivalences.Q.map (prodSnd T T))) :=
  isLimitClassesPair (isLimitProd T T)

/-- A spectrum is the loops of its shift in the stable homotopy category. -/
def loopShiftIso (T : Spectrum) :
    stableEquivalences.Q.obj T ≅ stableEquivalences.Q.obj (T.shift 1).loop :=
  (Localization.Construction.wIso T.adjointPathsPoint T.adjointPathsPoint_mem).symm ≪≫
    Localization.Construction.wIso T.adjointPathsEnd T.adjointPathsEnd_mem

/-- Pairs of classes of maps to a spectrum, as classes of maps to the product. -/
def pairClass {A T : Spectrum} (u v : HomotopyClasses A T) : HomotopyClasses A (T.prod T) :=
  (classPair T).lift (BinaryFan.mk u v)

theorem pairClass_fst {A T : Spectrum} (u v : HomotopyClasses A T) :
    pairClass u v ≫ stableEquivalences.Q.map (prodFst T T) = u :=
  (classPair T).fac (BinaryFan.mk u v) ⟨.left⟩

theorem pairClass_snd {A T : Spectrum} (u v : HomotopyClasses A T) :
    pairClass u v ≫ stableEquivalences.Q.map (prodSnd T T) = v :=
  (classPair T).fac (BinaryFan.mk u v) ⟨.right⟩

theorem classes_ext {A T : Spectrum} {p q : HomotopyClasses A (T.prod T)}
    (h₁ : p ≫ stableEquivalences.Q.map (prodFst T T) = q ≫ stableEquivalences.Q.map (prodFst T T))
    (h₂ : p ≫ stableEquivalences.Q.map (prodSnd T T) = q ≫ stableEquivalences.Q.map (prodSnd T T)) :
    p = q :=
  BinaryFan.IsLimit.hom_ext (classPair T) h₁ h₂

theorem comp_pairClass {A B T : Spectrum} (w : HomotopyClasses A B) (u v : HomotopyClasses B T) :
    w ≫ pairClass u v = pairClass (w ≫ u) (w ≫ v) :=
  classes_ext
    (by rw [Category.assoc, pairClass_fst, pairClass_fst])
    (by rw [Category.assoc, pairClass_snd, pairClass_snd])

/-- The sum of two classes of maps to loops. -/
theorem Q_prodLift_concat {A E : Spectrum} (f g : A ⟶ E.loop) :
    pairClass (stableEquivalences.Q.map f) (stableEquivalences.Q.map g) ≫
      stableEquivalences.Q.map (loopConcat (prodFst E.loop E.loop) (prodSnd E.loop E.loop)) =
      stableEquivalences.Q.map (loopConcat f g) := by
  rw [show pairClass (stableEquivalences.Q.map f) (stableEquivalences.Q.map g) =
    stableEquivalences.Q.map (prodLift f g) from classes_ext
      ((pairClass_fst _ _).trans
        (congrArg stableEquivalences.Q.map (prodLift_fst f g)).symm |>.trans
        (Functor.map_comp _ _ _))
      ((pairClass_snd _ _).trans
        (congrArg stableEquivalences.Q.map (prodLift_snd f g)).symm |>.trans
        (Functor.map_comp _ _ _)), ← Functor.map_comp]
  rfl

/-- Concatenation next to the second loop is a stable equivalence. -/
theorem concatShear_mem (E : Spectrum) : stableEquivalences
    (prodLift (loopConcat (prodFst E.loop E.loop) (prodSnd E.loop E.loop))
      (prodSnd E.loop E.loop)) := fun k => by
  refine Function.Bijective.of_comp_iff' (bijective_prod E.loop E.loop k) _ |>.1 ?_
  have h := Equiv.bijective
    ({ toFun := fun p => (p.1 + p.2, p.2)
       invFun := fun p => (p.1 - p.2, p.2)
       left_inv := fun p => Prod.ext (add_sub_cancel_right p.1 p.2) rfl
       right_inv := fun p => Prod.ext (sub_add_cancel p.1 p.2) rfl } :
      E.loop.StableHomotopyGroup k × E.loop.StableHomotopyGroup k ≃ _)
  convert h.comp (bijective_prod E.loop E.loop k) using 1
  funext c
  refine Prod.ext ?_ ?_
  · exact ((congrFun (stableHomotopyMap_comp _ _ k) c).symm.trans
      (stableHomotopyMap_loopConcat _ _ c))
  · exact (congrFun (stableHomotopyMap_comp _ _ k) c).symm

/-- The sum `T × T → T`: concatenation, for `T` written as loops. -/
def classSum (T : Spectrum) :
    stableEquivalences.Q.obj (T.prod T) ⟶ stableEquivalences.Q.obj T :=
  pairClass (stableEquivalences.Q.map (prodFst T T) ≫ (loopShiftIso T).hom)
      (stableEquivalences.Q.map (prodSnd T T) ≫ (loopShiftIso T).hom) ≫
    stableEquivalences.Q.map (loopConcat (prodFst _ _) (prodSnd _ _)) ≫ (loopShiftIso T).inv

theorem pairClass_classSum {A T : Spectrum} (u v : HomotopyClasses A T) :
    pairClass u v ≫ classSum T = pairClass (u ≫ (loopShiftIso T).hom) (v ≫ (loopShiftIso T).hom) ≫
      stableEquivalences.Q.map (loopConcat (prodFst _ _) (prodSnd _ _)) ≫
        (loopShiftIso T).inv := by
  rw [classSum, ← Category.assoc (pairClass u v), comp_pairClass]
  simp only [← Category.assoc, pairClass_fst, pairClass_snd]

theorem pairClass_trivial_classSum (T : Spectrum) :
    pairClass (stableEquivalences.Q.map (trivialMap T T)) (𝟙 (stableEquivalences.Q.obj T)) ≫
      classSum T = 𝟙 _ := by
  rw [pairClass_classSum, Q_trivialMap_comp, Category.id_comp,
    show pairClass (stableEquivalences.Q.map (trivialMap T (T.shift 1).loop))
        (loopShiftIso T).hom = (loopShiftIso T).hom ≫ pairClass
          (stableEquivalences.Q.map (trivialMap _ _)) (stableEquivalences.Q.map (𝟙 _)) by
      rw [comp_pairClass, Q_comp_trivialMap, CategoryTheory.Functor.map_id, Category.comp_id],
    Category.assoc, ← Category.assoc (pairClass _ _), Q_prodLift_concat, Q_loopConcat_trivial']
  simp

theorem pairClass_classSum_trivial (T : Spectrum) :
    pairClass (𝟙 (stableEquivalences.Q.obj T)) (stableEquivalences.Q.map (trivialMap T T)) ≫
      classSum T = 𝟙 _ := by
  rw [pairClass_classSum, Q_trivialMap_comp, Category.id_comp,
    show pairClass (loopShiftIso T).hom (stableEquivalences.Q.map (trivialMap T (T.shift 1).loop)) =
        (loopShiftIso T).hom ≫ pairClass (stableEquivalences.Q.map (𝟙 _))
          (stableEquivalences.Q.map (trivialMap _ _)) by
      rw [comp_pairClass, Q_comp_trivialMap, CategoryTheory.Functor.map_id, Category.comp_id],
    Category.assoc, ← Category.assoc (pairClass _ _), Q_prodLift_concat, Q_loopConcat_trivial]
  simp

/-- The sum next to the second component is invertible. -/
theorem isIso_shear (T : Spectrum) :
    IsIso (pairClass (classSum T) (stableEquivalences.Q.map (prodSnd T T))) := by
  let e := loopShiftIso T
  let L := (T.shift 1).loop
  let ee : stableEquivalences.Q.obj (T.prod T) ≅ stableEquivalences.Q.obj (L.prod L) :=
    (classPair T).conePointsIsoOfNatIso (classPair L) (mapPairIso e e)
  have hee : ee.hom = pairClass (stableEquivalences.Q.map (prodFst T T) ≫ e.hom)
      (stableEquivalences.Q.map (prodSnd T T) ≫ e.hom) :=
    classes_ext
      (((IsLimit.conePointsIsoOfNatIso_hom_comp (classPair T) (classPair L) (mapPairIso e e)
        ⟨.left⟩)).trans (pairClass_fst _ _).symm)
      (((IsLimit.conePointsIsoOfNatIso_hom_comp (classPair T) (classPair L) (mapPairIso e e)
        ⟨.right⟩)).trans (pairClass_snd _ _).symm)
  have : IsIso (stableEquivalences.Q.map (prodLift (loopConcat (prodFst L L) (prodSnd L L))
      (prodSnd L L))) := MorphismProperty.Q_inverts _ _ (concatShear_mem _)
  suffices h : pairClass (classSum T) (stableEquivalences.Q.map (prodSnd T T)) =
      ee.hom ≫ stableEquivalences.Q.map (prodLift (loopConcat (prodFst L L) (prodSnd L L))
        (prodSnd L L)) ≫ ee.inv by
    rw [h]; infer_instance
  rw [← Category.assoc, Iso.eq_comp_inv]
  refine classes_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, ← Functor.map_comp, prodLift_fst, hee, pairClass_fst,
      ← Category.assoc, pairClass_fst, classSum, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  · rw [Category.assoc, Category.assoc, ← Functor.map_comp, prodLift_snd, hee, pairClass_snd,
      ← Category.assoc, pairClass_snd]

/-- The difference `T × T → T`: the first component of the inverse of the sum next to the second
component. -/
def classDelta (T : Spectrum) :
    stableEquivalences.Q.obj (T.prod T) ⟶ stableEquivalences.Q.obj T :=
  have := isIso_shear T
  inv (pairClass (classSum T) (stableEquivalences.Q.map (prodSnd T T))) ≫
    stableEquivalences.Q.map (prodFst T T)

theorem pairClass_classDelta_of_sum {A T : Spectrum} {u v w : HomotopyClasses A T}
    (h : pairClass w v ≫ classSum T = u) : pairClass u v ≫ classDelta T = w := by
  have := isIso_shear T
  have e : pairClass u v =
      pairClass w v ≫ pairClass (classSum T) (stableEquivalences.Q.map (prodSnd T T)) := by
    rw [comp_pairClass, h, pairClass_snd]
  rw [e, classDelta, Category.assoc, IsIso.hom_inv_id_assoc, pairClass_fst]

/-- A class less the trivial one is that class. -/
theorem classDelta_trivial (T : Spectrum) :
    pairClass (𝟙 _) (stableEquivalences.Q.map (trivialMap T T)) ≫ classDelta T = 𝟙 _ :=
  pairClass_classDelta_of_sum (pairClass_classSum_trivial T)

/-- A class less itself is trivial. -/
theorem classDelta_diag (T : Spectrum) :
    pairClass (𝟙 _) (𝟙 _) ≫ classDelta T = stableEquivalences.Q.map (trivialMap T T) :=
  pairClass_classDelta_of_sum (pairClass_trivial_classSum T)

/-- The pair of the difference and the second component determines the pair. -/
theorem isIso_classDelta (T : Spectrum) :
    IsIso (pairClass (classDelta T) (stableEquivalences.Q.map (prodSnd T T))) := by
  have := isIso_shear T
  suffices h : pairClass (classDelta T) (stableEquivalences.Q.map (prodSnd T T)) =
      inv (pairClass (classSum T) (stableEquivalences.Q.map (prodSnd T T))) by
    rw [h]; infer_instance
  refine classes_ext (pairClass_fst _ _) ?_
  rw [pairClass_snd, IsIso.eq_inv_comp, pairClass_snd]

end Spectrum

/-! ### Differences in the image of a functor -/

/-- A functor out of the stable homotopy category that keeps the products `T × T`. -/
abbrev KeepsSquares {D : Type*} [Category* D] (L : stableEquivalences.Localization ⥤ D) :=
  ∀ T : Spectrum, IsLimit (BinaryFan.mk (L.map (stableEquivalences.Q.map (prodFst T T)))
    (L.map (stableEquivalences.Q.map (prodSnd T T))))

variable {D D' : Type*} [Category* D] [Category* D'] {L : stableEquivalences.Localization ⥤ D}
  (h : KeepsSquares L) {U V : D} {T : Spectrum}

/-- The trivial class in the image of a functor. -/
abbrev imageTrivial (L : stableEquivalences.Localization ⥤ D) (T : Spectrum) :
    L.obj (stableEquivalences.Q.obj T) ⟶ L.obj (stableEquivalences.Q.obj T) :=
  L.map (stableEquivalences.Q.map (trivialMap T T))

/-- Two maps to the image of a spectrum, as a map to the image of its square. -/
def imagePair (u v : U ⟶ L.obj (stableEquivalences.Q.obj T)) :
    U ⟶ L.obj (stableEquivalences.Q.obj (T.prod T)) :=
  (h T).lift (BinaryFan.mk u v)

theorem imagePair_fst (u v : U ⟶ L.obj (stableEquivalences.Q.obj T)) :
    imagePair h u v ≫ L.map (stableEquivalences.Q.map (prodFst T T)) = u :=
  (h T).fac (BinaryFan.mk u v) ⟨.left⟩

theorem imagePair_snd (u v : U ⟶ L.obj (stableEquivalences.Q.obj T)) :
    imagePair h u v ≫ L.map (stableEquivalences.Q.map (prodSnd T T)) = v :=
  (h T).fac (BinaryFan.mk u v) ⟨.right⟩

include h in
theorem image_ext {p q : U ⟶ L.obj (stableEquivalences.Q.obj (T.prod T))}
    (h₁ : p ≫ L.map (stableEquivalences.Q.map (prodFst T T)) =
      q ≫ L.map (stableEquivalences.Q.map (prodFst T T)))
    (h₂ : p ≫ L.map (stableEquivalences.Q.map (prodSnd T T)) =
      q ≫ L.map (stableEquivalences.Q.map (prodSnd T T))) : p = q :=
  BinaryFan.IsLimit.hom_ext (h T) h₁ h₂

theorem imagePair_eq_comp {A : Spectrum} (w : U ⟶ L.obj (stableEquivalences.Q.obj A))
    (a b : HomotopyClasses A T) :
    imagePair h (w ≫ L.map a) (w ≫ L.map b) = w ≫ L.map (pairClass a b) :=
  image_ext h
    (by rw [imagePair_fst, Category.assoc, ← L.map_comp, pairClass_fst])
    (by rw [imagePair_snd, Category.assoc, ← L.map_comp, pairClass_snd])

theorem comp_imagePair (w : V ⟶ U) (u v : U ⟶ L.obj (stableEquivalences.Q.obj T)) :
    w ≫ imagePair h u v = imagePair h (w ≫ u) (w ≫ v) :=
  image_ext h (by rw [Category.assoc, imagePair_fst, imagePair_fst])
    (by rw [Category.assoc, imagePair_snd, imagePair_snd])

/-- The difference of two maps to the image of a spectrum. -/
def imageDifference (u v : U ⟶ L.obj (stableEquivalences.Q.obj T)) :
    U ⟶ L.obj (stableEquivalences.Q.obj T) :=
  imagePair h u v ≫ L.map (Spectrum.classDelta T)

/-- Differences are natural in the source. -/
theorem comp_imageDifference (w : V ⟶ U) (u v : U ⟶ L.obj (stableEquivalences.Q.obj T)) :
    w ≫ imageDifference h u v = imageDifference h (w ≫ u) (w ≫ v) := by
  rw [imageDifference, imageDifference, ← Category.assoc, comp_imagePair]

/-- A map less itself is trivial. -/
theorem imageDifference_self (u : U ⟶ L.obj (stableEquivalences.Q.obj T)) :
    imageDifference h u u = u ≫ imageTrivial L T := by
  have e := imagePair_eq_comp h u (𝟙 (stableEquivalences.Q.obj T)) (𝟙 _)
  rw [L.map_id, Category.comp_id] at e
  rw [imageDifference, e, Category.assoc, ← L.map_comp, classDelta_diag]

/-- A map less the trivial one is that map. -/
theorem imageDifference_trivial (u : U ⟶ L.obj (stableEquivalences.Q.obj T)) :
    imageDifference h u (u ≫ imageTrivial L T) = u := by
  have e := imagePair_eq_comp h u (𝟙 (stableEquivalences.Q.obj T))
    (stableEquivalences.Q.map (trivialMap T T))
  rw [L.map_id, Category.comp_id] at e
  rw [imageDifference, e, Category.assoc, ← L.map_comp, classDelta_trivial, L.map_id,
    Category.comp_id]

/-- Maps are equal when their difference is that of the second with itself. -/
theorem eq_of_imageDifference {u v : U ⟶ L.obj (stableEquivalences.Q.obj T)}
    (e : imageDifference h u v = imageDifference h v v) : u = v := by
  have := isIso_classDelta T
  have key : imagePair h u v = imagePair h v v := by
    refine (cancel_mono (L.map (pairClass (classDelta T)
      (stableEquivalences.Q.map (prodSnd T T))))).1 (image_ext h ?_ ?_)
    · simp only [Category.assoc, ← L.map_comp, pairClass_fst]
      exact e
    · simp only [Category.assoc, ← L.map_comp, pairClass_snd, imagePair_snd]
  rw [← imagePair_fst h u v, key, imagePair_fst]

/-- A functor that carries one product-keeping functor to another, up to isomorphism, carries
differences to differences. -/
theorem map_imageDifference (Φ : D ⥤ D') {L' : stableEquivalences.Localization ⥤ D'}
    (h' : KeepsSquares L') (ι : L ⋙ Φ ≅ L') (u v : U ⟶ L.obj (stableEquivalences.Q.obj T)) :
    Φ.map (imageDifference h u v) ≫ ι.hom.app _ =
      imageDifference h' (Φ.map u ≫ ι.hom.app _) (Φ.map v ≫ ι.hom.app _) := by
  have e : Φ.map (L.map (classDelta T)) ≫ ι.hom.app _ = ι.hom.app _ ≫ L'.map (classDelta T) :=
    ι.hom.naturality (classDelta T)
  have e₁ : Φ.map (L.map (stableEquivalences.Q.map (prodFst T T))) ≫ ι.hom.app _ =
      ι.hom.app _ ≫ L'.map (stableEquivalences.Q.map (prodFst T T)) := ι.hom.naturality _
  have e₂ : Φ.map (L.map (stableEquivalences.Q.map (prodSnd T T))) ≫ ι.hom.app _ =
      ι.hom.app _ ≫ L'.map (stableEquivalences.Q.map (prodSnd T T)) := ι.hom.naturality _
  rw [imageDifference, imageDifference, Φ.map_comp, Category.assoc, e, ← Category.assoc]
  refine congrArg (· ≫ _) (image_ext h' ?_ ?_)
  · rw [imagePair_fst, Category.assoc, ← e₁, ← Category.assoc, ← Φ.map_comp, imagePair_fst]
  · rw [imagePair_snd, Category.assoc, ← e₂, ← Category.assoc, ← Φ.map_comp, imagePair_snd]

/-- A functor that identifies two maps carries their difference to the trivial map. -/
theorem map_imageDifference_eq (Φ : D ⥤ D') {L' : stableEquivalences.Localization ⥤ D'}
    (h' : KeepsSquares L') (ι : L ⋙ Φ ≅ L') {u v : U ⟶ L.obj (stableEquivalences.Q.obj T)}
    (e : Φ.map u = Φ.map v) : Φ.map (imageDifference h u v) = Φ.map (v ≫ imageTrivial L T) := by
  refine (cancel_mono (ι.hom.app (stableEquivalences.Q.obj T))).1 ?_
  rw [map_imageDifference h Φ h' ι, e, imageDifference_self, Φ.map_comp, Category.assoc,
    Category.assoc]
  exact congrArg (Φ.map v ≫ ·) (ι.hom.naturality _).symm

/-! ### Classes, classes of twists, and classes of spans -/

/-- A functor lifted to the localisations keeps squares when it sends them to products there. -/
def keepsSquaresLift {C : Type*} [Category* C] (W : MorphismProperty C) (K : Spectrum ⥤ C)
    (hK : ∀ ⦃A B : Spectrum⦄ (f : A ⟶ B), stableEquivalences f → IsIso ((K ⋙ W.Q).map f))
    (hq : ∀ T, IsLimit (BinaryFan.mk (W.Q.map (K.map (prodFst T T)))
      (W.Q.map (K.map (prodSnd T T))))) :
    KeepsSquares (Localization.Construction.lift (K ⋙ W.Q) hK) := fun T => by
  have e : ∀ {A B : Spectrum} (f : A ⟶ B),
      (Localization.Construction.lift (K ⋙ W.Q) hK).map (stableEquivalences.Q.map f) =
        W.Q.map (K.map f) := fun f => Category.id_comp _
  rw [e, e]
  exact hq T

/-- The stable homotopy category keeps its own squares. -/
def keepsSquaresId : KeepsSquares (𝟭 stableEquivalences.Localization) := classPair

/-- The twist keeps squares. -/
def keepsSquaresTwist : KeepsSquares gammaTwistClasses :=
  keepsSquaresLift _ gammaTwistFunctor _ fun T => isLimitBorelPair (isLimitTwistProd T T)

/-- Constant spans keep squares. -/
def keepsSquaresConstant : KeepsSquares constantClasses :=
  keepsSquaresLift _ (PositivitySpan.constantFunctor gammaTwistFunctor) _ fun T =>
    isLimitSpanPair (isLimitConstantProd T T)

/-- The twist of the loops, on classes. -/
abbrev loopTwistClasses : stableEquivalences.Localization ⥤ BorelHomotopyCategory TwoGroup :=
  Localization.Construction.lift
    ((loopSpectrumFunctor ⋙ gammaTwistFunctor) ⋙ (borelEquivalences TwoGroup).Q)
    fun _ _ _ h => (borelEquivalences TwoGroup).Q_inverts _
      (gammaTwistFunctor_map_mem (Spectrum.loopMap_mem h))

/-- The twist of the loops keeps squares. -/
def keepsSquaresLoopTwist : KeepsSquares loopTwistClasses :=
  keepsSquaresLift _ (loopSpectrumFunctor ⋙ gammaTwistFunctor) _ fun T =>
    isLimitBorelPair <| BinaryFan.IsLimit.mk _
      (fun a b => twistPair a b ≫ gammaTwistFunctor.map
        (Spectrum.loopPair (prodFst T.loop T.loop) (prodSnd T.loop T.loop)))
      (fun _ _ => Action.Hom.ext
        (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext rfl)))
      (fun _ _ => Action.Hom.ext
        (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext rfl)))
      fun _ _ _ ha hb => by
        subst ha hb
        exact Action.Hom.ext
          (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext rfl))

variable {A : BorelSpectrum TwoGroup} {B : Spectrum}

/-- The difference of two classes of maps to a twist. -/
def twistDifference (u v : BorelHomotopyClasses A (gammaTwistFunctor.obj T)) :
    BorelHomotopyClasses A (gammaTwistFunctor.obj T) :=
  imageDifference keepsSquaresTwist u v

theorem comp_twistDifference {A' : BorelSpectrum TwoGroup} (w : BorelHomotopyClasses A' A)
    (u v : BorelHomotopyClasses A (gammaTwistFunctor.obj T)) :
    w ≫ twistDifference u v = twistDifference (w ≫ u) (w ≫ v) :=
  comp_imageDifference keepsSquaresTwist w u v

theorem comp_twist_imageTrivial (u : BorelHomotopyClasses A (gammaTwistFunctor.obj T)) :
    u ≫ imageTrivial gammaTwistClasses T = (borelEquivalences TwoGroup).Q.map
      (StableSymmetryType.Splitting.trivialBorelMap _ _) :=
  (congrArg (u ≫ ·) (gammaTwistClasses_map_trivial T T)).trans (comp_Q_trivialBorelMap u)

/-- A class less itself is trivial. -/
theorem twistDifference_self (u : BorelHomotopyClasses A (gammaTwistFunctor.obj T)) :
    twistDifference u u = (borelEquivalences TwoGroup).Q.map
      (StableSymmetryType.Splitting.trivialBorelMap _ _) :=
  (imageDifference_self keepsSquaresTwist u).trans (comp_twist_imageTrivial u)

/-- Classes with trivial difference are equal. -/
theorem eq_of_twistDifference_eq_trivial {u v : BorelHomotopyClasses A (gammaTwistFunctor.obj T)}
    (e : twistDifference u v = (borelEquivalences TwoGroup).Q.map
      (StableSymmetryType.Splitting.trivialBorelMap _ _)) : u = v :=
  eq_of_imageDifference keepsSquaresTwist (e.trans (twistDifference_self v).symm)

/-- Classes that agree after forgetting the action have a difference that forgets to the trivial
class. -/
theorem forget_twistDifference_eq_trivial
    {u v : BorelHomotopyClasses A (gammaTwistFunctor.obj T)}
    (e : borelForgetClasses.map u = borelForgetClasses.map v) :
    borelForgetClasses.map (twistDifference u v) =
      stableEquivalences.Q.map (trivialMap A.V (gammaTwistFunctor.obj T).V) :=
  ((map_imageDifference_eq keepsSquaresTwist borelForgetClasses keepsSquaresId forgetTwistIso
    e).trans (congrArg borelForgetClasses.map (comp_twist_imageTrivial v))).trans
      (borelForgetClasses_map_trivial _ _)

/-- The difference of two classes of compatible pairs. -/
def spanDifference {P : RestrictionData}
    (x y : HomotopyPullbackClasses (borelEquivalences TwoGroup) stableEquivalences P T) :
    HomotopyPullbackClasses (borelEquivalences TwoGroup) stableEquivalences P T :=
  imageDifference (U := spanEquivalences.Q.obj P) keepsSquaresConstant x y

theorem comp_constant_imageTrivial {P : RestrictionData}
    (x : HomotopyPullbackClasses (borelEquivalences TwoGroup) stableEquivalences P T) :
    x ≫ imageTrivial constantClasses T =
      spanEquivalences.Q.map (spanTrivialMap P (PositivitySpan.constant gammaTwistFunctor T)) :=
  (congrArg (x ≫ ·) ((Category.id_comp _).trans (congrArg spanEquivalences.Q.map
    (show (PositivitySpan.constantFunctor gammaTwistFunctor).map (trivialMap T T) =
        spanTrivialMap _ _ from PositivitySpan.hom_ext (gammaTwistFunctor_map_trivialMap T T)
          (gammaTwistFunctor_map_trivialMap T T) rfl)))).trans (comp_Q_spanTrivialMap x)

variable {P : RestrictionData}
  (x y : HomotopyPullbackClasses (borelEquivalences TwoGroup) stableEquivalences P T)

/-- A class of pairs less itself is trivial. -/
theorem spanDifference_self :
    spanDifference x x = spanEquivalences.Q.map
      (spanTrivialMap P (PositivitySpan.constant gammaTwistFunctor T)) :=
  (imageDifference_self keepsSquaresConstant x).trans (comp_constant_imageTrivial x)

/-- A class of pairs less the trivial one is that class. -/
theorem spanDifference_trivial :
    spanDifference x (spanEquivalences.Q.map
      (spanTrivialMap P (PositivitySpan.constant gammaTwistFunctor T))) = x :=
  (congrArg (imageDifference keepsSquaresConstant x) (comp_constant_imageTrivial x).symm).trans
    (imageDifference_trivial keepsSquaresConstant x)

/-- Classes of pairs with trivial difference are equal. -/
theorem eq_of_spanDifference_eq_trivial
    (e : spanDifference x y = spanEquivalences.Q.map
      (spanTrivialMap P (PositivitySpan.constant gammaTwistFunctor T))) : x = y :=
  eq_of_imageDifference keepsSquaresConstant (e.trans (spanDifference_self y).symm)

/-- The bulk of a difference is the difference of the bulks. -/
theorem toBulk_spanDifference :
    HomotopyPullbackClasses.toBulk (spanDifference x y) =
      twistDifference (HomotopyPullbackClasses.toBulk x) (HomotopyPullbackClasses.toBulk y) := by
  have h := map_imageDifference keepsSquaresConstant HomotopyPullbackClasses.bulkLift
    keepsSquaresTwist (eqToIso (Localization.Construction.uniq
      (constantClasses ⋙ HomotopyPullbackClasses.bulkLift) gammaTwistClasses rfl)) x y
  simp only [eqToIso.hom, eqToHom_app] at h
  exact (Category.comp_id _).symm.trans
    (h.trans (congrArg₂ (imageDifference _) (Category.comp_id _) (Category.comp_id _)))

/-- The positive part of a difference is the difference of the positive parts. -/
theorem toPositive_spanDifference :
    HomotopyPullbackClasses.toPositive (spanDifference x y) =
      imageDifference (U := stableEquivalences.Q.obj P.positive) keepsSquaresId
        (HomotopyPullbackClasses.toPositive x) (HomotopyPullbackClasses.toPositive y) := by
  have h := map_imageDifference keepsSquaresConstant HomotopyPullbackClasses.positiveLift
    keepsSquaresId (eqToIso (Localization.Construction.uniq
      (constantClasses ⋙ HomotopyPullbackClasses.positiveLift) (𝟭 _) rfl)) x y
  simp only [eqToIso.hom, eqToHom_app] at h
  exact (Category.comp_id _).symm.trans
    (h.trans (congrArg₂ (imageDifference _) (Category.comp_id _) (Category.comp_id _)))

end StableHomotopy

end Canon

end
