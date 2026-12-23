import Canon.Other.Proofs.Lemmas.StableHomotopy.ClassDifference

/-!
# Naturality of the difference of classes

The difference `T × T → T` is natural in `T` in the stable homotopy category. Hence it is the only
operation that gives a class back from it and the trivial one and takes a class twice to the
trivial one, and the loops of the difference of `T` are the difference of the loops of `T`.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory Limits Spectrum

namespace Spectrum

variable {E F : Spectrum}

/-- Being the loops of the shift is natural. -/
theorem loopShiftIso_naturality (φ : E ⟶ F) :
    stableEquivalences.Q.map φ ≫ (loopShiftIso F).hom =
      (loopShiftIso E).hom ≫ stableEquivalences.Q.map (loopMap (shiftMap φ 1)) := by
  let pE := Localization.Construction.wIso E.adjointPathsPoint E.adjointPathsPoint_mem
  let pF := Localization.Construction.wIso F.adjointPathsPoint F.adjointPathsPoint_mem
  have h₁ : stableEquivalences.Q.map (adjointPathsMap φ) ≫ pF.hom =
      pE.hom ≫ stableEquivalences.Q.map φ :=
    ((stableEquivalences.Q.map_comp _ _).symm.trans
      (congrArg stableEquivalences.Q.map (show adjointPathsMap φ ≫ F.adjointPathsPoint =
        E.adjointPathsPoint ≫ φ from
        Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => rfl)))).trans
      (stableEquivalences.Q.map_comp _ _)
  have h₂ : stableEquivalences.Q.map (adjointPathsMap φ) ≫
      stableEquivalences.Q.map F.adjointPathsEnd =
        stableEquivalences.Q.map E.adjointPathsEnd ≫
          stableEquivalences.Q.map (loopMap (shiftMap φ 1)) :=
    ((stableEquivalences.Q.map_comp _ _).symm.trans
      (congrArg stableEquivalences.Q.map (show adjointPathsMap φ ≫ F.adjointPathsEnd =
        E.adjointPathsEnd ≫ loopMap (shiftMap φ 1) from
        Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext rfl)))).trans
      (stableEquivalences.Q.map_comp _ _)
  have h₃ : stableEquivalences.Q.map φ ≫ pF.inv =
      pE.inv ≫ stableEquivalences.Q.map (adjointPathsMap φ) := by
    rw [Iso.comp_inv_eq, Category.assoc, h₁, Iso.inv_hom_id_assoc]
  change stableEquivalences.Q.map φ ≫ pF.inv ≫ stableEquivalences.Q.map F.adjointPathsEnd =
    (pE.inv ≫ stableEquivalences.Q.map E.adjointPathsEnd) ≫ _
  rw [← Category.assoc, h₃, Category.assoc, h₂, Category.assoc]

/-- The sum is natural in maps of spectra. -/
theorem classSum_comp_Q (φ : E ⟶ F) :
    classSum E ≫ stableEquivalences.Q.map φ =
      pairClass (stableEquivalences.Q.map (prodFst E E) ≫ stableEquivalences.Q.map φ)
        (stableEquivalences.Q.map (prodSnd E E) ≫ stableEquivalences.Q.map φ) ≫ classSum F := by
  have hinv : (loopShiftIso E).inv ≫ stableEquivalences.Q.map φ =
      stableEquivalences.Q.map (loopMap (shiftMap φ 1)) ≫ (loopShiftIso F).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, loopShiftIso_naturality]
  let Ω (T : Spectrum) := (T.shift 1).loop
  have hcat : stableEquivalences.Q.map (loopConcat (prodFst (Ω E) (Ω E)) (prodSnd (Ω E) (Ω E))) ≫
      stableEquivalences.Q.map (loopMap (shiftMap φ 1)) =
        pairClass (stableEquivalences.Q.map (prodFst (Ω E) (Ω E) ≫ loopMap (shiftMap φ 1)))
          (stableEquivalences.Q.map (prodSnd (Ω E) (Ω E) ≫ loopMap (shiftMap φ 1))) ≫
            stableEquivalences.Q.map (loopConcat (prodFst (Ω F) (Ω F)) (prodSnd (Ω F) (Ω F))) := by
    refine ((CategoryTheory.Functor.map_comp _ _ _).symm.trans ?_).trans
      (Q_prodLift_concat _ _).symm
    refine congrArg stableEquivalences.Q.map
      (Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun p => Path.ext (funext fun s => ?_)))
    show (shiftMap φ 1).app n ((asPath (E := E.shift 1) p.1).trans (asPath p.2) s) =
      (asPath (E := F.shift 1) ((loopMap (shiftMap φ 1)).app n p.1)).trans
        (asPath ((loopMap (shiftMap φ 1)).app n p.2)) s
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs <;> rfl
  rw [pairClass_classSum, classSum, Category.assoc, Category.assoc, hinv,
    ← Category.assoc (stableEquivalences.Q.map (loopConcat _ _))]
  erw [hcat]
  rw [Category.assoc, ← Category.assoc (pairClass _ _) (pairClass _ _), comp_pairClass]
  refine congrArg (· ≫ _) (congrArg₂ pairClass ?_ ?_)
  · rw [CategoryTheory.Functor.map_comp]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pairClass_fst _ _)).trans ?_)
    rw [Category.assoc, Category.assoc, loopShiftIso_naturality]
  · rw [CategoryTheory.Functor.map_comp]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pairClass_snd _ _)).trans ?_)
    rw [Category.assoc, Category.assoc, loopShiftIso_naturality]

/-- The difference and the subtracted class sum to the class subtracted from. -/
theorem pairClass_classDelta_classSum (T : Spectrum) :
    pairClass (classDelta T) (stableEquivalences.Q.map (prodSnd T T)) ≫ classSum T =
      stableEquivalences.Q.map (prodFst T T) := by
  have := isIso_shear T
  have h : pairClass (classDelta T) (stableEquivalences.Q.map (prodSnd T T)) =
      inv (pairClass (classSum T) (stableEquivalences.Q.map (prodSnd T T))) :=
    classes_ext (pairClass_fst _ _) (by rw [pairClass_snd, IsIso.eq_inv_comp, pairClass_snd])
  rw [h, IsIso.inv_comp_eq, pairClass_fst]

/-- The difference is natural in maps of spectra. -/
theorem classDelta_comp_Q (φ : E ⟶ F) :
    classDelta E ≫ stableEquivalences.Q.map φ =
      pairClass (stableEquivalences.Q.map (prodFst E E) ≫ stableEquivalences.Q.map φ)
        (stableEquivalences.Q.map (prodSnd E E) ≫ stableEquivalences.Q.map φ) ≫ classDelta F := by
  refine (pairClass_classDelta_of_sum ?_).symm
  have h := congrArg (pairClass (classDelta E) (stableEquivalences.Q.map (prodSnd E E)) ≫ ·)
    (classSum_comp_Q φ)
  simp only [← Category.assoc, comp_pairClass, pairClass_classDelta_classSum, pairClass_fst,
    pairClass_snd] at h
  exact h.symm

/-- The difference is natural in classes. -/
theorem classDelta_natural (u : HomotopyClasses E F) :
    classDelta E ≫ u =
      pairClass (stableEquivalences.Q.map (prodFst E E) ≫ u)
        (stableEquivalences.Q.map (prodSnd E E) ≫ u) ≫ classDelta F := by
  let P : MorphismProperty stableEquivalences.Localization := fun A B u =>
    classDelta A.as.obj ≫
      (u : stableEquivalences.Q.obj A.as.obj ⟶ stableEquivalences.Q.obj B.as.obj) =
      pairClass (stableEquivalences.Q.map (prodFst A.as.obj A.as.obj) ≫ u)
        (stableEquivalences.Q.map (prodSnd A.as.obj A.as.obj) ≫ u) ≫ classDelta B.as.obj
  have key : ∀ {A B C : Spectrum} (u : HomotopyClasses A B) (v : HomotopyClasses B C),
      classDelta A ≫ u = pairClass (stableEquivalences.Q.map (prodFst A A) ≫ u)
        (stableEquivalences.Q.map (prodSnd A A) ≫ u) ≫ classDelta B →
      classDelta B ≫ v = pairClass (stableEquivalences.Q.map (prodFst B B) ≫ v)
        (stableEquivalences.Q.map (prodSnd B B) ≫ v) ≫ classDelta C →
      classDelta A ≫ u ≫ v = pairClass (stableEquivalences.Q.map (prodFst A A) ≫ u ≫ v)
        (stableEquivalences.Q.map (prodSnd A A) ≫ u ≫ v) ≫ classDelta C := fun u v hu hv => by
    rw [← Category.assoc, hu, Category.assoc, hv, ← Category.assoc, comp_pairClass]
    simp only [← Category.assoc, pairClass_fst, pairClass_snd]
  have keyInv : ∀ {A B : Spectrum} (i : stableEquivalences.Q.obj A ≅ stableEquivalences.Q.obj B),
      classDelta A ≫ i.hom = pairClass (stableEquivalences.Q.map (prodFst A A) ≫ i.hom)
        (stableEquivalences.Q.map (prodSnd A A) ≫ i.hom) ≫ classDelta B →
      classDelta B ≫ i.inv = pairClass (stableEquivalences.Q.map (prodFst B B) ≫ i.inv)
        (stableEquivalences.Q.map (prodSnd B B) ≫ i.inv) ≫ classDelta A := fun {A B} i h => by
    rw [Iso.comp_inv_eq, Category.assoc, h, ← Category.assoc, comp_pairClass]
    simp only [← Category.assoc, pairClass_fst, pairClass_snd]
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.comp_id,
      show pairClass (stableEquivalences.Q.map (prodFst B B))
          (stableEquivalences.Q.map (prodSnd B B)) = 𝟙 _ from
        classes_ext ((pairClass_fst _ _).trans (Category.id_comp _).symm)
          ((pairClass_snd _ _).trans (Category.id_comp _).symm), Category.id_comp]
  have : P.IsStableUnderComposition :=
    ⟨fun {A B C} u v => key (A := A.as.obj) (B := B.as.obj) (C := C.as.obj) u v⟩
  have hP := Localization.Construction.morphismProperty_eq_top P
    (fun A B f => classDelta_comp_Q f)
    (fun A B w hw => keyInv (Localization.Construction.wIso w hw) (classDelta_comp_Q w))
  exact (iff_of_eq (congrFun (congrFun (congrFun hP _) _) u)).2 trivial

/-- A class of maps of spectra carries differences to differences. -/
theorem pairClass_classDelta_comp {A B C : Spectrum} (p q : HomotopyClasses A B)
    (r : HomotopyClasses B C) :
    pairClass p q ≫ classDelta B ≫ r = pairClass (p ≫ r) (q ≫ r) ≫ classDelta C := by
  rw [classDelta_natural r, ← Category.assoc, comp_pairClass]
  simp only [← Category.assoc, pairClass_fst, pairClass_snd]

/-- A class less the trivial one is that class. -/
theorem pairClass_trivial_classDelta {A T : Spectrum} (u : HomotopyClasses A T) :
    pairClass u (stableEquivalences.Q.map (trivialMap A T)) ≫ classDelta T = u := by
  rw [show pairClass u (stableEquivalences.Q.map (trivialMap A T)) =
      u ≫ pairClass (𝟙 _) (stableEquivalences.Q.map (trivialMap T T)) by
    rw [comp_pairClass, Category.comp_id, Q_comp_trivialMap], Category.assoc, classDelta_trivial,
    Category.comp_id]

/-- A class less itself is trivial. -/
theorem pairClass_self_classDelta {A T : Spectrum} (u : HomotopyClasses A T) :
    pairClass u u ≫ classDelta T = stableEquivalences.Q.map (trivialMap A T) := by
  rw [show pairClass u u = u ≫ pairClass (𝟙 _) (𝟙 _) by rw [comp_pairClass, Category.comp_id],
    Category.assoc, classDelta_diag, Q_comp_trivialMap]

/-- The difference is the only operation that gives a class back from it and the trivial one and
takes a class twice to the trivial one. -/
theorem pairClass_comp_eq_classDelta {T : Spectrum} (D : HomotopyClasses (T.prod T) T)
    (h₁ : ∀ {A : Spectrum} (u : HomotopyClasses A T),
      pairClass u (stableEquivalences.Q.map (trivialMap A T)) ≫ D = u)
    (h₂ : ∀ {A : Spectrum} (u : HomotopyClasses A T),
      pairClass u u ≫ D = stableEquivalences.Q.map (trivialMap A T))
    {A : Spectrum} (u v : HomotopyClasses A T) :
    pairClass u v ≫ D = pairClass u v ≫ classDelta T := by
  let w := pairClass (pairClass u v) (pairClass v v) ≫ classDelta (T.prod T)
  have hw : w = pairClass (pairClass u v ≫ classDelta T)
      (stableEquivalences.Q.map (trivialMap A T)) :=
    classes_ext
      (by rw [pairClass_fst, Category.assoc, pairClass_classDelta_comp, pairClass_fst,
        pairClass_fst])
      (by rw [pairClass_snd, Category.assoc, pairClass_classDelta_comp, pairClass_snd,
        pairClass_snd, pairClass_self_classDelta])
  have e : w ≫ D = pairClass u v ≫ D := by
    rw [Category.assoc, pairClass_classDelta_comp, h₂ v, pairClass_trivial_classDelta]
  rw [← e, hw, h₁]

end Spectrum

/-- Loops keep squares. -/
def keepsSquaresLoop : KeepsSquares loopClasses :=
  keepsSquaresLift _ loopSpectrumFunctor _ fun T => isLimitClassesPair (isLimitLoopProd T T)

/-- The loops of the difference are the difference of the loops. -/
theorem imageDifference_loop {A T : Spectrum} (u v : HomotopyClasses A T.loop) :
    imageDifference (U := stableEquivalences.Q.obj A) keepsSquaresLoop u v =
      pairClass u v ≫ classDelta T.loop := by
  have htriv : imageTrivial loopClasses T = stableEquivalences.Q.map (trivialMap T.loop T.loop) :=
    (Category.id_comp _).trans (congrArg stableEquivalences.Q.map
      (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext rfl)))
  let D : HomotopyClasses (T.loop.prod T.loop) T.loop :=
    imageDifference (U := stableEquivalences.Q.obj (T.loop.prod T.loop)) keepsSquaresLoop
      (stableEquivalences.Q.map (prodFst _ _)) (stableEquivalences.Q.map (prodSnd _ _))
  have hD : ∀ {A : Spectrum} (x y : HomotopyClasses A T.loop), pairClass x y ≫ D =
      imageDifference (U := stableEquivalences.Q.obj A) keepsSquaresLoop x y := fun x y => by
    refine (comp_imageDifference keepsSquaresLoop (pairClass x y) _ _).trans ?_
    exact congrArg₂ (imageDifference _) (pairClass_fst x y) (pairClass_snd x y)
  have e : ∀ {A : Spectrum} (x : HomotopyClasses A T.loop),
      x ≫ imageTrivial loopClasses T = stableEquivalences.Q.map (trivialMap A T.loop) :=
    fun x => (congrArg (x ≫ ·) htriv).trans (Q_comp_trivialMap x)
  rw [← hD u v]
  refine pairClass_comp_eq_classDelta D (fun x => ?_) (fun x => ?_) u v
  · rw [hD, ← e x]
    exact imageDifference_trivial keepsSquaresLoop x
  · rw [hD, ← e x]
    exact imageDifference_self keepsSquaresLoop x

/-- The difference of classes of maps to the twist of loops is the twist of the loops of the
difference. -/
theorem twistDifference_loop {A : BorelSpectrum TwoGroup} {T : Spectrum}
    (u v : BorelHomotopyClasses A (gammaTwistFunctor.obj T.loop)) :
    twistDifference u v = imageDifference (U := (borelEquivalences TwoGroup).Q.obj A)
      keepsSquaresLoopTwist (T := T) u v := by
  have hmap : ∀ {A B : Spectrum} (f : HomotopyClasses A B),
      loopTwistClasses.map f = gammaTwistClasses.map (loopClasses.map f) := fun f =>
    (Functor.congr_hom (Localization.Construction.uniq loopTwistClasses
      (loopClasses ⋙ gammaTwistClasses) rfl) f).trans
        ((Category.id_comp _).trans (Category.comp_id _))
  let l₁ : HomotopyClasses (T.prod T).loop T.loop :=
    loopClasses.map (stableEquivalences.Q.map (prodFst T T))
  let l₂ : HomotopyClasses (T.prod T).loop T.loop :=
    loopClasses.map (stableEquivalences.Q.map (prodSnd T T))
  have hpair : imagePair keepsSquaresLoop l₁ l₂ =
      𝟙 (loopClasses.obj (stableEquivalences.Q.obj (T.prod T))) :=
    image_ext keepsSquaresLoop ((imagePair_fst _ _ _).trans (Category.id_comp _).symm)
      ((imagePair_snd _ _ _).trans (Category.id_comp _).symm)
  have hdelta : loopClasses.map (classDelta T) = pairClass l₁ l₂ ≫ classDelta T.loop :=
    ((congrArg (· ≫ _) hpair).trans (Category.id_comp _)).symm.trans (imageDifference_loop l₁ l₂)
  refine Eq.trans ?_ (congrArg (imagePair keepsSquaresLoopTwist u v ≫ ·)
    ((hmap (classDelta T)).trans ((congrArg gammaTwistClasses.map hdelta).trans
      (gammaTwistClasses.map_comp (pairClass l₁ l₂) (classDelta T.loop))))).symm
  refine (congrArg (· ≫ _) (image_ext keepsSquaresTwist ?_ ?_)).trans (Category.assoc _ _ _)
  · refine (imagePair_fst keepsSquaresTwist u v).trans ?_
    refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((gammaTwistClasses.map_comp _ _).symm.trans
      ((congrArg gammaTwistClasses.map (pairClass_fst l₁ l₂)).trans (hmap _).symm))).trans
        (imagePair_fst keepsSquaresLoopTwist u v))).symm
  · refine (imagePair_snd keepsSquaresTwist u v).trans ?_
    refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((gammaTwistClasses.map_comp _ _).symm.trans
      ((congrArg gammaTwistClasses.map (pairClass_snd l₁ l₂)).trans (hmap _).symm))).trans
        (imagePair_snd keepsSquaresLoopTwist u v))).symm

end StableHomotopy

end Canon

end
