import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelExactness
import Canon.Other.Proofs.Lemmas.StableHomotopy.ProductSpectrum
import Canon.Other.Proofs.Lemmas.StableHomotopy.TwistClasses

/-!
# Twisted loops of Borel spectra

The loops of a spectrum with an action of the group of order two, the generator acting on the
values and by reversal of the loops. Evaluation at the middle of a loop is equivariant; it is onto
on the classes that are trivial without the action, and its kernel consists of the classes that
come from underlying classes into the loops.

A class `u` that forgets to the trivial one dies on `Y → Y × Y, y ↦ (y, g y)`, the factors
exchanged by `g`. A null homotopy gives a path `a` to the map, and `a` out followed by the
translate of `a` back is a lift to the twisted loops.

## Main statements

* `Canon.StableHomotopy.exists_comp_twistEval`
* `Canon.StableHomotopy.eq_trivial_of_comp_twistEval`
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory Spectrum
open scoped unitInterval

/-- The loops of a Borel spectrum, an element of the group acting on the values and, if it is not
the identity, by reversal of the loops. -/
def twistLoop (X : BorelSpectrum TwoGroup) : BorelSpectrum TwoGroup where
  V := X.V.loop
  ρ :=
    { toFun := fun g => loopMap (show X.V ⟶ X.V from X.ρ g) ≫ reflectLoop X.V g
      map_one' := by
        rw [reflectLoop_one, Category.comp_id, map_one]
        exact Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun p => Path.ext rfl)
      map_mul' := fun g h => by
        change _ = (_ ≫ _) ≫ (_ ≫ _)
        rw [show loopMap (show X.V ⟶ X.V from X.ρ (g * h)) =
            loopMap (show X.V ⟶ X.V from X.ρ h) ≫ loopMap (show X.V ⟶ X.V from X.ρ g) by
          rw [map_mul]
          exact Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun p => Path.ext rfl)]
        rw [reflectLoop_mul, Category.assoc, Category.assoc]
        congr 1
        rw [← Category.assoc, loopMap_comp_reflectLoop, Category.assoc] }

/-- Twisted loops, as a functor. -/
def twistLoopFunctor : BorelSpectrum TwoGroup ⥤ BorelSpectrum TwoGroup where
  obj := twistLoop
  map {X Y} φ :=
    { hom := loopMap φ.hom
      comm := fun g => by
        change (loopMap _ ≫ reflectLoop _ g) ≫ loopMap φ.hom =
          loopMap φ.hom ≫ loopMap _ ≫ reflectLoop _ g
        rw [Category.assoc, ← loopMap_comp_reflectLoop, ← Category.assoc, ← Category.assoc]
        refine congrArg (· ≫ reflectLoop _ g) (Spectrum.Hom.ext (funext fun n =>
          ContinuousMap.ext fun p => Path.ext (funext fun s => ?_)))
        exact borel_comm_app φ g n (asPath p s) }
  map_id X := Action.Hom.ext
    (Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun p => Path.ext rfl))
  map_comp φ ψ := Action.Hom.ext
    (Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun p => Path.ext rfl))

theorem twistLoopFunctor_map_mem {X Y : BorelSpectrum TwoGroup} {φ : X ⟶ Y}
    (h : borelEquivalences TwoGroup φ) : borelEquivalences TwoGroup (twistLoopFunctor.map φ) :=
  loopMap_mem h

/-- Twisted loops on the Borel homotopy category. -/
def twistLoopClasses : BorelHomotopyCategory TwoGroup ⥤ BorelHomotopyCategory TwoGroup :=
  Localization.Construction.lift (twistLoopFunctor ⋙ (borelEquivalences TwoGroup).Q)
    fun _ _ _ h => MorphismProperty.Q_inverts _ _ (twistLoopFunctor_map_mem h)

/-- The middle of the unit interval. -/
private def middle : I := ⟨1 / 2, by norm_num, by norm_num⟩

private theorem symm_middle : unitInterval.symm middle = middle :=
  Subtype.ext (by norm_num [middle])

/-- The value of a twisted loop at its middle. -/
def twistEval (X : BorelSpectrum TwoGroup) : twistLoop X ⟶ X where
  hom :=
    { app := fun n => ⟨fun p => asPath p middle,
        (continuous_id (X := Path (X.V.base n) (X.V.base n))).eval continuous_const⟩
      map_base := fun _ => rfl
      comm := fun _ _ _ => rfl }
  comm g := Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun p => by
    change asPath ((reflectLoop X.V g).app n _) middle = _
    unfold reflectLoop
    split_ifs
    · rfl
    · exact congrArg (loopApp (show X.V ⟶ X.V from X.ρ g) (asPath p)) symm_middle)

theorem twistEval_naturality {X Y : BorelSpectrum TwoGroup} (φ : X ⟶ Y) :
    twistLoopFunctor.map φ ≫ twistEval Y = twistEval X ≫ φ :=
  rfl

/-- The element of order two of the group of order two. -/
private def generator : TwoGroup := Multiplicative.ofAdd 1

private theorem eq_one_or_generator : ∀ g : TwoGroup, g = 1 ∨ g = generator := by decide

private theorem reflectLoop_generator (E : Spectrum) : reflectLoop E generator = E.reverse :=
  if_neg (by decide)

private theorem act_act (X : BorelSpectrum TwoGroup) (n : ℕ) (x : X.V.space n) :
    (show X.V ⟶ X.V from X.ρ generator).app n
      ((show X.V ⟶ X.V from X.ρ generator).app n x) = x := by
  have h : X.ρ generator * X.ρ generator = 1 := by
    rw [← map_mul, show generator * generator = 1 by decide, map_one]
  exact DFunLike.congr_fun (congrArg (fun φ : X.V ⟶ X.V => φ.app n) h) x

section Lift

variable {X Y : BorelSpectrum TwoGroup}

/-- A path of `a` followed by the translate of another, run backwards. -/
private def liftValue (a : X.V ⟶ Y.V.paths) (n : ℕ) (x : X.V.space n) (s : I) : Y.V.space n :=
  if (s : ℝ) ≤ 1 / 2 then pathOf (a.app n x) (Set.projIcc 0 1 zero_le_one (2 * s))
  else (show Y.V ⟶ Y.V from Y.ρ generator).app n
    (pathOf (a.app n ((show X.V ⟶ X.V from X.ρ generator).app n x))
      (Set.projIcc 0 1 zero_le_one (2 - 2 * s)))

private theorem continuous_liftValue (φ : X ⟶ Y) (a : X.V ⟶ Y.V.paths)
    (h₁ : a ≫ Y.V.pathsEval 1 = φ.hom) (n : ℕ) :
    Continuous fun q : X.V.space n × I => liftValue a n q.1 q.2 := by
  have ht : Continuous fun q : X.V.space n × I => (q.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have h : ∀ x : X.V.space n, pathOf (a.app n x) 1 = φ.hom.app n x := fun x =>
    DFunLike.congr_fun (congrArg (fun b : X.V ⟶ Y.V => b.app n) h₁) x
  refine Continuous.if_le ?_ ?_ ht continuous_const fun q hq => ?_
  · exact Continuous.eval (F := C(I, Y.V.space n)) ((a.app n).continuous.comp continuous_fst)
      (continuous_projIcc.comp (continuous_const.mul ht))
  · exact ((show Y.V ⟶ Y.V from Y.ρ generator).app n).continuous.comp
      (Continuous.eval (F := C(I, Y.V.space n))
        ((a.app n).continuous.comp
          (((show X.V ⟶ X.V from X.ρ generator).app n).continuous.comp continuous_fst))
        (continuous_projIcc.comp (continuous_const.sub (continuous_const.mul ht))))
  · rw [hq, show (2 : ℝ) * (1 / 2) = 1 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num,
      Set.projIcc_right]
    exact (h q.1).trans ((congrArg (φ.hom.app n) (act_act X n q.1)).symm.trans
      ((borel_comm_app φ generator n _).trans (congrArg _ (h _).symm)))

private theorem liftValue_zero (a : X.V ⟶ Y.V.paths)
    (h₀ : a ≫ Y.V.pathsEval 0 = Spectrum.trivialMap X.V Y.V) (n : ℕ) (x : X.V.space n) :
    liftValue a n x 0 = Y.V.base n := by
  rw [liftValue, if_pos (show ((0 : I) : ℝ) ≤ 1 / 2 by norm_num), Set.Icc.coe_zero, mul_zero,
    Set.projIcc_left]
  exact DFunLike.congr_fun (congrArg (fun b : X.V ⟶ Y.V => b.app n) h₀) x

private theorem liftValue_one (a : X.V ⟶ Y.V.paths)
    (h₀ : a ≫ Y.V.pathsEval 0 = Spectrum.trivialMap X.V Y.V) (n : ℕ) (x : X.V.space n) :
    liftValue a n x 1 = Y.V.base n := by
  rw [liftValue, if_neg (show ¬ ((1 : I) : ℝ) ≤ 1 / 2 by norm_num), Set.Icc.coe_one, mul_one,
    sub_self, Set.projIcc_left]
  exact (congrArg _ (DFunLike.congr_fun (congrArg (fun b : X.V ⟶ Y.V => b.app n) h₀) _)).trans
    ((show Y.V ⟶ Y.V from Y.ρ generator).map_base n)

private theorem liftValue_generator (φ : X ⟶ Y) (a : X.V ⟶ Y.V.paths)
    (h₁ : a ≫ Y.V.pathsEval 1 = φ.hom) (n : ℕ) (x : X.V.space n) (s : I) :
    liftValue a n ((show X.V ⟶ X.V from X.ρ generator).app n x) s =
      (show Y.V ⟶ Y.V from Y.ρ generator).app n (liftValue a n x (unitInterval.symm s)) := by
  have h : ∀ x : X.V.space n, pathOf (a.app n x) 1 = φ.hom.app n x := fun x =>
    DFunLike.congr_fun (congrArg (fun b : X.V ⟶ Y.V => b.app n) h₁) x
  unfold liftValue
  rw [unitInterval.coe_symm_eq]
  rcases lt_trichotomy (s : ℝ) (1 / 2) with hs | hs | hs
  · rw [if_pos hs.le, if_neg (show ¬ 1 - (s : ℝ) ≤ 1 / 2 by linarith), act_act,
      show 2 - 2 * (1 - (s : ℝ)) = 2 * s by ring]
  · rw [if_pos hs.le, if_pos (show 1 - (s : ℝ) ≤ 1 / 2 by linarith), hs,
      show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      Set.projIcc_right]
    exact (h _).trans ((borel_comm_app φ generator n x).trans (congrArg _ (h x).symm))
  · rw [if_neg hs.not_ge, if_pos (show 1 - (s : ℝ) ≤ 1 / 2 by linarith), act_act,
      show 2 * (1 - (s : ℝ)) = 2 - 2 * s by ring]

/-- The twisted loops lifting an equivariant map `φ` along a path `a` from the base point to it:
`a` out, and the translate of `a` back. -/
def twistLift (φ : X ⟶ Y) (a : X.V ⟶ Y.V.paths)
    (h₀ : a ≫ Y.V.pathsEval 0 = Spectrum.trivialMap X.V Y.V)
    (h₁ : a ≫ Y.V.pathsEval 1 = φ.hom) : X ⟶ twistLoop Y where
  hom :=
    { app := fun n => ⟨fun x => (⟨⟨fun s => liftValue a n x s,
          (continuous_liftValue φ a h₁ n).comp (continuous_const.prodMk continuous_id)⟩,
          liftValue_zero a h₀ n x, liftValue_one a h₀ n x⟩ : Path (Y.V.base n) (Y.V.base n)),
        Path.continuous_uncurry_iff.1 (continuous_liftValue φ a h₁ n)⟩
      map_base := fun n => Path.ext (funext fun s => by
        change liftValue a n (X.V.base n) s = Y.V.base n
        unfold liftValue
        split_ifs
        · exact congrArg (fun p => pathOf p _) (a.map_base n)
        · rw [(show X.V ⟶ X.V from X.ρ generator).map_base]
          exact (congrArg _ (congrArg (fun p => pathOf p _) (a.map_base n))).trans
            ((show Y.V ⟶ Y.V from Y.ρ generator).map_base n))
      comm := fun n t x => Path.ext (funext fun s => by
        change liftValue a (n + 1) (X.V.structureMap n (t, x)) s =
          Y.V.structureMap n (t, liftValue a n x s)
        unfold liftValue
        split_ifs
        · exact congrArg (fun p => pathOf p _) (a.comm n t x)
        · rw [(show X.V ⟶ X.V from X.ρ generator).comm]
          exact (congrArg _ (congrArg (fun p => pathOf p _) (a.comm n t _))).trans
            ((show Y.V ⟶ Y.V from Y.ρ generator).comm n t _)) }
  comm g := by
    rcases eq_one_or_generator g with rfl | rfl
    · rw [map_one, map_one]
      change 𝟙 X.V ≫ _ = _ ≫ 𝟙 (twistLoop Y).V
      rw [Category.id_comp, Category.comp_id]
    · refine Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x =>
        Path.ext (funext fun s => ?_))
      refine (liftValue_generator φ a h₁ n x s).trans (Eq.symm ?_)
      change asPath ((reflectLoop Y.V generator).app n _) s = _
      rw [reflectLoop_generator]
      rfl

@[simp]
theorem twistLift_comp_twistEval (φ : X ⟶ Y) (a : X.V ⟶ Y.V.paths)
    (h₀ : a ≫ Y.V.pathsEval 0 = Spectrum.trivialMap X.V Y.V)
    (h₁ : a ≫ Y.V.pathsEval 1 = φ.hom) : twistLift φ a h₀ h₁ ≫ twistEval Y = φ :=
  Action.Hom.ext (Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x => by
    change liftValue a n x middle = _
    rw [liftValue, if_pos (show ((middle : I) : ℝ) ≤ 1 / 2 from le_refl _),
      show (2 : ℝ) * (middle : I) = 1 by norm_num [middle], Set.projIcc_right]
    exact DFunLike.congr_fun (congrArg (fun b : X.V ⟶ Y.V => b.app n) h₁) x))

end Lift

section Coinduced

/-- The swap of the two factors. -/
private def prodSwap (E : Spectrum) : prod E E ⟶ prod E E := prodLift (prodSnd E E) (prodFst E E)

/-- Two copies of a spectrum, exchanged by the generator. -/
private def coinducedObj (E : Spectrum) : BorelSpectrum TwoGroup where
  V := prod E E
  ρ :=
    { toFun := fun g => if g = 1 then 𝟙 _ else prodSwap E
      map_one' := if_pos rfl
      map_mul' := fun g h => by
        rcases eq_one_or_generator g with rfl | rfl <;> rcases eq_one_or_generator h with rfl | rfl
        · exact Eq.symm (Category.comp_id (X := prod E E) _)
        · exact Eq.symm (Category.comp_id (X := prod E E) _)
        · exact Eq.symm (Category.id_comp (Y := prod E E) _)
        · rfl }

/-- The coinduced Borel spectrum, as a functor. -/
private def coinduced : Spectrum ⥤ BorelSpectrum TwoGroup where
  obj := coinducedObj
  map {E F} φ :=
    { hom := prodLift (prodFst E E ≫ φ) (prodSnd E E ≫ φ)
      comm := fun g => by
        rcases eq_one_or_generator g with rfl | rfl
        · rw [map_one, map_one]
          exact (Category.id_comp _).trans (Category.comp_id _).symm
        · rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem coinduced_map_mem {E F : Spectrum} {φ : E ⟶ F} (h : stableEquivalences φ) :
    borelEquivalences TwoGroup (coinduced.map φ) := fun k => by
  refine ((bijective_prod F F k).of_comp_iff' _).1 ?_
  have e : (fun c : (prod F F).StableHomotopyGroup k =>
      (stableHomotopyMap (prodFst F F) k c, stableHomotopyMap (prodSnd F F) k c)) ∘
        stableHomotopyMap (coinduced.map φ).hom k =
      Prod.map (stableHomotopyMap φ k) (stableHomotopyMap φ k) ∘
        fun c : (prod E E).StableHomotopyGroup k =>
          (stableHomotopyMap (prodFst E E) k c, stableHomotopyMap (prodSnd E E) k c) := by
    funext c
    obtain ⟨a⟩ := c
    rfl
  exact e ▸ ((h k).prodMap (h k)).comp (bijective_prod E E k)

/-- A point and its translate. -/
private def coinducedUnit (X : BorelSpectrum TwoGroup) : X ⟶ coinduced.obj X.V where
  hom := prodLift (𝟙 X.V) (show X.V ⟶ X.V from X.ρ generator)
  comm g := by
    rcases eq_one_or_generator g with rfl | rfl
    · rw [map_one, map_one]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x =>
        Prod.ext rfl (act_act X n x))

private theorem coinducedUnit_naturality {X Y : BorelSpectrum TwoGroup} (φ : X ⟶ Y) :
    φ ≫ coinducedUnit Y = coinducedUnit X ≫ coinduced.map φ.hom :=
  Action.Hom.ext (Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x =>
    Prod.ext rfl (borel_comm_app φ generator n x).symm))

private def coinducedClasses : stableEquivalences.Localization ⥤ BorelHomotopyCategory TwoGroup :=
  Localization.Construction.lift (coinduced ⋙ (borelEquivalences TwoGroup).Q)
    fun _ _ _ h => MorphismProperty.Q_inverts _ _ (coinduced_map_mem h)

private theorem comp_Q_coinducedUnit {X Y : BorelSpectrum TwoGroup}
    (u : BorelHomotopyClasses X Y) :
    u ≫ (borelEquivalences TwoGroup).Q.map (coinducedUnit Y) =
      (borelEquivalences TwoGroup).Q.map (coinducedUnit X) ≫
        coinducedClasses.map (borelForgetClasses.map u) := by
  let τ : 𝟭 (BorelHomotopyCategory TwoGroup) ⟶ borelForgetClasses ⋙ coinducedClasses :=
    Localization.Construction.natTransExtension
      { app := fun W => (borelEquivalences TwoGroup).Q.map (coinducedUnit W)
        naturality := fun V W φ => by
          change (borelEquivalences TwoGroup).Q.map φ ≫ _ =
            _ ≫ (borelEquivalences TwoGroup).Q.map (coinduced.map φ.hom)
          exact ((borelEquivalences TwoGroup).Q.map_comp φ (coinducedUnit W)).symm.trans
            ((congrArg _ (coinducedUnit_naturality φ)).trans
              ((borelEquivalences TwoGroup).Q.map_comp _ _)) }
  have e : ∀ W, τ.app ((borelEquivalences TwoGroup).Q.obj W) =
      (borelEquivalences TwoGroup).Q.map (coinducedUnit W) := fun W =>
    congr_app (Localization.Construction.whiskerLeft_natTransExtension _) W
  have h := τ.naturality u
  erw [e, e] at h
  exact h

end Coinduced

open StableSymmetryType.Splitting (trivialBorelMap)

/-- A class that forgets to the trivial one is the value of twisted loops at their middle. -/
theorem exists_comp_twistEval {X Y : BorelSpectrum TwoGroup} (u : BorelHomotopyClasses X Y)
    (h : borelForgetClasses.map u =
      stableEquivalences.Q.map (Spectrum.trivialMap X.V Y.V)) :
    ∃ φ : BorelHomotopyClasses X (twistLoop Y),
      φ ≫ (borelEquivalences TwoGroup).Q.map (twistEval Y) = u := by
  let Q := (borelEquivalences TwoGroup).Q
  have hu : u ≫ Q.map (coinducedUnit Y) = Q.map (trivialBorelMap X (coinduced.obj Y.V)) := by
    rw [comp_Q_coinducedUnit]
    erw [h]
    exact (Q.map_comp (coinducedUnit X) (coinduced.map _)).symm.trans
      (congrArg Q.map (Action.Hom.ext (Spectrum.Hom.ext rfl)))
  obtain ⟨X', s, f, hs, hf⟩ := exists_roof u
  have hf' : Q.map (f ≫ coinducedUnit Y) = Q.map (trivialBorelMap X' _) := by
    rw [Functor.map_comp, ← hf, Category.assoc, hu, ← Functor.map_comp]
    exact congrArg Q.map (Action.Hom.ext (Spectrum.Hom.ext rfl))
  obtain ⟨X'', t, ht, hH⟩ := exists_homotopic_of_Q_map_eq hf'
  obtain ⟨H, h₀, h₁⟩ := hH.symm
  have h₀' : (H.hom ≫ pathsMap (prodFst Y.V Y.V)) ≫ Y.V.pathsEval 0 =
      Spectrum.trivialMap X''.V Y.V :=
    congrArg (· ≫ prodFst Y.V Y.V) h₀
  have h₁' : (H.hom ≫ pathsMap (prodFst Y.V Y.V)) ≫ Y.V.pathsEval 1 = (t ≫ f).hom :=
    congrArg (· ≫ prodFst Y.V Y.V) h₁
  have : IsIso (Q.map t) := MorphismProperty.Q_inverts _ _ ht
  have : IsIso (Q.map s) := MorphismProperty.Q_inverts _ _ hs
  refine ⟨inv (Q.map t ≫ Q.map s) ≫ Q.map (twistLift (t ≫ f) _ h₀' h₁'), ?_⟩
  rw [Category.assoc]
  refine (IsIso.inv_comp_eq _).2 ?_
  rw [← Functor.map_comp, twistLift_comp_twistEval, Functor.map_comp, Category.assoc, hf]

section Kernel

private theorem coe_projIcc {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1) :
    (Set.projIcc (0 : ℝ) 1 zero_le_one r : ℝ) = r := by
  rw [Set.projIcc_of_mem zero_le_one ⟨h₀, h₁⟩]

private theorem projIcc_eq {r : ℝ} {u : I} (h : r = u) : Set.projIcc 0 1 zero_le_one r = u :=
  h ▸ Set.projIcc_val zero_le_one u

variable {X Y : BorelSpectrum TwoGroup}

/-- A loop followed by the translate of another, run backwards. -/
private def twistFold (Y : BorelSpectrum TwoGroup) :
    coinduced.obj Y.V.loop ⟶ twistLoop Y where
  hom :=
    { app := fun n => ⟨fun p : Path (Y.V.base n) (Y.V.base n) × Path (Y.V.base n) (Y.V.base n) =>
          p.1.trans (loopApp (show Y.V ⟶ Y.V from Y.ρ generator) p.2).symm,
        continuous_fst.path_trans (Path.continuous_symm.comp
          (((loopMap (show Y.V ⟶ Y.V from Y.ρ generator)).app n).continuous.comp
            continuous_snd))⟩
      map_base := fun n => Path.ext (funext fun s => by
        change Path.trans _ _ s = Y.V.base n
        simp only [Path.trans_apply]
        split_ifs
        · rfl
        · exact (show Y.V ⟶ Y.V from Y.ρ generator).map_base n)
      comm := fun n t p => Path.ext (funext fun s => by
        change Path.trans _ _ s = Y.V.structureMap n (t, Path.trans _ _ s)
        simp only [Path.trans_apply]
        split_ifs
        · rfl
        · exact (show Y.V ⟶ Y.V from Y.ρ generator).comm n t _) }
  comm g := by
    rcases eq_one_or_generator g with rfl | rfl
    · rw [map_one, map_one]
      change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
    · refine Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun p => Eq.symm ?_)
      change (reflectLoop Y.V generator).app n _ = _
      rw [reflectLoop_generator]
      change Path.symm (loopApp _ (Path.trans _ _)) = Path.trans _ _
      refine Path.ext (funext fun s => ?_)
      change (show Y.V ⟶ Y.V from Y.ρ generator).app n (Path.trans _ _ (unitInterval.symm s)) = _
      refine (congrArg _ (DFunLike.congr_fun (Path.trans_symm _ _) s)).trans ?_
      simp only [Path.trans_apply]
      split_ifs
      · exact (congrArg _ (DFunLike.congr_fun (Path.symm_symm _) _)).trans (act_act Y n _)
      · rfl

private theorem continuous_transpose (E : Spectrum) (n : ℕ) :
    Continuous fun z : (Path (E.paths.base n) (E.paths.base n) × I) × I =>
      pathOf (T := E) (z.1.1 z.2) z.1.2 :=
  (continuous_eval (F := C(I, E.space n))).comp
    (((continuous_fst.comp continuous_fst).eval continuous_snd).prodMk
      (continuous_snd.comp continuous_fst))

/-- A loop of paths as a path of loops. -/
private def transposePaths (Y : BorelSpectrum TwoGroup) :
    twistLoop (borelPaths Y) ⟶ borelPaths (twistLoop Y) where
  hom :=
    { app := fun n => ⟨fun p : Path (Y.V.paths.base n) (Y.V.paths.base n) =>
          (⟨fun s => (⟨⟨fun u => pathOf (T := Y.V) (p u) s,
              (continuous_eval_const (F := C(I, Y.V.space n)) s).comp p.continuous⟩,
              congrArg (fun q : C(I, Y.V.space n) => q s) p.source,
              congrArg (fun q : C(I, Y.V.space n) => q s) p.target⟩ :
            Path (Y.V.base n) (Y.V.base n)),
          Path.continuous_uncurry_iff.1 ((continuous_transpose Y.V n).comp
            ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))⟩ :
          C(I, Path (Y.V.base n) (Y.V.base n))),
        ContinuousMap.continuous_of_continuous_uncurry _ (Path.continuous_uncurry_iff.1
          (continuous_transpose Y.V n))⟩
      map_base := fun _ => rfl
      comm := fun _ _ _ => rfl }
  comm g := Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun p =>
    ContinuousMap.ext fun s => by
      rcases eq_one_or_generator g with rfl | rfl <;>
        exact Path.ext rfl)

private theorem loopApp_generator (f : X ⟶ twistLoop Y) (n : ℕ) (x : X.V.space n) (u : I) :
    asPath (f.hom.app n ((show X.V ⟶ X.V from X.ρ generator).app n x)) u =
      (show Y.V ⟶ Y.V from Y.ρ generator).app n
        (asPath (f.hom.app n x) (unitInterval.symm u)) := by
  rw [borel_comm_app f generator n x]
  change asPath ((reflectLoop Y.V generator).app n _) u = _
  rw [reflectLoop_generator]
  rfl

/-- A loop lifting `f`, whose first half is that of `f` and whose second half is a homotopy of the
middle of `f` to the base point. -/
private theorem exists_loop_of_homotopy (f : X ⟶ twistLoop Y) (H : X ⟶ borelPaths Y)
    (h₀ : H.hom ≫ Y.V.pathsEval 0 = (f ≫ twistEval Y).hom)
    (h₁ : H.hom ≫ Y.V.pathsEval 1 = Spectrum.trivialMap X.V Y.V) :
    ∃ l : X.V ⟶ Y.V.loop,
      AreBorelHomotopic f (coinducedUnit X ≫ coinduced.map l ≫ twistFold Y) := by
  have e₀ : ∀ n x, pathOf (H.hom.app n x) 0 = asPath (f.hom.app n x) middle := fun n x =>
    DFunLike.congr_fun (congrArg (fun b : X.V ⟶ Y.V => b.app n) h₀) x
  have e₁ : ∀ n x, pathOf (H.hom.app n x) 1 = Y.V.base n := fun n x =>
    DFunLike.congr_fun (congrArg (fun b : X.V ⟶ Y.V => b.app n) h₁) x
  have hc : ∀ n, Continuous fun q : X.V.space n × I =>
      if (q.2 : ℝ) ≤ 1 / 2 then asPath (f.hom.app n q.1) q.2
      else pathOf (H.hom.app n q.1) (Set.projIcc 0 1 zero_le_one (2 * q.2 - 1)) := fun n => by
    have ht : Continuous fun q : X.V.space n × I => (q.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    refine Continuous.if_le ?_ ?_ ht continuous_const fun q hq => ?_
    · exact Continuous.eval (F := Path (Y.V.base n) (Y.V.base n))
        ((f.hom.app n).continuous.comp continuous_fst) continuous_snd
    · exact Continuous.eval (F := C(I, Y.V.space n)) ((H.hom.app n).continuous.comp continuous_fst)
        (continuous_projIcc.comp ((continuous_const.mul ht).sub continuous_const))
    · rw [hq, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, Set.projIcc_left,
        show q.2 = middle from Subtype.ext hq]
      exact (e₀ n q.1).symm
  let l : X.V ⟶ Y.V.loop :=
    { app := fun n => ⟨fun x => (⟨⟨fun u =>
            if (u : ℝ) ≤ 1 / 2 then asPath (f.hom.app n x) u
            else pathOf (H.hom.app n x) (Set.projIcc 0 1 zero_le_one (2 * u - 1)),
          (hc n).comp (continuous_const.prodMk continuous_id)⟩,
          by simp [Path.source (asPath (f.hom.app n x))],
          by simp [show ¬ (1 : ℝ) ≤ 2⁻¹ by norm_num, show (2 : ℝ) - 1 = 1 by norm_num,
            e₁ n x]⟩ :
          Path (Y.V.base n) (Y.V.base n)),
        Path.continuous_uncurry_iff.1 (hc n)⟩
      map_base := fun n => Path.ext (funext fun u => by
        change (if _ then _ else _) = Y.V.base n
        split_ifs
        · exact congrArg (fun p => asPath p u) (f.hom.map_base n)
        · exact congrArg (fun p => pathOf p _) (H.hom.map_base n))
      comm := fun n t x => Path.ext (funext fun u => by
        change (if _ then _ else _) = Y.V.structureMap n (t, if _ then _ else _)
        split_ifs
        · exact congrArg (fun p => asPath p u) (f.hom.comm n t x)
        · exact congrArg (fun p => pathOf p _) (H.hom.comm n t x)) }
  let a : X.V ⟶ Y.V.paths.paths :=
    { app := fun n => ((⟨fun q : (X.V.space n × I) × I => asPath (l.app n q.1.1)
          (Set.projIcc 0 1 zero_le_one ((1 + (q.2 : ℝ)) * (q.1.2 : ℝ) / 2)),
        Continuous.eval (F := Path (Y.V.base n) (Y.V.base n))
          ((l.app n).continuous.comp (continuous_fst.comp continuous_fst))
          (continuous_projIcc.comp (((continuous_const.add (continuous_subtype_val.comp
            continuous_snd)).mul (continuous_subtype_val.comp
              (continuous_snd.comp continuous_fst))).div_const 2))⟩ :
        C((X.V.space n × I) × I, Y.V.space n)).curry).curry
      map_base := fun n => ContinuousMap.ext fun u => ContinuousMap.ext fun s =>
        congrArg (fun p => asPath p _) (l.map_base n)
      comm := fun n t x => ContinuousMap.ext fun u => ContinuousMap.ext fun s =>
        congrArg (fun p => asPath p _) (l.comm n t x) }
  have a₀ : a ≫ (borelPaths Y).V.pathsEval 0 = Spectrum.trivialMap X.V (borelPaths Y).V :=
    Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x => ContinuousMap.ext fun s => by
      change asPath (l.app n x) (Set.projIcc 0 1 zero_le_one ((1 + (s : ℝ)) * (0 : ℝ) / 2)) = _
      rw [mul_zero, zero_div, Set.projIcc_left]
      exact (asPath (l.app n x)).source)
  have a₁ : a ≫ (borelPaths Y).V.pathsEval 1 = H.hom :=
    Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x => ContinuousMap.ext fun s => by
      have hs := s.2
      change asPath (l.app n x) (Set.projIcc 0 1 zero_le_one ((1 + (s : ℝ)) * (1 : ℝ) / 2)) =
        pathOf (H.hom.app n x) s
      rw [Set.projIcc_of_mem zero_le_one
        (x := (1 + (s : ℝ)) * 1 / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩]
      change (if _ then _ else _) = _
      split_ifs with h
      · obtain rfl : s = 0 := Subtype.ext (le_antisymm (by
          change (1 + (s : ℝ)) * 1 / 2 ≤ 1 / 2 at h
          change (s : ℝ) ≤ 0
          linarith) hs.1)
        refine Eq.trans (congrArg _ (Subtype.ext ?_)) (e₀ n x).symm
        norm_num [middle]
      · refine congrArg _ ((congrArg _ ?_).trans (Set.projIcc_val zero_le_one s))
        change 2 * ((1 + (s : ℝ)) * 1 / 2) - 1 = s
        ring)
  refine ⟨l, twistLift H a a₀ a₁ ≫ transposePaths Y, ?_, ?_⟩
  · refine Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x =>
      Path.ext (funext fun u => ?_))
    have hu := u.2
    change pathOf (T := Y.V) (liftValue (Y := borelPaths Y) a n x u) 0 = asPath (f.hom.app n x) u
    unfold liftValue
    split_ifs with h
    · change asPath (l.app n x) (Set.projIcc 0 1 zero_le_one ((1 + ((0 : I) : ℝ)) *
        (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * u) : ℝ) / 2)) = _
      refine (congrArg (asPath (l.app n x)) (projIcc_eq (u := u) ?_)).trans (if_pos h)
      rw [coe_projIcc (by linarith [hu.1]) (by linarith), Set.Icc.coe_zero]
      ring
    · change (show Y.V ⟶ Y.V from Y.ρ generator).app n (asPath (l.app n _)
        (Set.projIcc 0 1 zero_le_one ((1 + ((0 : I) : ℝ)) *
          (Set.projIcc (0 : ℝ) 1 zero_le_one (2 - 2 * u) : ℝ) / 2))) = _
      refine (congrArg _ (((congrArg (asPath (l.app n _))
        (projIcc_eq (u := unitInterval.symm u) ?_)).trans (if_pos ?_)).trans
          (loopApp_generator f n x _))).trans ?_
      · rw [coe_projIcc (by linarith [hu.2]) (by linarith), unitInterval.coe_symm_eq,
          Set.Icc.coe_zero]
        ring
      · rw [unitInterval.coe_symm_eq]; linarith
      · rw [act_act, unitInterval.symm_symm]
  · refine Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x =>
      Path.ext (funext fun u => ?_))
    have hu := u.2
    change pathOf (T := Y.V) (liftValue (Y := borelPaths Y) a n x u) 1 =
      Path.trans (asPath (l.app n x)) (loopApp (show Y.V ⟶ Y.V from Y.ρ generator)
        (asPath (l.app n ((show X.V ⟶ X.V from X.ρ generator).app n x)))).symm u
    rw [Path.trans_apply]
    unfold liftValue
    split_ifs with h
    · change asPath (l.app n x) (Set.projIcc 0 1 zero_le_one ((1 + ((1 : I) : ℝ)) *
        (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * u) : ℝ) / 2)) = _
      refine congrArg (asPath (l.app n x)) (projIcc_eq ?_)
      rw [coe_projIcc (by linarith [hu.1]) (by linarith), Set.Icc.coe_one]
      change (1 + 1) * (2 * (u : ℝ)) / 2 = 2 * u
      ring
    · change (show Y.V ⟶ Y.V from Y.ρ generator).app n (asPath (l.app n _)
        (Set.projIcc 0 1 zero_le_one ((1 + ((1 : I) : ℝ)) *
          (Set.projIcc (0 : ℝ) 1 zero_le_one (2 - 2 * u) : ℝ) / 2))) = _
      refine congrArg (fun t => (show Y.V ⟶ Y.V from Y.ρ generator).app n
        (asPath (l.app n ((show X.V ⟶ X.V from X.ρ generator).app n x)) t)) (projIcc_eq ?_)
      rw [coe_projIcc (by linarith [hu.2]) (by linarith), Set.Icc.coe_one]
      change (1 + 1) * (2 - 2 * (u : ℝ)) / 2 = 1 - (2 * u - 1)
      ring

/-- A loop followed by itself backwards is null by equivariant homotopies. -/
private theorem areBorelHomotopic_fold_unit (Y : BorelSpectrum TwoGroup) :
    AreBorelHomotopic (coinducedUnit (borelLoop Y) ≫ twistFold Y)
      (trivialBorelMap (borelLoop Y) (twistLoop Y)) := by
  let φ : borelLoop Y ⟶ borelPaths Y :=
    { hom :=
        { app := fun n => ((⟨fun q : Path (Y.V.base n) (Y.V.base n) × I =>
              q.1 (unitInterval.symm q.2),
            continuous_fst.eval (unitInterval.continuous_symm.comp continuous_snd)⟩ :
            C(Path (Y.V.base n) (Y.V.base n) × I, Y.V.space n))).curry
          map_base := fun _ => rfl
          comm := fun _ _ _ => rfl }
      comm := fun _ => Spectrum.Hom.ext rfl }
  let a : (borelLoop Y).V ⟶ Y.V.paths.paths :=
    { app := fun n => ((⟨fun q : (Path (Y.V.base n) (Y.V.base n) × I) × I =>
          q.1.1 (unitInterval.symm q.2 * q.1.2),
        (continuous_fst.comp continuous_fst).eval
          ((unitInterval.continuous_symm.comp continuous_snd).mul
            (continuous_snd.comp continuous_fst))⟩ :
        C((Path (Y.V.base n) (Y.V.base n) × I) × I, Y.V.space n)).curry).curry
      map_base := fun _ => rfl
      comm := fun _ _ _ => rfl }
  have a₀ : a ≫ (borelPaths Y).V.pathsEval 0 =
      Spectrum.trivialMap (borelLoop Y).V (borelPaths Y).V :=
    Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun l => ContinuousMap.ext fun s => by
      change asPath l (unitInterval.symm s * 0) = _
      rw [mul_zero]
      exact (asPath l).source)
  have a₁ : a ≫ (borelPaths Y).V.pathsEval 1 = φ.hom :=
    Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun l => ContinuousMap.ext fun s => by
      change asPath l (unitInterval.symm s * 1) = asPath l (unitInterval.symm s)
      rw [mul_one])
  refine ⟨twistLift φ a a₀ a₁ ≫ transposePaths Y, ?_, ?_⟩
  · refine Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun l =>
      Path.ext (funext fun u => ?_))
    have hu := u.2
    change pathOf (T := Y.V) (liftValue (Y := borelPaths Y) a n l u) 0 = Path.trans (asPath l)
      (loopApp (show Y.V ⟶ Y.V from Y.ρ generator)
        (loopApp (show Y.V ⟶ Y.V from Y.ρ generator) (asPath l))).symm u
    rw [Path.trans_apply]
    unfold liftValue
    split_ifs with h
    · change asPath l (unitInterval.symm 0 * _) = _
      rw [unitInterval.symm_zero, one_mul,
        Set.projIcc_of_mem zero_le_one ⟨by linarith [hu.1], by linarith⟩]
    · change (show Y.V ⟶ Y.V from Y.ρ generator).app n
        ((show Y.V ⟶ Y.V from Y.ρ generator).app n (asPath l (unitInterval.symm 0 * _))) = _
      rw [unitInterval.symm_zero, one_mul,
        Set.projIcc_of_mem zero_le_one (x := 2 - 2 * (u : ℝ))
          ⟨by linarith [hu.2], by linarith⟩]
      refine congrArg (fun t => (show Y.V ⟶ Y.V from Y.ρ generator).app n
        ((show Y.V ⟶ Y.V from Y.ρ generator).app n (asPath l t))) (Subtype.ext ?_)
      change 2 - 2 * (u : ℝ) = 1 - (2 * u - 1)
      ring
  · refine Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun l =>
      Path.ext (funext fun u => ?_))
    change pathOf (T := Y.V) (liftValue (Y := borelPaths Y) a n l u) 1 = Y.V.base n
    unfold liftValue
    split_ifs with h
    · change asPath l (unitInterval.symm 1 * _) = _
      rw [unitInterval.symm_one, zero_mul]
      exact (asPath l).source
    · change (show Y.V ⟶ Y.V from Y.ρ generator).app n
        ((show Y.V ⟶ Y.V from Y.ρ generator).app n (asPath l (unitInterval.symm 1 * _))) = _
      rw [unitInterval.symm_one, zero_mul, act_act]
      exact (asPath l).source

/-- A class killed by the value at the middle is trivial if every underlying class into the loops
comes from an equivariant one. -/
theorem eq_trivial_of_comp_twistEval
    (hs : Function.Surjective fun v : BorelHomotopyClasses X (borelLoop Y) =>
      borelForgetClasses.map v)
    (φ : BorelHomotopyClasses X (twistLoop Y))
    (h : φ ≫ (borelEquivalences TwoGroup).Q.map (twistEval Y) =
      (borelEquivalences TwoGroup).Q.map (trivialBorelMap X Y)) :
    φ = (borelEquivalences TwoGroup).Q.map (trivialBorelMap X (twistLoop Y)) := by
  let Q := (borelEquivalences TwoGroup).Q
  obtain ⟨X', s, f, hsm, hf⟩ := exists_roof φ
  have hf' : Q.map (f ≫ twistEval Y) = Q.map (trivialBorelMap X' Y) := by
    rw [Functor.map_comp, ← hf, Category.assoc, h, ← Functor.map_comp]
    exact congrArg Q.map (Action.Hom.ext (Spectrum.Hom.ext rfl))
  obtain ⟨X'', t, ht, H, h₀, h₁⟩ := exists_homotopic_of_Q_map_eq hf'
  obtain ⟨l, K, k₀, k₁⟩ := exists_loop_of_homotopy (t ≫ f) H h₀
    (h₁.trans (Spectrum.Hom.ext rfl))
  have : IsIso (Q.map t) := MorphismProperty.Q_inverts _ _ ht
  have : IsIso (Q.map s) := MorphismProperty.Q_inverts _ _ hsm
  let e := asIso (Q.map t ≫ Q.map s)
  obtain ⟨v, hv : borelForgetClasses.map v = _⟩ :=
    hs (borelForgetClasses.map e.inv ≫ stableEquivalences.Q.map l)
  refine (cancel_epi e.hom).1 ?_
  have e₁ : e.hom ≫ φ = Q.map (coinducedUnit X'') ≫ coinducedClasses.map
      (stableEquivalences.Q.map l) ≫ Q.map (twistFold Y) := by
    change (Q.map t ≫ Q.map s) ≫ φ = _
    rw [Category.assoc, hf, ← Functor.map_comp, borel_Q_map_eq_of_homotopy K k₀ k₁,
      Functor.map_comp, Functor.map_comp]
    rfl
  have e₂ : Q.map (coinducedUnit X'') ≫ coinducedClasses.map (stableEquivalences.Q.map l) =
      e.hom ≫ v ≫ Q.map (coinducedUnit (borelLoop Y)) := by
    have hl : borelForgetClasses.map (e.hom ≫ v) = stableEquivalences.Q.map l := by
      rw [Functor.map_comp, hv]
      refine (Category.assoc _ _ _).symm.trans ?_
      rw [← Functor.map_comp, e.hom_inv_id, borelForgetClasses.map_id]
      exact Category.id_comp _
    rw [← Category.assoc]
    erw [comp_Q_coinducedUnit, hl]
    rfl
  obtain ⟨L, L₀, L₁⟩ := areBorelHomotopic_fold_unit Y
  refine e₁.trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ Q.map (twistFold Y)) e₂).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (e.hom ≫ ·) ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (v ≫ ·) ((Q.map_comp _ _).symm.trans
    (borel_Q_map_eq_of_homotopy L L₀ L₁))).trans (comp_Q_trivialBorelMap v)

/-- A class killed by the value at the middle is trivial if the underlying classes into the loops
are one. -/
theorem eq_trivial_of_comp_twistEval_of_subsingleton [Subsingleton (HomotopyClasses X.V Y.V.loop)]
    (φ : BorelHomotopyClasses X (twistLoop Y))
    (h : φ ≫ (borelEquivalences TwoGroup).Q.map (twistEval Y) =
      (borelEquivalences TwoGroup).Q.map (trivialBorelMap X Y)) :
    φ = (borelEquivalences TwoGroup).Q.map (trivialBorelMap X (twistLoop Y)) :=
  eq_trivial_of_comp_twistEval
    (fun w => ⟨(borelEquivalences TwoGroup).Q.map (trivialBorelMap X (borelLoop Y)),
      Subsingleton.elim (α := HomotopyClasses X.V Y.V.loop) _ w⟩) φ h

end Kernel

end StableHomotopy

end Canon

end
