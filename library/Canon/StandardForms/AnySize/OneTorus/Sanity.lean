import Canon.CobordismLurie.AnyUniverse.Sanity
import Canon.Lemmas.StandardForms.AnySize.LiftedArrows
import Canon.Lemmas.StandardForms.AnySize.LiftedLabels
import Canon.FurtherTheorems.ToriDetect.Sanity
import Canon.StandardForms.AnySize.OneTorus
import Canon.StandardForms.AnySize.TorusValues.Sanity

/-!
# Tests of invertible values at the framed tori, for targets of any size

* In the lowest universe lifted theories are the small ones, and the notion is the small one.
* For a complete target one point and one frame in each component may be replaced by all points and
  frames.
* A theory with invertible values at the tori with all structures has invertible values at the
  framed tori. So have every invertible theory and every theory with values in a commutative monoid
  of any size.
* In every universe the identity theory of the lifted bordisms has no invertible value at a framed
  torus.
* Every component of `X` counts: the theory that records where the labels in an open and closed
  subset of `X` occur, which has a complete symmetric monoidal target, has invertible values at the
  framed tori of the points outside that subset and no others, and so has not invertible values at
  the framed tori unless the subset is empty.
-/

namespace StandardForms.AnySize

namespace OneTorusSanity

universe w

open Bundle CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLurie
open FurtherTheorems.ToriDetect

section Values

variable {k : ℕ} {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- **The small notion**: in the lowest universe lifted theories are compared with small ones by an
isomorphism (`CobordismLurie.AnyUniverseSanity.isIso_compare`), and a lifted theory has invertible
values at the framed tori exactly when the small one has. -/
theorem hasInvertibleFramedTorusValues_compare_iff
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
    (Z : (symmMonoidalFun (liftGamma.{0} (PBordStrGamma F E (1 + (k + 1)) (1 + 1))) C).Obj) :
    FurtherTheorems.ToriDetect.HasInvertibleFramedTorusValues
        ((AnyUniverseSanity.compare (PBordStrGamma F E (1 + (k + 1)) (1 + 1)) C).app (op ⦋0⦌) Z) ↔
      AnySize.HasInvertibleFramedTorusValues Z :=
  Iff.rfl

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)}
  {Z : (symmMonoidalFun (liftGamma.{w} (PBordStrGamma F E (1 + (k + 1)) (1 + 1))) C).Obj}

/-- **One point and one frame in each component are enough**: for a complete target of any size, a
theory with invertible values at the framed tori has an invertible value at the lifted framed torus
of every point and every frame. -/
theorem hasInvertibleFramedTorusValues_iff (hF : Module.finrank ℝ F = 1 + (k + 1))
    (hC : IsSymmetricMonoidalComplete C) : AnySize.HasInvertibleFramedTorusValues Z ↔
      ∀ (x : X) (b : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E x), IsInvertible ((C.obj (1 : ℕ)).cellLine 1)
        ((symmMonoidalFun.evalAt (A := liftGamma.{w} (PBordStrGamma F E (1 + (k + 1)) (1 + 1))) C _
          (ULift.up (framedTorus F x b))).app (op ⦋0⦌) Z) := by
  constructor
  · intro h x b
    obtain ⟨y, b', hy, h'⟩ := h (ZerothHomotopy.mk x)
    refine (TwoFold.invHor_congr (A := liftGamma.{w} (PBordStrGamma F E (1 + (k + 1)) (1 + 1)))
      hC (p := ULift.up (framedTorus F y b')) (p' := ULift.up (framedTorus F x b)) ?_).1 h'
    exact congrArg (SSet.π₀.lift (fun z => SSet.π₀.mk (X := liftSSet.{w} _) (ULift.up z))
      fun _ _ e => SSet.π₀.sound (SSet.Edge.mk (X := liftSSet.{w} _) (ULift.up e.edge)
        (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq))) (piZero_mk_framedTorus hy b' b)
  · exact fun h => ZerothHomotopy.rec fun x =>
      (nonempty_frame (F := F) (E := E) hF x).elim fun b => ⟨x, b, rfl, h x b⟩

/-- Invertible values at the tori with all structures give invertible values at the framed tori. -/
theorem hasInvertibleFramedTorusValues_of_hasInvertibleTorusValues
    (hF : Module.finrank ℝ F = 1 + (k + 1)) {hC : IsSymmetricMonoidalComplete C}
    (hZ : AnySize.HasInvertibleTorusValues hC Z) : AnySize.HasInvertibleFramedTorusValues Z :=
  ZerothHomotopy.rec fun x => (nonempty_frame (F := F) (E := E) hF x).elim fun b =>
    ⟨x, b, rfl, TorusValuesSanity.isInvertible_framedTorus hZ x b⟩

/-- An invertible theory has invertible values at the framed tori, whatever the size of its
target. -/
theorem hasInvertibleFramedTorusValues_of_isInvertibleTheory
    (hF : Module.finrank ℝ F = 1 + (k + 1)) (hZ : symmMonoidalFun.IsInvertibleTheory Z) :
    AnySize.HasInvertibleFramedTorusValues Z :=
  ZerothHomotopy.rec fun x => (nonempty_frame (F := F) (E := E) hF x).elim fun b =>
    ⟨x, b, rfl, hZ.2 1 Nat.one_pos (by omega) (ULift.up (framedTorus F x b))⟩

/-- With values in a commutative monoid of any size, which has only identity morphisms, every theory
has invertible values at the framed tori. -/
theorem hasInvertibleFramedTorusValues_gammaConst (hF : Module.finrank ℝ F = 1 + (k + 1))
    (M : Type w) [AddCommMonoid M]
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordStrGamma F E (1 + (k + 1)) (1 + 1)))
      ((gammaConst (1 + 1)).obj (AddCommMonCat.of M))).Obj) :
    AnySize.HasInvertibleFramedTorusValues Z :=
  ZerothHomotopy.rec fun x => (nonempty_frame (F := F) (E := E) hF x).elim fun b =>
    ⟨x, b, rfl, InvertibleTheorySanity.isInvertible_cellLine_gammaConst M 1 _⟩

/-- In every universe the identity theory of the lifted bordisms has no invertible value at a framed
torus. -/
theorem not_hasInvertibleFramedTorusValues_id [Nonempty X] :
    ¬ AnySize.HasInvertibleFramedTorusValues (symmMonoidalFun.ofNatTrans
      (𝟙 (liftGamma.{w} (PBordStrGamma F E (1 + (k + 1)) (1 + 1))))) := fun h => by
  obtain ⟨x, b, -, h'⟩ := h (ZerothHomotopy.mk (Classical.arbitrary X))
  exact not_isInvertible_up_of_nonempty _ (nonempty_framedTorus x b)
    (ClosedOneMorphismSanity.edgeSource_eq_empty (isClosedOneMorphism_structuredTorus x _ _))
      ((congrArg (IsInvertible _) (MonoidalFunSanity.evalAt_ofNatTrans_id _ _ _)).mp h')

end Values

section Labels

variable {k : ℕ} {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {U : Set X}

/-- The theory that records where the labels in an open and closed set `U` occur, whose target is a
complete symmetric monoidal 2-category, has an invertible value at the framed torus of the point `x`
exactly when `x` is not in `U`. -/
theorem isInvertible_labelTheory_framedTorus_iff (hU : IsClopen U) (x : X)
    (b : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E x) :
    IsInvertible ((zeroSquareGamma.obj (1 : ℕ)).cellLine 1)
        ((symmMonoidalFun.evalAt (A := liftGamma.{0} (PBordStrGamma F E (1 + (k + 1)) (1 + 1)))
          zeroSquareGamma (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌)))
            (ULift.up (framedTorus F x b))).app (op ⦋0⦌) (labelTheory F E (1 + (k + 1)) hU)) ↔
      x ∉ U := by
  refine (isInvertible_labelTheory_iff hU (framedTorus F x b) fun y hy =>
    ((isClosedOneMorphism_structuredTorus x _ _).2 y hy).1).trans ⟨fun h hx => ?_, fun h q hq => ?_⟩
  · obtain ⟨q, hq⟩ := nonempty_framedTorus (F := F) x b
    exact h q hq ((proj_framedTorus q hq).symm ▸ hx)
  · exact (proj_framedTorus q hq).symm ▸ h

/-- **One component is not enough**: the theory that records where the labels in an open and closed
set `U` occur has invertible values at the framed tori exactly when `U` is empty. -/
theorem hasInvertibleFramedTorusValues_labelTheory_iff (hF : Module.finrank ℝ F = 1 + (k + 1))
    (hU : IsClopen U) :
    AnySize.HasInvertibleFramedTorusValues (labelTheory F E (1 + (k + 1)) hU) ↔ U = ∅ := by
  refine ⟨fun h => Set.eq_empty_of_forall_notMem fun x hx => ?_, fun h => ZerothHomotopy.rec
    fun x => (nonempty_frame (F := F) (E := E) hF x).elim fun b => ⟨x, b, rfl,
      (isInvertible_labelTheory_framedTorus_iff hU x b).2 (h ▸ Set.notMem_empty x)⟩⟩
  obtain ⟨y, b, hy, h'⟩ := h (ZerothHomotopy.mk x)
  refine (isInvertible_labelTheory_framedTorus_iff hU y b).1 h' ?_
  let γ := Joined.somePath (show Joined y x from Quotient.exact hy)
  have := (isClopen_iff.1 (hU.preimage γ.continuous)).resolve_left
    (Set.nonempty_iff_ne_empty.1 ⟨1, by simpa using hx⟩)
  simpa using (this ▸ Set.mem_univ 0 : (0 : unitInterval) ∈ γ ⁻¹' U)

end Labels

end OneTorusSanity

end StandardForms.AnySize
