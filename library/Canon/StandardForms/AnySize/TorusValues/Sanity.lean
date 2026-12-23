import Canon.Bordism.Higher.Spherophilic
import Canon.CobordismLurie.AnyUniverse.Sanity
import Canon.Lemmas.Bordism.Higher.ColouredCircle
import Canon.Lemmas.Bordism.Higher.UnitSphereTangent
import Canon.Lemmas.Bordism.SumEulerCharacteristic
import Canon.Lemmas.CobordismLurie.FunctorCategory.EssentiallyConstant
import Canon.Lemmas.StandardForms.AnySize.LiftedEuler
import Canon.Lemmas.StandardForms.AnySize.LiftedLabels
import Canon.FurtherTheorems.ToriDetect.Sanity
import Canon.StandardForms.AnySize.TorusValues

/-!
# Tests of invertible values at the tori, for targets of any size

* In the lowest universe a lifted theory has invertible values at the tori exactly when the small
  theory that it is has them.
* In every universe an invertible theory has invertible values at the tori, and equivalent theories
  have them together.
* In every universe and dimension the Euler field theories have invertible values at the tori.  For
  a spherophilic structure for surfaces the Euler field theory of `μ` has the value `2μ` at spheres.
* In every dimension the theory that records where some labels occur has invertible values at the
  tori exactly when there are no such labels.
* All structures on the torus count: some theory has an invertible value at the circle of one colour
  and has not invertible values at the tori.
* With all structures there are those of the paper on the detection of invertibility: a theory with
  invertible values at the tori has an invertible value at the torus `x_*(θ₊₁ × θ_Lie)` for every
  point `x` of `X`.
-/

namespace StandardForms.AnySize

namespace TorusValuesSanity

universe w

open CategoryTheory Opposite Simplicial Bundle HigherCat HigherBord CobordismLurie
open scoped Manifold ContDiff

variable {k : ℕ} {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-! ### The small notion -/

/-- In the lowest universe the value of a lifted theory at the lift of a cell is the value of the
small theory at the cell. -/
theorem compare_evalAt {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (p : ((A.obj (1 : ℕ)).obj K) _⦋0⦌) :
    AnyUniverseSanity.compare A C ≫ symmMonoidalFun.evalAt C K p =
      symmMonoidalFun.evalAt (A := liftGamma.{0} A) C K (ULift.up p) :=
  coherentNat.precomp_evalAt _ _ _

/-- In the lowest universe a lifted theory has invertible values at the tori exactly when the small
theory has: `HigherBord.PBordStrGamma.HasInvertibleTorusValues` is given back. -/
theorem hasInvertibleTorusValues_iff_small {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
    (hC : IsSymmetricMonoidalComplete C)
    (Z : (symmMonoidalFun (liftGamma.{0} (PBordStrGamma F E (1 + k) (1 + 1))) C).Obj) :
    HasInvertibleTorusValues hC Z ↔ PBordStrGamma.HasInvertibleTorusValues
      ((AnyUniverseSanity.compare (PBordStrGamma F E (1 + k) (1 + 1)) C).app (op ⦋0⦌) Z) := by
  refine forall_congr' fun p => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => ?_
  have h := congrArg (fun g => g.app (op ⦋0⦌) Z) (compare_evalAt C _ p)
  exact iff_of_eq (congrArg (IsInvertible ((C.obj (1 : ℕ)).cellLine 1)) h.symm)

/-! ### Theories with invertible values at the tori -/

section Values

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)} {hC : IsSymmetricMonoidalComplete C}

/-- In every universe an invertible theory has invertible values at the tori. -/
theorem hasInvertibleTorusValues_of_isInvertibleTheory
    {Z : (symmMonoidalFun (liftGamma.{w} (PBordStrGamma F E (1 + k) (1 + 1))) C).Obj}
    (h : symmMonoidalFun.IsInvertibleTheory Z) : HasInvertibleTorusValues hC Z :=
  fun p _ _ _ => h.2 1 Nat.one_pos (by omega) (ULift.up p)

/-- In every universe equivalent theories have invertible values at the tori together. -/
theorem hasInvertibleTorusValues_of_isEquivalentObj
    {W Z : (symmMonoidalFun (liftGamma.{w} (PBordStrGamma F E (1 + k) (1 + 1))) C).Obj}
    (h : IsEquivalentObj
      (symmMonoidalFun (liftGamma.{w} (PBordStrGamma F E (1 + k) (1 + 1))) C) W Z)
    (hW : HasInvertibleTorusValues hC W) : HasInvertibleTorusValues hC Z := by
  intro p M hM hp
  have transfer : ∀ (L : SimplexCategory ⥤ (Fin (1 + 1) → SimplexCategory))
      (_ : L = NUpleSimplicialSpace.oneLine)
      (q : (((liftGamma.{w} (PBordStrGamma F E (1 + k) (1 + 1))).obj (1 : ℕ)).obj
        (op (L.obj ⦋1⦌))) _⦋0⦌),
      IsInvertible (L.op ⋙ C.obj (1 : ℕ)) ((symmMonoidalFun.evalAt C _ q).app (op ⦋0⦌) W) →
        IsInvertible (L.op ⋙ C.obj (1 : ℕ)) ((symmMonoidalFun.evalAt C _ q).app (op ⦋0⦌) Z) := by
    rintro L rfl q hq
    exact symmMonoidalFun.isInvertible_evalAt_of_isEquivalentObj (hC.2 (1 : ℕ)) h q hq
  refine transfer (Prod.sectL SimplexCategory (⦋0⦌ : SimplexCategory) ⋙
    cellIndexFunctor 1 (1 + 1)) ?_ (ULift.up p) (hW p M hM hp)
  refine Functor.pi_ext _ _ fun i => ?_
  fin_cases i <;> rfl

/-- **The condition of the paper on detection** follows: a theory with invertible values at the tori
has an invertible value at the torus `x_*(θ₊₁ × θ_Lie)` for every point `x` and every frame over it,
so in every component of `X`. -/
theorem isInvertible_framedTorus
    {Z : (symmMonoidalFun (liftGamma.{w} (PBordStrGamma F E (1 + (k + 1)) (1 + 1))) C).Obj}
    (hZ : HasInvertibleTorusValues hC Z) (x : X) (b : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E x) :
    IsInvertible ((C.obj (1 : ℕ)).cellLine 1)
      ((symmMonoidalFun.evalAt (A := liftGamma.{w} (PBordStrGamma F E (1 + (k + 1)) (1 + 1))) C _
        (ULift.up (FurtherTheorems.ToriDetect.framedTorus F x b))).app (op ⦋0⦌) Z) :=
  let ⟨M, hM, hp⟩ := FurtherTheorems.ToriDetect.exists_isClosedOneMorphism_framedTorus (F := F) x b
  hZ _ M hM hp

end Values

/-! ### The Euler field theories -/

section Euler

variable {A : Type w} [AddCommGroup A] (μ : A)

/-- In every dimension the Euler field theory of an element `μ` of a commutative group of any
universe, whose value at a closed manifold is the multiple of `μ` by the Euler characteristic, has
invertible values at the tori. -/
theorem hasInvertibleTorusValues_eulerTheory :
    HasInvertibleTorusValues isSymmetricMonoidalComplete_cocycleGamma
      (eulerTheory F E (1 + k) μ) :=
  fun _ _ _ _ => isInvertible_cellLine_of_isEssentiallyConstant
    (isEssentiallyConstant_cocycleGamma _) (kanComplex_cocycleGamma _) 1 _

/-- For a spherophilic structure for surfaces the Euler field theory of `μ` has invertible values at
the tori and is not trivial: in each component of `X` there is a sphere, and the value at it is
`2μ`. -/
theorem exists_sphere_eulerTheory (h : IsSpherophilic F E) (x : X) :
    HasInvertibleTorusValues (k := 1) isSymmetricMonoidalComplete_cocycleGamma
        (eulerTheory F E (1 + 1) μ) ∧
      ∃ (N : StructuredSubset F E (1 + 1) (EuclideanSpace ℝ (Fin 3))) (hN : IsCompact N.carrier),
        N.carrier = Metric.sphere 0 1 ∧ (∀ v, Joined x (N.base v)) ∧
          cocycleGamma.integral
            ((symmMonoidalFun.evalAt (A := liftGamma.{w} (PBordStrGamma F E (1 + 1) (1 + 1)))
              (cocycleGamma (1 + 1) A) (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋1⦌)))
                (ULift.up (N.closedCell hN))).app (op ⦋0⦌) (eulerTheory F E (1 + 1) μ)) =
            (2 : ℤ) • μ := by
  obtain ⟨f, t, hf, hx, ht⟩ := h x
  let N : StructuredSubset F E (1 + 1) (EuclideanSpace ℝ (Fin 3)) :=
    { carrier := Metric.sphere 0 1
      isSubmanifold := isSubmanifold_unitSphere
      base := f
      continuous_base := hf
      triv := t
      continuous_triv := ht.comp (Continuous.subtype_mk
        ((Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _).prodMk
          (continuous_snd.comp continuous_subtype_val)) fun q => q.2.2) }
  refine ⟨hasInvertibleTorusValues_eulerTheory μ, N, isCompact_sphere _ _, rfl, hx,
    (integral_eulerTheory μ N _).trans ?_⟩
  exact congrArg (· • μ) (AlgebraicTopology.eulerCharacteristic_unitSphere 2)

end Euler

/-! ### Theories without -/

/-- In every dimension the theory that records where the labels in an open and closed set `U` occur
has invertible values at the tori exactly when `U` is empty. -/
theorem hasInvertibleTorusValues_labelTheory_iff (hF : Module.finrank ℝ F = 1 + k) {U : Set X}
    (hU : IsClopen U) : HasInvertibleTorusValues isSymmetricMonoidalComplete_zeroSquareGamma
      (labelTheory F E (1 + k) hU) ↔ U = ∅ := by
  refine ⟨fun h => Set.eq_empty_of_forall_notMem fun x hx => ?_, fun h p M _ hp =>
    (isInvertible_labelTheory_iff hU p fun y hy => (hp.2 y hy).1).2 fun z _ hz =>
      Set.notMem_empty _ (h ▸ hz)⟩
  obtain ⟨p, M, hM, hp, ⟨z, hz⟩, hpx⟩ :=
    ClosedOneMorphismSanity.exists_isClosedOneMorphism_torus_over (F := F) (E := E) hF x
  exact (isInvertible_labelTheory_iff hU p fun y hy => (hp.2 y hy).1).1 (h p M hM hp) z hz
    ((hpx z hz).symm ▸ hx)

/-- The theory of framed surfaces that records where they have points has not invertible values at
the tori. -/
theorem not_hasInvertibleTorusValues_labelTheory :
    ¬ HasInvertibleTorusValues (k := 1) isSymmetricMonoidalComplete_zeroSquareGamma
      (labelTheory (EuclideanSpace ℝ (Fin (1 + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (1 + 1)))) (1 + 1) isClopen_univ) := fun h =>
  Set.univ_nonempty.ne_empty ((hasInvertibleTorusValues_labelTheory_iff (by simp) _).1 h)

/-! ### All structures -/

/-- **One structure on the torus is not enough**: a theory with values in a symmetric monoidal
2-category, on surfaces with one of two colours, has an invertible value at the circle of one colour
and has not invertible values at the tori.  It records where the other colour occurs. -/
theorem exists_isInvertible_circle_not_hasInvertibleTorusValues :
    ∃ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)) (hC : IsSymmetricMonoidalComplete C)
      (Z : (symmMonoidalFun (liftGamma.{0} (PBordStrGamma (EuclideanSpace ℝ (Fin (1 + 1)))
        (Bundle.Trivial Bool (EuclideanSpace ℝ (Fin (1 + 1)))) (1 + 1) (1 + 1))) C).Obj),
      IsInvertible ((C.obj (1 : ℕ)).cellLine 1)
          ((symmMonoidalFun.evalAt C (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌)))
            (ULift.up (colouredCircle false))).app (op ⦋0⦌) Z) ∧
        ¬ HasInvertibleTorusValues (k := 1) hC Z := by
  have hp := (ClosedOneMorphismSanity.isClosedOneMorphism_colouredCircle false).2
  refine ⟨zeroSquareGamma, isSymmetricMonoidalComplete_zeroSquareGamma,
    labelTheory _ _ _ (isClopen_discrete {true}),
    (isInvertible_labelTheory_iff _ _ fun y hy => (hp y hy).1).2 fun z hz => ?_, fun h => ?_⟩
  · rw [proj_colouredCircle false z hz]
    exact Bool.false_ne_true
  · exact Set.singleton_ne_empty _ ((hasInvertibleTorusValues_labelTheory_iff (by simp) _).1 h)

end TorusValuesSanity

end StandardForms.AnySize
