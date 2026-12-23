/-
Tests for the universal family over ΠTX and the closed forms of a parity.
-/
import Canon.Supergeometry.PiTangent
import Canon.Supergeometry.Witnesses.PointFamily
import Canon.Lemmas.Supergeometry.ConstantPath
import Canon.Lemmas.Supergeometry.ExampleTheories
import Canon.Manifold.DifferentialForm.Sanity
import Canon.Geometry.Manifold.TwoFormPullback
import Canon.Lemmas.Supergeometry.OddTangentForms
import Canon.Lemmas.Supergeometry.UniversalOddPathEquivalence
import Canon.Lemmas.Supergeometry.UniversalOddPathInvariance
import Canon.Lemmas.Supergeometry.UniversalOddPathForms
import Canon.Lemmas.FurtherNotions.Superfamily.FormsProduct
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Tests for `UniversalOddPath`, `closedFormsOfParity`, `HasValue`, `pullbackForms`

The universal family over the point and its invariant functions; the existence, uniqueness and
dimension of the mapping supermanifold, and its twist-invariant functions, the closed forms of a
parity; what a universal family does to functions and their differentials, its identification of
products of functions with wedge products of forms and the uniqueness of the identification; forms
that are or are not closed of a parity, their sums, and wedging with exact one-forms; the vanishing
of forms above the dimension; the values of constant theories, which forms are values of theories,
the theories with values `dt` and `dx ∧ dy`, the value at a point, and the values of pulled back
theories and of tensor products; pullbacks of forms, their composites, and the Jacobian
determinant.
-/

noncomputable section

section Tests

open TopologicalSpace Set CategoryTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

universe u

namespace Supermanifold.PiTangentSanity

open SuperCommAlgebra (OddIsometry)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- A universal family exists over the point, its functions being the real numbers. -/
theorem nonempty_point :
    ∃ U : UniversalOddPath 𝓘(ℝ, Pt) Pt, Nonempty (U.base.functions ⊤ ≃ₐ[ℝ] ℝ) :=
  ⟨pointFamily, ⟨pointFunctionsEquiv⟩⟩

/-- The universal family has no endomorphism over itself but the identity. -/
theorem eq_id_of_comp_eval (C : MappingSupermanifold I X) (f : Supermanifold.Hom C.base C.base)
    (h : C.eval.comp f = C.eval) : f = Supermanifold.Hom.id C.base :=
  (C.existsUnique_classify C.eval).unique h rfl

/-- Two families with the same classifying morphism are equal, and every family has one. -/
theorem exists_classify (C : MappingSupermanifold I X) {S : Supermanifold.{u}}
    (P : OddPath I X S) : ∃ f : Supermanifold.Hom S C.base, C.eval.comp f = P :=
  (C.existsUnique_classify P).exists

/-- **The mapping supermanifold is unique**: between the parameters of two universal families over
`X` exactly one morphism carries one family to the other, and it is an isomorphism. -/
theorem existsUnique_iso (C D : MappingSupermanifold I X) :
    ∃! f : Supermanifold.Hom D.base C.base, C.eval.comp f = D.eval ∧
      ∃ g : Supermanifold.Hom C.base D.base,
        f.comp g = Supermanifold.Hom.id C.base ∧ g.comp f = Supermanifold.Hom.id D.base := by
  obtain ⟨f, hf, hu⟩ := C.existsUnique_classify D.eval
  obtain ⟨g, hg⟩ := exists_classify D C.eval
  have h₁ : C.eval.comp (f.comp g) = C.eval := (congrArg (OddPath.comp · g) hf).trans hg
  have h₂ : D.eval.comp (g.comp f) = D.eval := (congrArg (OddPath.comp · f) hg).trans hf
  exact ⟨f, ⟨hf, g, eq_id_of_comp_eval C _ h₁, eq_id_of_comp_eval D _ h₂⟩, fun f' h => hu f' h.1⟩

/-- The odd line is not the mapping supermanifold of the point. -/
theorem ne_oddPoint : ¬ ∃ C : MappingSupermanifold 𝓘(ℝ, Pt) Pt, C.base = oddPoint := by
  rintro ⟨⟨B, ev, hC⟩, rfl : B = oddPoint⟩
  refine oddPointFlip_ne_id ?_
  exact (hC ev).unique (oddPath_point_eq _ _) rfl

/-- In degree zero twist invariance is the plain invariance: pulling back along two morphisms
whose families differ by a point of `Iso(ℝ^{0|1})` gives the same function. -/
theorem isTwistInvariant_zero_iff (U : UniversalOddPath I X) (a : U.base.functions ⊤) :
    U.IsTwistInvariant 0 a ↔
      ∀ {S : Supermanifold.{u}} (f f' : Supermanifold.Hom S U.base)
        (g : OddIsometry (S.functions ⊤)), U.eval.comp f' = (U.eval.comp f).reparam g →
          f'.onGlobal a = f.onGlobal a := by
  rw [U.isTwistInvariant_iff_reparam]
  simp only [Int.natAbs_zero, pow_zero, one_mul]

/-- A universal family lies over every point of the manifold. -/
theorem exists_point_over : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] (C : MappingSupermanifold I X) (x : X),
    ∃ p : C.base.space, C.eval.toContinuousMap p = x := by
  intro E _ _ H _ I X _ _ _ C x
  obtain ⟨f, hf, -⟩ := C.existsUnique_classify (OddPath.const I pointSupermanifold x)
  exact ⟨f.toContinuousMap basePoint,
    congrArg (fun P : OddPath I X pointSupermanifold => P.toContinuousMap basePoint) hf⟩

/-- The source's example: over every manifold without boundary there is a universal family, on a
supermanifold whose functions are the forms. -/
theorem exists_universal [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X]
    [SecondCountableTopology X] : Nonempty (UniversalOddPath I X) :=
  OddTangent.nonempty_universalOddPath I X

/-- The mapping supermanifold of a manifold of dimension `n` has dimension `n|n`, as `ΠTX` has. -/
theorem exists_universal_dim [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X]
    [SecondCountableTopology X] : ∃ U : UniversalOddPath I X,
      U.base.evenDim = Module.finrank ℝ E ∧ U.base.oddDim = Module.finrank ℝ E :=
  ⟨OddTangent.universalOddPath I X, rfl, rfl⟩

/-- **The reduced manifold of the mapping supermanifold is `X`**: the evaluation is a homeomorphism
of the underlying spaces. -/
theorem isHomeomorph_eval [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X]
    [SecondCountableTopology X] (C : MappingSupermanifold I X) :
    IsHomeomorph C.eval.toContinuousMap := by
  obtain ⟨f, ⟨hf, g, hfg, -⟩, -⟩ :=
    existsUnique_iso C (OddTangent.universalOddPath I X).toMappingSupermanifold
  have h₁ : ∀ x : X, C.eval.toContinuousMap (f.toContinuousMap x) = x := fun x =>
    congrArg (fun P : OddPath I X (OddTangent.base I X) => P.toContinuousMap x) hf
  have h₂ : ∀ p, f.toContinuousMap (g.toContinuousMap p) = p := fun p =>
    congrArg (fun k : Supermanifold.Hom C.base C.base => k.toContinuousMap p) hfg
  exact (Homeomorph.mk
    ⟨C.eval.toContinuousMap, fun x : X => f.toContinuousMap x,
      fun p => (congrArg f.toContinuousMap ((congrArg C.eval.toContinuousMap (h₂ p).symm).trans
        (h₁ _))).trans (h₂ p), h₁⟩
    C.eval.toContinuousMap.continuous f.toContinuousMap.continuous).isHomeomorph

/-- `f₀` is the function `f` as a form of degree zero. -/
theorem forms_const (U : UniversalOddPath I X) (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) :
    (U.forms (U.eval.onGlobal f).const).1 0 = zeroForm f := by
  funext x
  have h := U.forms_const_mul f 1 0 x
  rw [mul_one] at h
  rw [h, U.forms_one.1]
  ext v
  change f x • (1 : ℝ) = f x
  rw [smul_eq_mul, mul_one]

/-- `f₀` has no part of positive degree. -/
theorem forms_const_succ (U : UniversalOddPath I X) (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (q : ℕ) :
    (U.forms (U.eval.onGlobal f).const).1 (q + 1) = 0 := by
  funext x
  have h := U.forms_const_mul f 1 (q + 1) x
  rw [mul_one] at h
  rw [h, U.forms_one.2 q]
  exact smul_zero _

/-- `f₁` has no part of degree zero and is `df` in degree one. -/
theorem forms_coeff (U : UniversalOddPath I X) (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) :
    (U.forms (U.eval.onGlobal f).coeff).1 0 = 0 ∧
      (U.forms (U.eval.onGlobal f).coeff).1 1 =
        Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (Manifold.extDeriv I (zeroForm f))
          (zeroForm 1) := by
  have h := U.forms_coeff_mul f 1
  rw [mul_one] at h
  exact ⟨h.1, by rw [h.2 0, U.forms_one.1]⟩

/-- `f₀ g₀` is the product of the functions. -/
theorem forms_const_mul_const (U : UniversalOddPath I X) (f g : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) :
    (U.forms ((U.eval.onGlobal f).const * (U.eval.onGlobal g).const)).1 0 = zeroForm (f * g) := by
  funext x
  rw [U.forms_const_mul, forms_const]
  ext v
  rfl

/-- `f₁ g₁` is `df ∧ dg`. -/
theorem forms_coeff_mul_coeff (U : UniversalOddPath I X) (f g : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) :
    (U.forms ((U.eval.onGlobal f).coeff * (U.eval.onGlobal g).coeff)).1 2 =
      Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (Manifold.extDeriv I (zeroForm f))
        (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (Manifold.extDeriv I (zeroForm g))
          (zeroForm 1)) := by
  rw [(U.forms_coeff_mul f _).2 1, (forms_coeff U g).2]

/-- The forms of the parity of `n` are those of the parity of `n + 2`. -/
theorem closedFormsOfParity_add_two (n : ℤ) :
    closedFormsOfParity I X (n + 2) = closedFormsOfParity I X n := by
  have e : ∀ q : ℕ, Even ((q : ℤ) - (n + 2)) ↔ Even ((q : ℤ) - n) := fun q => by
    rw [show (q : ℤ) - (n + 2) = ((q : ℤ) - n) - 2 by ring, Int.even_sub]
    simp
  refine le_antisymm ?_ ?_ <;> intro η hη <;>
    exact ⟨hη.1, fun q => ⟨(hη.2 q).1, fun hq => (hη.2 q).2 (by simpa [e] using hq)⟩⟩

/-- The closed forms of a parity are smooth forms. -/
theorem closedFormsOfParity_le (n : ℤ) : closedFormsOfParity I X n ≤ allForms I X :=
  fun _ h => h.1

/-- A form that has a part of the other parity is not in the space. -/
theorem not_mem_of_ne_zero {n : ℤ} {η : ∀ q : ℕ, (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (q : ℕ) (hq : ¬Even ((q : ℤ) - n)) (hη : η q ≠ 0) : η ∉ closedFormsOfParity I X n :=
  fun h => hη ((h.2 q).2 hq)

/-- The exterior derivative of a form with parts of one parity is closed of the other parity. -/
theorem extDeriv_mem_closedFormsOfParity {n : ℤ}
    {η θ : ∀ q : ℕ, (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hη : η ∈ allForms I X)
    (hn : ∀ q : ℕ, ¬Even ((q : ℤ) - n) → η q = 0) (h₀ : θ 0 = 0)
    (h₁ : ∀ q, θ (q + 1) = Manifold.extDeriv I (η q)) : θ ∈ closedFormsOfParity I X (n + 1) := by
  have hs : ∀ q, Manifold.IsSmoothForm I (η q) := hη
  have hz : ∀ q, Manifold.extDeriv I (0 : (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) = 0 :=
    fun q => map_zero (Manifold.extDerivLinear I X q)
  refine ⟨fun q => ?_, fun q => ?_⟩
  · cases q with
    | zero => exact h₀ ▸ zero_mem _
    | succ q => exact h₁ q ▸ (hs q).extDeriv
  · cases q with
    | zero => exact ⟨h₀ ▸ hz 0, fun _ => h₀⟩
    | succ q =>
      refine ⟨h₁ q ▸ Manifold.extDeriv_extDeriv (hs q), fun hq => ?_⟩
      rw [h₁, hn q fun h => hq (by simpa using h), hz]

/-- **Every closed form is the sum of a closed form of even and one of odd parity**, in one way. -/
theorem existsUnique_add_closedFormsOfParity
    {η : ∀ q : ℕ, (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hη : η ∈ allForms I X)
    (hd : ∀ q, Manifold.extDeriv I (η q) = 0) :
    ∃! p : closedFormsOfParity I X 0 × closedFormsOfParity I X 1, p.1.1 + p.2.1 = η := by
  have hz : ∀ q, Manifold.extDeriv I (0 : (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) = 0 :=
    fun q => map_zero (Manifold.extDerivLinear I X q)
  have key : ∀ n : ℤ, (fun q : ℕ => if Even ((q : ℤ) - n) then η q else 0) ∈
      closedFormsOfParity I X n := fun n => by
    refine ⟨fun q => ?_, fun q => ⟨?_, fun hq => if_neg hq⟩⟩
    · dsimp only
      split_ifs
      exacts [hη q, zero_mem _]
    · dsimp only
      split_ifs
      exacts [hd q, hz q]
  have hpar : ∀ q : ℕ, Even ((q : ℤ) - 1) ↔ ¬Even ((q : ℤ) - 0) := fun q => by
    simp
  refine ⟨(⟨_, key 0⟩, ⟨_, key 1⟩), funext fun q => ?_, fun p hp => ?_⟩
  · by_cases h : Even ((q : ℤ) - 0)
    · exact (congrArg₂ (· + ·) (if_pos h) (if_neg fun h' => (hpar q).1 h' h)).trans (add_zero _)
    · exact (congrArg₂ (· + ·) (if_neg h) (if_pos ((hpar q).2 h))).trans (zero_add _)
  · have he : ∀ q, p.1.1 q + p.2.1 q = η q := congrFun hp
    refine Prod.ext (Subtype.ext (funext fun q => ?_)) (Subtype.ext (funext fun q => ?_)) <;>
      by_cases h : Even ((q : ℤ) - 0)
    · have h' := (p.2.2.2 q).2 fun h' => (hpar q).1 h' h
      exact (by rw [← he q, h', add_zero] : p.1.1 q = η q).trans (if_pos h).symm
    · exact ((p.1.2.2 q).2 h).trans (if_neg h).symm
    · have h' := fun h' => (hpar q).1 h' h
      exact ((p.2.2.2 q).2 h').trans (if_neg h').symm
    · exact (by rw [← he q, (p.1.2.2 q).2 h, zero_add] : p.2.1 q = η q).trans
        (if_pos ((hpar q).2 h)).symm

/-- The constant one is a closed form of the even parities and of no odd one. -/
theorem pointForm_one_mem_iff (n : ℤ) :
    pointForm 1 ∈ closedFormsOfParity 𝓘(ℝ, Pt) Pt n ↔ Even n := by
  constructor
  · intro h
    by_contra hn
    refine not_mem_of_ne_zero (η := pointForm 1) 0 ?_ ?_ h
    · simpa using hn
    · intro h0
      exact one_ne_zero (congrArg (fun ξ : (x : Pt) → TangentSpace 𝓘(ℝ, Pt) x [⋀^Fin 0]→L[ℝ] ℝ =>
        ξ 0 ![]) h0)
  · intro hn
    refine ⟨pointForm_mem 1, fun q => ?_⟩
    cases q with
    | zero =>
      exact ⟨Manifold.extDeriv_constOfIsEmpty_const 1, fun h => (h (by simpa using hn)).elim⟩
    | succ q => exact ⟨point_form_succ_eq_zero _, fun _ => rfl⟩

/-- The coordinate on the line as a form of degree zero. -/
def lineCoordinate : ∀ q : ℕ, (x : ℝ) → TangentSpace 𝓘(ℝ) x [⋀^Fin q]→L[ℝ] ℝ
  | 0 => zeroForm (⟨fun t : ℝ => t, contMDiff_id⟩ : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯)
  | _ + 1 => 0

/-- It is a smooth form that is not closed. -/
theorem lineCoordinate_spec : lineCoordinate ∈ allForms 𝓘(ℝ) ℝ ∧
    lineCoordinate ∉ closedFormsOfParity 𝓘(ℝ) ℝ 0 := by
  refine ⟨fun q => ?_, fun h => ?_⟩
  · cases q with
    | zero => exact (Manifold.isSmoothForm_constOfIsEmpty_iff _).2 contMDiff_id
    | succ q => exact zero_mem _
  · have h0 := congrArg (fun ξ : (x : ℝ) → TangentSpace 𝓘(ℝ) x [⋀^Fin 1]→L[ℝ] ℝ => ξ 0 ![(1 : ℝ)])
      (h.2 0).1
    have h1 := Manifold.extDeriv_constOfIsEmpty_apply (I := 𝓘(ℝ)) (fun t : ℝ => t) 0
      mdifferentiableAt_id (1 : ℝ)
    have h2 : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => t) 0 (1 : ℝ) = (1 : ℝ) := by
      rw [show (fun t : ℝ => t) = id from rfl, mfderiv_id]
      rfl
    exact one_ne_zero ((h1.trans h2).symm.trans h0)

/-- The absolute value is not a form on the line. -/
theorem abs_not_mem_allForms {η : ∀ q : ℕ, (x : ℝ) → TangentSpace 𝓘(ℝ) x [⋀^Fin q]→L[ℝ] ℝ}
    (h : η 0 = fun x =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ) x) (Fin 0) |x|) :
    η ∉ allForms 𝓘(ℝ) ℝ := fun hη =>
  Manifold.DifferentialFormSanity.not_isSmoothForm_abs (h ▸ hη 0)

omit [IsManifold I ∞ X] in
/-- A function pulls back to its composite. -/
theorem pullbackForms_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*}
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace G Y] [IsManifold J ∞ Y] (g : C^∞⟮J, Y; I, X⟯)
    (η : ∀ q : ℕ, (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) (y : Y) :
    pullbackForms g η 0 y ![] = η 0 (g y) ![] := by
  change η 0 (g y) _ = _
  congr 1
  exact Subsingleton.elim _ _

/-- The identity pulls every form back to itself. -/
theorem pullbackForms_id (η : ∀ q : ℕ, (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :
    pullbackForms (⟨id, contMDiff_id⟩ : C^∞⟮I, X; I, X⟯) η = η := by
  funext q x
  ext v
  change η q x (mfderiv I I (id : X → X) x ∘ v) = η q x v
  rw [mfderiv_id]
  rfl

/-- On the line doubling doubles one-forms. -/
theorem pullbackForms_double (η : ∀ q : ℕ, (x : ℝ) → TangentSpace 𝓘(ℝ) x [⋀^Fin q]→L[ℝ] ℝ)
    (g : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) (hg : ∀ t, g t = 2 * t) (x : ℝ) :
    pullbackForms g η 1 x ![(1 : ℝ)] = 2 * η 1 (2 * x) ![(1 : ℝ)] := by
  have hf : (g : ℝ → ℝ) = fun t => 2 * t := funext hg
  change η 1 (g x) (mfderiv 𝓘(ℝ) 𝓘(ℝ) (g : ℝ → ℝ) x ∘ ![(1 : ℝ)]) = _
  rw [hf, mfderiv_eq_fderiv]
  have hv : fderiv ℝ (fun t : ℝ => 2 * t) x ∘ ![(1 : ℝ)] = (2 : ℝ) • ![(1 : ℝ)] := by
    funext i
    fin_cases i
    simp
  refine (congrArg (η 1 (2 * x)) hv).trans ?_
  have hu := (η 1 (2 * x)).toMultilinearMap.map_smul_univ (fun _ => (2 : ℝ)) ![(1 : ℝ)]
  exact hu.trans (by simp)

/-- The theory with constant value `c` has the constant form `c` as its value. -/
theorem hasValue_constTheory {n : ℤ} (hn : Even n) (c : ℝ)
    (η : ∀ q : ℕ, (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)
    (h₀ : η 0 = c • zeroForm (1 : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯)) (h₁ : ∀ q, η (q + 1) = 0) :
    (TheorySanity.constTheory (I := I) (X := X) hn c).HasValue η := by
  intro U
  refine (congrArg (fun a => (U.forms a).1) (TheorySanity.constTheory_onPath hn c U.eval)).trans ?_
  rw [Algebra.algebraMap_eq_smul_one, map_smul]
  funext q
  cases q with
  | zero =>
    change c • (U.forms 1).1 0 = η 0
    rw [U.forms_one.1, h₀]
  | succ q =>
    change c • (U.forms 1).1 (q + 1) = η (q + 1)
    rw [U.forms_one.2, h₁, smul_zero]

/-- Over the point a theory of odd degree has the zero form as its only value. -/
theorem value_odd_point (Φ : EuclideanFieldTheory 1 𝓘(ℝ, Pt) Pt)
    (η : ∀ q : ℕ, (x : Pt) → TangentSpace 𝓘(ℝ, Pt) x [⋀^Fin q]→L[ℝ] ℝ) (h : Φ.HasValue η) :
    η = 0 := by
  refine (h pointFamily).symm.trans ((congrArg (fun a => (pointFamily.forms a).1) ?_).trans
    (congrArg Subtype.val (map_zero pointFamily.forms)))
  have e := Φ.onPath_reparam pointFamily.eval (.reflection _)
  rw [oddPath_point_eq (pointFamily.eval.reparam _) pointFamily.eval, Int.natAbs_one, pow_one] at e
  have := IsAddTorsionFree.of_isTorsionFree ℝ (pointFamily.base.functions ⊤)
  exact self_eq_neg.1 (e.trans (neg_one_mul _))

/-- Over the line the universal family exists, on a supermanifold of dimension `1|1`, and the odd
part of the coordinate is not zero. -/
theorem exists_line : ∃ U : UniversalOddPath 𝓘(ℝ) ℝ, U.base.evenDim = 1 ∧ U.base.oddDim = 1 ∧
    (U.eval.onGlobal (⟨fun t : ℝ => t, contMDiff_id⟩ : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯)).coeff ≠ 0 := by
  refine ⟨OddTangent.universalOddPath 𝓘(ℝ) ℝ, ?_, ?_, fun h => ?_⟩
  · exact Module.finrank_self ℝ
  · exact Module.finrank_self ℝ
  · have h1 := (forms_coeff (OddTangent.universalOddPath 𝓘(ℝ) ℝ)
      (⟨fun t : ℝ => t, contMDiff_id⟩ : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯)).2
    rw [h, map_zero] at h1
    have h2 := congrArg
      (fun ξ : (x : ℝ) → TangentSpace 𝓘(ℝ) x [⋀^Fin 1]→L[ℝ] ℝ => ξ 0 ![(1 : ℝ)]) h1
    have h3 := Manifold.extDeriv_constOfIsEmpty_apply (I := 𝓘(ℝ)) (fun t : ℝ => t) 0
      mdifferentiableAt_id (1 : ℝ)
    have h4 : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => t) 0 (1 : ℝ) = (1 : ℝ) := by
      rw [show (fun t : ℝ => t) = id from rfl, mfderiv_id]
      rfl
    have h5 := Manifold.DifferentialFormSanity.wedgeOne_function_apply (I := 𝓘(ℝ))
      (ContinuousLinearMap.mul ℝ ℝ)
      (Manifold.extDeriv 𝓘(ℝ)
        (zeroForm (⟨fun t : ℝ => t, contMDiff_id⟩ : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯)))
      (fun _ => (1 : ℝ)) 0 (1 : ℝ)
    have h6 : (1 : ℝ) * 1 = 0 :=
      (congrArg (· * (1 : ℝ)) (h3.trans h4).symm).trans (h5.symm.trans h2.symm)
    norm_num at h6

/-- The value is unique, given a universal family. -/
theorem hasValue_unique {n : ℤ} (Φ : EuclideanFieldTheory n I X) (U : UniversalOddPath I X)
    {η η' : ∀ q : ℕ, (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (h : Φ.HasValue η)
    (h' : Φ.HasValue η') : η = η' :=
  (h U).symm.trans (h' U)

/-- On the point the twist-invariant functions are all functions in even degree and zero in odd
degree. -/
theorem isTwistInvariant_point_iff (n : ℤ) (a : pointFamily.base.functions ⊤) :
    pointFamily.IsTwistInvariant n a ↔ (Even n ∨ a = 0) := by
  rw [pointFamily.isTwistInvariant_iff_reparam]
  constructor
  · refine fun h => or_iff_not_imp_left.2 fun hn => ?_
    have ha := h (.id _) (.id _) (.reflection _) (oddPath_point_eq _ _)
    rw [(OddIsometry.reflection (pointFamily.base.functions ⊤)).sign_pow_congr (l := 1)
      (by have := Int.natAbs_odd.2 (Int.not_even_iff_odd.1 hn); exact Nat.odd_iff.1 this), pow_one,
      Hom.onGlobal_id_apply] at ha
    have := IsAddTorsionFree.of_isTorsionFree ℝ (pointFamily.base.functions ⊤)
    exact self_eq_neg.1 (ha.trans (neg_one_mul a))
  · rintro (hn | rfl) S f f' g -
    · rw [g.sign_pow_congr (l := 0) (Nat.even_iff.1 (Int.natAbs_even.2 hn)), pow_zero, one_mul,
        eq_algebraMap_pointValue a]
      exact (AlgHom.commutes f'.onGlobal.toAlgHom _).trans
        (AlgHom.commutes f.onGlobal.toAlgHom _).symm
    · rw [map_zero, map_zero, mul_zero]

/-- **The twist-invariant functions are the closed forms of the parity of the degree**, on every
manifold in the source's sense. -/
theorem isTwistInvariant_iff_mem [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X]
    [SecondCountableTopology X] (U : UniversalOddPath I X) (n : ℤ) (a : U.base.functions ⊤) :
    U.IsTwistInvariant n a ↔ (U.forms a).1 ∈ closedFormsOfParity I X n :=
  U.isTwistInvariant_iff (OddTangent.nonempty_universalOddPath _ _) a

/-- **On the line the coordinate is not invariant**: a translation of the odd coordinate moves
it, `x` not being a closed form. -/
theorem not_isTwistInvariant_coordinate : ∀ U : UniversalOddPath 𝓘(ℝ) ℝ,
    ¬ U.IsTwistInvariant 0
      (U.eval.onGlobal (⟨fun t : ℝ => t, contMDiff_id⟩ : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯)).const := by
  intro U h
  let f : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ := ⟨fun t : ℝ => t, contMDiff_id⟩
  have hd : Manifold.extDeriv 𝓘(ℝ) ((U.forms (U.eval.onGlobal f).const).1 0) = 0 :=
    ((((U.isTwistInvariant_iff
      ⟨OddTangent.universalOddPath (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × ℝ)⟩) _).1 h).2 0).1
  refine lineCoordinate_spec.2 ⟨lineCoordinate_spec.1, fun q => ?_⟩
  cases q with
  | zero =>
    refine ⟨?_, fun hq => (hq (by simp)).elim⟩
    rw [forms_const] at hd
    exact hd
  | succ q => exact ⟨map_zero (Manifold.extDerivLinear 𝓘(ℝ) ℝ (q + 1)), fun _ => rfl⟩

/-- **The identification with forms is no choice**: two universal families over a manifold give
the same forms to functions that correspond under the morphism between their parameters. -/
theorem forms_unique [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X]
    (U V : UniversalOddPath I X) (φ : Supermanifold.Hom V.base U.base)
    (hφ : U.eval.comp φ = V.eval) (a : U.base.functions ⊤) :
    (V.forms (φ.onGlobal a)).1 = (U.forms a).1 := by
  rw [U.forms_onGlobal V ⟨id, contMDiff_id⟩ φ (hφ.trans rfl) a, pullbackForms_id]

/-- The differential of the coordinate of the line, as a form with all its parts. -/
def lineDifferential : ∀ q : ℕ, (x : ℝ) → TangentSpace 𝓘(ℝ) x [⋀^Fin q]→L[ℝ] ℝ
  | 1 => Manifold.differential 𝓘(ℝ) (fun t : ℝ => t)
  | _ => 0

/-- The differential of the coordinate is a closed form of odd parity and of no even one. -/
theorem lineDifferential_mem_iff (n : ℤ) :
    lineDifferential ∈ closedFormsOfParity 𝓘(ℝ) ℝ n ↔ Odd n := by
  have hz : ∀ q, (0 : (x : ℝ) → TangentSpace 𝓘(ℝ) x [⋀^Fin q]→L[ℝ] ℝ) ∈
      Manifold.smoothForms 𝓘(ℝ) ℝ q := fun q => zero_mem _
  have hs : Manifold.IsSmoothForm 𝓘(ℝ)
      (Manifold.functionForm 𝓘(ℝ) fun t : ℝ => t) :=
    (Manifold.isSmoothForm_constOfIsEmpty_iff _).2 contMDiff_id
  constructor
  · intro h
    by_contra hn
    refine not_mem_of_ne_zero (η := lineDifferential) 1 ?_ ?_ h
    · simpa [Int.even_sub, Int.not_odd_iff_even] using hn
    · intro h0
      have h1 : Manifold.differential 𝓘(ℝ) (fun t : ℝ => t) 0 ![(1 : ℝ)] = 0 :=
        congrArg (fun ξ : (x : ℝ) → TangentSpace 𝓘(ℝ) x [⋀^Fin 1]→L[ℝ] ℝ => ξ 0 ![(1 : ℝ)]) h0
      have h2 : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => t) 0 (1 : ℝ) = (1 : ℝ) := by
        rw [show (fun t : ℝ => t) = id from rfl, mfderiv_id]
        rfl
      exact one_ne_zero
        (((Manifold.differential_apply mdifferentiableAt_id (1 : ℝ)).trans h2).symm.trans h1)
  · intro hn
    have hq : ∀ q, q ≠ 1 → lineDifferential q = 0 := fun q h => by
      unfold lineDifferential
      split
      · exact absurd rfl h
      · rfl
    refine ⟨fun q => ?_, fun q => ⟨?_, fun hodd => hq q ?_⟩⟩
    · rcases eq_or_ne q 1 with rfl | h
      · exact hs.extDeriv
      · rw [hq q h]
        exact hz q
    · rcases eq_or_ne q 1 with rfl | h
      · exact Manifold.extDeriv_extDeriv hs
      · rw [hq q h]
        exact map_zero (Manifold.extDerivLinear 𝓘(ℝ) ℝ q)
    · rintro rfl
      exact hodd (by simpa [Int.even_sub, Int.not_even_iff_odd] using hn)

/-- **The differential of the coordinate of the line is invariant in odd degree only.** -/
theorem isTwistInvariant_differential_iff : ∀ (U : UniversalOddPath 𝓘(ℝ) ℝ) (n : ℤ)
    (a : U.base.functions ⊤), (U.forms a).1 = lineDifferential →
      (U.IsTwistInvariant n a ↔ Odd n) := by
  intro U n a ha
  rw [U.isTwistInvariant_iff ⟨OddTangent.universalOddPath (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × ℝ)⟩, ha,
    lineDifferential_mem_iff]

/-- Some function on the universal base over the line is the differential of the coordinate. -/
theorem exists_forms_eq_lineDifferential (U : UniversalOddPath 𝓘(ℝ) ℝ) :
    ∃ a : U.base.functions ⊤, a ≠ 0 ∧ (U.forms a).1 = lineDifferential := by
  have hm : lineDifferential ∈ allForms 𝓘(ℝ) ℝ :=
    ((lineDifferential_mem_iff 1).2 odd_one).1
  refine ⟨U.forms.symm ⟨_, hm⟩, fun h => ?_, by rw [LinearEquiv.apply_symm_apply]⟩
  have h0 : lineDifferential = 0 := by
    have e := congrArg (fun b => (U.forms b).1) h
    simpa using e
  refine Int.not_odd_iff_even.2 (even_two : Even (2 : ℤ)) ((lineDifferential_mem_iff 2).1 ?_)
  rw [h0]
  exact zero_mem _

/-- Wedging with the differential of a function takes the closed forms of one parity to those of
the other. -/
theorem differential_wedge_mem_closedFormsOfParity {n : ℤ} (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯)
    (η θ : ∀ q : ℕ, (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)
    (hη : η ∈ closedFormsOfParity I X n) (h₀ : θ 0 = 0)
    (h₁ : ∀ q, θ (q + 1) =
      Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (Manifold.differential I f) (η q)) :
    θ ∈ closedFormsOfParity I X (n + 1) := by
  have hs : ∀ q, Manifold.IsSmoothForm I (fun x => f x • η q x) := fun q =>
    Manifold.IsSmoothForm.fun_smul f.contMDiff (hη.1 q)
  have e : ∀ q, Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (Manifold.differential I f)
      (η q) = Manifold.extDeriv I (fun x => f x • η q x) := fun q => by
    rw [Manifold.extDeriv_fun_smul f.contMDiff (hη.1 q), (hη.2 q).1]
    funext x
    exact (add_eq_left.2 (smul_zero (f x))).symm
  refine ⟨fun q => ?_, fun q => ?_⟩
  · cases q with
    | zero => rw [h₀]; exact zero_mem _
    | succ q => rw [h₁, e]; exact (hs q).extDeriv
  · cases q with
    | zero => exact ⟨by rw [h₀]; exact map_zero (Manifold.extDerivLinear I X 0), fun _ => h₀⟩
    | succ q =>
      refine ⟨by rw [h₁, e]; exact Manifold.extDeriv_extDeriv (hs q), fun hq => ?_⟩
      rw [h₁, e, (hη.2 q).2 fun h => hq (by simpa using h)]
      refine (congrArg (Manifold.extDeriv I) ?_).trans (map_zero (Manifold.extDerivLinear I X q))
      funext x
      exact smul_zero (f x)

/-- On a manifold of finite dimension a form has no parts above the dimension, so the forms of
`allForms` have almost all parts zero. -/
theorem allForms_eq_zero_of_finrank_lt [FiniteDimensional ℝ E] :
    ∀ η ∈ allForms I X, ∀ q : ℕ, Module.finrank ℝ E < q → η q = 0 := by
  intro η _ q hq
  funext x
  ext v
  let w : Fin q → E := v
  refine (η q x).toAlternatingMap.map_linearDependent v fun hv => ?_
  have hw : LinearIndependent ℝ w := hv
  have := hw.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

omit [IsManifold I ∞ X] in
/-- On two-forms it is the pullback of two-forms. -/
theorem pullbackForms_two {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*}
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace G Y] [IsManifold J ∞ Y] (g : C^∞⟮J, Y; I, X⟯)
    (η : ∀ q : ℕ, (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :
    pullbackForms g η 2 = Manifold.pullbackTwoForm J I g (η 2) :=
  rfl

omit [IsManifold I ∞ X] in
/-- Pullback is contravariant. -/
theorem pullbackForms_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*}
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace G Y] [IsManifold J ∞ Y] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {G' : Type*} [TopologicalSpace G'] {K : ModelWithCorners ℝ F' G'} {Z : Type u}
    [TopologicalSpace Z] [ChartedSpace G' Z] [IsManifold K ∞ Z] (g : C^∞⟮J, Y; I, X⟯)
    (h : C^∞⟮K, Z; J, Y⟯) (η : ∀ q : ℕ, (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :
    pullbackForms (g.comp h) η = pullbackForms h (pullbackForms g η) := by
  funext q
  exact Manifold.pullback_comp (g.contMDiff.mdifferentiable (by simp))
    (h.contMDiff.mdifferentiable (by simp)) (η q)

/-- Pullback keeps closed forms of a parity closed of that parity. -/
theorem pullbackForms_mem_closedFormsOfParity {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace G Y] [IsManifold J ∞ Y] (g : C^∞⟮J, Y; I, X⟯) {n : ℤ}
    {η : ∀ q : ℕ, (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hη : η ∈ closedFormsOfParity I X n) :
    pullbackForms g η ∈ closedFormsOfParity J Y n := by
  have hs : ∀ q, Manifold.IsSmoothForm I (η q) := hη.1
  refine ⟨fun q => (hs q).pullback g.contMDiff, fun q => ⟨?_, fun hq => ?_⟩⟩
  · change Manifold.extDeriv J (Manifold.pullback J I g (η q)) = 0
    rw [Manifold.extDeriv_pullback (hs q) g.contMDiff, (hη.2 q).1]
    rfl
  · change Manifold.pullback J I g (η q) = 0
    rw [(hη.2 q).2 hq]
    rfl

/-- On the plane `(x, y) ↦ (2 x, 3 y)` multiplies two-forms by `6`. -/
theorem pullbackForms_plane
    (η : ∀ q : ℕ, (p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin q]→L[ℝ] ℝ)
    (g : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) (hg : ∀ p, g p = (2 * p.1, 3 * p.2))
    (p : ℝ × ℝ) :
    pullbackForms g η 2 p ![((1 : ℝ), (0 : ℝ)), (0, 1)] =
      6 * η 2 (2 * p.1, 3 * p.2) ![((1 : ℝ), (0 : ℝ)), (0, 1)] := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hf : (g : ℝ × ℝ → ℝ × ℝ) = ⇑L := funext fun p => (hg p).trans (by simp [L])
  change η 2 (g p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (g : ℝ × ℝ → ℝ × ℝ) p ∘
    ![((1 : ℝ), (0 : ℝ)), (0, 1)]) = _
  rw [hg p, hf, mfderiv_eq_fderiv, L.fderiv]
  have hv : L ∘ ![((1 : ℝ), (0 : ℝ)), (0, 1)] =
      fun i => ![(2 : ℝ), 3] i • ![((1 : ℝ), (0 : ℝ)), (0, 1)] i := by
    funext i
    fin_cases i <;> simp [L]
  refine (congrArg (η 2 (2 * p.1, 3 * p.2)) hv).trans ?_
  exact ((η 2 (2 * p.1, 3 * p.2)).toMultilinearMap.map_smul_univ ![(2 : ℝ), 3]
    ![((1 : ℝ), (0 : ℝ)), (0, 1)]).trans (by norm_num [Fin.prod_univ_two])

/-- There is a form of degree two on the plane, `dx ∧ dy`. -/
theorem exists_twoForm : ∃ η ∈ allForms 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ), η 2 ≠ 0 := by
  refine ⟨Pi.single 2 (Manifold.extDeriv 𝓘(ℝ, ℝ × ℝ) Manifold.DifferentialFormSanity.xdy),
    fun q => ?_, fun h => ?_⟩
  · rcases eq_or_ne q 2 with rfl | hq
    · rw [Pi.single_eq_same]
      exact Manifold.DifferentialFormSanity.isSmoothForm_xdy.extDeriv
    · rw [Pi.single_eq_of_ne hq]
      exact zero_mem _
  · rw [Pi.single_eq_same] at h
    have := congrArg (fun ξ : (p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 2]→L[ℝ] ℝ =>
      ξ 0 ![((1 : ℝ), (0 : ℝ)), (0, 1)]) h
    exact one_ne_zero
      ((Manifold.DifferentialFormSanity.extDeriv_xdy_basis 0).symm.trans this)

/-- The projection of the plane to the line pulls `dx` back to `dx`. -/
theorem pullbackForms_fst (η : ∀ q : ℕ, (x : ℝ) → TangentSpace 𝓘(ℝ) x [⋀^Fin q]→L[ℝ] ℝ)
    (g : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ), ℝ⟯) (hg : ∀ p, g p = p.1) (p v : ℝ × ℝ) :
    pullbackForms g η 1 p ![v] = η 1 p.1 ![v.1] := by
  have hf : (g : ℝ × ℝ → ℝ) = ContinuousLinearMap.fst ℝ ℝ ℝ := funext hg
  change η 1 (g p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (g : ℝ × ℝ → ℝ) p ∘ ![v]) = _
  rw [hg p, hf, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  refine congrArg (η 1 p.1) (funext fun i => ?_)
  fin_cases i
  rfl

/-- **A form of the top degree is multiplied by the Jacobian determinant.** -/
theorem pullbackForms_finrank [FiniteDimensional ℝ E]
    (η : ∀ q : ℕ, (x : E) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℝ)
    (g : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, E), E⟯) (x : E) (v : Fin (Module.finrank ℝ E) → E) :
    pullbackForms g η (Module.finrank ℝ E) x v =
      (fderiv ℝ g x).det * η (Module.finrank ℝ E) (g x) v := by
  let b := Module.finBasis ℝ E
  let ξ : E [⋀^Fin (Module.finrank ℝ E)]→ₗ[ℝ] ℝ := (η (Module.finrank ℝ E) (g x)).toAlternatingMap
  have hv : ∀ w, ξ w = ξ b * b.det w := DFunLike.congr_fun (ξ.eq_smul_basis_det b)
  change ξ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x ∘ v) = _ * ξ v
  rw [mfderiv_eq_fderiv, hv, hv v]
  refine (congrArg (ξ b * ·) (b.det_comp (fderiv ℝ g x : E →ₗ[ℝ] E) v)).trans ?_
  exact mul_left_comm _ _ _

/-- Polar coordinates pull `dx ∧ dy` back to `r dr ∧ dφ`. -/
theorem pullbackForms_polar
    (η : ∀ q : ℕ, (p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin q]→L[ℝ] ℝ)
    (g : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯)
    (hg : ∀ p, g p = (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) (p : ℝ × ℝ) (v : Fin 2 → ℝ × ℝ) :
    pullbackForms g η 2 p v = p.1 * η 2 (p.1 * Real.cos p.2, p.1 * Real.sin p.2) v := by
  have hf : (g : ℝ × ℝ → ℝ × ℝ) = polarCoord.symm := funext hg
  have h2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have h := pullbackForms_finrank η g p
  rw [hf, (hasFDerivAt_polarCoord_symm p).fderiv, det_fderivPolarCoordSymm, ← hf, hg p, h2] at h
  exact h v

/-- On a manifold in the source's sense the value on one universal family is the value. -/
theorem hasValue_iff_forms_eq [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] {n : ℤ}
    (Φ : EuclideanFieldTheory n I X) (U : UniversalOddPath I X)
    (η : ∀ q : ℕ, (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :
    Φ.HasValue η ↔ (U.forms (Φ.value (EuclideanBordism.single U.eval))).1 = η :=
  ⟨fun h => h U, fun h => h ▸ Φ.hasValue_of_universal U⟩

/-- **On a manifold in the source's sense every theory has exactly one value.** -/
theorem existsUnique_hasValue [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X]
    [SecondCountableTopology X] {n : ℤ} (Φ : EuclideanFieldTheory n I X) :
    ∃! η : ∀ q : ℕ, (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ, Φ.HasValue η := by
  obtain ⟨U⟩ := OddTangent.nonempty_universalOddPath I X
  exact ⟨_, Φ.hasValue_of_universal U, fun η h => (h U).symm⟩

/-- **On a manifold in the source's sense the values of the theories of degree `n` are the closed
forms of the parity of `n`.** -/
theorem exists_hasValue_iff [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X]
    [SecondCountableTopology X] (n : ℤ)
    (η : ∀ q : ℕ, (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :
    (∃ Φ : EuclideanFieldTheory n I X, Φ.HasValue η) ↔ η ∈ closedFormsOfParity I X n := by
  obtain ⟨U⟩ := OddTangent.nonempty_universalOddPath I X
  constructor
  · rintro ⟨Φ, h⟩
    rw [← h U]
    exact (U.isTwistInvariant_iff (OddTangent.nonempty_universalOddPath _ _) _).1
      (Φ.isTwistInvariant_value U)
  · intro h
    have hf : (U.forms (U.forms.symm ⟨η, h.1⟩)).1 = η := by rw [LinearEquiv.apply_symm_apply]
    obtain ⟨Φ, hΦ⟩ := U.exists_fieldTheory (n := n)
      (U.isTwistInvariant_of_mem (by rw [hf]; exact h))
    exact ⟨Φ, (hasValue_iff_forms_eq Φ U η).2 ((congrArg (fun a => (U.forms a).1) hΦ).trans hf)⟩

/-- On the line `dt` is the value of a theory of every odd degree and of no even one. -/
theorem exists_hasValue_lineDifferential_iff (n : ℤ) :
    (∃ Φ : EuclideanFieldTheory n 𝓘(ℝ) ℝ, Φ.HasValue lineDifferential) ↔ Odd n :=
  (exists_hasValue_iff n lineDifferential).trans (lineDifferential_mem_iff n)

/-- **A theory with value `dg₁ ∧ ⋯ ∧ dg_k`** takes a family to the product of the odd parts of the
functions `g₁, …, g_k` pulled back along it. -/
theorem value_of_hasValue_diffWedge (U : UniversalOddPath I X) {n : ℤ} {k : ℕ}
    (Φ : EuclideanFieldTheory n I X) (g : Fin k → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯)
    (h : Φ.HasValue (Pi.single k (Manifold.diffWedge I g))) {S : Supermanifold.{u}}
    (P : OddPath I X S) :
    (Φ.value (EuclideanBordism.single P) : S.functions ⊤) =
      (List.ofFn fun i => (P.onGlobal (g i)).coeff).prod := by
  obtain ⟨f, rfl, -⟩ := U.existsUnique_classify P
  have hv : Φ.onPath U.eval = (List.ofFn fun i => (U.eval.onGlobal (g i)).coeff).prod :=
    U.ext_forms fun q => congrFun ((h U).trans (U.forms_prod_coeff g).symm) q
  refine (Φ.onPath_comp U.eval f).trans ?_
  rw [hv]
  refine (map_list_prod f.onGlobal.toAlgHom _).trans ?_
  rw [List.map_ofFn]
  exact congrArg List.prod (congrArg List.ofFn (funext fun i =>
    (U.eval.comp_onGlobal f (g i)).2.symm))

/-- The form `dx ∧ dy` on the plane, with all its parts. -/
def planeArea : ∀ q : ℕ, (p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin q]→L[ℝ] ℝ :=
  Pi.single 2 (Manifold.extDeriv 𝓘(ℝ, ℝ × ℝ) Manifold.DifferentialFormSanity.xdy)

/-- It is the wedge product of the differentials of the coordinates. -/
theorem planeArea_eq_diffWedge (x y : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ), ℝ⟯) (hx : ∀ p, x p = p.1)
    (hy : ∀ p, y p = p.2) :
    planeArea = Pi.single 2 (Manifold.diffWedge 𝓘(ℝ, ℝ × ℝ) ![x, y]) := by
  refine congrArg (Pi.single 2) (congrArg (Manifold.extDeriv 𝓘(ℝ, ℝ × ℝ)) (funext fun p => ?_))
  ext v
  have hv : v = ![v 0] := funext fun i => by fin_cases i; rfl
  have hf : (fun q : ℝ × ℝ => y q • ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace 𝓘(ℝ, ℝ × ℝ) q) (Fin 0) (1 : ℝ)) = Manifold.functionForm 𝓘(ℝ, ℝ × ℝ) y := by
    funext q
    ext w
    exact mul_one _
  have hs : (y : ℝ × ℝ → ℝ) = ContinuousLinearMap.snd ℝ ℝ ℝ := funext hy
  have h2 : Manifold.diffWedge 𝓘(ℝ, ℝ × ℝ) (Fin.tail ![x, y]) p v = (v 0 : ℝ × ℝ).2 := by
    change Manifold.extDeriv 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => y q •
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) q) (Fin 0) (1 : ℝ)) p v =
        _
    rw [hf, hv]
    refine (Manifold.differential_apply (y.contMDiff.mdifferentiableAt (by simp)) _).trans ?_
    rw [hs, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  change (p.1 : ℝ) * (v 0 : ℝ × ℝ).2 = x p * Manifold.diffWedge 𝓘(ℝ, ℝ × ℝ) (Fin.tail ![x, y]) p v
  rw [h2, hx]

/-- **On the plane a theory of degree two has the value `dx ∧ dy`**, and it takes a family to the
product of the odd parts of the two coordinates. -/
theorem exists_hasValue_planeArea (x y : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ), ℝ⟯)
    (hx : ∀ p, x p = p.1) (hy : ∀ p, y p = p.2) :
    ∃ Φ : EuclideanFieldTheory 2 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ), Φ.HasValue planeArea ∧
      ∀ {S : Supermanifold.{0}} (P : OddPath 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) S),
        (Φ.value (EuclideanBordism.single P) : S.functions ⊤) =
          (P.onGlobal x).coeff * (P.onGlobal y).coeff := by
  have hm : planeArea ∈ closedFormsOfParity 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 2 := by
    refine ⟨fun q => ?_, fun q => ⟨?_, fun hq => ?_⟩⟩
    · rcases eq_or_ne q 2 with rfl | hq
      · rw [planeArea, Pi.single_eq_same]
        exact Manifold.DifferentialFormSanity.isSmoothForm_xdy.extDeriv
      · rw [planeArea, Pi.single_eq_of_ne hq]
        exact zero_mem _
    · rcases eq_or_ne q 2 with rfl | hq
      · rw [planeArea, Pi.single_eq_same]
        exact Manifold.extDeriv_extDeriv Manifold.DifferentialFormSanity.isSmoothForm_xdy
      · rw [planeArea, Pi.single_eq_of_ne hq]
        exact map_zero (Manifold.extDerivLinear 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) q)
    · refine Pi.single_eq_of_ne ?_ _
      rintro rfl
      exact hq (by decide)
  obtain ⟨Φ, hΦ⟩ := (exists_hasValue_iff 2 planeArea).2 hm
  refine ⟨Φ, hΦ, fun {S} P => ?_⟩
  rw [value_of_hasValue_diffWedge (OddTangent.universalOddPath _ _) Φ ![x, y]
    (planeArea_eq_diffWedge x y hx hy ▸ hΦ) P]
  simp

/-- **The value at a point is the function part of the form there**: on the constant family at `x`
a theory with value `η` is the number `η₀(x)`. -/
theorem value_const_of_hasValue {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    [T2Space X] [SecondCountableTopology X] {n : ℤ} (Φ : EuclideanFieldTheory n I X)
    {η : ∀ q : ℕ, (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (h : Φ.HasValue η) (x : X)
    (S : Supermanifold.{0}) :
    (Φ.value (EuclideanBordism.single (OddPath.const I S x)) : S.functions ⊤) =
      algebraMap ℝ _ (η 0 x ![]) := by
  obtain ⟨U⟩ := exists_universal (I := I) (X := X)
  let c : C^∞⟮𝓘(ℝ, Pt), Pt; I, X⟯ := ⟨fun _ => x, contMDiff_const⟩
  let P : OddPath 𝓘(ℝ, Pt) Pt pointSupermanifold := pointFamily.eval
  have e := (Φ.hasValue_pullback U c pointFamily).trans (congrArg (pullbackForms c) (h U))
  have e₁ : (Φ.pullback c).onPath P = algebraMap ℝ _ (η 0 x ![]) :=
    pointFunctionsEquiv.injective
      (((congrArg (fun w => w ![]) (congrFun (congrFun e 0) 0)).trans
        (pullbackForms_zero c η 0)).trans (pointFunctionsEquiv.commutes _).symm)
  exact (Φ.pullback_const_onPath x (P.comp (toPoint S))).symm.trans
    (((Φ.pullback c).onPath_comp P (toPoint S)).trans
      ((congrArg (toPoint S).onGlobal e₁).trans (AlgHom.commutes _ _)))

/-- **The functions on the mapping supermanifold are the algebra of forms**: the forms of a product
are the wedge product of the forms of the factors. -/
theorem forms_mul [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] (U : UniversalOddPath I X)
    (a b : U.base.functions ⊤) (n : ℕ) (x : X) (v : Fin n → TangentSpace I x) :
    (U.forms (a * b)).1 n x v = ∑ k : Finset.antidiagonal n,
      Manifold.wedgeForms ((U.forms a).1 k.1.1) ((U.forms b).1 k.1.2) x
        (v ∘ Fin.cast (Finset.mem_antidiagonal.1 k.2)) :=
  FurtherNotions.Superfamily.forms_mul U a b n x v

/-- Theories of degrees `n` and `m` have a **tensor product** of degree `n + m`, whose value on a
connected family is the product of theirs, and its value is the wedge product of their values. -/
theorem hasValue_tensorProduct [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X]
    [SecondCountableTopology X] {n m : ℤ} {Φ : EuclideanFieldTheory n I X}
    {Ψ : EuclideanFieldTheory m I X}
    {η θ : ∀ q : ℕ, (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hη : Φ.HasValue η)
    (hθ : Ψ.HasValue θ) :
    ∃ Θ : EuclideanFieldTheory (n + m) I X,
      (∀ {S : Supermanifold.{u}} (P : OddPath I X S),
        (Θ.value (EuclideanBordism.single P) : S.functions ⊤) =
          (Φ.value (EuclideanBordism.single P) : S.functions ⊤) *
            (Ψ.value (EuclideanBordism.single P) : S.functions ⊤)) ∧
      ∀ {ζ : ∀ q : ℕ, (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}, Θ.HasValue ζ →
        ∀ (q : ℕ) (x : X) (v : Fin q → TangentSpace I x),
          ζ q x v = ∑ k : Finset.antidiagonal q, Manifold.wedgeForms (η k.1.1) (θ k.1.2) x
            (v ∘ Fin.cast (Finset.mem_antidiagonal.1 k.2)) := by
  refine ⟨.ofConnected (n + m) (fun P => Φ.onPath P * Ψ.onPath P) (fun P f => ?_) (fun P g => ?_),
    EuclideanFieldTheory.ofConnected_onPath _ _, fun hζ q x v => ?_⟩
  · rw [Φ.onPath_comp, Ψ.onPath_comp]
    exact (map_mul f.onGlobal.toAlgHom _ _).symm
  · have h : Commute g.sign (Φ.onPath P) := SuperCommAlgebra.even_comm _ _ _ g.parity_sign
    rw [Φ.onPath_reparam, Ψ.onPath_reparam, g.sign_pow_natAbs_add,
      (h.pow_left _).symm.mul_mul_mul_comm]
  · obtain ⟨U⟩ := OddTangent.nonempty_universalOddPath I X
    rw [← hη U, ← hθ U, ← hζ U, ← forms_mul]
    exact congrArg (fun a => (U.forms a).1 q x v)
      (EuclideanFieldTheory.ofConnected_onPath _ _ U.eval)

/-- The value of the pullback of a theory is the pullback of its value. -/
theorem hasValue_pullback [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X]
    [SecondCountableTopology X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*}
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace G Y] [IsManifold J ∞ Y] {n : ℤ} {Φ : EuclideanFieldTheory n I X}
    {η : ∀ q : ℕ, (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (h : Φ.HasValue η)
    (g : C^∞⟮J, Y; I, X⟯) : (Φ.pullback g).HasValue (pullbackForms g η) := by
  obtain ⟨U⟩ := OddTangent.nonempty_universalOddPath I X
  exact h U ▸ Φ.hasValue_pullback U g

end Supermanifold.PiTangentSanity

end Tests

end
