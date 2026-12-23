/-
Tests of the trace form of a representation.
-/
import Canon.Lemmas.Skein.AnnulusCore
import Canon.Lemmas.Skein.TraceHom
import Canon.Lemmas.Skein.TraceMap
import Canon.Lemmas.Surface.SpinTorsorGeneral
import Canon.Published2.SkeinTrace
import Canon.Skein.TraceHom
import Canon.Skein.TraceMap
import Canon.Skein.UnionAlgebra
import Canon.Surface.Torus
import Mathlib.Tactic.NormNum

/-!
# Tests of the trace form of a representation

* The values on framed links and framed knots, and the uniqueness of a linear map with these values.
* The empty link goes to `1`, the union of two disjoint framed links to the product of their values,
  and a trivial framed knot to `-2`.
* Representations with the same traces, as conjugate ones, have the same trace form.  A homomorphism
  of the ring of the matrices carries the trace form along.
* For `SL₂(ℂ)` it is the value of the trace map of Bullock, Przytycki and Sikora at the
  representation, and on a thickened surface the trace homomorphism.
* The open solid torus: for the representation that sends the class of the core to the integral matrix
  with rows `(2, 1)` and `(1, 1)`, the core knot goes to `-3`.
-/

namespace Published2.SkeinTraceSanity

open scoped Manifold ContDiff
open Skein SkeinTrace

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [ConnectedSpace M] (o : Manifold.Orientation I M) (x : M)
  (R : Type*) [CommRing R] {B : Type*} [CommRing B] [Algebra R B]
  (ρ : FundamentalGroup M x →* Matrix.SpecialLinearGroup (Fin 2) B)

/-- The value on a framed link: the product of the numbers `-tr ρ(γ)` over its components. -/
theorem traceForm_mk_link {k : ℕ} {L : FramedLink I M} {c : Fin k → C(Circle, M)}
    (hL : L.HasCores c) {γ : Fin k → FundamentalGroup M x}
    (hγ : ∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) :
    traceForm o x R ρ (SkeinModule.mk o R (-1) L) =
      ∏ i, -Matrix.trace (ρ (γ i) : Matrix (Fin 2) (Fin 2) B) :=
  Classical.choose_spec (existsUnique_traceForm o x R ρ).exists k L c hL γ hγ

/-- Uniqueness: a linear map with these values is the trace form. -/
theorem eq_traceForm_of_forall_link (T : SkeinModule o R (-1) →ₗ[R] B)
    (hT : ∀ (k : ℕ) (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c →
      ∀ γ : Fin k → FundamentalGroup M x,
        (∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) →
        T (SkeinModule.mk o R (-1) L) =
          ∏ i, -Matrix.trace (ρ (γ i) : Matrix (Fin 2) (Fin 2) B)) :
    T = traceForm o x R ρ :=
  (existsUnique_traceForm o x R ρ).unique hT fun _ _ _ hL _ hγ => traceForm_mk_link o x R ρ hL hγ

/-- The value on a framed knot: minus the trace of an element represented by its core curve. -/
theorem traceForm_mk_knot {K : FramedLink I M} {c : C(Circle, M)} {γ : FundamentalGroup M x}
    (hK : K.HasCores fun _ : Fin 1 => c) (hγ : FundamentalGroup.RepresentsLoop γ c) :
    traceForm o x R ρ (SkeinModule.mk o R (-1) K) =
      -Matrix.trace (ρ γ : Matrix (Fin 2) (Fin 2) B) := by
  rw [traceForm_mk_link o x R ρ hK (γ := fun _ => γ) fun _ => hγ, Fin.prod_univ_one]

/-- The trace form sends the empty link to `1` and the union of two disjoint framed links to the
product of their values. -/
theorem isUnionHom_traceForm : SkeinModule.IsUnionHom (traceForm o x R ρ) :=
  SkeinModule.isUnionHom_of_forall_eq_prod x
    (fun g => -Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) B))
    fun _ _ _ hc _ hγ => traceForm_mk_link o x R ρ hc hγ

/-- The class of the empty link goes to `1`. -/
theorem traceForm_mk_empty : traceForm o x R ρ (SkeinModule.mk o R (-1) ∅) = 1 :=
  (isUnionHom_traceForm o x R ρ).1

/-- The union of a framed link with a trivial framed knot goes to `-2` times the value of the link;
in particular a trivial framed knot goes to `-2`. -/
theorem traceForm_mk_trivialUnion {L L' : FramedLink I M} (h : IsTrivialUnion o L L') :
    traceForm o x R ρ (SkeinModule.mk o R (-1) L') =
      -2 * traceForm o x R ρ (SkeinModule.mk o R (-1) L) := by
  rw [SkeinModule.mk_trivialUnion o R (-1) h, map_neg, map_smul, Algebra.smul_def]
  simp
  norm_num

/-- Two representations with the same traces have the same trace form. -/
theorem traceForm_eq_of_trace_eq
    (ρ' : FundamentalGroup M x →* Matrix.SpecialLinearGroup (Fin 2) B)
    (h : ∀ g, Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) B) =
      Matrix.trace (ρ' g : Matrix (Fin 2) (Fin 2) B)) :
    traceForm o x R ρ = traceForm o x R ρ' :=
  eq_traceForm_of_forall_link o x R ρ' _ fun _ _ _ hL _ hγ => by
    rw [traceForm_mk_link o x R ρ hL hγ]
    simp only [h]

/-- A homomorphism of algebras applied to the entries of the matrices carries the trace form
along. -/
theorem traceForm_map {B' : Type*} [CommRing B'] [Algebra R B'] (f : B →ₐ[R] B') :
    traceForm o x R ((Matrix.SpecialLinearGroup.map (f : B →+* B')).comp ρ) =
      f.toLinearMap ∘ₗ traceForm o x R ρ :=
  (eq_traceForm_of_forall_link o x R _ _ fun _ _ _ hL _ hγ => by
    rw [LinearMap.comp_apply, traceForm_mk_link o x R ρ hL hγ, AlgHom.toLinearMap_apply, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_neg, AddMonoidHom.map_trace]
    rfl).symm

/-- **The trace map.**  For a representation `ρ` in `SL₂(ℂ)` the trace form is the value at `ρ` of the
trace map of Bullock, Przytycki and Sikora. -/
theorem traceForm_eq_traceMap_apply
    (ρ : FundamentalGroup M x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) (a : SkeinModule o ℂ (-1)) :
    traceForm o x ℂ ρ a =
      (SkeinModule.traceMap o x (Matrix.SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ)) a :
        (FundamentalGroup M x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ) ρ := by
  have h : ((LinearMap.proj ρ :
        ((FundamentalGroup M x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ) →ₗ[ℂ] ℂ) ∘ₗ
      (CharacterVariety.traceAlgebra (Matrix.SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ))
        (FundamentalGroup M x)).val.toLinearMap) ∘ₗ
      SkeinModule.traceMap o x (Matrix.SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ)) =
      traceForm o x ℂ ρ :=
    eq_traceForm_of_forall_link o x ℂ ρ _ fun k L c hL γ hγ => by
      have h1 := congrFun (SkeinModule.traceMap_mk_link o x
        (Matrix.SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ)) (fun g => g.det_coe) hL hγ) ρ
      rw [Finset.prod_apply] at h1
      exact h1
  exact (DFunLike.congr_fun h a).symm

/-- **The trace homomorphism of a surface.**  On a thickened surface the trace form of the
representation that `r` gives through the projection is the trace homomorphism of `r`. -/
theorem traceForm_eq_traceHom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2) {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
    [IsManifold J ∞ F] [T2Space F] [ConnectedSpace F] (o : Manifold.Orientation J F) (x : F)
    (r : FundamentalGroup F x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    traceForm (thickenedOrientation o) (x, (0 : ℝ)) ℂ
        (r.comp (FundamentalGroup.mapOfEq ContinuousMap.fst rfl)) =
      (SkeinAlgebra.traceHom hE o x r).toLinearMap := by
  obtain ⟨T, hT⟩ := SkeinAlgebra.exists_algHom_link_eq_prod_neg_trace o x r
  have h := SkeinAlgebra.existsUnique_algHom_knot_eq_neg_trace hE o x r
  have e : T = SkeinAlgebra.traceHom hE o x r := h.unique (fun K c γ hK hγ => by
    rw [hT 1 K _ hK (fun _ => γ) fun _ => hγ, Fin.prod_univ_one]) h.exists.choose_spec
  rw [← e]
  have h1 := eq_traceForm_of_forall_link (thickenedOrientation o) (x, (0 : ℝ)) ℂ
    (r.comp (FundamentalGroup.mapOfEq ContinuousMap.fst rfl)) T.toLinearMap
    fun k L c hL γ hγ => hT k L c hL _ fun i => (hγ i).mapOfEq ContinuousMap.fst rfl
  exact h1.symm

end Manifold

section SolidTorus

attribute [local instance] connectedSpace_annulus

/-- The solid torus: for the representation in `SL₂(ℂ)` sending the class of the core to `A`, the core
knot goes to `-tr A`. -/
theorem traceForm_solidTorusRep (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    traceForm (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
        (((1 : Circle), (0 : ℝ)), (0 : ℝ)) ℂ (solidTorusRep A)
        (SkeinModule.mk (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
          ℂ (-1) annulusCore) = -Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℂ) := by
  have : PathConnectedSpace ((Circle × ℝ) × ℝ) :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners
      (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ)
  obtain ⟨a, ha⟩ := FundamentalGroup.exists_representsLoop
    (((1 : Circle), (0 : ℝ)), (0 : ℝ)) annulusCoreLoop
  rw [traceForm_mk_knot _ _ ℂ _ hasCores_annulusCore ha, solidTorusRep_apply_of_representsLoop A ha]

/-- The representation of the fundamental group of the open solid torus `(Circle × ℝ) × ℝ` which sends
a loop winding `n` times around it to `A ^ n`. -/
noncomputable def windingRep {B : Type*} [CommRing B] (A : Matrix.SpecialLinearGroup (Fin 2) B) :
    FundamentalGroup ((Circle × ℝ) × ℝ) (((1 : Circle), (0 : ℝ)), (0 : ℝ)) →*
      Matrix.SpecialLinearGroup (Fin 2) B :=
  (zpowersHom (Matrix.SpecialLinearGroup (Fin 2) B) A).comp
    (((Circle.fundamentalGroupEquiv 1).toMonoidHom).comp
      (FundamentalGroup.map (ContinuousMap.fst.comp ContinuousMap.fst)
        (((1 : Circle), (0 : ℝ)), (0 : ℝ))))

/-- The solid torus: for the representation sending the class of the core to `A`, the core knot goes
to `-tr A`. -/
theorem traceForm_annulusCore {B : Type*} [CommRing B] (A : Matrix.SpecialLinearGroup (Fin 2) B) :
    traceForm (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
        (((1 : Circle), (0 : ℝ)), (0 : ℝ)) B (windingRep A)
        (SkeinModule.mk (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
          B (-1) annulusCore) = -Matrix.trace (A : Matrix (Fin 2) (Fin 2) B) := by
  have : PathConnectedSpace ((Circle × ℝ) × ℝ) :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners
      (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ)
  obtain ⟨a, ha⟩ := FundamentalGroup.exists_representsLoop
    (((1 : Circle), (0 : ℝ)), (0 : ℝ)) annulusCoreLoop
  rw [traceForm_mk_knot _ _ B _ hasCores_annulusCore ha]
  have h1 : FundamentalGroup.RepresentsLoop
      (FundamentalGroup.map (ContinuousMap.fst.comp ContinuousMap.fst)
        (((1 : Circle), (0 : ℝ)), (0 : ℝ)) a) (ContinuousMap.id Circle) :=
    ha.map (ContinuousMap.fst.comp ContinuousMap.fst)
  have h2 : Circle.fundamentalGroupEquiv 1
      (FundamentalGroup.map (ContinuousMap.fst.comp ContinuousMap.fst)
        (((1 : Circle), (0 : ℝ)), (0 : ℝ)) a) = Multiplicative.ofAdd 1 := by
    have := (Circle.representsLoop_iff (ContinuousMap.id Circle) _).1 h1
    rwa [Circle.degree_id] at this
  have h3 : windingRep A a = A := by
    show zpowersHom (Matrix.SpecialLinearGroup (Fin 2) B) A (Circle.fundamentalGroupEquiv 1
      (FundamentalGroup.map (ContinuousMap.fst.comp ContinuousMap.fst)
        (((1 : Circle), (0 : ℝ)), (0 : ℝ)) a)) = A
    rw [h2, zpowersHom_apply, toAdd_ofAdd, zpow_one]
  rw [h3]

/-- The integral matrix with rows `(2, 1)` and `(1, 1)`. -/
def coreMatrix : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![2, 1; 1, 1], by rw [Matrix.det_fin_two_of]; norm_num⟩

/-- The solid torus: for the representation sending the class of the core to the integral matrix with
rows `(2, 1)` and `(1, 1)`, the core knot goes to `-3`. -/
theorem traceForm_annulusCore_coreMatrix :
    traceForm (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
        (((1 : Circle), (0 : ℝ)), (0 : ℝ)) ℤ (windingRep coreMatrix)
        (SkeinModule.mk (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
          ℤ (-1) annulusCore) = -3 := by
  rw [traceForm_annulusCore, coreMatrix, Matrix.trace_fin_two_of]
  norm_num

end SolidTorus

end Published2.SkeinTraceSanity
