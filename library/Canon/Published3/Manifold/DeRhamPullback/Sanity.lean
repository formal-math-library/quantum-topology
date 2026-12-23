/-
Tests for the pull-back homomorphism on differential forms.
-/
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.DifferentialForm.FunctionForm
import Canon.Manifold.DeRhamMap
import Canon.Published3.Manifold.DeRhamPullback

namespace Published3.DeRhamPullbackSanity

open scoped Manifold ContDiff DirectSum
open CategoryTheory Manifold
open DeRhamForms (of)

set_option maxSynthPendingDepth 3

noncomputable section

universe u v

variable {E E' E'' : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H H' H'' : Type*}
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H''] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ E'' H''} {M N P : Type v}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N] [TopologicalSpace P] [ChartedSpace H'' P]
  [IsManifold K ∞ P]

/-- Value: the pull-back of a form of degree `q` is a form of degree `q`. On tangent vectors at `x`
it takes the value of the given form at `f x` on the images of these vectors. -/
theorem of_eq_of (f : C^∞⟮I, M; J, N⟯) {q : ℕ} (η : smoothForms J N q) (θ : smoothForms I M q)
    (h : ∀ x v, θ.1 x v = η.1 (f x) fun i => mfderiv I J f x (v i)) :
    (deRhamPullback f).hom.toAlgHom (of J N q η) = of I M q θ :=
  (DeRhamForms.pullback_of η).trans (congrArg (of I M q)
    (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => (h x v).symm)))

/-- Two morphisms from the de Rham complex are equal if they agree on the forms of each degree. -/
theorem hom_ext {A : CommDGAlgCat ℝ} {φ ψ : deRhamAlgebra I M ⟶ A}
    (h : ∀ q η, φ.hom.toAlgHom (of I M q η) = ψ.hom.toAlgHom (of I M q η)) : φ = ψ :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext
    (DirectSum.algHom_ext' ℝ (fun q => smoothForms I M q) fun q => LinearMap.ext fun η => h q η))

/-- Property: the identity map induces the identity. -/
theorem map_id : deRhamPullback (ContMDiffMap.id : C^∞⟮I, M; I, M⟯) = 𝟙 (deRhamAlgebra I M) :=
  hom_ext fun q η => of_eq_of _ η η fun x v =>
    congrArg (fun ζ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ => ζ x v) (pullback_id η.1).symm

/-- Property: a composite induces the composite in the opposite order. -/
theorem map_comp (g : C^∞⟮J, N; K, P⟯) (f : C^∞⟮I, M; J, N⟯) :
    deRhamPullback (g.comp f) = deRhamPullback g ≫ deRhamPullback f :=
  hom_ext fun q η => (of_eq_of (g.comp f) η ⟨_, (η.2.pullback g.2).pullback f.2⟩ fun x v =>
    congrArg (fun ζ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ => ζ x v)
      (pullback_comp (g.2.mdifferentiable (by simp)) (f.2.mdifferentiable (by simp))
        η.1).symm).trans
    ((DeRhamForms.pullback_of _).symm.trans
      (congrArg (deRhamPullback f).hom.toAlgHom (DeRhamForms.pullback_of η).symm))

/-- Value: the pull-back of a function is its composite with the map. -/
theorem of_function (f : C^∞⟮I, M; J, N⟯) (g : C^∞⟮J, N; 𝓘(ℝ), ℝ⟯) :
    (deRhamPullback f).hom.toAlgHom (of J N 0 ⟨functionForm J g, isSmoothForm_functionForm g.2⟩) =
      of I M 0 ⟨functionForm I (g ∘ f), isSmoothForm_functionForm (g.comp f).2⟩ :=
  of_eq_of f _ _ fun _ _ => rfl

/-- Example: the map `t ↦ t ^ 2` of the line pulls the form `dt` back to `2 t dt`. -/
theorem square (f : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) (hf : ∀ t, f t = t ^ 2)
    (η θ : smoothForms 𝓘(ℝ) ℝ 1) (hη : ∀ t v : ℝ, η.1 t ![v] = v)
    (hθ : ∀ t v : ℝ, θ.1 t ![v] = 2 * t * v) :
    (deRhamPullback f).hom.toAlgHom (of _ _ 1 η) = of _ _ 1 θ := by
  refine of_eq_of f η θ fun t v => ?_
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, v = ![s] := ⟨v 0, funext fun i => by
    rw [Subsingleton.elim i 0]
    rfl⟩
  have h : (fun i => mfderiv 𝓘(ℝ) 𝓘(ℝ) f t ((![s] : Fin 1 → ℝ) i)) = ![2 * t * s] := by
    have hd : fderiv ℝ f t s = 2 * t * s := by
      rw [show ⇑f = fun t => t ^ 2 from funext hf]
      simp [mul_comm]
    rw [mfderiv_eq_fderiv]
    exact funext fun i => by
      rw [Subsingleton.elim i 0]
      exact hd
  exact (hθ t s).trans ((congrArg (η.1 (f t)) h).trans (hη (f t) _)).symm

/-- Non-example: a constant map sends the forms of positive degree to zero. -/
theorem const (p : N) {q : ℕ} (η : smoothForms J N (q + 1)) :
    (deRhamPullback (ContMDiffMap.const p : C^∞⟮I, M; J, N⟯)).hom.toAlgHom (of J N _ η) = 0 := by
  refine (of_eq_of _ η 0 fun x v => ?_).trans (map_zero _)
  refine ((η.1 p).map_coord_zero 0 ?_).symm
  exact congrArg (fun L : E →L[ℝ] E' => L (v 0))
    (mfderiv_const (I := I) (I' := J) (x := x) (c := p))

/-- Example: the projection from a product embeds the forms of the factor. -/
theorem eq_zero_of_fst [Nonempty N] {q : ℕ} (η : smoothForms I M q)
    (h : (deRhamPullback (ContMDiffMap.fst : C^∞⟮I.prod J, M × N; I, M⟯)).hom.toAlgHom
      (of I M q η) = 0) : η = 0 := by
  have h1 := DeRhamForms.of_injective
      ((DeRhamForms.pullback_of η).symm.trans (h.trans (map_zero _).symm))
  refine Subtype.ext (eq_zero_of_pullback_eq_zero Prod.fst_surjective (fun x v => ⟨(v, 0), ?_⟩)
    (congrArg Subtype.val h1))
  exact congrArg (fun L : E × E' →L[ℝ] E => L (v, 0)) mfderiv_fst

set_option backward.inferInstanceAs.wrap false in
/-- Comparison: the pull-back of closed forms induces the map `Manifold.deRhamCohomologyMap` on
cohomology. -/
theorem exists_cohomologyMap_mk (f : C^∞⟮I, M; J, N⟯) {q : ℕ}
    (η : LinearMap.ker (extDerivLinear J N q)) :
    ∃ θ : LinearMap.ker (extDerivLinear I M q),
      (deRhamPullback f).hom.toAlgHom (of J N q η) = of I M q θ ∧
      deRhamCohomologyMap f q (Submodule.Quotient.mk η) = Submodule.Quotient.mk θ :=
  ⟨pullbackClosedForms f q η, DeRhamForms.pullback_of η.1, rfl⟩

end

end Published3.DeRhamPullbackSanity
