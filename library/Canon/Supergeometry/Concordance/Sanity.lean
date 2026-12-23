/-
Tests for concordance of field theories.
-/
import Canon.Lemmas.Supergeometry.Concordance
import Canon.Supergeometry.Concordance
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tests for `EuclideanFieldTheory.IsConcordant`

Concordance is an equivalence relation that isomorphic theories satisfy and that pullbacks keep;
the slices of a theory over the cylinder at any two times are concordant; on the line two
constant theories of degree `0` with different values are not concordant, and in degree `1` the
theory of `dt` is concordant to that of `0` without being isomorphic to it.  Concordant means
cohomologous and the classes are de Rham cohomology; homotopic maps pull a theory back to
concordant ones; the definition by the two half cylinders beyond `±1` gives the same relation.
-/

noncomputable section

open CategoryTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

universe u

namespace Supermanifold.ConcordanceSanity

open EuclideanFieldTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X] {n : ℤ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X] in
/-- The slice at time `t` sends `x` to `(x, t)`. -/
theorem slice_apply (t : ℝ) (x : X) : slice I X t x = (x, t) :=
  rfl

/-- Isomorphic theories are concordant. -/
theorem isConcordant_of_iso {Φ Ψ : EuclideanFieldTheory n I X} (e : Φ ≅ Ψ) :
    IsConcordant Φ Ψ :=
  isConcordant_iff.2 fun q _ => by
    rw [nonempty_iso_iff.1 ⟨e⟩, sub_self]
    exact zero_mem _

/-- Concordance is symmetric and transitive. -/
theorem isConcordant_symm_trans {Φ Ψ Θ : EuclideanFieldTheory n I X} (h : IsConcordant Φ Ψ)
    (h' : IsConcordant Ψ Θ) : IsConcordant Θ Φ :=
  concordance_equivalence.symm (concordance_equivalence.trans h h')

/-- The slices of a theory over the cylinder at any two times are concordant. -/
theorem isConcordant_slices (Θ : EuclideanFieldTheory n (I.prod 𝓘(ℝ)) (X × ℝ)) (a b : ℝ) :
    IsConcordant (Θ.pullback (slice I X a)) (Θ.pullback (slice I X b)) := by
  refine isConcordant_iff.2 fun q _ => ?_
  rw [closedForm_pullback, closedForm_pullback]
  exact Manifold.pullback_slice_sub_mem_exactForms (Θ.closedForm.2.1 q)
    (Θ.closedForm.2.2 q).1 a b

/-- Pullbacks of concordant theories are concordant. -/
theorem isConcordant_pullback {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [J.Boundaryless] {Y : Type u} [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y]
    [T2Space Y] [SecondCountableTopology Y] (g : C^∞⟮J, Y; I, X⟯)
    {Φ Ψ : EuclideanFieldTheory n I X} (h : IsConcordant Φ Ψ) :
    IsConcordant (Φ.pullback g) (Ψ.pullback g) :=
  isConcordant_iff_deRhamClass.2 <| DFinsupp.ext fun q => by
    rw [deRhamClass_pullback, deRhamClass_pullback, isConcordant_iff_deRhamClass.1 h]

/-- Non-example. Two constant theories of degree `0` on the line with different values are not
concordant. -/
theorem exists_not_isConcordant :
    ∃ Φ Ψ : EuclideanFieldTheory 0 𝓘(ℝ) ℝ, ¬ IsConcordant Φ Ψ := by
  let c : ℝ → closedFormsOfParity 𝓘(ℝ) ℝ 0 := fun r => ⟨fun q => match q with
      | 0 => zeroForm (⟨fun _ => r, contMDiff_const⟩ : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯)
      | _ + 1 => 0,
    fun q => match q with
      | 0 => Manifold.isSmoothForm_constOfIsEmpty_const r
      | _ + 1 => zero_mem _,
    fun q => match q with
      | 0 => ⟨Manifold.extDeriv_constOfIsEmpty_const r, fun h => absurd (by simp) h⟩
      | _ + 1 => ⟨map_zero (Manifold.extDerivLinear _ _ _), fun _ => rfl⟩⟩
  obtain ⟨Φ, hΦ⟩ := closedForm_surjective (c 0)
  obtain ⟨Ψ, hΨ⟩ := closedForm_surjective (c 1)
  refine ⟨Φ, Ψ, fun h => ?_⟩
  have h0 := isConcordant_iff.1 h 0 (by simp)
  rw [hΦ, hΨ] at h0
  have h1 := congrArg (fun ξ : (x : ℝ) → TangentSpace 𝓘(ℝ) x [⋀^Fin 0]→L[ℝ] ℝ => ξ 0 ![])
    ((Submodule.mem_bot ℝ).1 h0)
  change (1 : ℝ) - 0 = 0 at h1
  norm_num at h1

/-- Concordance is coarser than isomorphism: on the line the theory of degree `1` of the form
`dt` is concordant to that of the form `0`, and not isomorphic to it. -/
theorem exists_isConcordant_not_iso :
    ∃ Φ Ψ : EuclideanFieldTheory 1 𝓘(ℝ) ℝ, IsConcordant Φ Ψ ∧ ¬ Nonempty (Φ ≅ Ψ) := by
  let t : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ := ⟨fun s => s, contMDiff_id⟩
  have ht : Manifold.IsSmoothForm 𝓘(ℝ) (zeroForm t) :=
    (Manifold.isSmoothForm_constOfIsEmpty_iff _).2 t.contMDiff
  let η : closedFormsOfParity 𝓘(ℝ) ℝ 1 := ⟨fun q => match q with
      | 1 => Manifold.extDeriv 𝓘(ℝ) (zeroForm t)
      | _ => 0,
    fun q => match q with
      | 0 => zero_mem _
      | 1 => ht.extDeriv
      | _ + 2 => zero_mem _,
    fun q => match q with
      | 0 => ⟨map_zero (Manifold.extDerivLinear _ _ _), fun _ => rfl⟩
      | 1 => ⟨Manifold.extDeriv_extDeriv ht, fun h => absurd (by simp) h⟩
      | _ + 2 => ⟨map_zero (Manifold.extDerivLinear _ _ _), fun _ => rfl⟩⟩
  obtain ⟨Φ, hΦ⟩ := closedForm_surjective (n := 1) (0 : closedFormsOfParity 𝓘(ℝ) ℝ 1)
  obtain ⟨Ψ, hΨ⟩ := closedForm_surjective η
  refine ⟨Φ, Ψ, isConcordant_iff.2 fun q hq => ?_, fun h => ?_⟩
  · rw [hΦ, hΨ]
    match q with
    | 0 => simp at hq
    | 1 =>
      refine ⟨⟨zeroForm t, ht⟩, ?_⟩
      exact (sub_zero _).symm
    | q + 2 => exact (sub_zero (0 : (x : ℝ) → TangentSpace 𝓘(ℝ) x [⋀^Fin (q + 2)]→L[ℝ] ℝ)).symm ▸
        zero_mem _
  · have h1 := congrArg
      (fun ξ : closedFormsOfParity 𝓘(ℝ) ℝ 1 => ξ.1 1 0 ![(1 : ℝ)]) (nonempty_iso_iff.1 h)
    rw [hΦ, hΨ] at h1
    have h2 := Manifold.extDeriv_constOfIsEmpty_apply (I := 𝓘(ℝ)) (fun s : ℝ => s) 0
      mdifferentiableAt_id (1 : ℝ)
    have h3 : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => s) 0 (1 : ℝ) = (1 : ℝ) := by
      rw [show (fun s : ℝ => s) = id from rfl, mfderiv_id]
      rfl
    exact zero_ne_one (α := ℝ) (h1.trans (h2.trans h3))

/-- The source's example: theories are concordant exactly when their closed forms differ by exact
forms. -/
theorem isConcordant_iff_exact {Φ Ψ : EuclideanFieldTheory n I X}
    {η ξ : ∀ q : ℕ, (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hη : Φ.HasValue η) (hξ : Ψ.HasValue ξ) :
    IsConcordant Φ Ψ ↔ ∀ q : ℕ, Even ((q : ℤ) - n) → ξ q - η q ∈ Manifold.exactForms I X q := by
  rw [hasValue_inj (OddTangent.universalOddPath I X) hη Φ.hasValue_closedForm,
    hasValue_inj (OddTangent.universalOddPath I X) hξ Ψ.hasValue_closedForm]
  exact isConcordant_iff

/-- The source's example: in degree zero the concordance classes are the even de Rham
cohomology. -/
theorem nonempty_classes_equiv_even :
    Nonempty (Quot (IsConcordant (n := 0) (I := I) (X := X)) ≃
      DirectSum {q : ℕ // Even ((q : ℤ) - 0)} fun q => Manifold.deRhamCohomology I X q) :=
  ⟨classEquiv⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [SecondCountableTopology X] in
/-- Homotopy invariance: the pullbacks along the two ends of a smooth homotopy are concordant. -/
theorem isConcordant_of_homotopy {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {Y : Type u}
    [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y]
    (Φ : EuclideanFieldTheory n I X) (h : C^∞⟮J.prod 𝓘(ℝ), Y × ℝ; I, X⟯) :
    IsConcordant (Φ.pullback (h.comp (slice J Y 0))) (Φ.pullback (h.comp (slice J Y 1))) :=
  ⟨Φ.pullback h, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩

/-- The inclusion of `X × U` in `X × ℝ`. -/
def bandIncl (U : TopologicalSpace.Opens ℝ) :
    C^∞⟮I.prod 𝓘(ℝ), X × U; I.prod 𝓘(ℝ), X × ℝ⟯ :=
  ⟨fun p => (p.1, p.2.1), contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)⟩

/-- The projection of `X × U` to `X`. -/
def bandProj (U : TopologicalSpace.Opens ℝ) : C^∞⟮I.prod 𝓘(ℝ), X × U; I, X⟯ :=
  ⟨Prod.fst, contMDiff_fst⟩

/-- The times before `-1`. -/
def earlyTimes : TopologicalSpace.Opens ℝ := ⟨Set.Iio (-1), isOpen_Iio⟩

/-- The times after `1`. -/
def lateTimes : TopologicalSpace.Opens ℝ := ⟨Set.Ioi 1, isOpen_Ioi⟩

/-- The survey's definition: some theory over the cylinder restricts on the two half cylinders
beyond `±1` to the pullbacks of the two theories along the projections.  It is the same
relation. -/
theorem isConcordant_iff_halfCylinders {Φ Ψ : EuclideanFieldTheory n I X} :
    IsConcordant Φ Ψ ↔ ∃ Θ : EuclideanFieldTheory n (I.prod 𝓘(ℝ)) (X × ℝ),
      Nonempty (Θ.pullback (bandIncl earlyTimes) ≅ Φ.pullback (bandProj earlyTimes)) ∧
        Nonempty (Θ.pullback (bandIncl lateTimes) ≅ Ψ.pullback (bandProj lateTimes)) := by
  constructor
  · rintro ⟨Θ, ⟨e₀⟩, ⟨e₁⟩⟩
    have hτ : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition ((t + 1) / 2) :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)
    let r : C^∞⟮I.prod 𝓘(ℝ), X × ℝ; I.prod 𝓘(ℝ), X × ℝ⟯ :=
      ⟨fun p => (p.1, Real.smoothTransition ((p.2 + 1) / 2)),
        contMDiff_fst.prodMk (hτ.contMDiff.comp contMDiff_snd)⟩
    have h₀ : r.comp (bandIncl earlyTimes) = (slice I X 0).comp (bandProj earlyTimes) :=
      ContMDiffMap.ext fun p => by
        show (p.1, Real.smoothTransition ((p.2.1 + 1) / 2)) = (p.1, (0 : ℝ))
        rw [Real.smoothTransition.zero_of_nonpos]
        have := Set.mem_Iio.1 p.2.2
        linarith
    have h₁ : r.comp (bandIncl lateTimes) = (slice I X 1).comp (bandProj lateTimes) :=
      ContMDiffMap.ext fun p => by
        show (p.1, Real.smoothTransition ((p.2.1 + 1) / 2)) = (p.1, (1 : ℝ))
        rw [Real.smoothTransition.one_of_one_le]
        have := Set.mem_Ioi.1 p.2.2
        linarith
    exact ⟨Θ.pullback r,
      ⟨eqToIso (congrArg Θ.pullback h₀) ≪≫ (pullbackFunctor (bandProj earlyTimes)).mapIso e₀⟩,
      ⟨eqToIso (congrArg Θ.pullback h₁) ≪≫ (pullbackFunctor (bandProj lateTimes)).mapIso e₁⟩⟩
  · rintro ⟨Θ, ⟨e₀⟩, ⟨e₁⟩⟩
    let j₀ : C^∞⟮I, X; I.prod 𝓘(ℝ), X × earlyTimes⟯ :=
      ⟨fun x => (x, ⟨-2, by show (-2 : ℝ) < -1; norm_num⟩), contMDiff_id.prodMk contMDiff_const⟩
    let j₁ : C^∞⟮I, X; I.prod 𝓘(ℝ), X × lateTimes⟯ :=
      ⟨fun x => (x, ⟨2, by show (1 : ℝ) < 2; norm_num⟩), contMDiff_id.prodMk contMDiff_const⟩
    have f₀ : Θ.pullback (slice I X (-2)) ≅ Φ := (pullbackFunctor j₀).mapIso e₀
    have f₁ : Θ.pullback (slice I X 2) ≅ Ψ := (pullbackFunctor j₁).mapIso e₁
    exact concordance_equivalence.trans (isConcordant_of_iso f₀.symm)
      (concordance_equivalence.trans (isConcordant_slices Θ (-2) 2) (isConcordant_of_iso f₁))

end Supermanifold.ConcordanceSanity

end
