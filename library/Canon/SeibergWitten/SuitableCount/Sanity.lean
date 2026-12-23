/-
Tests for the Seiberg-Witten count of a suitable perturbation.
-/
import Canon.SeibergWitten.SuitableCount
import Canon.SeibergWitten.Count.Sanity
import Canon.Lemmas.SeibergWitten.TorusMonopolePerturbation

/-!
# Tests for the Seiberg-Witten count of a suitable perturbation

General facts, for every three-manifold without boundary with a frame:

* the equations behind `SeibergWitten.IsSuitableCount` have the form of the source: a
  configuration is a solution exactly when `D_A ψ = 0` and `∗F_A = (1/2) q(ψ) + i ∗η` almost
  everywhere, and the count is the sum of the signs over a finite set of solutions of these
  equations, all irreducible and non-degenerate, with exactly one in each gauge equivalence
  class of solutions;
* a count of `η` is a count of the monopoles of the form `-η` in the sense of the library
  (`SeibergWitten.IsMonopoleCount`), and on a non-empty closed Hausdorff manifold the relation
  for `η` is suitability and the count of monopoles (`SeibergWitten.IsSuitable`,
  `SeibergWitten.IsMonopoleCount`) of the form `-η`: that `-η` lies off the wall need not be
  asked, a solution with vanishing spinor not being irreducible;
* a perturbation with a count is a closed two-form of class `L²_k`; the count is unique; there
  is a count only for a smooth vector field without zeros, and the relation is the same for a
  positive smooth multiple of the field: the field enters through its direction;
* on a compact manifold, if the equations have no solution at all the count of a closed form of
  class `L²_k` is `0`;
* on a manifold which is not compact, outside the domain of the source, no perturbation has a
  count, and on a compact one the relation is the one without the clause of compactness;
* on a compact Hausdorff manifold a two-form with smooth components in the frame has a count for
  one Sobolev index exactly when it is closed in the classical sense and has this count for any
  other index: for the smooth forms of the source the index plays no role;
* the zero form has no count for the spin-c structure of a field of the frame: the base gauge
  field is a solution with vanishing spinor, so the zero form is not suitable;
* on a compact Hausdorff manifold the relation is the same for two frames which are orthonormal
  for one metric and define one orientation.

On the flat three-torus, with the spin-c structure of the third coordinate field:

* the constant spinor `1` with the base gauge field solves the equations for the form
  `-(1 / 4) • θ⁰ ∧ θ¹`, and does not solve them for `(1 / 4) • θ⁰ ∧ θ¹`: this fixes the sign of
  the perturbation;
* the form `-(1 / 4) • θ⁰ ∧ θ¹` is suitable, and its count is `1` and only `1`;
* a perturbation has exactly one count if `-η` is suitable, and none otherwise;
* a form with a component which is not square integrable has no solutions at all, but it is not
  a closed two-form of class `L²_k` and has no count.

On flat space, which is not compact, no form has a count; a form with constant components, not
all zero, has no solutions at all there and is not a closed two-form of class `L²_k`.
-/

namespace SeibergWitten

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {k : ℕ}
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {n : ℤ}

/-- The configuration `c = (ψ, A)` satisfies the perturbed Seiberg-Witten equations in the form
of the source, `D_A ψ = 0` and `∗F_A = (1/2) q(ψ) + i ∗η`, almost everywhere; the second equation
is written in its three components in the frame, divided by `i`. -/
def SolvesStandardForm (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (c : Configuration he) : Prop :=
  ∀ᵐ x ∂frameVolume e,
    dirac he u x (c.1 x).1.2 (c.1 x).1.1 (fun i => ((c.1 x).2 i).1) = 0 ∧
    ∀ k, curvature he u x (c.1 x).1.2 (fun i => ((c.1 x).2 i).2) (k + 1) (k + 2) =
      (1 / 2) * (quadratic (direction he u x) (c.1 x).1.1 (Pi.single k 1)).im
        + η x ![e (k + 1) x, e (k + 2) x]

/-- **The equations in the form of the source.**  The solutions of the equations perturbed by
`η` are the configurations with `D_A ψ = 0`, `∗F_A = (1/2) q(ψ) + i ∗η` almost everywhere. -/
theorem isStandardSolution_iff_solvesStandardForm (c : Configuration he) :
    IsStandardSolution he u η c ↔ SolvesStandardForm he u η c := by
  unfold IsStandardSolution
  rw [isMonopole_iff]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun x => and_congr Iff.rfl
    (forall_congr' fun k => ?_))
  have hneg : (-η) x ![e (k + 1) x, e (k + 2) x] = -(η x ![e (k + 1) x, e (k + 2) x]) := rfl
  rw [hneg]
  constructor <;> intro h <;> linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] in
/-- Minus one times a two-form is its negative. -/
theorem neg_one_smul_twoForm (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (-1 : ℝ) • η = -η :=
  funext fun x => neg_one_smul ℝ (η x)

/-- **The count is a sum of signs over the solutions of the equations of the source.**  If `n` is
the count of the suitable perturbation `η`, there is a finite set of configurations with
`D_A ψ = 0`, `∗F_A = (1/2) q(ψ) + i ∗η`, all irreducible and non-degenerate, which contains
exactly one configuration gauge equivalent to any given configuration with these equations, and
`n` is the sum of the signs `ε (ψ, A)` over this set. -/
theorem IsSuitableCount.exists_representatives (h : IsSuitableCount he u k η n) :
    ∃ R : Finset (Configuration he),
      (∀ r ∈ R, SolvesStandardForm he u η r ∧ IsIrreducible he u r ∧
        IsNondegenerate he u (-η) r) ∧
      (∀ c : Configuration he, SolvesStandardForm he u η c →
        ∃! r, r ∈ R ∧ GaugeEquivalent he u c r) ∧
      n = ∑ r ∈ R, monopoleSign he u r := by
  obtain ⟨-, -, -, ⟨R, hR⟩, hall, hsum⟩ := h
  exact ⟨R, fun r hr => ⟨(isStandardSolution_iff_solvesStandardForm r).1 (hR.1 r hr),
      hall r (hR.1 r hr)⟩,
    fun c hc => hR.2 c ((isStandardSolution_iff_solvesStandardForm c).2 hc), hsum R hR⟩

/-- **Link with the count of the library.**  A count of the suitable perturbation `η` is a count
of the monopoles of the form `-η`, in the convention `∗(F_A + i η') = (1/2) q(ψ)` of
`SeibergWitten.IsMonopole`. -/
theorem IsSuitableCount.isMonopoleCount (h : IsSuitableCount he u k η n) :
    IsMonopoleCount he u (-η) n :=
  ⟨h.2.1, h.2.2.2.1, fun R h1 h2 => h.2.2.2.2.2 R ⟨h1, h2⟩⟩

/-- A perturbation with a count is a closed two-form of class `L²_k`. -/
theorem IsSuitableCount.mem_closedTwoForms (h : IsSuitableCount he u k η n) :
    η ∈ closedTwoForms he k :=
  h.2.2.1

/-- **The manifold of a count is closed.**  A perturbation has a count only on a compact
manifold; the manifolds here have no boundary. -/
theorem IsSuitableCount.compactSpace (h : IsSuitableCount he u k η n) : CompactSpace M :=
  h.1

/-- **Manifolds which are not compact**, outside the domain of the source: there no perturbation
has a count. -/
theorem not_isSuitableCount_of_not_compactSpace (hM : ¬ CompactSpace M) :
    ¬ IsSuitableCount he u k η n :=
  fun h => hM h.1

/-- **On a closed manifold** the relation is the one of the source, without the clause of
compactness: the field is smooth without zeros, `η` is a closed two-form of class `L²_k`, the
moduli space is finite, its points are irreducible and non-degenerate, and `n` is the sum of the
signs over every list of its points. -/
theorem isSuitableCount_iff_of_compactSpace [CompactSpace M] :
    IsSuitableCount he u k η n ↔
      (ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) ∧
        η ∈ closedTwoForms he k ∧
        (∃ R : Finset (Configuration he), IsModuliList he u η R) ∧
        (∀ c : Configuration he, SolvesStandardForm he u η c →
          IsIrreducible he u c ∧ IsNondegenerate he u (-η) c) ∧
        ∀ R : Finset (Configuration he), IsModuliList he u η R →
          n = ∑ r ∈ R, monopoleSign he u r := by
  constructor
  · rintro ⟨-, hu, hη, hR, hall, hsum⟩
    exact ⟨hu, hη, hR,
      fun c hc => hall c ((isStandardSolution_iff_solvesStandardForm c).2 hc), hsum⟩
  · rintro ⟨hu, hη, hR, hall, hsum⟩
    exact ⟨inferInstance, hu, hη, hR,
      fun c hc => hall c ((isStandardSolution_iff_solvesStandardForm c).1 hc), hsum⟩

/-- **Every solution is irreducible and non-degenerate.**  For a perturbation with a count, a
configuration with `D_A ψ = 0`, `∗F_A = (1/2) q(ψ) + i ∗η` is irreducible and its rolled-up
operator is invertible. -/
theorem IsSuitableCount.isIrreducible_and_isNondegenerate (h : IsSuitableCount he u k η n)
    {c : Configuration he} (hc : SolvesStandardForm he u η c) :
    IsIrreducible he u c ∧ IsNondegenerate he u (-η) c :=
  h.2.2.2.2.1 c ((isStandardSolution_iff_solvesStandardForm c).2 hc)

/-- **Link with the notions of the library.**  On a non-empty closed Hausdorff manifold the
relation for `η` is suitability and the count of monopoles of the form `-η`.  The clause of
`SeibergWitten.IsSuitable` that `-η` lies off the wall, that is, that no gauge field has
`F_A = i η`, holds by itself: such a gauge field with the zero spinor would be a solution which
is not irreducible. -/
theorem isSuitableCount_iff_isSuitable_and_isMonopoleCount [T2Space M] [Nonempty M]
    [CompactSpace M] :
    IsSuitableCount he u k η n ↔ IsSuitable he u k (-η) ∧ IsMonopoleCount he u (-η) n := by
  constructor
  · intro h
    have hmc := h.isMonopoleCount
    obtain ⟨-, hu, hη, ⟨R, hR⟩, hall, -⟩ := h
    have hcl : -η ∈ closedTwoForms he k := by
      have h1 := smul_mem_closedTwoForms (-1) hη
      rwa [neg_one_smul_twoForm] at h1
    refine ⟨⟨(mem_restrictedPerturbations_iff_forall_isMonopole hcl).2 fun c hc h0 => ?_, hall,
      ⟨R, fun c hc => ?_⟩, hu⟩, hmc⟩
    · exact not_isIrreducible_of_ae_eq_zero_of_compactSpace he u c h0 (hall c hc).1
    · obtain ⟨r, ⟨hr, hcr⟩, -⟩ := hR.2 c hc
      exact ⟨r, hr, hcr⟩
  · rintro ⟨⟨hres, hall, -, hu⟩, -, hex, hsum⟩
    have hη : η ∈ closedTwoForms he k := by
      have h1 := smul_mem_closedTwoForms (-1) hres.1
      rwa [neg_one_smul_twoForm, neg_neg] at h1
    exact ⟨inferInstance, hu, hη, hex, hall, fun R hR => hsum R hR.1 hR.2⟩

/-- In terms of the perturbation of `SeibergWitten.IsMonopole`: on a non-empty closed Hausdorff
manifold the count of a suitable perturbation `η'` in that convention is the count of `-η'`
here. -/
theorem isSuitableCount_neg_iff [T2Space M] [Nonempty M] [CompactSpace M] :
    IsSuitableCount he u k (-η) n ↔ IsSuitable he u k η ∧ IsMonopoleCount he u η n := by
  rw [isSuitableCount_iff_isSuitable_and_isMonopoleCount, neg_neg]

/-- For a perturbation with a count on a non-empty Hausdorff manifold the form `-η` lies off the
wall: there is no gauge field with `F_A = i η`, which would be a solution with vanishing
spinor. -/
theorem IsSuitableCount.neg_mem_restrictedPerturbations [T2Space M] [Nonempty M]
    (h : IsSuitableCount he u k η n) : -η ∈ restrictedPerturbations he u k :=
  haveI := h.compactSpace
  (isSuitableCount_iff_isSuitable_and_isMonopoleCount.1 h).1.1

/-- **The count is unique.**  A suitable perturbation has at most one count. -/
theorem IsSuitableCount.unique {n' : ℤ} (h : IsSuitableCount he u k η n)
    (h' : IsSuitableCount he u k η n') : n = n' := by
  obtain ⟨R, hR⟩ := h.2.2.2.1
  exact (h.2.2.2.2.2 R hR).trans (h'.2.2.2.2.2 R hR).symm

/-- A count of class `L²_{k+1}` is a count of class `L²_k`. -/
theorem IsSuitableCount.of_succ (h : IsSuitableCount he u (k + 1) η n) :
    IsSuitableCount he u k η n :=
  ⟨h.1, h.2.1, closedTwoForms_succ_subset he k h.2.2.1, h.2.2.2⟩

/-- **The spin-c structure of a count.**  A perturbation is suitable with a count only for a
vector field which is smooth and has no zeros. -/
theorem IsSuitableCount.contMDiff_and_ne_zero (h : IsSuitableCount he u k η n) :
    ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0 :=
  h.2.1

/-- For a vector field with a zero no perturbation has a count. -/
theorem not_isSuitableCount_of_eq_zero {x : M} (hx : u x = 0) : ¬ IsSuitableCount he u k η n :=
  fun h => h.2.1.2 x hx

/-- **The field enters through its direction.**  The relation is the same for a positive smooth
multiple of the vector field: the equations, the gauge action, the operators `T_(ψ,A)` and the
signs are those of the unit field `u / |u|`, the field which describes the spin-c structure. -/
theorem isSuitableCount_smul_iff {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf0 : ∀ x, 0 < f x) :
    IsSuitableCount he (fun x => f x • u x) k η n ↔ IsSuitableCount he u k η n := by
  have hdir : direction he (fun x => f x • u x) = direction he u :=
    funext fun x => direction_smul he u f x (hf0 x)
  have key : ∀ (v : (x : M) → TangentSpace I x) (d : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ d →
      (∀ x, 0 < d x) →
      (ContMDiff I I.tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M)) ∧ ∀ x, v x ≠ 0) →
      (ContMDiff I I.tangent ∞ (fun x => (⟨x, d x • v x⟩ : TangentBundle I M)) ∧
        ∀ x, d x • v x ≠ 0) :=
    fun v d hd hd0 h => ⟨hd.smul_section h.1, fun x => smul_ne_zero (hd0 x).ne' (h.2 x)⟩
  have hs : (ContMDiff I I.tangent ∞ (fun x => (⟨x, f x • u x⟩ : TangentBundle I M)) ∧
      ∀ x, f x • u x ≠ 0) =
      (ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) := by
    refine propext ⟨fun h => ?_, key u f hf hf0⟩
    have h' := key _ (fun x => (f x)⁻¹) (hf.inv₀ fun x => (hf0 x).ne')
      (fun x => inv_pos.2 (hf0 x)) h
    have hu : ∀ x, (f x)⁻¹ • f x • u x = u x := fun x => by
      rw [smul_smul, inv_mul_cancel₀ (hf0 x).ne', one_smul]
    simpa only [hu] using h'
  have hD : spinorDeriv he (fun x => f x • u x) = spinorDeriv he u := by
    unfold spinorDeriv
    simp only [hdir]
  have hdirac : dirac he (fun x => f x • u x) = dirac he u := by
    unfold dirac
    simp only [hD]
  have hcurv : curvature he (fun x => f x • u x) = curvature he u := by
    unfold curvature
    simp only [hdir]
  have hsw : seibergWittenAt he (fun x => f x • u x) = seibergWittenAt he u := by
    unfold seibergWittenAt
    simp only [hdir, hdirac, hcurv]
  have hmono : IsMonopole he (fun x => f x • u x) = IsMonopole he u := by
    unfold IsMonopole
    simp only [hsw]
  have himage : IsGaugeImage he (fun x => f x • u x) = IsGaugeImage he u := by
    unfold IsGaugeImage
    simp only [hdir]
  have hcarries : GaugeCarries he (fun x => f x • u x) = GaugeCarries he u := by
    unfold GaugeCarries
    simp only [hs, himage]
  have hequiv : GaugeEquivalent he (fun x => f x • u x) = GaugeEquivalent he u := by
    unfold GaugeEquivalent
    simp only [hcarries]
  have hirr : IsIrreducible he (fun x => f x • u x) = IsIrreducible he u := by
    unfold IsIrreducible
    simp only [hs, hcarries]
  have hlinS : linearizationSpinor he (fun x => f x • u x) = linearizationSpinor he u := by
    unfold linearizationSpinor
    simp only [hdir, hdirac]
  have hlinF : linearizationForm he (fun x => f x • u x) = linearizationForm he u := by
    unfold linearizationForm
    simp only [hdir]
  have hlinf : linearizationFunction he (fun x => f x • u x) = linearizationFunction he u := by
    unfold linearizationFunction
    simp only [hdir]
  have hsymb : linearizationSymbol he (fun x => f x • u x) = linearizationSymbol he u := by
    unfold linearizationSymbol
    simp only [hlinS, hlinF, hlinf]
  have hat : linearizationAt he (fun x => f x • u x) = linearizationAt he u := by
    unfold linearizationAt
    simp only [hsymb]
  have hlin : linearization he (fun x => f x • u x) = linearization he u := by
    unfold linearization
    simp only [hat]
  have hop : linearizationOperator he (fun x => f x • u x) = linearizationOperator he u := by
    unfold linearizationOperator
    simp only [hlin]
  have hnd : IsNondegenerate he (fun x => f x • u x) = IsNondegenerate he u := by
    unfold IsNondegenerate
    simp only [hmono, hirr, hlin]
  have hpath : linearizationPath he (fun x => f x • u x) = linearizationPath he u := by
    unfold linearizationPath
    simp only [hop]
  have hsign : monopoleSign he (fun x => f x • u x) = monopoleSign he u := by
    funext c
    have hP : (CompactSpace M ∧
        (ContMDiff I I.tangent ∞ (fun x => (⟨x, f x • u x⟩ : TangentBundle I M)) ∧
          ∀ x, f x • u x ≠ 0) ∧
        ∃ n : ℤ, SpectralFlow.IsSpectralFlow (linearizationPath he (fun x => f x • u x) c) 0 1 n ∧
          Even n) ↔
        (CompactSpace M ∧ (ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧
          ∀ x, u x ≠ 0) ∧
        ∃ n : ℤ, SpectralFlow.IsSpectralFlow (linearizationPath he u c) 0 1 n ∧ Even n) := by
      rw [hs, hpath]
    unfold monopoleSign
    beta_reduce
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hP.1 h1) h2
    · exact absurd (hP.2 h2) h1
    · rfl
  have hsol : IsStandardSolution he (fun x => f x • u x) = IsStandardSolution he u := by
    unfold IsStandardSolution
    simp only [hmono]
  have hlist : IsModuliList he (fun x => f x • u x) = IsModuliList he u := by
    unfold IsModuliList
    simp only [hequiv, hsol]
  unfold IsSuitableCount
  simp only [hs, hirr, hnd, hsign, hsol, hlist]

/-- **No solutions.**  On a compact manifold, if the equations for `η` have no solution at all,
for the spin-c structure of a smooth vector field without zeros, then `η` is suitable with a
count exactly when it is a closed two-form of class `L²_k`, and the count is `0`, the empty
sum. -/
theorem isSuitableCount_iff_of_forall_not_solvesStandardForm [CompactSpace M]
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (h : ∀ c : Configuration he, ¬ SolvesStandardForm he u η c) :
    IsSuitableCount he u k η n ↔ η ∈ closedTwoForms he k ∧ n = 0 := by
  have h' : ∀ c : Configuration he, ¬ IsStandardSolution he u η c := fun c hc =>
    h c ((isStandardSolution_iff_solvesStandardForm c).1 hc)
  have hempty : IsModuliList he u η (∅ : Finset (Configuration he)) :=
    ⟨fun r hr => absurd hr (Finset.notMem_empty r), fun c hc => absurd hc (h' c)⟩
  constructor
  · intro hs
    refine ⟨hs.2.2.1, ?_⟩
    have h1 := hs.2.2.2.2.2 ∅ hempty
    rwa [Finset.sum_empty] at h1
  · rintro ⟨hη, rfl⟩
    refine ⟨inferInstance, ⟨hu, hu0⟩, hη, ⟨∅, hempty⟩, fun c hc => absurd hc (h' c),
      fun R hR => ?_⟩
    have hR0 : R = ∅ := Finset.eq_empty_of_forall_notMem fun r hr => h' r (hR.1 r hr)
    rw [hR0, Finset.sum_empty]

/-- **Smooth forms, the forms of the source.**  On a compact Hausdorff manifold without boundary
let `η` be the two-form with smooth components `c` in the frame.  It has the count `n` for the
Sobolev index `k` exactly when it is closed in the classical sense, the function
`∑ i, (e i (c i) + (div e i) * c i)`, the value of `d η` on the frame, being zero everywhere,
and it has the count `n` for any other index `k'`: for smooth forms the index plays no role. -/
theorem isSuitableCount_frameTwoForm_iff_of_contMDiff [T2Space M] [CompactSpace M]
    {c : M → Fin 3 → ℝ} (hc : ∀ i, ContMDiff I 𝓘(ℝ) ∞ fun x => c x i) (k k' : ℕ) :
    IsSuitableCount he u k (frameTwoForm he c) n ↔
      (∀ x, ∑ i, (frameDeriv e i (fun y => c y i) x + frameDivergence he i x * c x i) = 0) ∧
        IsSuitableCount he u k' (frameTwoForm he c) n := by
  have hk := fun m : ℕ => frameTwoForm_mem_closedTwoForms_iff_of_contMDiff he m hc
  constructor
  · intro h
    exact ⟨(hk k).1 h.2.2.1, h.1, h.2.1, (hk k').2 ((hk k).1 h.2.2.1), h.2.2.2⟩
  · rintro ⟨hcl, h⟩
    exact ⟨h.1, h.2.1, (hk k).2 hcl, h.2.2.2⟩

/-- **Something that is not suitable.**  On a non-empty Hausdorff manifold the zero form has no
count for the spin-c structure of a field of the frame: the base gauge field with the zero
spinor solves the equations, and it is not irreducible. -/
theorem not_isSuitableCount_zero_frame [T2Space M] [Nonempty M]
    (he : IsLocalFrameOn I E ∞ e univ) (j : Fin 3) (k : ℕ) (n : ℤ) :
    ¬ IsSuitableCount he (e j) k (0 : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) n := by
  intro h
  have := h.compactSpace
  have h1 := (isSuitableCount_iff_isSuitable_and_isMonopoleCount.1 h).1
  rw [neg_zero] at h1
  exact not_isSuitable_zero_frame he j k h1

/-- **The count does not depend on the orthonormal frame.**  Let `e` and
`e' i = ∑ j, A i j • e j` be smooth frames of a non-empty compact Hausdorff three-manifold
without boundary, with `A` a map into the rotation group: two frames which are orthonormal for
one metric and define one orientation.  For every smooth vector field `u` without zeros, `n` is
the count of the suitable perturbation `η` for `e` if and only if it is so for `e'`. -/
theorem isSuitableCount_iff_of_frames_of_specialOrthogonalGroup [T2Space M] [CompactSpace M]
    [Nonempty M] {e' : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    {A : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ x, A x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hAe : ∀ i x, e' i x = ∑ j, A x i j • e j x)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (k : ℕ)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (n : ℤ) :
    IsSuitableCount he u k η n ↔ IsSuitableCount he' u k η n := by
  rw [isSuitableCount_iff_isSuitable_and_isMonopoleCount,
    isSuitableCount_iff_isSuitable_and_isMonopoleCount]
  exact and_congr (isSuitable_iff_of_frames_of_specialOrthogonalGroup he he' hA hAe hu hu0 k (-η))
    (isMonopoleCount_iff_of_frames_of_specialOrthogonalGroup he he' hA hAe hu hu0 (-η) n)

end General

section FlatSpace

/-- **No solutions.**  On flat space, of infinite volume, the equations for a form with constant
components in the frame of the coordinate fields, not all zero, have no solution of class
`L²_1` at all. -/
theorem not_solvesStandardForm_frameTwoForm_const_stdFrame (j : Fin 3) (c₀ : Fin 3 → ℝ)
    (hc₀ : c₀ ≠ 0) (c : Configuration isLocalFrameOn_stdFrame) :
    ¬ SolvesStandardForm isLocalFrameOn_stdFrame (stdFrame j)
      (frameTwoForm isLocalFrameOn_stdFrame fun _ => c₀) c := by
  have hneg : -frameTwoForm isLocalFrameOn_stdFrame (fun _ : Fin 3 → ℝ => c₀) =
      frameTwoForm isLocalFrameOn_stdFrame fun _ => -c₀ := by
    rw [← neg_one_smul_twoForm, ← frameTwoForm_smul]
    simp
  intro hc
  rw [← isStandardSolution_iff_solvesStandardForm] at hc
  unfold IsStandardSolution at hc
  rw [hneg] at hc
  exact not_isMonopole_frameTwoForm_const_stdFrame j (-c₀) (neg_ne_zero.2 hc₀) c hc

/-- **Flat space, which is not compact: no form has a count**, for any vector field and any
Sobolev index. -/
theorem not_isSuitableCount_stdFrame (u : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x)
    (k : ℕ) (η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ) (n : ℤ) :
    ¬ IsSuitableCount isLocalFrameOn_stdFrame u k η n :=
  not_isSuitableCount_of_not_compactSpace
    (not_compactSpace_iff.2 (inferInstance : NoncompactSpace (Fin 3 → ℝ)))

/-- **Not suitable, although there are no solutions.**  On flat space a form with constant
components in the frame of the coordinate fields, not all zero, has no count for a second
reason: the moduli space is empty, but the form is not a closed two-form of class `L²_k`. -/
theorem not_isSuitableCount_frameTwoForm_const_stdFrame (j : Fin 3) (c₀ : Fin 3 → ℝ)
    (hc₀ : c₀ ≠ 0) (k : ℕ) (n : ℤ) :
    ¬ IsSuitableCount isLocalFrameOn_stdFrame (stdFrame j) k
      (frameTwoForm isLocalFrameOn_stdFrame fun _ => c₀) n :=
  fun h => frameTwoForm_const_notMem_closedTwoForms_stdFrame c₀ hc₀ k h.mem_closedTwoForms

end FlatSpace

section Torus

open Manifold.FlatTorus

/-- On the flat three-torus, minus the form with constant components `c₀` is the form with
components `-c₀`. -/
theorem neg_frameTwoForm_const_torusFrame
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (c₀ : Fin 3 → ℝ) :
    -frameTwoForm he (fun _ : FlatTorus 3 => c₀) = frameTwoForm he fun _ => -c₀ := by
  rw [← neg_one_smul_twoForm, ← frameTwoForm_smul]
  simp

/-- **The sign of the perturbation.**  On the flat three-torus with the spin-c structure of the
third coordinate field, a configuration with the constant spinor `1` and the base gauge field
satisfies the equations `D_A ψ = 0`, `∗F_A = (1/2) q(ψ) + i ∗η` for the form
`η = -(1 / 4) • θ⁰ ∧ θ¹`, and does not satisfy them for `η = (1 / 4) • θ⁰ ∧ θ¹`: the curvature
vanishes and `(1/2) q(ψ) = (i / 4) θ²`. -/
theorem solvesStandardForm_frameTwoForm_torusFrame_one
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    {c : Configuration he} (hc : ∀ᵐ q ∂haar 3, (c.1 q).1 = (1, 0)) :
    SolvesStandardForm he (torusFrame 2) (frameTwoForm he fun _ => ![0, 0, -(1 / 4)]) c ∧
      ¬ SolvesStandardForm he (torusFrame 2) (frameTwoForm he fun _ => ![0, 0, 1 / 4]) c := by
  have hne : (ae (haar 3)).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero _)
  constructor
  · rw [← isStandardSolution_iff_solvesStandardForm]
    unfold IsStandardSolution
    rw [neg_frameTwoForm_const_torusFrame, isMonopole_torusFrame_const_iff _ hc]
    refine ⟨clifford_zero_left _, ae_of_all _ fun q k => ?_⟩
    rw [frameTwoForm_apply_succ]
    fin_cases k <;> simp [imQ_imI, imQ_imJ, imQ_imK]
  · rw [← isStandardSolution_iff_solvesStandardForm]
    unfold IsStandardSolution
    rw [neg_frameTwoForm_const_torusFrame, isMonopole_torusFrame_const_iff _ hc]
    rintro ⟨-, h⟩
    obtain ⟨q, hq⟩ := h.exists
    have h2 := hq 2
    rw [frameTwoForm_apply_succ] at h2
    simp [imQ_imI, imQ_imJ, imQ_imK] at h2
    norm_num at h2

/-- **A suitable perturbation and its count.**  On the flat three-torus with the spin-c structure
of the third coordinate field, the form `-(1 / 4) • θ⁰ ∧ θ¹` is a suitable perturbation of
every Sobolev class, and its Seiberg-Witten count is `1` and only `1`: the moduli space is the
single point of the constant spinor `1` with the base gauge field, whose sign is `+1`. -/
theorem isSuitableCount_frameTwoForm_torusFrame_iff
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (k : ℕ) (n : ℤ) :
    IsSuitableCount he (torusFrame 2) k (frameTwoForm he fun _ => ![0, 0, -(1 / 4)]) n ↔
      n = 1 := by
  have h0 : (-![0, 0, -(1 / 4)] : Fin 3 → ℝ) = ![0, 0, 1 / 4] := by
    ext i
    fin_cases i <;> simp
  rw [isSuitableCount_iff_isSuitable_and_isMonopoleCount, neg_frameTwoForm_const_torusFrame, h0]
  obtain ⟨h1, h2⟩ := isSuitable_and_isMonopoleCount_iff_frameTwoForm_torusFrame he k
  exact ⟨fun h => (h2 n).1 h.2, fun h => ⟨h1, (h2 n).2 h⟩⟩

/-- **No solutions and no count on a closed manifold.**  On the flat three-torus let `c` be the
components in the coordinate frame of a two-form, one of them not square integrable.  For the
spin-c structure of the third coordinate field the equations perturbed by this form have no
solution of class `L²_1` at all: a solution forces the components to be square integrable. -/
theorem not_solvesStandardForm_frameTwoForm_torusFrame_of_not_memLp
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    {c : FlatTorus 3 → Fin 3 → ℝ} (hc : ¬ ∀ i, MemLp (fun q => c q i) 2 (haar 3))
    (cfg : Configuration he) :
    ¬ SolvesStandardForm he (torusFrame 2) (frameTwoForm he c) cfg := by
  intro hcfg
  rw [← isStandardSolution_iff_solvesStandardForm] at hcfg
  unfold IsStandardSolution at hcfg
  refine hc fun i => ?_
  have h := (IsMonopole.memLp_perturbation_torusFrame hcfg i).neg
  have h2 : (-fun q => (-frameTwoForm he c) q ![torusFrame (i + 1) q, torusFrame (i + 2) q]) =
      fun q => c q i := by
    funext q
    change -(-(frameTwoForm he c q ![torusFrame (i + 1) q, torusFrame (i + 2) q])) = c q i
    rw [neg_neg, frameTwoForm_apply_succ]
  rwa [h2] at h

/-- **Not suitable, although the manifold is closed and there are no solutions.**  On the flat
three-torus a two-form with a component in the coordinate frame which is not square integrable
has no count, for any Sobolev index: its moduli space is empty, but it is not a closed two-form
of class `L²_k`. -/
theorem not_isSuitableCount_frameTwoForm_torusFrame_of_not_memLp
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    {c : FlatTorus 3 → Fin 3 → ℝ} (hc : ¬ ∀ i, MemLp (fun q => c q i) 2 (haar 3))
    (k : ℕ) (n : ℤ) :
    ¬ IsSuitableCount he (torusFrame 2) k (frameTwoForm he c) n :=
  fun h => hc fun i =>
    (((frameTwoForm_mem_closedTwoForms_torusFrame_iff he k c).1 h.mem_closedTwoForms).1 i).1

/-- The zero form is not suitable on the flat three-torus for the spin-c structure of a
coordinate field, and no integer is its count. -/
theorem not_isSuitableCount_zero_torusFrame
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (j : Fin 3) (k : ℕ) (n : ℤ) :
    ¬ IsSuitableCount he (torusFrame j) k 0 n :=
  not_isSuitableCount_zero_frame he j k n

/-- **Exactly one count.**  On the flat three-torus with the spin-c structure of the third
coordinate field, a perturbation `η` has exactly one count when `-η` is suitable, and no count
otherwise. -/
theorem existsUnique_isSuitableCount_torusFrame_iff
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ}
    {k : ℕ} {η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ} :
    (∃! n : ℤ, IsSuitableCount he (torusFrame 2) k η n) ↔ IsSuitable he (torusFrame 2) k (-η) := by
  constructor
  · rintro ⟨n, hn, -⟩
    exact (isSuitableCount_iff_isSuitable_and_isMonopoleCount.1 hn).1
  · intro h
    obtain ⟨n, hn, huniq⟩ := h.existsUnique_isMonopoleCount_torusFrame
    exact ⟨n, isSuitableCount_iff_isSuitable_and_isMonopoleCount.2 ⟨h, hn⟩,
      fun m hm => huniq m hm.isMonopoleCount⟩

end Torus

end SeibergWitten
