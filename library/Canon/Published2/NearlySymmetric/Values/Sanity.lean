import Canon.Lemmas.Links2.InducedArea.Form
import Canon.Published2.NearlySymmetric.Values
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Tests for the values of nearly symmetric structures

Multiplication by `i` is a value everywhere and the only one over `V`.  Off `V` the values are the
complex structures of the tangent space that tame the form; in the plane there is another one than
`i`.  Multiplication by `-i` and the identity are no values.  A nearly symmetric path is a smooth
path with these values.
-/

namespace Published2.NearlySymmetric.Sanity

open scoped Manifold ContDiff
open HeegaardFloer Published2.SymmetricProductDerivative

/-- Multiplication by `i` twice is multiplication by `-1`. -/
theorem I_smul_I_smul {d : ℕ} (v : Fin d → ℂ) : Complex.I • Complex.I • v = -v := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {V : Set (SymmetricProductSpace S d)} {x : SymmetricProductSpace S d}

/-- The complex structure of the symmetric product is a value at every point, if `V` contains the
diagonal. -/
theorem complexStructure_mem
    (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V) :
    complexStructure (d := d) (SymmetricProductSpace S d) x ∈ values g V x := by
  refine ⟨fun v => I_smul_I_smul v, fun _ => rfl, fun hx v hv => ?_⟩
  exact InducedArea.form_smul_I_pos g (fun p hp => by_contra fun h => hx (hV ⟨p, h, hp⟩)) hv

/-- Over `V` it is the only one. -/
theorem values_eq_singleton (hx : x ∈ V) :
    values g V x = {complexStructure (d := d) (SymmetricProductSpace S d) x} :=
  Set.eq_singleton_iff_unique_mem.2
    ⟨⟨fun v => I_smul_I_smul v, fun _ => rfl, fun h => absurd hx h⟩, fun _ hA => hA.2.1 hx⟩

/-- Off `V` the values are the complex structures of the tangent space that tame the form. -/
theorem mem_values_iff (hx : x ∉ V)
    {A : TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x} :
    A ∈ values g V x ↔
      (∀ v, A (A v) = -v) ∧ ∀ v, v ≠ 0 → 0 < InducedArea.form g x v (A v) :=
  ⟨fun h => ⟨h.1, h.2.2 hx⟩, fun h => ⟨h.1, fun hx' => absurd hx' hx, fun _ => h.2⟩⟩

/-- **The condition on paths.** A path is nearly symmetric exactly when it is smooth and takes all
its values in the sets `values g V x`. -/
theorem isNearlySymmetricPathFor_iff
    (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x} :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J ↔
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, J s x ∈ values g V x) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
          (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
            (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ :
              TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
  rw [InducedArea.isNearlySymmetricPathFor_iff g hV]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨fun s hs x => ⟨h1 s hs x, fun hx => ContinuousLinearMap.ext (h3 s hs x hx),
      fun hx => h4 s hs x hx⟩, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun s hs x => (h1 s hs x).1, h2⟩,
      fun s hs x hx v => by rw [(h1 s hs x).2.1 hx]; rfl, fun s hs x hx => (h1 s hs x).2.2 hx⟩

/-- Multiplication by `-i` is no value: over `V` it is not the complex structure, and off `V` it
does not tame the form. -/
theorem neg_complexStructure_notMem [NeZero d] :
    -complexStructure (d := d) (SymmetricProductSpace S d) x ∉ values g V x := by
  intro h
  have h1 : (1 : Fin d → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  by_cases hx : x ∈ V
  · have h2 : -(Complex.I • (1 : Fin d → ℂ)) = Complex.I • 1 :=
      congrArg (fun A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => A 1) (h.2.1 hx)
    have h3 : -(Complex.I * 1) = Complex.I * 1 := congrFun h2 0
    rw [mul_one] at h3
    have h4 := congrArg Complex.im h3
    norm_num at h4
  · have h2 : 0 < InducedArea.form g x (1 : Fin d → ℂ) (-(Complex.I • (1 : Fin d → ℂ))) :=
      h.2.2 hx _ h1
    rw [InducedArea.form_neg] at h2
    by_cases hp : ∃ p : Fin d → S, Function.Injective p ∧ SymmetricProductSpace.mk p = x
    · obtain ⟨p, hp, rfl⟩ := hp
      have h3 := InducedArea.form_smul_I_pos g (x := SymmetricProductSpace.mk p) (fun q hq => by
        obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hq
        exact (σ.injective_comp q).1 hp) h1
      linarith
    · have h3 : InducedArea.form g x (1 : Fin d → ℂ) (Complex.I • (1 : Fin d → ℂ)) = 0 := dif_neg hp
      linarith

/-- The identity is no value: it is no complex structure of the tangent space. -/
theorem id_notMem [NeZero d] :
    ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) x) ∉ values g V x := fun h => by
  have h1 : (1 : Fin d → ℂ) = -1 := h.1 (1 : Fin d → ℂ)
  have h2 : (1 : ℂ) = -1 := congrFun h1 0
  norm_num at h2

end General

/-! ### The plane -/

/-- The Euclidean metric of the plane. -/
noncomputable def plane :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : ℂ => TangentSpace 𝓘(ℝ, ℂ) x :=
  { riemannianMetricVectorSpace ℂ with
    contMDiff := (riemannianMetricVectorSpace ℂ).contMDiff.of_le le_top }

/-- **Other structures.** In the first symmetric product of the plane there are other values off `V`
than multiplication by `i`, such as `a + b i ↦ -2 b + (a / 2) i`. -/
theorem exists_ne_complexStructure :
    ∃ A ∈ values plane ∅ (SymmetricProductSpace.mk fun _ : Fin 1 => (0 : ℂ)),
      A ≠ complexStructure (d := 1) (SymmetricProductSpace ℂ 1) _ := by
  set p : Fin 1 → ℂ := fun _ => 0
  have hp : Function.Injective p := Function.injective_of_subsingleton p
  have hD := isInvertible_quotientDeriv hp
  let b : ℂ →L[ℝ] ℂ := ((-2 : ℝ) • Complex.imCLM).smulRight (1 : ℂ) +
    ((1 / 2 : ℝ) • Complex.reCLM).smulRight Complex.I
  let B : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
    ContinuousLinearMap.pi fun k => b.comp (ContinuousLinearMap.proj k)
  have hB : ∀ u, B (B u) = -u := fun u => funext fun k => by
    apply Complex.ext <;> simp [B, b]
  let D := quotientDeriv p
  have hA : ∀ v, D.inverse ((D.comp (B.comp D.inverse)) v) = B (D.inverse v) := fun v =>
    hD.inverse_apply_self _
  refine ⟨D.comp (B.comp D.inverse), (mem_values_iff (Set.notMem_empty _)).2
    ⟨fun v => ?_, fun v hv => ?_⟩, fun h => ?_⟩
  · have h1 : (D.comp (B.comp D.inverse)) ((D.comp (B.comp D.inverse)) v) =
        D (B (B (D.inverse v))) :=
      congrArg (fun u => D (B u)) (hA v)
    refine h1.trans ?_
    rw [hB, map_neg]
    exact congrArg Neg.neg (hD.self_apply_inverse v)
  · have hu : D.inverse v ≠ 0 := fun h0 => hv <| by
      rw [← hD.self_apply_inverse v]
      exact (congrArg D h0).trans (map_zero D)
    refine lt_of_lt_of_eq ?_ (InducedArea.form_eq plane hp rfl v _).symm
    have h1 : ∀ a c : ℂ, plane.inner (p 0) a c = inner ℝ a c := fun _ _ => rfl
    have h2 : D.inverse v 0 ≠ 0 := fun h0 => hu <| funext fun k => by
      rw [Subsingleton.elim k 0, h0]
      rfl
    have h3 : 0 < inner ℝ (Complex.I * D.inverse v 0) (B (D.inverse v) 0) := by
      have h4 : (D.inverse v 0).re ≠ 0 ∨ (D.inverse v 0).im ≠ 0 := by
        by_contra! h5
        exact h2 (Complex.ext h5.1 h5.2)
      rw [Complex.inner]
      simp [B, b]
      have := mul_self_nonneg (D.inverse v 0).re
      have := mul_self_nonneg (D.inverse v 0).im
      rcases h4 with h4 | h4 <;> linarith [mul_self_pos.2 h4]
    refine h3.trans_eq ?_
    rw [Fin.sum_univ_one]
    exact (congrArg (fun w : Fin 1 → ℂ => inner ℝ (Complex.I * D.inverse v 0) (w 0)) (hA v)).symm
  · have h1 : (D.comp (B.comp D.inverse)) (D 1) = Complex.I • D 1 :=
      congrArg (fun L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) => L (D 1)) h
    obtain ⟨E, hE⟩ : ∃ E : (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ), ∀ v, D v = E v :=
      ⟨_, ComplexStructurePath.mfderiv_mk_real p⟩
    have h2 : D.inverse (Complex.I • D 1) = Complex.I • 1 := by
      rw [hE, ← map_smul, ← hE, hD.inverse_apply_self]
    have h4 : B 1 = Complex.I • 1 := by
      rw [← h2, ← h1, hA, hD.inverse_apply_self]
    have h5 := congrArg Complex.im (congrFun h4 0)
    norm_num [B, b] at h5

end Published2.NearlySymmetric.Sanity
