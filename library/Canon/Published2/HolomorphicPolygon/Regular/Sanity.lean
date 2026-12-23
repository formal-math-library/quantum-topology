/-
Tests for regular holomorphic polygons.
-/
import Canon.Lemmas.Links2.HolomorphicPolygon.Chart
import Canon.Lemmas.Links2.HolomorphicPolygon.Disk
import Canon.Lemmas.Links2.HolomorphicPolygon.Lines
import Canon.Lemmas.Links2.HolomorphicPolygon.Plane
import Canon.Lemmas.Links2.HolomorphicPolygon.TransverseFamily
import Canon.Published2.HolomorphicPolygon.Regular
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Tests for regular holomorphic polygons

* The linearisation is the derivative of the equation, and does not depend on the chart.
* For constant families, to be regular in the family is to be regular.
* The triangles of a multi-diagram are regular exactly when the linearised equation is onto between
  Sobolev spaces.
* The unit disk with all its sides on the circle is regular as a triangle, but not as a rectangle
  with fixed vertices; it is regular as a rectangle when one vertex may move.
* All holomorphic polygons with their sides on lines through the origin of the plane, each turned
  from the one before by the same angle, are regular.
-/

namespace Published2.HolomorphicPolygon.RegularSanity

noncomputable section

open scoped Manifold ContDiff Topology ComplexConjugate Real

open FloerAnalysis HeegaardFloer Metric Complex Set

section Families

variable {d m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- **Constant families.** When neither the structure nor the vertices depend on the parameter, to
be regular in the family is to be regular. -/
theorem isRegularInFamily_const_iff
    {J : ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p}
    {P : PolygonVertices m} {T : Fin (m + 1) → Set X} {x : Fin m → X} {y : X} {l : Λ}
    {u : C(closedBall (0 : ℂ) 1, X)} :
    IsRegularInFamily (fun _ : Λ => J) (fun _ => P) T x y l u ↔ IsSmoothlyRegular J P T x y u := by
  refine and_congr_right fun _ => forall_congr' fun η => imp_congr_right fun _ =>
    imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨a, w, hw, ξ, hξ, hv, h⟩
    obtain rfl : w = 0 := funext fun j => (hw j).unique (hasDerivAt_const _ _)
    simp only [Pi.zero_apply, zero_smul, add_zero] at hv
    exact ⟨ξ, ⟨hξ, hv⟩, fun z hz => ((sub_eq_zero (G := Fin d → ℂ)).1
      ((h z hz).unique (hasDerivAt_const _ _))).symm⟩
  · rintro ⟨ξ, hξ, h⟩
    refine ⟨0, 0, fun j => hasDerivAt_const _ _, ξ, hξ.1, fun j => ?_, fun z hz => ?_⟩
    · simpa only [Pi.zero_apply, zero_smul, add_zero] using hξ.2 j
    · exact (hasDerivAt_const (0 : ℝ) _).congr_deriv
        ((sub_eq_zero (G := Fin d → ℂ)).2 (h z hz).symm).symm

/-- A regular polygon is regular in every family. -/
theorem isRegularInFamily_of_isSmoothlyRegular
    {J : Λ → ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p}
    {P : Λ → PolygonVertices m} {T : Fin (m + 1) → Set X} {x : Fin m → X} {y : X} {l : Λ}
    {u : C(closedBall (0 : ℂ) 1, X)} (h : IsSmoothlyRegular (J l) (P l) T x y u) :
    IsRegularInFamily J P T x y l u := by
  refine ⟨h.1, fun η hη h0 => ?_⟩
  obtain ⟨ξ, hξ, heq⟩ := h.2 η hη h0
  refine ⟨0, 0, fun j => ?_, ξ, hξ.1, fun j => ?_, fun z hz => ?_⟩
  · simp only [smul_zero, add_zero]
    exact hasDerivAt_const _ _
  · simpa only [Pi.zero_apply, zero_smul, add_zero] using hξ.2 j
  · simp only [smul_zero, add_zero]
    exact (hasDerivAt_const (0 : ℝ) _).congr_deriv
      ((sub_eq_zero (G := Fin d → ℂ)).2 (heq z hz).symm).symm

/-- **A line of structures.** When the vertices rest and the structures are `J + l B`, the polygon
is regular in the family at `l = 0` exactly when `D_u ξ + a B ∂u/∂y = η` is solvable for every `η`,
by a number `a` and an infinitesimal deformation `ξ`. -/
theorem isRegularInFamily_add_smul_iff
    {J B : ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p}
    {P : PolygonVertices m} {T : Fin (m + 1) → Set X} {x : Fin m → X} {y : X}
    {u : C(closedBall (0 : ℂ) 1, X)} :
    IsRegularInFamily (fun (l : ℝ) z p => J z p + l • B z p) (fun _ => P) T x y 0 u ↔
      IsHolomorphicPolygon 𝓘(ℝ, Fin d → ℂ) J P T x y u ∧
        ∀ η : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (diskExtension u z),
          ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
            (fun z => (⟨diskExtension u z, η z⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (ball 0 1) →
          (∃ r < 1, ∀ z, r < ‖z‖ → η z = 0) →
          ∃ a : ℝ, ∃ ξ ∈ deformations P T (diskExtension u), ∀ z ∈ ball (0 : ℂ) 1,
            linearization J (diskExtension u) ξ z + a • B z (diskExtension u z)
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z I) = η z := by
  have h0 : (fun z p => J z p + (0 : ℝ) • B z p) = J := by
    funext z p
    rw [zero_smul, add_zero]
  have hd : ∀ (a : ℝ) (z : ℂ), HasDerivAt (fun τ : ℝ => (show Fin d → ℂ from
      (J z (diskExtension u z) + (0 + τ • a) • B z (diskExtension u z))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z I)))
      (show Fin d → ℂ from a • B z (diskExtension u z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z I)) 0 := fun a z => by
    have h := (((hasDerivAt_id (0 : ℝ)).mul_const a).smul_const (show Fin d → ℂ from
      B z (diskExtension u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z I))).const_add
        (show Fin d → ℂ from J z (diskExtension u z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z I))
    rw [one_mul] at h
    refine h.congr_of_eventuallyEq (.of_forall fun τ => ?_)
    beta_reduce
    rw [zero_add, smul_eq_mul]
    rfl
  unfold IsRegularInFamily
  beta_reduce
  rw [h0]
  refine and_congr_right fun _ => forall_congr' fun η => imp_congr_right fun _ =>
    imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨a, w, hw, ξ, hξ, hv, h⟩
    obtain rfl : w = 0 := funext fun j => (hw j).unique (hasDerivAt_const _ _)
    simp only [Pi.zero_apply, zero_smul, add_zero] at hv
    exact ⟨a, ξ, ⟨hξ, hv⟩, fun z hz => (eq_sub_iff_add_eq' (G := Fin d → ℂ)).1
      ((hd a z).unique (h z hz))⟩
  · rintro ⟨a, ξ, hξ, h⟩
    refine ⟨a, 0, fun j => hasDerivAt_const _ _, ξ, hξ.1, fun j => ?_, fun z hz => ?_⟩
    · simpa only [Pi.zero_apply, zero_smul, add_zero] using hξ.2 j
    · exact (hd a z).congr_deriv ((eq_sub_iff_add_eq' (G := Fin d → ℂ)).2 (h z hz))

/-- The same for all polygons. -/
theorem isTransverseFamily_const_iff
    {J : ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p}
    {P : PolygonVertices m} {T : Fin (m + 1) → Set X} {S : Set Λ} (hS : S.Nonempty) :
    IsTransverseFamily (fun _ : Λ => J) (fun _ => P) T S ↔ IsSmoothlyTransverse J P T := by
  obtain ⟨l, hl⟩ := hS
  exact ⟨fun h x y u hu => isRegularInFamily_const_iff.1 (h l hl x y u hu),
    fun h l _ x y u hu => isRegularInFamily_const_iff.2 (h x y u hu)⟩

end Families

section Sobolev

open scoped ENNReal

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l)
  {J₁ J₂ J₃ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (h₁ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₁)
  (h₂ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₂)
  (h₃ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₃)
  {T : ℝ} {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
    Δ.nearDiagonal Δ.metric J₁ J₂ J₃ T K)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
include Δ hij hjl hil h₁ h₂ h₃ hK hp hp'

/-- **Sobolev spaces.** A holomorphic triangle between the tori of a multi-diagram is regular
exactly when the linearised equation along it, in the coordinates of a chart family, is onto `L^p`
from the fields of class `W^{1,p}` that are tangent to the tori on the sides. -/
theorem isRegular_iff_sobolev {x y v : SymmetricProductSpace D.Surface D.d}
    {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ) :
    IsRegular K WhitneyPolygon.triangleVertices
        ![torus (range ∘ D.curve i), torus (range ∘ D.curve j), torus (range ∘ D.curve l)]
        ![x, y] v u ↔
      IsRegularTriangle p K (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x y v u :=
  Published2.Links.HolomorphicPolygon.isRegular_iff_isRegularTriangle Δ hij hjl hil h₁ h₂ h₃ hK hp
    hp' hu

/-- The same for all triangles of a family. -/
theorem isTransverse_iff_sobolev :
    IsTransverse K WhitneyPolygon.triangleVertices
        ![torus (range ∘ D.curve i), torus (range ∘ D.curve j), torus (range ∘ D.curve l)] ↔
      HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p K :=
  Published2.Links.HolomorphicPolygon.isTransverse_iff_hasRegularTriangles Δ hij hjl hil h₁ h₂ h₃ hK
    hp hp'

end Sobolev

section Linearization

variable {d m : ℕ}

/-- **The linearisation** is the derivative of the equation in the direction of the vector field. -/
theorem hasDerivAt_equation {J : ℂ → (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {u ξ : ℂ → Fin d → ℂ} {z : ℂ} (hJ : DifferentiableAt ℝ (J z) (u z))
    (hu : DifferentiableAt ℝ u z) (hξ : DifferentiableAt ℝ ξ z) :
    HasDerivAt (fun τ : ℝ => fderiv ℝ (u + τ • ξ) z 1 +
        J z (u z + τ • ξ z) (fderiv ℝ (u + τ • ξ) z I))
      (linearization (X := Fin d → ℂ) J u ξ z) 0 := by
  have h1 : ∀ (τ : ℝ) (v : ℂ), fderiv ℝ (u + τ • ξ) z v = fderiv ℝ u z v + τ • fderiv ℝ ξ z v :=
    fun τ v => by
      rw [fderiv_add hu (hξ.const_smul τ), fderiv_const_smul hξ]
      rfl
  simp only [h1]
  have h2 : ∀ v : ℂ, HasDerivAt (fun τ : ℝ => fderiv ℝ u z v + τ • fderiv ℝ ξ z v)
      (fderiv ℝ ξ z v) 0 := fun v => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ ξ z v)).const_add (fderiv ℝ u z v)
  have h3 : HasDerivAt (fun τ : ℝ => u z + τ • ξ z) (ξ z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ξ z)).const_add (u z)
  have h4 : HasDerivAt (fun τ : ℝ => J z (u z + τ • ξ z)) (fderiv ℝ (J z) (u z) (ξ z)) 0 := by
    have h5 : HasFDerivAt (J z) (fderiv ℝ (J z) (u z)) (u z + (0 : ℝ) • ξ z) := by
      simpa using hJ.hasFDerivAt
    exact h5.comp_hasDerivAt (0 : ℝ) h3
  have h6 := (h2 1).add (h4.clm_apply (h2 I))
  refine h6.congr_deriv ?_
  rw [linearization_model]
  simp only [zero_smul, add_zero]
  abel

/-- **Independence of the chart.** At a solution of the equation the linearisation has the same
expression in every chart of the manifold. -/
theorem linearization_chart {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {J : ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p}
    {u : ℂ → X} {ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (u z)} {z : ℂ} {q : X}
    (hq : u z ∈ (chartAt (Fin d → ℂ) q).source)
    (hJ : ∀ q, u z ∈ (chartAt (Fin d → ℂ) q).source → DifferentiableAt ℝ
      (fun e => familyInChart 𝓘(ℝ, Fin d → ℂ) J q (z, e)) (extChartAt 𝓘(ℝ, Fin d → ℂ) q (u z)))
    (hξ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ).tangent
      (fun z => (⟨u z, ξ z⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) z)
    (heq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) u z (1 : ℂ) +
      J z (u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) u z I) = 0) :
    inChart q (linearization J u ξ z) =
      fderiv ℝ (fun w => inChart q (ξ w)) z 1 +
        familyInChart 𝓘(ℝ, Fin d → ℂ) J q (z, extChartAt 𝓘(ℝ, Fin d → ℂ) q (u z))
          (fderiv ℝ (fun w => inChart q (ξ w)) z I) +
        fderiv ℝ (fun e => familyInChart 𝓘(ℝ, Fin d → ℂ) J q (z, e))
          (extChartAt 𝓘(ℝ, Fin d → ℂ) q (u z)) (inChart q (ξ z))
          (fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) q ∘ u) z I) :=
  inChart_linearization hq hJ hξ heq

end Linearization

section Circle

/-- The inclusion of the closed unit disk in the plane. -/
def incl : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ) :=
  ⟨fun z _ => z, continuous_pi fun _ => continuous_subtype_val⟩

/-- The unit circle. -/
def circle : Set (Fin 1 → ℂ) := {p | ‖p 0‖ = 1}

/-- The tangent vectors of the circle. -/
theorem mem_tangentVectors_circle_iff {p v : Fin 1 → ℂ} (hp : p ∈ circle) :
    v ∈ tangentVectors circle p ↔ (v 0 * conj (p 0)).re = 0 := by
  have hp' : p 0 * conj (p 0) = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, show ‖p 0‖ = 1 from hp]
    simp
  constructor
  · rintro ⟨c, hc, hsub, rfl, rfl⟩
    have hd : DifferentiableAt ℝ c 0 := (contMDiff_iff_contDiff.1 hc).differentiable (by simp) 0
    have hd0 : HasDerivAt (fun t => c t 0) (fderiv ℝ c 0 1 0) 0 :=
      (hasDerivAt_pi.1 hd.hasFDerivAt.hasDerivAt) 0
    have h1 : HasDerivAt (fun t => c t 0 * conj (c t 0))
        (fderiv ℝ c 0 1 0 * conj (c 0 0) + c 0 0 * conj (fderiv ℝ c 0 1 0)) 0 :=
      hd0.mul (conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd0)
    have h2 : (fun t => c t 0 * conj (c t 0)) = fun _ => (1 : ℂ) := funext fun t => by
      rw [mul_conj, normSq_eq_norm_sq, show ‖c t 0‖ = 1 from hsub (mem_range_self t)]
      simp
    rw [h2] at h1
    have h3 := congrArg re (h1.unique (hasDerivAt_const (0 : ℝ) (1 : ℂ)))
    have h4 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℂ) c 0 : ℝ →L[ℝ] Fin 1 → ℂ) (1 : ℝ) 0 =
        fderiv ℝ c 0 1 0 := by
      rw [mfderiv_eq_fderiv]
      rfl
    change ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℂ) c 0 : ℝ →L[ℝ] Fin 1 → ℂ) (1 : ℝ) 0 *
      conj (c 0 0)).re = 0
    rw [h4]
    simp only [add_re, mul_re, conj_re, conj_im, zero_re] at h3 ⊢
    linarith
  · intro hv
    set r := (v 0 * conj (p 0)).im with hr
    have hv' : v 0 = r * I * p 0 := by
      have : v 0 * conj (p 0) = r * I := Complex.ext (by simp [hv]) (by simp [hr])
      linear_combination p 0 * this - v 0 * hp'
    refine ⟨fun t _ => p 0 * cexp (t * (r * I)), ?_, ?_, ?_, ?_⟩
    · refine contMDiff_iff_contDiff.2 (contDiff_pi.2 fun _ => ?_)
      exact contDiff_const.mul ((ofRealCLM.contDiff.mul contDiff_const).cexp)
    · rintro _ ⟨t, rfl⟩
      change ‖p 0 * cexp (t * (r * I))‖ = 1
      rw [norm_mul, show ‖p 0‖ = 1 from hp, norm_exp]
      simp
    · exact funext fun i => by rw [Subsingleton.elim i 0]; simp
    · have h1 : HasDerivAt (fun t : ℝ => p 0 * cexp (t * (r * I))) (v 0) 0 := by
        have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * (r * I)) (1 * (r * I)) 0 :=
          (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const _
        have h3 := h2.cexp.const_mul (p 0)
        simpa [hv', mul_comm, mul_assoc, mul_left_comm] using h3
      have h4 : HasDerivAt (fun (t : ℝ) (_ : Fin 1) => p 0 * cexp (t * (r * I))) v 0 :=
        hasDerivAt_pi.2 fun i => by rw [Subsingleton.elim i 0]; exact h1
      change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℂ) (fun (t : ℝ) (_ : Fin 1) =>
        p 0 * cexp (t * (r * I))) 0 : ℝ →L[ℝ] Fin 1 → ℂ) (1 : ℝ) = v
      rw [mfderiv_eq_fderiv]
      exact h4.deriv

variable {m : ℕ}

/-- The vertex of index `j`. -/
def vertex (P : PolygonVertices m) (j : Fin (m + 1)) : ℂ := cexp (P.angle j.castSucc * I)

theorem norm_vertex (P : PolygonVertices m) (j : Fin (m + 1)) : ‖vertex P j‖ = 1 :=
  norm_exp_ofReal_mul_I _

theorem vertex_injective (P : PolygonVertices m) : Function.Injective (vertex P) := fun i j h => by
  have hm : ∀ j : Fin (m + 1), P.angle j.castSucc ∈ Ioc (P.angle 0 - 2 * π) (P.angle 0) := fun j =>
    P.angle_last ▸ ⟨P.strictAnti_angle (Fin.castSucc_lt_last j),
      P.strictAnti_angle.antitone (Fin.zero_le _)⟩
  exact Fin.castSucc_injective _ (P.strictAnti_angle.injective
    (Circle.exp_injOn_Ioc (by linarith) (hm i) (hm j) (Subtype.ext (by simpa [vertex] using h))))

theorem mem_range_vertices_iff (P : PolygonVertices m) {z : ℂ} :
    (z ∈ range fun j => cexp (P.angle j * I)) ↔ ∃ j, vertex P j = z := by
  refine ⟨?_, fun ⟨j, hj⟩ => ⟨j.castSucc, hj⟩⟩
  rintro ⟨j, rfl⟩
  induction j using Fin.lastCases with
  | last =>
    refine ⟨0, ?_⟩
    change cexp (P.angle 0 * I) = cexp (P.angle (Fin.last (m + 1)) * I)
    rw [P.angle_last]
    push_cast
    rw [sub_mul, exp_sub, exp_two_pi_mul_I, div_one]
  | cast j => exact ⟨j, rfl⟩

/-- **Non-example.** A constant vector field, other than zero, along a constant polygon is no
infinitesimal deformation: it moves the corners. -/
theorem const_notMem_deformations {d m : ℕ} (P : PolygonVertices m) {e : Fin d → ℂ} (he : e ≠ 0) :
    (fun _ => e) ∉ deformations (X := Fin d → ℂ) P (fun _ => univ) fun _ => 0 := fun h => by
  have h1 := (hasVertexDecay_model_iff.1 (h.2 0)).tendsto
  have h2 : (𝓝[ball (0 : ℂ) 1] vertex P 0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_ball 0 one_ne_zero]
    exact mem_closedBall_zero_iff.2 (norm_vertex P 0).le)
  exact he (@tendsto_nhds_unique _ _ _ _ _ _ _ _ h2 tendsto_const_nhds h1)

/-- **Property.** On the sides that lie in a point an infinitesimal deformation vanishes. -/
theorem eq_zero_of_mem_deformations {d m : ℕ} {P : PolygonVertices m} {ξ : ℂ → Fin d → ℂ}
    (h : ξ ∈ deformations (X := Fin d → ℂ) P (fun _ => {0}) fun _ => 0) {j : Fin (m + 1)} {t : ℝ}
    (ht : t ∈ Ioo (P.angle j.succ) (P.angle j.castSucc)) : ξ (cexp (t * I)) = 0 := by
  obtain ⟨c, -, hc, -, hv⟩ := h.1.2 j t ht
  obtain rfl : c = fun _ => 0 := funext fun s => hc (mem_range_self s)
  rw [mfderiv_const] at hv
  exact hv.symm

theorem diskExtension_incl {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskExtension incl z = fun _ => z :=
  diskExtension_of_mem incl hz

/-- The unit disk is a holomorphic polygon with any vertices, all its sides on the circle. -/
theorem isHolomorphicPolygon_incl (P : PolygonVertices m) :
    IsHolomorphicPolygon (X := Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (standardStructure 1) P
      (fun _ => circle) (fun i _ => vertex P i.succ) (fun _ => vertex P 0) incl := by
  refine ⟨⟨fun z hz => funext fun _ => hz, fun i z hz => funext fun _ => hz, fun j t _ z hz => ?_⟩,
    fun z _ => standardStructure_apply_apply z, fun z _ => z, fun z => rfl, ?_, fun z _ => ?_⟩
  · change ‖(z : ℂ)‖ = 1
    rw [hz, norm_exp_ofReal_mul_I]
  · exact contMDiffOn_iff_contDiffOn.2 (contDiffOn_pi.2 fun _ => contDiffOn_id)
  · have h : HasFDerivAt (fun (z : ℂ) (_ : Fin 1) => z)
        (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℂ) z :=
      hasFDerivAt_pi.2 fun _ => hasFDerivAt_id z
    have h' : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) (fun (z : ℂ) (_ : Fin 1) => z) z :
        ℂ →L[ℝ] Fin 1 → ℂ) = ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℂ := by
      rw [mfderiv_eq_fderiv, h.fderiv]
    rw [h']
    exact funext fun _ => (mul_one I).symm

/-- **Example.** The unit disk with three vertices, all its sides on the circle, is a regular
triangle. -/
theorem isSmoothlyRegular_incl (P : PolygonVertices 2) :
    IsSmoothlyRegular (X := Fin 1 → ℂ) (standardStructure 1) P (fun _ => circle)
      (fun i _ => vertex P i.succ) (fun _ => vertex P 0) incl := by
  refine isSmoothlyRegular_plane_iff.2 ⟨isHolomorphicPolygon_incl P, fun φ hφ hs => ?_⟩
  obtain ⟨g, hg, ht, h0, h1, h2, heq⟩ := exists_tangent_solution_vanishing hφ hs
    (norm_vertex P 0) (norm_vertex P 1) (norm_vertex P 2)
    ((vertex_injective P).ne (by decide)) ((vertex_injective P).ne (by decide))
    ((vertex_injective P).ne (by decide))
  refine ⟨g, hg.contDiffOn, fun j t _ => ?_,
    fun j => decaysAt_of_contDiffAt (hg.contDiffAt.of_le (by simp)) ?_, heq⟩
  · have hn : ‖cexp (t * I)‖ = 1 := norm_exp_ofReal_mul_I t
    rw [diskExtension_incl (mem_closedBall_zero_iff.2 hn.le), mem_tangentVectors_circle_iff hn]
    exact ht _ hn
  · fin_cases j
    exacts [h0, h1, h2]

/-- The vertices `1`, `-i`, `-1`, `i`, of which the second is moved by the angle `sin l`. -/
def square (l : ℝ) : PolygonVertices 3 where
  angle := ![0, -(π / 2) + Real.sin l, -π, -(3 * π / 2), -(2 * π)]
  strictAnti_angle := by
    have h1 := Real.neg_one_le_sin l
    have h2 := Real.sin_le_one l
    have h3 := Real.pi_gt_d2
    rw [Fin.strictAnti_iff_succ_lt]
    intro i
    fin_cases i
    · change -(π / 2) + Real.sin l < 0
      linarith
    · change -π < -(π / 2) + Real.sin l
      linarith
    · change -(3 * π / 2) < -π
      linarith
    · change -(2 * π) < -(3 * π / 2)
      linarith
  angle_last := by
    change -(2 * π) = 0 - 2 * π
    ring

theorem vertex_square : vertex (square 0) 0 = 1 ∧ vertex (square 0) 1 = -I ∧
    vertex (square 0) 2 = -1 ∧ vertex (square 0) 3 = I := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change cexp ((0 : ℝ) * I) = 1
    simp
  · change cexp ((-(π / 2) + Real.sin 0 : ℝ) * I) = -I
    rw [exp_ofReal_mul_I]
    simp
  · change cexp ((-π : ℝ) * I) = -1
    rw [exp_ofReal_mul_I]
    simp
  · change cexp ((-(3 * π / 2) : ℝ) * I) = I
    rw [exp_ofReal_mul_I, show -(3 * π / 2) = π / 2 - 2 * π by ring]
    simp

/-- A smooth function that is `i (z³ + 1 / z) / 2`, a vector field tangent to the circle, away from
the centre. -/
def polarField (z : ℂ) : ℂ :=
  Real.smoothTransition (16 / 3 * (normSq z - 1 / 16)) * (I / 2 * (z ^ 3 + z⁻¹))

theorem polarField_of_le {z : ℂ} (hz : 1 / 2 ≤ ‖z‖) : polarField z = I / 2 * (z ^ 3 + z⁻¹) := by
  have h : 1 ≤ 16 / 3 * (normSq z - 1 / 16) := by
    rw [normSq_eq_norm_sq]
    nlinarith
  rw [polarField, Real.smoothTransition.one_of_one_le h, ofReal_one, one_mul]

theorem contDiff_polarField : ContDiff ℝ ∞ polarField := by
  have hn : ContDiff ℝ ∞ fun z : ℂ => normSq z := by
    simp only [normSq_apply]
    exact (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)
  have hχ : ContDiff ℝ ∞ fun z : ℂ => 16 / 3 * (normSq z - 1 / 16) :=
    contDiff_const.mul (hn.sub contDiff_const)
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · refine contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq ?_
    have h0 : ∀ᶠ w : ℂ in 𝓝 z, 16 / 3 * (normSq w - 1 / 16) < 0 :=
      hχ.continuous.continuousAt.eventually_lt continuousAt_const (by simp [hz])
    filter_upwards [h0] with w hw
    rw [polarField, Real.smoothTransition.zero_of_nonpos hw.le]
    simp
  · exact (ofRealCLM.contDiff.contDiffAt.comp z
      (Real.smoothTransition.contDiff.contDiffAt.comp z hχ.contDiffAt)).mul
        (contDiffAt_const.mul ((contDiffAt_id.pow 3).add (contDiffAt_id.inv hz)))

/-- **Non-example.** With the four vertices `1`, `-i`, `-1`, `i` the disk is not regular: with one
condition more the equation is not always solvable. -/
theorem not_isSmoothlyRegular_square (x : Fin 3 → Fin 1 → ℂ) (y : Fin 1 → ℂ) :
    ¬ IsSmoothlyRegular (X := Fin 1 → ℂ) (standardStructure 1) (square 0) (fun _ => circle)
      x y incl := by
  intro h
  have hS := contDiff_polarField
  have hSd : Differentiable ℝ polarField := hS.differentiable (by simp)
  obtain ⟨g, hc, ht, hv, heq⟩ := (isSmoothlyRegular_plane_iff.1 h).2
    (fun z => fderiv ℝ polarField z I - I * fderiv ℝ polarField z 1)
    (((hS.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub
      (contDiff_const.mul ((hS.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)))
    ⟨1 / 2, by norm_num, fun z hz => by
      have h0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
      have h1 : polarField =ᶠ[𝓝 z] fun z => I / 2 * (z ^ 3 + z⁻¹) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
        exact polarField_of_le hw.le
      have h2 : DifferentiableAt ℂ (fun z : ℂ => I / 2 * (z ^ 3 + z⁻¹)) z :=
        ((differentiableAt_id.pow 3).add (differentiableAt_id.inv h0)).const_mul _
      have h3 := (differentiableAt_complex_iff_differentiableAt_real.1 h2).2
      rw [h1.fderiv_eq, h3, smul_eq_mul, sub_self]⟩
  set q : ℂ → ℂ := fun z => polarField z - g z with hq
  have hqd : DifferentiableOn ℂ q (ball 0 1) := fun z hz => by
    have hgz : DifferentiableAt ℝ g z :=
      ((hc.mono (ball_subset_sdiff_vertices _)).contDiffAt
        (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    refine (differentiableAt_complex_iff_differentiableAt_real.2
      ⟨(hSd z).sub hgz, ?_⟩).differentiableWithinAt
    rw [fderiv_sub (hSd z) hgz]
    simp only [sub_apply, smul_eq_mul]
    linear_combination -heq z hz
  have hv0 : ∀ j, Filter.Tendsto g (𝓝[ball 0 1] vertex (square 0) j) (𝓝 0) := fun j => by
    obtain ⟨δ, hδ, C, hC⟩ := hv j
    refine squeeze_zero_norm' (hC.mono fun _ h => h.1) ?_
    have h1 : Filter.Tendsto (fun z => C * ‖z - vertex (square 0) j‖ ^ δ)
        (𝓝 (vertex (square 0) j)) (𝓝 (C * ‖vertex (square 0) j - vertex (square 0) j‖ ^ δ)) :=
      ((continuous_id.sub continuous_const).norm.rpow_const fun _ => Or.inr hδ.le).continuousAt
        |>.const_mul C
    rw [sub_self, norm_zero, Real.zero_rpow hδ.ne', mul_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hlim : ∀ z ∈ closedBall (0 : ℂ) 1, (∀ j, z ≠ vertex (square 0) j) →
      Filter.Tendsto q (𝓝[ball 0 1] z) (𝓝 (polarField z - g z)) := fun z hz hz' =>
    (hS.continuous.continuousAt.mono_left nhdsWithin_le_nhds).sub
      ((hc.continuousOn z ⟨hz, fun h => by
        obtain ⟨j, hj⟩ := (mem_range_vertices_iff _).1 h
        exact hz' j hj.symm⟩).mono_left (nhdsWithin_mono z (ball_subset_sdiff_vertices _)))
  have hlim' : ∀ j, Filter.Tendsto q (𝓝[ball 0 1] vertex (square 0) j)
      (𝓝 (polarField (vertex (square 0) j))) := fun j => by
    simpa using (hS.continuous.continuousAt.mono_left nhdsWithin_le_nhds).sub (hv0 j)
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  set k : ℂ → ℂ := extendFrom (ball 0 1) q with hk
  have hkz : ∀ z ∈ closedBall (0 : ℂ) 1, (∀ j, z ≠ vertex (square 0) j) →
      k z = polarField z - g z := fun z hz hz' => extendFrom_eq (hcl ▸ hz) (hlim z hz hz')
  have hkv : ∀ j, k (vertex (square 0) j) = polarField (vertex (square 0) j) := fun j =>
    extendFrom_eq (hcl ▸ mem_closedBall_zero_iff.2 (norm_vertex _ _).le) (hlim' j)
  have hne : ∀ z ∈ ball (0 : ℂ) 1, ∀ j, z ≠ vertex (square 0) j := fun z hz j h => by
    rw [h, mem_ball_zero_iff, norm_vertex] at hz
    exact lt_irrefl _ hz
  have hkd : DiffContOnCl ℂ k (ball 0 1) := by
    refine ⟨hqd.congr fun z hz => hkz z (ball_subset_closedBall hz) (hne z hz), ?_⟩
    refine continuousOn_extendFrom subset_rfl fun z hz => ?_
    rw [hcl] at hz
    by_cases h : ∃ j, z = vertex (square 0) j
    · obtain ⟨j, rfl⟩ := h
      exact ⟨_, hlim' j⟩
    · push Not at h
      exact ⟨_, hlim z hz h⟩
  have hpt : ∀ z : ℂ, ‖z‖ = 1 → (polarField z * conj z).re = 0 := fun z hz => by
    have h1 : conj z = z⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [mul_comm, mul_conj, normSq_eq_norm_sq, hz]
      simp
    have h0 : z ≠ 0 := norm_pos_iff.1 (by rw [hz]; exact one_pos)
    have h2 : polarField z * conj z = I * ((z ^ 2).re : ℝ) := by
      rw [polarField_of_le (by rw [hz]; norm_num), re_eq_add_conj, map_pow, h1]
      field_simp
    rw [h2]
    simp
  obtain ⟨r, hr⟩ := eq_quadratic_of_tangent hkd fun z hz => by
    by_cases h : ∃ j, z = vertex (square 0) j
    · obtain ⟨j, rfl⟩ := h
      rw [hkv]
      exact hpt _ hz
    · push Not at h
      rw [hkz z (mem_closedBall_zero_iff.2 hz.le) h, sub_mul, sub_re, hpt z hz]
      obtain ⟨j, t, ht', rfl⟩ := exists_mem_side (square 0) hz h
      have := ht j t ht'
      rw [diskExtension_incl (mem_closedBall_zero_iff.2 hz.le),
        mem_tangentVectors_circle_iff (show _ ∈ circle from hz)] at this
      rw [this, sub_zero]
  obtain ⟨v0, v1, v2, v3⟩ := vertex_square
  have e : ∀ j, polarField (vertex (square 0) j) = k 0 - conj (k 0) * vertex (square 0) j ^ 2 +
      r * I * vertex (square 0) j := fun j => by
    rw [← hkv j]
    exact hr _ (mem_closedBall_zero_iff.2 (norm_vertex _ _).le)
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  rw [polarField_of_le (by rw [norm_vertex]; norm_num)] at e0 e1 e2 e3
  rw [v0] at e0
  rw [v1] at e1
  rw [v2] at e2
  rw [v3] at e3
  rw [inv_one] at e0
  rw [inv_neg, inv_I, neg_neg] at e1
  rw [inv_neg, inv_one] at e2
  rw [inv_I] at e3
  have h1 : (r : ℂ) = 1 := mul_right_cancel₀ I_ne_zero (by linear_combination (e2 - e0) / 2)
  have h2 : (r : ℂ) = -1 := by
    linear_combination (e3 - e1) / 2 + (r + 1 - I ^ 2 / 2) * I_sq
  norm_num [h1] at h2

/-- The inclusion of the disk is the identity inside. -/
theorem hasFDerivAt_incl {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasFDerivAt (diskExtension incl)
      (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℂ) z := by
  refine HasFDerivAt.congr_of_eventuallyEq (hasFDerivAt_pi.2 fun _ => hasFDerivAt_id z) ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact diskExtension_incl (ball_subset_closedBall hw)

/-- **Moving vertices.**  Along the disk the field that belongs to a function `g` makes up for a
vertex `v` that turns with the velocity `w` exactly when `g + w i z` decays there. -/
theorem hasVertexDecay_incl_iff {g : ℂ → ℂ} (hg : DifferentiableOn ℝ g (ball 0 1)) (w : ℝ) (v : ℂ) :
    HasVertexDecay (X := Fin 1 → ℂ) (diskExtension incl) (fun z =>
        (show TangentSpace 𝓘(ℝ, Fin 1 → ℂ) (diskExtension incl z) from fun _ => g z) +
          w • mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) (diskExtension incl) z (I * z)) v ↔
      DecaysAt (fun z => g z + w * (I * z)) v := by
  refine hasVertexDecay_model_iff.trans ((decaysAt_congr (Filter.eventually_of_mem
    self_mem_nhdsWithin fun z hz => ?_)).trans (decaysAt_single_iff
      (g := fun z => g z + w * (I * z)) fun z hz => ?_))
  · have h : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) (diskExtension incl) z : ℂ →L[ℝ] Fin 1 → ℂ) =
        ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℂ := by
      rw [mfderiv_eq_fderiv, (hasFDerivAt_incl hz).fderiv]
    exact (congrArg (fun L : ℂ →L[ℝ] Fin 1 → ℂ =>
      (fun _ => g z : Fin 1 → ℂ) + w • L (I * z)) h).trans (funext fun _ => by simp)
  · exact (hg z hz).add ((differentiableWithinAt_id.const_mul I).const_mul _)

/-- The fields along the disk that are tangent to the circle on the sides. -/
theorem isTangentToSides_incl {P : PolygonVertices m} {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g)
    (ht : ∀ z : ℂ, ‖z‖ = 1 → (g z * conj z).re = 0) :
    IsTangentToSides (X := Fin 1 → ℂ) P (fun _ => circle) (diskExtension incl)
      fun z => (fun _ => g z : Fin 1 → ℂ) := by
  have hd : ContDiffOn ℝ ∞ (diskExtension incl)
      (closedBall 0 1 \ range fun j => cexp (P.angle j * I)) :=
    contMDiffOn_iff_contDiffOn.1 (isHolomorphicPolygon_incl P).contMDiffOn_diskExtension
  refine (isTangentToSides_model_iff hd).2 ⟨contDiffOn_pi.2 fun _ => hg.contDiffOn, fun j t _ => ?_⟩
  have hn : ‖cexp (t * I)‖ = 1 := norm_exp_ofReal_mul_I t
  rw [diskExtension_incl (mem_closedBall_zero_iff.2 hn.le), mem_tangentVectors_circle_iff hn]
  exact ht _ hn

/-- **The rotations of the disk** move its vertices: the field `i z` along the disk is smooth and
tangent to the sides, but no infinitesimal deformation, as the vertices are to rest. -/
theorem rotation_notMem_deformations (P : PolygonVertices m) :
    IsTangentToSides (X := Fin 1 → ℂ) P (fun _ => circle) (diskExtension incl)
        (fun z => (fun _ => I * z : Fin 1 → ℂ)) ∧
      (fun z => (fun _ => I * z : Fin 1 → ℂ)) ∉
        deformations (X := Fin 1 → ℂ) P (fun _ => circle) (diskExtension incl) := by
  refine ⟨isTangentToSides_incl (contDiff_const.mul contDiff_id) fun z hz => ?_, fun h => ?_⟩
  · rw [mul_assoc, mul_conj]
    simp
  · have h1 := ((decaysAt_single_iff fun z _ =>
      (differentiableAt_id.const_mul I).differentiableWithinAt).1
        (hasVertexDecay_model_iff.1 (h.2 0))).tendsto
    have h2 : Filter.Tendsto (fun z : ℂ => I * z) (𝓝[ball 0 1] vertex P 0) (𝓝 (I * vertex P 0)) :=
      ((continuous_const.mul continuous_id).continuousAt).mono_left nhdsWithin_le_nhds
    have h3 : (𝓝[ball (0 : ℂ) 1] vertex P 0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [closure_ball 0 one_ne_zero]
      exact mem_closedBall_zero_iff.2 (norm_vertex P 0).le)
    have h4 := congrArg norm (@tendsto_nhds_unique _ _ _ _ _ _ _ _ h3 h1 h2)
    rw [norm_mul, norm_I, norm_vertex] at h4
    simp at h4

/-- **Example.** When the second of the four vertices may move the disk is regular: it is a regular
rectangle of variable modulus. -/
theorem isRegularInFamily_square :
    IsRegularInFamily (X := Fin 1 → ℂ) (fun _ : ℝ => standardStructure 1) square (fun _ => circle)
      (fun i _ => vertex (square 0) i.succ) (fun _ => vertex (square 0) 0) 0 incl := by
  refine ⟨isHolomorphicPolygon_incl _, ?_⟩
  rintro (η : ℂ → Fin 1 → ℂ) hη ⟨r, hr, h0⟩
  have hη' := contDiffOn_pi.1 (contMDiffOn_field_model_iff.1 hη).2 0
  obtain ⟨v0, v1, v2, v3⟩ := vertex_square
  obtain ⟨g, hg, ht, h1, h2, h3, heq⟩ := exists_tangent_solution_vanishing
    (φ := fun z => -I * η z 0)
    (contDiff_const.mul (contDiff_of_eq_zero hη' hr fun z hz => congrFun (h0 z hz) 0))
    ⟨r, hr, fun z hz => by rw [show η z 0 = 0 from congrFun (h0 z hz) 0, mul_zero]⟩
    (norm_vertex (square 0) 0) (norm_vertex (square 0) 2) (norm_vertex (square 0) 3)
    ((vertex_injective _).ne (by decide)) ((vertex_injective _).ne (by decide))
    ((vertex_injective _).ne (by decide))
  have hgv : g (-I) = (g (-I)).re := by
    have := ht (-I) (by simp)
    exact Complex.ext (by simp) (by simpa using this)
  set a : ℝ := -(g (-I)).re with ha
  refine ⟨a, ![0, a, 0, 0], fun j => ?_, fun z => (fun _ => g z : Fin 1 → ℂ),
    isTangentToSides_incl hg ht, fun j => (hasVertexDecay_incl_iff
      (hg.differentiable (by simp)).differentiableOn _ _).2 (decaysAt_of_contDiffAt
        ((hg.add (contDiff_const.mul (contDiff_const.mul contDiff_id))).contDiffAt.of_le
          (by simp)) ?_), fun z hz => ?_⟩
  · fin_cases j
    · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · change HasDerivAt (fun τ : ℝ => -(π / 2) + Real.sin (0 + τ * a)) a 0
      have h := ((((hasDerivAt_id (0 : ℝ)).mul_const a).const_add 0).sin).const_add (-(π / 2))
      simpa using h
    · exact hasDerivAt_const (0 : ℝ) (-π)
    · exact hasDerivAt_const (0 : ℝ) (-(3 * π / 2))
  · fin_cases j
    · change g (vertex (square 0) 0) + (0 : ℝ) * _ = 0
      rw [h1]
      simp
    · change g (vertex (square 0) 1) + (a : ℝ) * (I * vertex (square 0) 1) = 0
      rw [v1, hgv, ha]
      simp
    · change g (vertex (square 0) 2) + (0 : ℝ) * _ = 0
      rw [h2]
      simp
    · change g (vertex (square 0) 3) + (0 : ℝ) * _ = 0
      rw [h3]
      simp
  · have h : linearization (X := Fin 1 → ℂ) (standardStructure 1) (diskExtension incl)
        (fun z => (fun _ => g z : Fin 1 → ℂ)) z = η z := by
      refine (linearization_plane _ (hg.differentiable (by simp) z)).trans (funext fun i => ?_)
      rw [Subsingleton.elim i 0]
      linear_combination I * heq z hz + (fderiv ℝ g z 1 - η z 0) * I_sq
    exact (hasDerivAt_const (0 : ℝ) _).congr_deriv (sub_eq_zero.2 h.symm).symm

/-- With four sides on the circle not every polygon is regular. -/
theorem not_isSmoothlyTransverse_circle :
    ¬ IsSmoothlyTransverse (X := Fin 1 → ℂ) (standardStructure 1) (square 0)
      fun _ => circle := fun h =>
  not_isSmoothlyRegular_square _ _ (h _ _ incl (isHolomorphicPolygon_incl _))

/-- Nor is it in a family in which the vertices rest. -/
theorem not_isTransverseFamily_circle :
    ¬ IsTransverseFamily (X := Fin 1 → ℂ) (fun _ : ℝ => standardStructure 1) (fun _ => square 0)
      (fun _ => circle) {0} := fun h =>
  not_isSmoothlyTransverse_circle ((isTransverseFamily_const_iff (singleton_nonempty 0)).1 h)

end Circle

section Lines

variable {m : ℕ}

/-- The lines through the origin of the plane, each turned by `π / (m + 2)` from the one before. -/
def lines (m : ℕ) (k : Fin (m + 2)) : Set (Fin 1 → ℂ) := line (π * k / (m + 2 : ℕ))

theorem zero_mem_line (θ : ℝ) : (0 : Fin 1 → ℂ) ∈ line θ := by
  simp [line]

/-- The constant map at the origin is a holomorphic polygon with its sides on the lines. -/
theorem isHolomorphicPolygon_zero (P : PolygonVertices (m + 1)) :
    IsHolomorphicPolygon (X := Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (standardStructure 1) P (lines m) 0 0
      (ContinuousMap.const _ 0) := by
  refine ⟨⟨fun z _ => rfl, fun i z _ => rfl, fun j t _ z _ => zero_mem_line _⟩,
    fun z _ => standardStructure_apply_apply z, fun _ => 0, fun z => rfl, contMDiffOn_const,
    fun z _ => ?_⟩
  have h : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) (fun _ : ℂ => (0 : Fin 1 → ℂ)) z :
      ℂ →L[ℝ] Fin 1 → ℂ) = 0 := by
    rw [mfderiv_eq_fderiv]
    exact fderiv_const_apply _
  rw [h]
  exact (map_zero (standardStructure 1 z (0 : Fin 1 → ℂ))).symm

/-- **Example.** With their sides on lines that cross at the origin, in this order, all holomorphic
polygons are regular: triangles, rectangles and all others, for all positions of the vertices. -/
theorem isSmoothlyTransverse_lines (P : PolygonVertices (m + 1)) :
    IsSmoothlyTransverse (X := Fin 1 → ℂ) (standardStructure 1) P (lines m) := by
  intro x y u hu
  refine isSmoothlyRegular_plane_iff.2 ⟨hu, fun φ hφ hs => ?_⟩
  obtain ⟨g, hg, ht, hv, heq⟩ := exists_line_solution P hφ hs
  refine ⟨g, hg, fun j t htj => ?_, hv, heq⟩
  rw [diskExtension_eq_zero_of_lines hu _
    (mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t).le)]
  refine (mem_tangentVectors_line_iff (zero_mem_line _)).2 ?_
  have e : ((m + 2 : ℕ) : ℝ) = (m + 1 : ℕ) + 1 := by push_cast; ring
  change (g _ * cexp (-((π * j / (m + 2 : ℕ) : ℝ) * I))).im = 0
  rw [e]
  exact ht j t htj

/-- The same for all positions of the vertices at once. -/
theorem isTransverseFamily_lines {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (P : Λ → PolygonVertices (m + 1)) (S : Set Λ) :
    IsTransverseFamily (X := Fin 1 → ℂ) (fun _ => standardStructure 1) P (lines m) S :=
  fun l _ x y u hu =>
    isRegularInFamily_of_isSmoothlyRegular (isSmoothlyTransverse_lines (P l) x y u hu)

/-- **Example.** The constant polygon at the point where the lines cross is regular. -/
theorem isSmoothlyRegular_const_lines (P : PolygonVertices (m + 1)) :
    IsSmoothlyRegular (X := Fin 1 → ℂ) (fun _ _ => I • ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) P
      (fun k => {p | (p 0 * cexp (-((π * k / (m + 2 : ℕ) : ℝ) * I))).im = 0}) 0 0
      (ContinuousMap.const _ 0) :=
  isSmoothlyTransverse_lines P 0 0 _ (isHolomorphicPolygon_zero P)

/-- It is regular in every family in which the vertices move. -/
theorem isRegularInFamily_const_lines {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (P : Λ → PolygonVertices (m + 1)) (l : Λ) :
    IsRegularInFamily (X := Fin 1 → ℂ) (fun _ _ _ => I • ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) P
      (fun k => {p | (p 0 * cexp (-((π * k / (m + 2 : ℕ) : ℝ) * I))).im = 0}) 0 0 l
      (ContinuousMap.const _ 0) :=
  isRegularInFamily_of_isSmoothlyRegular (isSmoothlyRegular_const_lines (P l))

end Lines

end

end Published2.HolomorphicPolygon.RegularSanity
