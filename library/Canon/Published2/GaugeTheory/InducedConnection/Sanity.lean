import Canon.Published2.GaugeTheory.InducedConnection
import Canon.Published2.GaugeTheory.GaugeGroup
import Canon.Lemmas.Gauge.SpecialLinearTwo
import Canon.Lemmas.Gauge.VectorSpace
import Canon.Lemmas.Manifold.DifferentialForm.CompLinear
import Canon.Manifold.DifferentialForm.Sanity

/-!
# Tests of induced connections

* There is at most one induced connection.  There is one if the homomorphism has a linear
  differential `D`, and its form is `D ∘ A`.
* The identity, which induces no other connection; composites, inclusions, the trivial connection.
* A differential preserves brackets, so the induced connection has the curvature `D ∘ F`.  If `A` is
  flat, so is the induced connection.
* Values: homomorphisms of algebras; the determinant of `2 × 2` matrices induces the trace.
-/

namespace Published2.GaugeTheory.InducedConnectionSanity

open Gauge
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℝ 𝔹]
  {𝔻 : Type*} [NormedRing 𝔻] [NormedAlgebra ℝ 𝔻]
  {G : Submonoid 𝔸} {G' : Submonoid 𝔹} {G'' : Submonoid 𝔻}
  {A : Connection I M G} {A' B' : Connection I M G'} {A'' : Connection I M G''}

/-- In a complete algebra an element is determined by its one-parameter group. -/
theorem eq_of_exp_smul_eq [CompleteSpace 𝔹] {X Y : 𝔹}
    (h : ∀ t : ℝ, NormedSpace.exp (t • X) = NormedSpace.exp (t • Y)) : X = Y := by
  have h1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Y)) Y 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) Y (0 : ℝ)
  rw [funext h] at h1
  exact h1.unique h2

/-- There is at most one induced connection. -/
theorem eq_of_isInducedConnection [CompleteSpace 𝔹] {h : G →* G'} (hA : IsInducedConnection h A A')
    (hB : IsInducedConnection h A B') : A' = B' := by
  have key : A'.toFun = B'.toFun := funext fun x => ContinuousAlternatingMap.ext fun v =>
    eq_of_exp_smul_eq fun t => (hA x v t).symm.trans (hB x v t)
  cases A'
  cases B'
  congr

/-- If the homomorphism `h` has the differential `D`, the induced connection exists, and a
connection is the induced one exactly when its form is `D ∘ A`. -/
theorem exists_isInducedConnection (h : G →* G') (D : 𝔸 →L[ℝ] 𝔹)
    (hD : ∀ (X : 𝔸) (hX : X ∈ lieAlgebra G) (t : ℝ),
      (h ⟨NormedSpace.exp (t • X), hX t⟩ : 𝔹) = NormedSpace.exp (t • D X)) (A : Connection I M G) :
    ∃ A' : Connection I M G', IsInducedConnection h A A' ∧ ∀ x v, A' x v = D (A x v) :=
  ⟨{ toFun := fun x => D.compContinuousAlternatingMap (A x)
     smooth' :=
      Manifold.DifferentialFormSanity.isSmoothForm_compContinuousAlternatingMap D A.smooth'
     mem_lieAlgebra' := fun x v t => hD _ (A.mem_lieAlgebra' x v) t ▸ (h _).2 },
    fun x v t => hD _ (A.mem_lieAlgebra' x v) t, fun _ _ => rfl⟩

/-- The identity induces the same connection and no other one. -/
theorem isInducedConnection_id_iff [CompleteSpace 𝔸] {A B : Connection I M G} :
    IsInducedConnection (.id G) A B ↔ A = B := by
  have h (A : Connection I M G) : IsInducedConnection (.id G) A A := fun _ _ _ => rfl
  exact ⟨eq_of_isInducedConnection (h A), fun e => e ▸ h A⟩

/-- A composite of homomorphisms induces the composite. -/
theorem comp {h : G →* G'} {h' : G' →* G''} (hA : IsInducedConnection h A A')
    (hA' : IsInducedConnection h' A' A'') : IsInducedConnection (h'.comp h) A A'' := by
  intro x v t
  rw [← hA' x v t, MonoidHom.comp_apply]
  congr 2
  exact Subtype.ext (hA x v t)

/-- The inclusion into a larger group of matrices induces the extension of the connection. -/
theorem isInducedConnection_inclusion {K : Submonoid 𝔸} (h : G ≤ K) (A : Connection I M G) :
    IsInducedConnection (Submonoid.inclusion h) A (extendConnection h A) :=
  fun _ _ _ => rfl

/-- The trivial connection induces the trivial connection. -/
theorem isInducedConnection_trivial (h : G →* G') :
    IsInducedConnection h (Connection.trivial I M G) (Connection.trivial I M G') := by
  intro x v t
  have h0 : t • (Connection.trivial I M G') x v = 0 := smul_zero t
  have h1 : t • (Connection.trivial I M G) x v = 0 := smul_zero t
  rw [h0, NormedSpace.exp_zero]
  have h2 : (⟨NormedSpace.exp (t • (Connection.trivial I M G) x v),
      (Connection.trivial I M G).mem_lieAlgebra' x v t⟩ : G) = 1 :=
    Subtype.ext ((congrArg NormedSpace.exp h1).trans NormedSpace.exp_zero)
  rw [h2, map_one]
  rfl

/-! ### Curvature -/

/-- The derivative at `0` of the conjugates of `Y` by the one-parameter group of `X` is the bracket
of `X` and `Y`. -/
theorem hasDerivAt_conj [CompleteSpace 𝔸] (X Y : 𝔸) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X) * Y * NormedSpace.exp (-(s • X)))
      (X * Y - Y * X) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ => NormedSpace.exp (-(s • X))) (-X) 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) (0 : ℝ)
  exact ((h1.mul_const Y).mul h2).congr_deriv (by simp [sub_eq_add_neg])

/-- Conjugation by the one-parameter group of `X` commutes with the exponential. -/
theorem exp_smul_conj [CompleteSpace 𝔸] (X Y : 𝔸) (s t : ℝ) :
    NormedSpace.exp (t • (NormedSpace.exp (s • X) * Y * NormedSpace.exp (-(s • X)))) =
      NormedSpace.exp (s • X) * NormedSpace.exp (t • Y) * NormedSpace.exp (-(s • X)) := by
  let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have inv (Z : 𝔸) : NormedSpace.exp Z * NormedSpace.exp (-Z) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl Z).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  have inv' : NormedSpace.exp (-(s • X)) * NormedSpace.exp (s • X) = 1 := by
    simpa using inv (-(s • X))
  have h := NormedSpace.exp_units_conj ⟨_, _, inv (s • X), inv'⟩ (t • Y)
  rw [← smul_mul_assoc, ← mul_smul_comm]
  exact h

/-- The differential of a homomorphism preserves brackets. -/
theorem map_bracket [CompleteSpace 𝔸] [CompleteSpace 𝔹] (h : G →* G') (D : 𝔸 →L[ℝ] 𝔹)
    (hD : ∀ (X : 𝔸) (hX : X ∈ lieAlgebra G) (t : ℝ),
      (h ⟨NormedSpace.exp (t • X), hX t⟩ : 𝔹) = NormedSpace.exp (t • D X))
    {X Y : 𝔸} (hX : X ∈ lieAlgebra G) (hY : Y ∈ lieAlgebra G) :
    D (X * Y - Y * X) = D X * D Y - D Y * D X := by
  have key (s : ℝ) : D (NormedSpace.exp (s • X) * Y * NormedSpace.exp (-(s • X))) =
      NormedSpace.exp (s • D X) * D Y * NormedSpace.exp (-(s • D X)) := by
    have hG : NormedSpace.exp (-(s • X)) ∈ G := neg_smul s X ▸ hX (-s)
    have hc : NormedSpace.exp (s • X) * Y * NormedSpace.exp (-(s • X)) ∈ lieAlgebra G := fun t =>
      exp_smul_conj X Y s t ▸ G.mul_mem (G.mul_mem (hX s) (hY t)) hG
    refine eq_of_exp_smul_eq fun t => ?_
    have e1 : (⟨_, hc t⟩ : G) = ⟨_, hX s⟩ * ⟨_, hY t⟩ * ⟨_, hG⟩ :=
      Subtype.ext (exp_smul_conj X Y s t)
    have e2 : (h ⟨_, hG⟩ : 𝔹) = NormedSpace.exp (-(s • D X)) := by
      rw [← neg_smul s (D X), ← hD X hX (-s)]
      exact congrArg (fun g => (h g : 𝔹))
        (Subtype.ext (congrArg NormedSpace.exp (neg_smul s X).symm))
    rw [← hD _ hc t, e1, map_mul, map_mul, exp_smul_conj, ← hD X hX s, ← hD Y hY t, ← e2]
    rfl
  have h1 := D.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_conj X Y)
  have h2 := hasDerivAt_conj (D X) (D Y)
  rw [← funext key] at h2
  exact h1.unique h2

/-- If the homomorphism has the differential `D`, the curvature of the induced connection is the
curvature of the connection followed by `D`. -/
theorem curvature_of_isInducedConnection [CompleteSpace 𝔸] [CompleteSpace 𝔹] {h : G →* G'}
    (D : 𝔸 →L[ℝ] 𝔹) (hD : ∀ (X : 𝔸) (hX : X ∈ lieAlgebra G) (t : ℝ),
      (h ⟨NormedSpace.exp (t • X), hX t⟩ : 𝔹) = NormedSpace.exp (t • D X))
    (hA : IsInducedConnection h A A') (x : M) :
    A'.curvature x = D.compContinuousAlternatingMap (A.curvature x) := by
  obtain ⟨B', hB, hB'⟩ := exists_isInducedConnection h D hD A
  obtain rfl := eq_of_isInducedConnection hA hB
  have e : A'.toFun = fun y => D.compContinuousAlternatingMap (A y) :=
    funext fun y => ContinuousAlternatingMap.ext (hB' y)
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  have h1 : Manifold.extDeriv I A'.toFun x v = D (Manifold.extDeriv I A.toFun x v) := by
    rw [e, Manifold.extDeriv_comp_continuousLinearMap D A.smooth' x]
    rfl
  have h2 := map_bracket h D hD (A.mem_lieAlgebra' x ![v 0]) (A.mem_lieAlgebra' x ![v 1])
  change Manifold.extDeriv I A'.toFun x v +
      Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ 𝔹) A'.toFun A'.toFun x v =
    D (Manifold.extDeriv I A.toFun x v +
      Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ 𝔸) A.toFun A.toFun x v)
  rw [h1, map_add, hv, Manifold.wedgeOne_apply_one, Manifold.wedgeOne_apply_one]
  simp only [ContinuousLinearMap.mul_apply']
  rw [h2, hB', hB']

/-- A flat connection induces a flat connection. -/
theorem isFlat_of_isInducedConnection [CompleteSpace 𝔸] [CompleteSpace 𝔹] {h : G →* G'}
    (D : 𝔸 →L[ℝ] 𝔹) (hD : ∀ (X : 𝔸) (hX : X ∈ lieAlgebra G) (t : ℝ),
      (h ⟨NormedSpace.exp (t • X), hX t⟩ : 𝔹) = NormedSpace.exp (t • D X))
    (hA : IsInducedConnection h A A') (hF : A.IsFlat) : A'.IsFlat := by
  intro x
  rw [curvature_of_isInducedConnection D hD hA, hF x]
  exact ContinuousAlternatingMap.ext fun v => map_zero D

/-! ### Values -/

/-- **Example.** A homomorphism `f` of algebras which sends `G` to `G'` induces the connection with
the form `f ∘ A`: it is its own differential. -/
theorem isInducedConnection_algHom_iff [CompleteSpace 𝔸] [CompleteSpace 𝔹] (f : 𝔸 →ₐ[ℝ] 𝔹)
    (hf : Continuous f) (hG : ∀ g ∈ G, f g ∈ G') :
    IsInducedConnection (((f : 𝔸 →* 𝔹).comp G.subtype).codRestrict G' fun g => hG g g.2) A A' ↔
      ∀ x v, A' x v = f (A x v) := by
  let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  let : NormedAlgebra ℚ 𝔹 := .restrictScalars ℚ ℝ 𝔹
  have key (X : 𝔸) (t : ℝ) : f (NormedSpace.exp (t • X)) = NormedSpace.exp (t • f X) := by
    rw [← map_smul, NormedSpace.map_exp f hf]
  constructor
  · intro h x v
    exact eq_of_exp_smul_eq fun t => (h x v t).symm.trans (key _ t)
  · intro h x v t
    rw [h x v]
    exact key _ t

open scoped Matrix.Norms.L2Operator

/-- The determinant, as a homomorphism from the complex `2 × 2` matrices to the complex numbers. -/
noncomputable def detHom :
    (⊤ : Submonoid (Matrix (Fin 2) (Fin 2) ℂ)) →* (⊤ : Submonoid ℂ) :=
  (Matrix.detMonoidHom.comp (Submonoid.subtype _)).codRestrict _ fun _ => trivial

/-- **Example.** The determinant induces the trace of a connection. -/
theorem isInducedConnection_detHom_iff
    {A : Connection I M (⊤ : Submonoid (Matrix (Fin 2) (Fin 2) ℂ))}
    {A' : Connection I M (⊤ : Submonoid ℂ)} :
    IsInducedConnection detHom A A' ↔ ∀ x v, A' x v = (A x v).trace := by
  have key (X : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) :
      (NormedSpace.exp (t • X)).det = NormedSpace.exp (t • X.trace) := by
    rw [det_exp_fin_two, Matrix.trace_smul, Complex.exp_eq_exp_ℂ]
  constructor
  · intro h x v
    exact eq_of_exp_smul_eq fun t => (h x v t).symm.trans (key _ t)
  · intro h x v t
    rw [h x v]
    exact key _ t

end Published2.GaugeTheory.InducedConnectionSanity
