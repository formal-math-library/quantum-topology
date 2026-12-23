import Canon.Gauge.Connection
import Canon.Lemmas.StatementNotions.FlatOneForm.Heisenberg
import Canon.Lemmas.StatementNotions.FlatOneForm.KnizhnikZamolodchikov
import Canon.StatementNotions.FlatOneForm
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Tactic.NoncommRing

/-!
# Tests for flat one-forms

* Forms on the plane and on `𝕜ⁿ` that are flat only for the right signs and factors
  (`heisenberg_iff`, `plane_iff`, `const_iff`), and a form that fails to be smooth (`abs_iff`).
* For values in a finite-dimensional Lie algebra the derivatives are those of Mathlib
  (`finiteDimensional_iff`), and for matrices the equation is `dα + α ∧ α = 0` (`algebra_iff`).  It
  says that `∇_X ∇_Y - ∇_Y ∇_X = ∇_[X, Y]` for the covariant derivatives (`covariant_iff`), and that
  the connection on the trivial bundle is flat (`connection_iff`).
* Changes of coordinates and of the trivialisation keep forms flat (`comp`, `gauge_iff`); the forms
  `g⁻¹ dg` are flat (`inv_mul_fderiv`).
* The Knizhnik–Zamolodchikov form is flat (`knizhnikZamolodchikov`).  For three points this is
  equivalent to Kohno's relations between its coefficients (`threePoints_iff`).
-/

noncomputable section

open scoped ContDiff Manifold

namespace StatementNotions.FlatOneFormSanity

section Plane

variable {𝕜 L : Type*} [NontriviallyNormedField 𝕜] [LieRing L] [LieAlgebra 𝕜 L]

/-- **The sign and the factor of the bracket.**  If `[a, b] = c` commutes with `a`, the form
`a dx + (b + s x c) dy` is flat exactly for `(s + 1) c = 0`. -/
theorem heisenberg_iff {a b c : L} (hab : ⁅a, b⁆ = c) (hac : ⁅a, c⁆ = 0) (s : 𝕜) :
    IsFlatOneForm 𝕜 (fun (z : {_z : 𝕜 × 𝕜 // True}) u =>
      u.1 • a + u.2 • (b + (s * z.1.1) • c)) ↔ (s + 1) • c = 0 := by
  have h : ∀ (z : {_z : 𝕜 × 𝕜 // True}) (u : 𝕜 × 𝕜), u.1 • a + u.2 • (b + (s * z.1.1) • c) =
      ∑ i, heisenbergForm s i z u • ![a, b, c] i :=
    fun z u => (sum_heisenbergForm s a b c z.1 u).symm
  refine (isFlatOneForm_iff (T := ![a, b, c]) (f := heisenbergForm s) (by simp)
    (fun i => (contDiff_heisenbergForm s i).contDiffOn) h).trans ?_
  simp only [sum_fderiv_heisenbergForm, lie_heisenbergForm hab hac, ← add_smul, ← add_one_mul]
  constructor
  · intro h
    simpa using h ⟨0, trivial⟩ (1, 0) (0, 1)
  · intro h z u v
    rw [mul_comm, mul_smul, h, smul_zero]

/-- **The derivative.**  The form `(s x dy + t y dx) a` is flat exactly for `(s - t) a = 0`. -/
theorem plane_iff (a : L) (s t : 𝕜) :
    IsFlatOneForm 𝕜 (fun (z : {_z : 𝕜 × 𝕜 // True}) u =>
      (s * z.1.1 * u.2 + t * z.1.2 * u.1) • a) ↔ (s - t) • a = 0 := by
  let x : 𝕜 × 𝕜 →L[𝕜] 𝕜 := ContinuousLinearMap.fst 𝕜 𝕜 𝕜
  let y : 𝕜 × 𝕜 →L[𝕜] 𝕜 := ContinuousLinearMap.snd 𝕜 𝕜 𝕜
  let f : 𝕜 × 𝕜 →L[𝕜] 𝕜 × 𝕜 →L[𝕜] 𝕜 := (s • x).smulRight y + (t • y).smulRight x
  rw [isFlatOneForm_iff (ι := Unit) (T := fun _ => a) (f := fun _ => f) (by simp)
    (fun _ => f.contDiff.contDiffOn) fun z u => by simp [f, x, y]]
  simp only [ContinuousLinearMap.fderiv, smul_lie, lie_smul, lie_self, smul_zero, add_zero]
  constructor
  · intro h
    simpa [f, x, y] using h ⟨0, trivial⟩ (1, 0) (0, 1)
  · intro h z u v
    have h1 : ((u.1 * v.2 - v.1 * u.2) * (s - t)) • a = 0 := by rw [mul_smul, h, smul_zero]
    rw [← h1]
    simp [f, x, y]
    module

/-- **Constant coefficients.**  The form `∑ i, T i dxᵢ` on `𝕜ⁿ` is flat exactly when the `T i`
commute with each other. -/
theorem const_iff {n : ℕ} (T : Fin n → L) :
    IsFlatOneForm 𝕜 (fun (_ : {_z : Fin n → 𝕜 // True}) u => ∑ i, u i • T i) ↔
      ∀ i j, ⁅T i, T j⁆ = 0 := by
  rw [isFlatOneForm_iff (T := T) (f := fun i _ => ContinuousLinearMap.proj i) (by simp)
    (fun i => contDiffOn_const) fun z u => by simp]
  simp only [fderiv_const_apply, zero_apply, sub_self, zero_smul, Finset.sum_const_zero, zero_add]
  constructor
  · intro h i j
    simpa using h ⟨0, trivial⟩ (Pi.single i 1) (Pi.single j 1)
  · intro h z u v
    simp [sum_lie, lie_sum, h]

/-- **The domain** is open: there is no flat form on a single point of a line. -/
theorem not_isFlatOneForm_point (Ω : {z : 𝕜 // z = 0} → 𝕜 → L) : ¬ IsFlatOneForm 𝕜 Ω := fun h =>
  not_isOpen_singleton (0 : 𝕜) h.1

/-- **Smoothness.**  The form `|t| T dt` on the real line is flat for `T = 0` only. -/
theorem abs_iff [LieAlgebra ℝ L] (T : L) :
    IsFlatOneForm ℝ (fun (z : {_z : ℝ // True}) u => (|z.1| * u) • T) ↔ T = 0 := by
  constructor
  · rintro ⟨-, m, S, f, hf, h⟩
    refine (Module.forall_dual_apply_eq_zero_iff ℝ T).1 fun c => by_contra fun hc => ?_
    have h1 : (fun t : ℝ => |t|) = fun t => (c T)⁻¹ * ∑ i, f i t 1 * c (S i) := by
      funext t
      have := congrArg c (h ⟨t, trivial⟩ 1 0).1
      simp only [mul_one, map_smul, map_sum, smul_eq_mul] at this
      rw [← this]
      field_simp
    refine not_differentiableAt_abs_zero ?_
    change DifferentiableAt ℝ (fun t : ℝ => |t|) 0
    rw [h1]
    exact (DifferentiableAt.fun_sum fun i _ => (((hf i).contDiffAt (by simp)).differentiableAt
      (by simp)).clm_apply (differentiableAt_const 1) |>.mul_const _).const_mul _
  · rintro rfl
    exact (isFlatOneForm_iff (ι := Fin 0) (T := nofun) (f := nofun) (by simp) nofun (by simp)).2
      (by simp)

end Plane

section Values

variable {𝕜 E L F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [LieRing L] [LieAlgebra 𝕜 L] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [FiniteDimensional 𝕜 F] {p : E → Prop} {Ω : {z // p z} → E → L}

/-- **Finite-dimensional Lie algebras.**  For values in a Lie algebra with a norm, written by an
isomorphism `e` with a normed space, the derivatives are the usual ones. -/
theorem finiteDimensional_iff (e : L ≃ₗ[𝕜] F) (hp : IsOpen {z | p z}) {α : E → E →L[𝕜] F}
    (hα : ContDiffOn 𝕜 ∞ α {z | p z}) (h : ∀ z u, e (Ω z u) = α z u) :
    IsFlatOneForm 𝕜 Ω ↔ ∀ (z : {z // p z}) (u v : E),
      fderiv 𝕜 α z u v - fderiv 𝕜 α z v u + e ⁅Ω z u, Ω z v⁆ = 0 := by
  let b := Module.finBasis 𝕜 F
  let c : Fin (Module.finrank 𝕜 F) → F →L[𝕜] 𝕜 := fun i =>
    LinearMap.toContinuousLinearMap (b.coord i)
  let C : Fin (Module.finrank 𝕜 F) → (E →L[𝕜] F) →L[𝕜] E →L[𝕜] 𝕜 := fun i =>
    ContinuousLinearMap.compL 𝕜 E F 𝕜 (c i)
  have hsum : ∀ y : F, ∑ i, c i y • e.symm (b i) = e.symm y := fun y => by
    simp only [← map_smul, ← map_sum]
    exact congrArg e.symm (b.sum_repr y)
  have hd : ∀ (z : {z // p z}) i, fderiv 𝕜 (fun w => C i (α w)) z = (C i).comp (fderiv 𝕜 α z) :=
    fun z i => ((C i).hasFDerivAt.comp (z : E) (hasFDerivAt_of_contDiffOn hp hα z.2)).fderiv
  rw [isFlatOneForm_iff hp (T := fun i => e.symm (b i)) (f := fun i w => C i (α w))
    (fun i => (C i).contDiff.comp_contDiffOn hα) fun z u => ?_]
  · refine forall_congr' fun z => forall_congr' fun u => forall_congr' fun v => ?_
    simp only [hd]
    rw [← e.map_eq_zero_iff, map_add]
    refine Eq.congr (congrArg (· + _) ?_) rfl
    rw [← e.apply_symm_apply (fderiv 𝕜 α z u v - fderiv 𝕜 α z v u), ← hsum]
    simp [C]
  · exact (e.symm_apply_apply _).symm.trans ((congrArg e.symm (h z u)).trans (hsum _).symm)

end Values

section Pullback

variable {𝕜 E E' L : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [LieRing L] [LieAlgebra 𝕜 L] {p : E → Prop}
  {q : E' → Prop} {Ω : {z // p z} → E → L}

/-- **Changes of coordinates.**  The pullback of a flat form along a smooth map is flat. -/
theorem comp (hΩ : IsFlatOneForm 𝕜 Ω) (hq : IsOpen {w | q w}) {h : E' → E}
    (hh : ContDiffOn 𝕜 ∞ h {w | q w}) (hpq : ∀ w, q w → p (h w)) :
    IsFlatOneForm 𝕜 (fun (w : {w // q w}) u => Ω ⟨h w, hpq w w.2⟩ (fderiv 𝕜 h w u)) := by
  obtain ⟨hp, m, T, f, hf, H⟩ := hΩ
  have hh' : ContDiffOn 𝕜 ∞ (fderiv 𝕜 h) {w | q w} := hh.fderiv_of_isOpen hq (by simp)
  refine ⟨hq, m, T, fun i w => (f i (h w)).comp (fderiv 𝕜 h w), fun i =>
    ((hf i).comp hh hpq).clm_comp hh', fun w u v => ⟨(H _ _ 0).1, ?_⟩⟩
  have dh := hasFDerivAt_of_contDiffOn hq hh w.2
  have ddh := hasFDerivAt_of_contDiffOn hq hh' w.2
  have hsymm : fderiv 𝕜 (fderiv 𝕜 h) w u v = fderiv 𝕜 (fderiv 𝕜 h) w v u :=
    (hh.contDiffAt (hq.mem_nhds w.2)).isSymmSndFDerivAt
      (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)) u v
  have df := fun i => hasFDerivAt_of_contDiffOn hp (hf i) (hpq w w.2)
  have key : ∀ i u v, fderiv 𝕜 (fun w => (f i (h w)).comp (fderiv 𝕜 h w)) w u v =
      f i (h w) (fderiv 𝕜 (fderiv 𝕜 h) w u v) +
        fderiv 𝕜 (f i) (h w) (fderiv 𝕜 h w u) (fderiv 𝕜 h w v) := fun i u v =>
    DFunLike.congr_fun (DFunLike.congr_fun (((df i).comp _ dh).clm_comp ddh).fderiv u) v
  refine Eq.trans ?_ (H ⟨h w, hpq w w.2⟩ (fderiv 𝕜 h w u) (fderiv 𝕜 h w v)).2
  simp only [key, hsymm, add_sub_add_left_eq_sub]

end Pullback

section Curvature

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing A] [NormedAlgebra ℝ A]
  {G : Submonoid A}

/-- The curvature of a connection on the trivial bundle over a normed space, in coordinates. -/
theorem exists_curvature (B : Gauge.Connection 𝓘(ℝ, E) E G) :
    ∃ α : E → E →L[ℝ] A, ContDiff ℝ ∞ α ∧ (∀ x u : E, α x u = B x ![u]) ∧ ∀ x u v : E,
      B.curvature x ![u, v] =
        fderiv ℝ α x u v - fderiv ℝ α x v u + (α x u * α x v - α x v * α x u) := by
  let e : (E [⋀^Fin 1]→L[ℝ] A) ≃ₗᵢ[ℝ] E →L[ℝ] A :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).symm
  let β : E → E [⋀^Fin 1]→L[ℝ] A := B.toFun
  have hβ : ContDiff ℝ ∞ β := (Manifold.isSmoothForm_self_iff B.toFun).1 B.smooth'
  have he : ∀ (a : E [⋀^Fin 1]→L[ℝ] A) (u : E), e a u = a ![u] := fun a u =>
    congrArg a (Matrix.cons_fin_one u _).symm
  refine ⟨e ∘ β, e.contDiff.comp hβ, fun x u => he _ _, fun x u v => ?_⟩
  have h1 : Manifold.extDeriv 𝓘(ℝ, E) B.toFun x ![u, v] =
      fderiv ℝ β x u ![v] - fderiv ℝ β x v ![u] := by
    have h0 : Fin.removeNth (0 : Fin 2) ![u, v] = ![v] := List.ofFn_inj.1 rfl
    have h1 : Fin.removeNth (1 : Fin 2) ![u, v] = ![u] := List.ofFn_inj.1 rfl
    refine (congrArg (fun η : E [⋀^Fin 2]→L[ℝ] A => η ![u, v])
      (congrFun (Manifold.extDeriv_self β) x)).trans
        ((ContinuousAlternatingMap.alternatizeUncurryFin_apply (fderiv ℝ β x) ![u, v]).trans ?_)
    rw [Fin.sum_univ_two, h0, h1]
    simp [sub_eq_add_neg]
  rw [e.comp_fderiv]
  refine (congrArg₂ (· + ·) h1 (Manifold.wedgeOne_apply_one (ContinuousLinearMap.mul ℝ A)
    B.toFun B.toFun x u v)).trans ?_
  exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (he _ _).symm (he _ _).symm) <|
    congrArg₂ (· - ·) (congrArg₂ (· * ·) (he _ _).symm (he _ _).symm)
      (congrArg₂ (· * ·) (he _ _).symm (he _ _).symm)

end Curvature

section Algebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Matrices.**  For values in a finite-dimensional algebra, such as an algebra of matrices, with
the commutator, the equation is `dα + α ∧ α = 0`. -/
theorem algebra_iff {𝕜 E A : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedRing A] [NormedAlgebra 𝕜 A]
    [FiniteDimensional 𝕜 A] {p : E → Prop} (hp : IsOpen {z | p z}) {α : E → E →L[𝕜] A}
    (hα : ContDiffOn 𝕜 ∞ α {z | p z}) :
    IsFlatOneForm 𝕜 (fun (z : {z // p z}) u => α z u) ↔ ∀ (z : {z // p z}) (u v : E),
      fderiv 𝕜 α z u v - fderiv 𝕜 α z v u + (α z u * α z v - α z v * α z u) = 0 :=
  finiteDimensional_iff (LinearEquiv.refl 𝕜 A) hp hα fun _ _ => rfl

/-- **Covariant derivatives.**  A matrix `α` of one-forms is flat exactly when the covariant
derivatives `∇_X = ∂_X + α(X)` of vector-valued functions satisfy `∇_X ∇_Y - ∇_Y ∇_X = ∇_[X, Y]`. -/
theorem covariant_iff {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] {p : E → Prop}
    (hp : IsOpen {z | p z}) {α : E → E →L[𝕜] F →L[𝕜] F} (hα : ContDiffOn 𝕜 ∞ α {z | p z}) :
    IsFlatOneForm 𝕜 (fun (z : {z // p z}) u => α z u) ↔
      ∀ (σ : E → F) (X Y : E → E), ContDiffOn 𝕜 ∞ σ {z | p z} → ContDiffOn 𝕜 ∞ X {z | p z} →
        ContDiffOn 𝕜 ∞ Y {z | p z} → ∀ z : {z // p z},
          let D (X : E → E) (τ : E → F) (w : E) : F := fderiv 𝕜 τ w (X w) + α w (X w) (τ w)
          D X (D Y σ) z - D Y (D X σ) z = D (VectorField.lieBracket 𝕜 X Y) σ z := by
  have : FiniteDimensional 𝕜 (F →L[𝕜] F) :=
    (LinearMap.toContinuousLinearMap (𝕜 := 𝕜) (E := F) (F' := F)).finiteDimensional
  have dα := fun z : {z // p z} => hasFDerivAt_of_contDiffOn hp hα z.2
  have key : ∀ (σ : E → F) (X Y : E → E), ContDiffOn 𝕜 ∞ σ {z | p z} → ContDiffOn 𝕜 ∞ Y {z | p z} →
      ∀ z : {z // p z}, fderiv 𝕜 (fun w => fderiv 𝕜 σ w (Y w) + α w (Y w) (σ w)) z (X z) +
        α z (X z) (fderiv 𝕜 σ z (Y z) + α z (Y z) (σ z)) =
          fderiv 𝕜 (fderiv 𝕜 σ) z (X z) (Y z) + (fderiv 𝕜 σ z (fderiv 𝕜 Y z (X z)) +
            α z (fderiv 𝕜 Y z (X z)) (σ z)) +
              (α z (Y z) (fderiv 𝕜 σ z (X z)) + α z (X z) (fderiv 𝕜 σ z (Y z))) +
                (fderiv 𝕜 α z (X z) (Y z) + α z (X z) * α z (Y z)) (σ z) := by
    intro σ X Y hσ hY z
    have dσ := hasFDerivAt_of_contDiffOn hp hσ z.2
    have ddσ := hasFDerivAt_of_contDiffOn hp (hσ.fderiv_of_isOpen hp (m := ∞) (by simp)) z.2
    have dY := hasFDerivAt_of_contDiffOn hp hY z.2
    refine (congrArg (· + _) (DFunLike.congr_fun ((ddσ.clm_apply dY).add
      (((dα z).clm_apply dY).clm_apply dσ)).fderiv (X z))).trans ?_
    simp
    abel
  rw [algebra_iff hp hα]
  constructor
  · intro h σ X Y hσ hX hY z
    have hsymm : fderiv 𝕜 (fderiv 𝕜 σ) z (X z) (Y z) = fderiv 𝕜 (fderiv 𝕜 σ) z (Y z) (X z) :=
      (hσ.contDiffAt (hp.mem_nhds z.2)).isSymmSndFDerivAt
        (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)) _ _
    have h1 := DFunLike.congr_fun (h z (X z) (Y z)) (σ z)
    refine (congrArg₂ (· - ·) (key σ X Y hσ hY z) (key σ Y X hσ hX z)).trans ?_
    rw [← sub_eq_zero, ← show _ = (0 : F) from h1, hsymm]
    simp [VectorField.lieBracket]
    abel
  · intro h z u v
    refine ContinuousLinearMap.ext fun x => ?_
    have h1 := (congrArg₂ (· - ·) (key (fun _ => x) (fun _ => u) (fun _ => v) contDiffOn_const
      contDiffOn_const z) (key (fun _ => x) (fun _ => v) (fun _ => u) contDiffOn_const
        contDiffOn_const z)).symm.trans (h (fun _ => x) (fun _ => u) (fun _ => v) contDiffOn_const
          contDiffOn_const contDiffOn_const z)
    simp [VectorField.lieBracket] at h1
    refine Eq.trans ?_ h1
    simp
    abel

/-- **Changes of trivialisation.**  For a smooth function `g` with invertible values, the form
`g⁻¹ α g + g⁻¹ dg` is flat exactly when `α` is. -/
theorem gauge_iff {𝕜 E A : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedRing A] [NormedAlgebra 𝕜 A] [FiniteDimensional 𝕜 A] {p : E → Prop}
    (hp : IsOpen {z | p z}) {α : E → E →L[𝕜] A} (hα : ContDiffOn 𝕜 ∞ α {z | p z}) {g h : E → A}
    (hg : ContDiffOn 𝕜 ∞ g {z | p z}) (hh : ContDiffOn 𝕜 ∞ h {z | p z})
    (h1 : ∀ z, p z → h z * g z = 1) (h2 : ∀ z, p z → g z * h z = 1) :
    IsFlatOneForm 𝕜 (fun (z : {z // p z}) u => h z * (α z u * g z + fderiv 𝕜 g z u)) ↔
      IsFlatOneForm 𝕜 (fun (z : {z // p z}) u => α z u) := by
  let M := ContinuousLinearMap.mul 𝕜 A
  let β : E → E →L[𝕜] A := fun w => (M (h w)).comp ((M.flip (g w)).comp (α w) + fderiv 𝕜 g w)
  have hg' : ContDiffOn 𝕜 ∞ (fderiv 𝕜 g) {z | p z} := hg.fderiv_of_isOpen hp (by simp)
  have hβ : ContDiffOn 𝕜 ∞ β {z | p z} :=
    (M.contDiff.comp_contDiffOn hh).clm_comp (((M.flip.contDiff.comp_contDiffOn hg).clm_comp
      hα).add hg')
  refine (algebra_iff hp hβ).trans (Iff.trans ?_ (algebra_iff hp hα).symm)
  refine forall_congr' fun z => forall_congr' fun u => forall_congr' fun v => ?_
  have dα := hasFDerivAt_of_contDiffOn hp hα z.2
  have dg := hasFDerivAt_of_contDiffOn hp hg z.2
  have dh := hasFDerivAt_of_contDiffOn hp hh z.2
  have ddg := hasFDerivAt_of_contDiffOn hp hg' z.2
  have hsymm : fderiv 𝕜 (fderiv 𝕜 g) z u v = fderiv 𝕜 (fderiv 𝕜 g) z v u :=
    (hg.contDiffAt (hp.mem_nhds z.2)).isSymmSndFDerivAt
      (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)) u v
  have hinv : ∀ u, fderiv 𝕜 h z u = -(h z * fderiv 𝕜 g z u * h z) := by
    intro u
    have h3 := (dh.mul' dg).unique ((hasFDerivAt_const (1 : A) (z : E)).congr_of_eventuallyEq
      (by filter_upwards [hp.mem_nhds z.2] with w hw using h1 w hw))
    have h4 := congrArg (· * h z) (DFunLike.congr_fun h3 u)
    simp only [add_apply, smul_apply, zero_apply, zero_mul, add_mul, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_assoc, h2 z z.2, mul_one] at h4
    rw [mul_assoc]
    exact eq_neg_of_add_eq_zero_right h4
  have dβ : ∀ u v, fderiv 𝕜 β z u v = h z * (fderiv 𝕜 α z u v * g z + α z v * fderiv 𝕜 g z u +
      fderiv 𝕜 (fderiv 𝕜 g) z u v) -
        h z * fderiv 𝕜 g z u * (h z * (α z v * g z + fderiv 𝕜 g z v)) := by
    intro u v
    have h5 := ((M.hasFDerivAt.comp (z : E) dh).clm_comp (((M.flip.hasFDerivAt.comp (z : E)
      dg).clm_comp dα).add ddg)).fderiv
    refine (DFunLike.congr_fun (DFunLike.congr_fun h5 u) v).trans ?_
    simp [M, hinv]
    noncomm_ring
  have h2' : ∀ x, g z * (h z * x) = x := fun x => by rw [← mul_assoc, h2 z z.2, one_mul]
  have key : fderiv 𝕜 β z u v - fderiv 𝕜 β z v u + (β z u * β z v - β z v * β z u) =
      h z * (fderiv 𝕜 α z u v - fderiv 𝕜 α z v u + (α z u * α z v - α z v * α z u)) * g z := by
    have h5 : ∀ u, β z u = h z * (α z u * g z + fderiv 𝕜 g z u) := fun _ => rfl
    simp only [dβ, h5, hsymm, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, h2']
    abel
  refine ⟨fun H => ?_, fun H => by rw [key, H, mul_zero, zero_mul]⟩
  rw [key] at H
  have h6 := congrArg (fun x => g z * (x * h z)) H
  simpa only [mul_assoc, h2 z z.2, mul_one, h2', zero_mul, mul_zero] using h6

/-- **The sign convention.**  For a smooth function `g` with invertible values the form `g⁻¹ dg` is
flat. -/
theorem inv_mul_fderiv {𝕜 E A : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedRing A] [NormedAlgebra 𝕜 A] [FiniteDimensional 𝕜 A] {p : E → Prop}
    (hp : IsOpen {z | p z}) {g h : E → A} (hg : ContDiffOn 𝕜 ∞ g {z | p z})
    (hh : ContDiffOn 𝕜 ∞ h {z | p z}) (h1 : ∀ z, p z → h z * g z = 1)
    (h2 : ∀ z, p z → g z * h z = 1) :
    IsFlatOneForm 𝕜 (fun (z : {z // p z}) u => h z * fderiv 𝕜 g z u) := by
  have h0 := (gauge_iff (α := fun _ => 0) hp contDiffOn_const hg hh h1 h2).2
    ((algebra_iff hp contDiffOn_const).2 (by simp))
  simpa using h0

/-- **Connections.**  A connection on the trivial bundle over a normed space, for a group of
matrices, is flat exactly when its form is. -/
theorem connection_iff {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing A]
    [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {G : Submonoid A}
    (B : Gauge.Connection 𝓘(ℝ, E) E G) :
    IsFlatOneForm ℝ (fun (z : {_z : E // True}) u => B z.1 ![u]) ↔ B.IsFlat := by
  obtain ⟨α, hα, h, hB⟩ := exists_curvature B
  simp only [← h]
  rw [algebra_iff (by simp) hα.contDiffOn]
  refine ⟨fun H x => ContinuousAlternatingMap.ext fun w => ?_, fun H x u v => ?_⟩
  · have hw : w = ![w 0, w 1] := List.ofFn_inj.1 rfl
    rw [hw]
    exact (hB x (w 0) (w 1)).trans (H ⟨x, trivial⟩ (w 0) (w 1))
  · rw [← hB, H]
    rfl

end Algebra

section KnizhnikZamolodchikov

open ChordDiagram.DrinfeldKohnoLieAlgebra

/-- **The Knizhnik–Zamolodchikov form.** -/
theorem knizhnikZamolodchikov (n : ℕ) :
    IsFlatOneForm ℂ (fun (z : {q : Fin n → ℂ // ∀ i j, i ≠ j → q i ≠ q j}) u =>
      ∑ a : {a : Fin n × Fin n // a.1 < a.2},
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          KnizhnikZamolodchikov.oneForm a.1.1 a.1.2 a.2.ne z u) • gen ℂ a.1.1 a.1.2 a.2.ne) :=
  isFlatOneForm_knizhnikZamolodchikov fun _ _ => rfl

/-- **Kohno's relations.**  On the triples of distinct complex numbers, the form
`a dlog(z₀ - z₁) + b dlog(z₀ - z₂) + c dlog(z₁ - z₂)` is flat exactly for `[a, b + c] = 0` and
`[a + b, c] = 0`. -/
theorem threePoints_iff {L : Type*} [LieRing L] [LieAlgebra ℂ L] (a b c : L) :
    IsFlatOneForm ℂ (fun (z : {q : Fin 3 → ℂ // ∀ i j, i ≠ j → q i ≠ q j}) u =>
      ((u 0 - u 1) / (z.1 0 - z.1 1)) • a + ((u 0 - u 2) / (z.1 0 - z.1 2)) • b +
        ((u 1 - u 2) / (z.1 1 - z.1 2)) • c) ↔ ⁅a, b + c⁆ = 0 ∧ ⁅a + b, c⁆ = 0 := by
  rw [isFlatOneForm_iff (isOpen_distinct 3) (ι := Fin 3) (T := ![a, b, c])
    (f := ![logForm 1 0 1, logForm 1 0 2, logForm 1 1 2]) (fun i => ?_) fun z u => ?_]
  · have key : ∀ x y z x' y' z' : ℂ, ⁅x • a + y • b + z • c, x' • a + y' • b + z' • c⁆ =
        (x * y' - x' * y) • ⁅a, b⁆ + (x * z' - x' * z) • ⁅a, c⁆ + (y * z' - y' * z) • ⁅b, c⁆ := by
      intro x y z x' y' z'
      have h1 : ⁅b, a⁆ = -⁅a, b⁆ := (lie_skew b a).symm
      have h2 : ⁅c, a⁆ = -⁅a, c⁆ := (lie_skew c a).symm
      have h3 : ⁅c, b⁆ = -⁅b, c⁆ := (lie_skew c b).symm
      simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h1, h2, h3]
      module
    have h0 : ∀ (z : {q : Fin 3 → ℂ // ∀ i j, i ≠ j → q i ≠ q j}) (u v : Fin 3 → ℂ),
        ∑ i, (fderiv ℂ (![logForm 1 0 1, logForm 1 0 2, logForm 1 1 2] i) z u v -
          fderiv ℂ (![logForm 1 0 1, logForm 1 0 2, logForm 1 1 2] i) z v u) •
            ![a, b, c] i = 0 := by
      intro z u v
      simp [Fin.sum_univ_three, fderiv_logForm_comm 1 (z.2 0 1 (by decide)) u v,
        fderiv_logForm_comm 1 (z.2 0 2 (by decide)) u v,
        fderiv_logForm_comm 1 (z.2 1 2 (by decide)) u v]
    simp only [h0, key, zero_add]
    constructor
    · intro h
      have h1 := h ⟨![2, 1, 0], fun i j => by fin_cases i <;> fin_cases j <;> norm_num⟩
        ![1, 0, 0] ![0, 1, 0]
      have h2 := h ⟨![-1, 1, 0], fun i j => by fin_cases i <;> fin_cases j <;> norm_num⟩
        ![1, 0, 0] ![0, 1, 0]
      simp only [Matrix.cons_val] at h1 h2
      norm_num at h1 h2
      rw [← lie_skew c b] at h2
      rw [lie_add, add_lie]
      constructor
      · linear_combination (norm := module) (4 / 3 : ℂ) • h1 + (2 / 3 : ℂ) • h2
      · linear_combination (norm := module) (2 / 3 : ℂ) • h1 - (2 / 3 : ℂ) • h2
    · rintro ⟨h1, h2⟩ z u v
      have h3 : ⁅a, b⁆ = -⁅a, c⁆ := eq_neg_of_add_eq_zero_left (by rw [← lie_add, h1])
      have h4 : ⁅b, c⁆ = -⁅a, c⁆ := eq_neg_of_add_eq_zero_right (by rw [← add_lie, h2])
      have e1 := sub_ne_zero.2 (z.2 0 1 (by decide))
      have e2 := sub_ne_zero.2 (z.2 0 2 (by decide))
      have e3 := sub_ne_zero.2 (z.2 1 2 (by decide))
      rw [h3, h4]
      simp only [smul_neg, ← neg_smul, ← add_smul]
      refine smul_eq_zero_of_left ?_ _
      have e4 : z.1 0 - z.1 2 = (z.1 0 - z.1 1) + (z.1 1 - z.1 2) := by ring
      field_simp
      ring
  · fin_cases i
    · exact contDiffOn_logForm 1 (by decide)
    · exact contDiffOn_logForm 1 (by decide)
    · exact contDiffOn_logForm 1 (by decide)
  · simp [Fin.sum_univ_three, logForm, div_eq_inv_mul]

end KnizhnikZamolodchikov

end StatementNotions.FlatOneFormSanity

end
