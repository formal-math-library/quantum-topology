import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.DifferentialForm.WedgeLeibniz
import Canon.Published2.ChernSimonsVariation
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Tests for the two-form of a path of connections

* `pathForm_apply`: the value on two tangent vectors.
* `chernSimons_cylinder`: on the cylinder `ℝ × F` over a vector space the Chern–Simons form of the
  path, as a connection without `dt`-part, is minus the two-form of the path on the pairs of vectors
  of `F`.
* `pathForm_affine`: for the straight path from `a` in the direction `b` the two-form is `⟨a ∧ b⟩`
  at every time; for a path that stands still it is zero.
* `chernSimons_variation`: along a straight path of abelian connections the change of the
  Chern–Simons form is twice the curvature term minus the exterior derivative of the two-form, so
  that for flat connections only the boundary counts.
* `pathForm_normalForm`: for connections `2πi (α dx + β dy) diag (1, -1)` on the torus, which is the
  normal form at the boundary of a knot exterior, the two-form is `-8π² (α β' - β α') dx ∧ dy`.
* `pathForm_plane`: the path `dx + (t + t²) dy` on the plane has the two-form `(1 + 2t) dx ∧ dy`.
-/

namespace Published2.ChernSimonsVariation.Sanity

open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {𝔸 : Type*} [NormedAddCommGroup 𝔸] [NormedSpace ℝ 𝔸]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The value on two tangent vectors `u`, `v`, for a path with the velocity `η'` at the time `t`. -/
theorem pathForm_apply (B : 𝔸 →L[ℝ] 𝔸 →L[ℝ] V)
    (η : ℝ → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸) (t : ℝ) (x : M)
    {η' : TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸}
    (h : HasDerivAt (F := E [⋀^Fin 1]→L[ℝ] 𝔸) (fun s => η s x) η' t) (u v : TangentSpace I x) :
    pathForm B η t x ![u, v] = B (η t x ![u]) (η' ![v]) - B (η t x ![v]) (η' ![u]) := by
  have e : deriv (fun s => η s x) t = η' := h.deriv
  rw [pathForm, Manifold.wedgeOne_apply_one, e]

/-- The two-form of the straight path `a + t b` is `⟨a ∧ b⟩` at every time. -/
theorem pathForm_affine (B : 𝔸 →L[ℝ] 𝔸 →L[ℝ] V) (hB : ∀ X Y, B X Y = B Y X)
    (a b : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸) (t : ℝ) (x : M) (u v : TangentSpace I x) :
    pathForm B (fun s => a + s • b) t x ![u, v] = Manifold.wedgeOne I B a b x ![u, v] := by
  have h : HasDerivAt (F := E [⋀^Fin 1]→L[ℝ] 𝔸) (fun s : ℝ => (a + s • b) x) (b x) t := by
    have h := ((hasDerivAt_id t).smul_const (show E [⋀^Fin 1]→L[ℝ] 𝔸 from b x)).const_add
      (show E [⋀^Fin 1]→L[ℝ] 𝔸 from a x)
    rw [one_smul] at h
    exact h
  rw [pathForm_apply B _ t x h, Manifold.wedgeOne_apply_one]
  have e : ∀ w : TangentSpace I x, (a + t • b) x ![w] = a x ![w] + t • b x ![w] := fun _ => rfl
  rw [e, e, map_add, map_add, map_smul, map_smul]
  simp only [add_apply, smul_apply]
  rw [hB (b x ![u])]
  abel

/-- A path that stands still has the two-form zero. -/
theorem pathForm_const (B : 𝔸 →L[ℝ] 𝔸 →L[ℝ] V)
    (a : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸) (t : ℝ) (x : M) (u v : TangentSpace I x) :
    pathForm B (fun _ => a) t x ![u, v] = 0 := by
  rw [pathForm_apply B _ t x (hasDerivAt_const t (show E [⋀^Fin 1]→L[ℝ] 𝔸 from a x))]
  change B (a x ![u]) 0 - B (a x ![v]) 0 = 0
  simp

variable [IsManifold I ∞ M]

/-- **The change of the Chern–Simons form** of the abelian connections `aₜ = a + t b`: the
derivative of `⟨aₜ ∧ daₜ⟩` is `2 ⟨b ∧ daₜ⟩ - d ⟨aₜ ∧ b⟩`, the exterior derivative being that of the
two-form of the path.  For flat connections, `daₜ = 0`, only this term is left, an integral over the
boundary. -/
theorem chernSimons_variation (B : 𝔸 →L[ℝ] 𝔸 →L[ℝ] V) (hB : ∀ X Y, B X Y = B Y X)
    {a b : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸} (ha : Manifold.IsSmoothForm I a)
    (hb : Manifold.IsSmoothForm I b) (t : ℝ) (x : M) (u v w : TangentSpace I x) :
    HasDerivAt
      (fun s : ℝ =>
        Manifold.wedgeOne I B (a + s • b) (Manifold.extDeriv I (a + s • b)) x ![u, v, w])
      ((2 : ℝ) • Manifold.wedgeOne I B b (Manifold.extDeriv I (a + t • b)) x ![u, v, w] -
        Manifold.extDeriv I (pathForm B (fun s => a + s • b) t) x ![u, v, w]) t := by
  have hp : pathForm B (fun s => a + s • b) t = Manifold.wedgeOne I B a b := by
    funext y
    ext z
    have hz : z = ![z 0, z 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hz]
    exact pathForm_affine B hB a b t y _ _
  have hd (s : ℝ) : Manifold.extDeriv I (a + s • b) =
      Manifold.extDeriv I a + s • Manifold.extDeriv I b := by
    rw [Manifold.extDeriv_add ha (hb.const_smul s), Manifold.extDeriv_smul]
  have e1 (s : ℝ) (z : TangentSpace I x) : (a + s • b) x ![z] = a x ![z] + s • b x ![z] := rfl
  have e2 (s : ℝ) (z z' : TangentSpace I x) :
      (Manifold.extDeriv I a + s • Manifold.extDeriv I b) x ![z, z'] =
        Manifold.extDeriv I a x ![z, z'] + s • Manifold.extDeriv I b x ![z, z'] := rfl
  rw [hp, Manifold.extDeriv_wedgeOne_apply_one B ha hb, hd]
  simp only [hd, Manifold.wedgeOne_apply_two, e1, e2, map_add, map_smul, add_apply, smul_apply,
    hB (Manifold.extDeriv I a x _)]
  generalize Manifold.extDeriv I a x ![v, w] = a₁, Manifold.extDeriv I a x ![u, w] = a₂,
    Manifold.extDeriv I a x ![u, v] = a₃, Manifold.extDeriv I b x ![v, w] = b₁,
    Manifold.extDeriv I b x ![u, w] = b₂, Manifold.extDeriv I b x ![u, v] = b₃,
    a x ![u] = α₁, a x ![v] = α₂, a x ![w] = α₃, b x ![u] = β₁, b x ![v] = β₂, b x ![w] = β₃
  have h := ((hasDerivAt_id t).smul_const (B β₁ a₁ - B β₂ a₂ + B β₃ a₃ +
    (B α₁ b₁ - B α₂ b₂ + B α₃ b₃))).add (((hasDerivAt_id t).mul (hasDerivAt_id t)).smul_const
      (B β₁ b₁ - B β₂ b₂ + B β₃ b₃))
  refine ((h.const_add (B α₁ a₁ - B α₂ a₂ + B α₃ a₃)).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => ?_)
  · simp only [id_eq]
    module
  · simp only [id_eq, Pi.add_apply, Pi.mul_apply]
    module

end Manifold

section Cylinder

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {𝔸 : Type*} [NormedAddCommGroup 𝔸] [NormedSpace ℝ 𝔸]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The wedge product of two one-forms on a vector space, on two vectors. -/
theorem wedgeOne_self_one {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] (B : V₁ →L[ℝ] V₂ →L[ℝ] V)
    (α : F → F [⋀^Fin 1]→L[ℝ] V₁) (β : F → F [⋀^Fin 1]→L[ℝ] V₂) (x u w : F) :
    (Manifold.wedgeOne 𝓘(ℝ, F) (M := F) B α β x : F [⋀^Fin 2]→L[ℝ] V) ![u, w] =
      B (α x ![u]) (β x ![w]) - B (α x ![w]) (β x ![u]) :=
  Manifold.wedgeOne_apply_one (I := 𝓘(ℝ, F)) (M := F) B α β x u w

/-- The wedge product of a one-form and a two-form on a vector space, on three vectors. -/
theorem wedgeOne_self_two {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] (B : V₁ →L[ℝ] V₂ →L[ℝ] V)
    (α : F → F [⋀^Fin 1]→L[ℝ] V₁) (β : F → F [⋀^Fin 2]→L[ℝ] V₂) (x u v w : F) :
    (Manifold.wedgeOne 𝓘(ℝ, F) (M := F) B α β x : F [⋀^Fin 3]→L[ℝ] V) ![u, v, w] =
      B (α x ![u]) (β x ![v, w]) - B (α x ![v]) (β x ![u, w]) + B (α x ![w]) (β x ![u, v]) :=
  Manifold.wedgeOne_apply_two (I := 𝓘(ℝ, F)) (M := F) B α β x u v w

/-- A path of one-forms on the vector space `F` as a one-form on the cylinder `ℝ × F`, without
`dt`-part. -/
def cylinderForm (η : ℝ → F → F [⋀^Fin 1]→L[ℝ] 𝔸) (p : ℝ × F) : (ℝ × F) [⋀^Fin 1]→L[ℝ] 𝔸 :=
  (η p.1 p.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℝ F)

/-- The value of the form on the cylinder. -/
theorem cylinderForm_apply (η : ℝ → F → F [⋀^Fin 1]→L[ℝ] 𝔸) (p v : ℝ × F) :
    cylinderForm η p ![v] = η p.1 p.2 ![v.2] := by
  refine congrArg (η p.1 p.2) ?_
  funext i
  fin_cases i
  rfl

/-- A differentiable path gives a differentiable form on the cylinder. -/
theorem differentiable_cylinderForm {η : ℝ → F → F [⋀^Fin 1]→L[ℝ] 𝔸}
    (hη : Differentiable ℝ fun p : ℝ × F => η p.1 p.2) : Differentiable ℝ (cylinderForm η) :=
  (show (F [⋀^Fin 1]→L[ℝ] 𝔸) →L[ℝ] ((ℝ × F) [⋀^Fin 1]→L[ℝ] 𝔸) from
    ContinuousAlternatingMap.compContinuousLinearMapCLM
      (ContinuousLinearMap.snd ℝ ℝ F)).differentiable.comp hη

/-- The exterior derivative of the form on the cylinder on `∂ₜ` and a vector of `F` is the velocity
of the path. -/
theorem extDeriv_cylinderForm {η : ℝ → F → F [⋀^Fin 1]→L[ℝ] 𝔸}
    (hη : Differentiable ℝ fun p : ℝ × F => η p.1 p.2) (t : ℝ) (y v : F) :
    (Manifold.extDeriv 𝓘(ℝ, ℝ × F) (M := ℝ × F) (cylinderForm η) (t, y) :
      (ℝ × F) [⋀^Fin 2]→L[ℝ] 𝔸) ![((1 : ℝ), (0 : F)), (0, v)] =
      deriv (fun s => η s y) t ![v] := by
  have h := Manifold.extDeriv_oneForm_apply (differentiable_cylinderForm hη (t, y))
    ((1 : ℝ), (0 : F)) (0, v)
  refine h.trans ?_
  have e0 (p : ℝ × F) : η p.1 p.2 ![(0 : F)] = 0 := (η p.1 p.2).map_coord_zero 0 rfl
  simp only [cylinderForm_apply, e0, fderiv_fun_const, Pi.zero_apply, zero_apply, sub_zero]
  have h1 : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : F)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  have h2 := (hη (t, y)).hasFDerivAt.comp_hasDerivAt t h1
  have h3 : HasDerivAt (fun s => η s y) _ t := h2
  rw [h3.deriv]
  let ev : (F [⋀^Fin 1]→L[ℝ] 𝔸) →L[ℝ] 𝔸 := ContinuousAlternatingMap.apply ℝ F 𝔸 ![v]
  have h4 := ev.hasFDerivAt.comp (t, y) (hη (t, y)).hasFDerivAt
  exact congrArg (fun L : ℝ × F →L[ℝ] 𝔸 => L (1, 0)) h4.fderiv

/-- The form `dθ + c [θ ∧ θ]` of a one-form `θ` on a vector space, for a product
`[X, Y] = L X Y`. -/
def curvatureForm (L : 𝔸 →L[ℝ] 𝔸 →L[ℝ] 𝔸) (c : ℝ) (θ : F → F [⋀^Fin 1]→L[ℝ] 𝔸) (x : F) :
    F [⋀^Fin 2]→L[ℝ] 𝔸 :=
  (Manifold.extDeriv 𝓘(ℝ, F) (M := F) θ x : F [⋀^Fin 2]→L[ℝ] 𝔸) +
    c • (Manifold.wedgeOne 𝓘(ℝ, F) (M := F) L θ θ x : F [⋀^Fin 2]→L[ℝ] 𝔸)

/-- **The Chern–Simons form on a cylinder**: the Chern–Simons form `⟨θ ∧ (dθ + c [θ ∧ θ])⟩` of a
path, taken as a connection `θ` on the cylinder, is minus the two-form of the path on `∂ₜ`, `u`, `v`
with `u`, `v` tangent to `F`.  The cubic term, for any product `[X, Y]` and any factor `c`, does not
count. -/
theorem chernSimons_cylinder (B : 𝔸 →L[ℝ] 𝔸 →L[ℝ] V) (L : 𝔸 →L[ℝ] 𝔸 →L[ℝ] 𝔸) (c : ℝ)
    (η : ℝ → F → F [⋀^Fin 1]→L[ℝ] 𝔸) (hη : Differentiable ℝ fun p : ℝ × F => η p.1 p.2)
    (t : ℝ) (y u v : F) :
    (Manifold.wedgeOne 𝓘(ℝ, ℝ × F) (M := ℝ × F) B (cylinderForm η)
        (curvatureForm L c (cylinderForm η)) (t, y) : (ℝ × F) [⋀^Fin 3]→L[ℝ] V)
        ![((1 : ℝ), (0 : F)), (0, u), (0, v)] =
      -(pathForm (I := 𝓘(ℝ, F)) (M := F) B η t y : F [⋀^Fin 2]→L[ℝ] V) ![u, v] := by
  have h0 : cylinderForm η (t, y) ![((1 : ℝ), (0 : F))] = 0 := by
    rw [cylinderForm_apply]
    exact (η t y).map_coord_zero 0 rfl
  have hd (w : F) : curvatureForm L c (cylinderForm η) (t, y) ![((1 : ℝ), (0 : F)), (0, w)] =
      deriv (fun s => η s y) t ![w] := by
    refine (congrArg₂ (fun X Y : 𝔸 => X + c • Y) (extDeriv_cylinderForm hη t y w)
      (wedgeOne_self_one L _ _ _ _ _)).trans ?_
    rw [h0]
    simp
  refine (wedgeOne_self_two B _ _ _ _ _ _).trans ?_
  rw [h0, hd, hd, cylinderForm_apply, cylinderForm_apply]
  refine Eq.trans ?_ (congrArg Neg.neg (wedgeOne_self_one B (η t)
    (fun x => deriv (fun s => η s x) t) y u v).symm)
  simp only [map_zero, zero_apply]
  abel

end Cylinder

section Plane

variable {𝔸 : Type*} [NormedAddCommGroup 𝔸] [NormedSpace ℝ 𝔸]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The one-form `X dx + Y dy` on the plane, with constant coefficients in `𝔸`. -/
def planeForm (X Y : 𝔸) (_ : ℝ × ℝ) : (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] 𝔸 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) 𝔸 (0 : Fin 1)
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight X + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Y)

/-- The value of `X dx + Y dy` on a vector. -/
theorem planeForm_apply (X Y : 𝔸) (p v : ℝ × ℝ) : planeForm X Y p ![v] = v.1 • X + v.2 • Y :=
  rfl

/-- The two-form of a path `X(t) dx + Y(t) dy` on the standard basis is `⟨X, Y'⟩ - ⟨Y, X'⟩`. -/
theorem pathForm_planeForm (B : 𝔸 →L[ℝ] 𝔸 →L[ℝ] V) {X Y : ℝ → 𝔸} {t : ℝ} {X' Y' : 𝔸}
    (hX : HasDerivAt X X' t) (hY : HasDerivAt Y Y' t) (p : ℝ × ℝ) :
    (pathForm (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) B (fun s => planeForm (X s) (Y s)) t p :
      (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] V) ![(1, 0), (0, 1)] = B (X t) Y' - B (Y t) X' := by
  have h : HasDerivAt (fun s => planeForm (X s) (Y s) p) (planeForm X' Y' p) t :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ × ℝ) (F := 𝔸)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) 𝔸
        (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt.comp_hasDerivAt t hX).add
        ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) 𝔸
          (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasFDerivAt.comp_hasDerivAt t hY))
  refine (pathForm_apply (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) B (fun s => planeForm (X s) (Y s)) t p h
    (1, 0) (0, 1)).trans ?_
  change B (planeForm (X t) (Y t) p ![(1, 0)]) (planeForm X' Y' p ![(0, 1)]) -
    B (planeForm (X t) (Y t) p ![(0, 1)]) (planeForm X' Y' p ![(1, 0)]) = _
  simp [planeForm_apply]

/-- The path `dx + (t + t²) dy` on the plane has the two-form `(1 + 2t) dx ∧ dy`: its value on the
standard basis is `1 + 2t`. -/
theorem pathForm_plane (t : ℝ) (p : ℝ × ℝ) :
    (pathForm (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) (ContinuousLinearMap.mul ℝ ℝ)
      (fun s _ => (ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
        (ContinuousLinearMap.fst ℝ ℝ ℝ + (s + s ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) :
          (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ)) t p : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ) ![(1, 0), (0, 1)] =
      1 + 2 * t := by
  have e : (fun (s : ℝ) (_ : ℝ × ℝ) =>
      ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + (s + s ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) =
      fun s => planeForm (1 : ℝ) (s + s ^ 2) := by
    funext s x
    refine congrArg (ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)) ?_
    ext <;> simp
  refine (congrArg (fun η : ℝ → ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ =>
    (pathForm (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) (ContinuousLinearMap.mul ℝ ℝ) η t p :
      (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ) ![(1, 0), (0, 1)]) e).trans ?_
  refine (pathForm_planeForm (ContinuousLinearMap.mul ℝ ℝ) (hasDerivAt_const t (1 : ℝ))
    ((hasDerivAt_id t).add (hasDerivAt_pow 2 t)) p).trans ?_
  simp

/-- The form `trace (X Y)` on `2 × 2` matrices. -/
def traceMul : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.compL ℝ (Matrix (Fin 2) (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ) ℂ
    (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 2) ℝ ℂ))).comp
      (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ))

/-- The value of the form. -/
theorem traceMul_apply (X Y : Matrix (Fin 2) (Fin 2) ℂ) : traceMul X Y = (X * Y).trace := rfl

/-- **Normal forms**: for the connections `2πi (α dx + β dy) diag (1, -1)` on the torus and the form
`trace (X Y)` the two-form of the path is `-8π² (α β' - β α') dx ∧ dy`. -/
theorem pathForm_normalForm {α β : ℝ → ℂ} {t : ℝ} {α' β' : ℂ} (hα : HasDerivAt α α' t)
    (hβ : HasDerivAt β β' t) (p : ℝ × ℝ) :
    (pathForm (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) traceMul (fun s =>
      planeForm ((2 * Real.pi * Complex.I * α s) • Matrix.diagonal ![(1 : ℂ), -1])
        ((2 * Real.pi * Complex.I * β s) • Matrix.diagonal ![(1 : ℂ), -1])) t p :
      (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ) ![(1, 0), (0, 1)] =
      -(8 * Real.pi ^ 2) * (α t * β' - β t * α') := by
  refine (pathForm_planeForm traceMul
    ((hα.const_mul (2 * Real.pi * Complex.I)).smul_const (Matrix.diagonal ![(1 : ℂ), -1]))
    ((hβ.const_mul (2 * Real.pi * Complex.I)).smul_const (Matrix.diagonal ![(1 : ℂ), -1]))
    p).trans ?_
  simp only [traceMul_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (8 * Real.pi ^ 2 * (α t * β' - β t * α') : ℂ) * Complex.I_sq

end Plane

end

end Published2.ChernSimonsVariation.Sanity
