import Canon.Skein.Cluster.FockGoncharov.Polygon
import Canon.Skein.Teichmuller.FockGoncharov.CyclicSet
import Canon.Skein.Teichmuller.FockGoncharov.PositiveFlag
import Canon.Geometry.Hyperbolic.Model
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

noncomputable section

open Matrix Filter Topology MulAction
open scoped LinearAlgebra.Projectivization MatrixGroups

namespace SymplecticPlane

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

/-- The symplectic form `ω(v, w) = v₀w₁ − v₁w₀` of `V₂ = ℝ²`.
See more: fock-goncharov-moduli-local-systems, §11.2, unnumbered.
Catalogue: qt-def-quadratic-form-on-s-v2-induced-by-a-symplectic-form. -/
def omega (v w : Fin 2 → ℝ) : ℝ := v 0 * w 1 - v 1 * w 0

/-- `S²V₂`, realised as the symmetric `2 × 2` real matrices.
See more: fock-goncharov-moduli-local-systems, §11.2, unnumbered.
Catalogue: qt-def-quadratic-form-on-s-v2-induced-by-a-symplectic-form. -/
def symmetricSquare : Submodule ℝ (M₂) where
  carrier := {M | Mᵀ = M}
  add_mem' {M N} hM hN := by simp only [Set.mem_ofPred_eq, transpose_add] at *; rw [hM, hN]
  zero_mem' := transpose_zero
  smul_mem' c M hM := by simp only [Set.mem_ofPred_eq, transpose_smul] at *; rw [hM]

/-- The product `v · w = ½(vwᵀ + wvᵀ)` in `S²V₂`.
See more: fock-goncharov-moduli-local-systems, §11.2, unnumbered.
Catalogue: qt-def-quadratic-form-on-s-v2-induced-by-a-symplectic-form. -/
def symmetricProduct (v w : Fin 2 → ℝ) : symmetricSquare :=
  ⟨(1 / 2 : ℝ) • (vecMulVec v w + vecMulVec w v), by
    show (_ : M₂)ᵀ = _
    rw [transpose_smul, transpose_add, transpose_vecMulVec, transpose_vecMulVec, add_comm]⟩

/-- The canonical map `s : V₂ → S²V₂`, `v ↦ v · v`.
See more: fock-goncharov-moduli-local-systems, §11.2, unnumbered.
Catalogue: qt-def-quadratic-form-on-s-v2-induced-by-a-symplectic-form. -/
def square (v : Fin 2 → ℝ) : symmetricSquare := symmetricProduct v v

/-- The form `(M, N) = tr(M · adj N)` on `S²V₂`: the symmetric bilinear form with
`(v₁ · v₂, v₃ · v₄) = ½(ω(v₁,v₃)ω(v₂,v₄) + ω(v₁,v₄)ω(v₂,v₃))`; `(M, M) = 2 det M`, of signs
`(+, −, −)`.
See more: fock-goncharov-moduli-local-systems, §11.2, unnumbered.
Catalogue: qt-def-quadratic-form-on-s-v2-induced-by-a-symplectic-form. -/
def symplecticSquareForm : LinearMap.BilinForm ℝ symmetricSquare :=
  LinearMap.mk₂ ℝ (fun M N => M.1 0 0 * N.1 1 1 + M.1 1 1 * N.1 0 0 - M.1 0 1 * N.1 1 0 -
      M.1 1 0 * N.1 0 1)
    (fun _ _ _ => by simp only [Submodule.coe_add, Matrix.add_apply]; ring)
    (fun _ _ _ => by simp only [Submodule.coe_smul, Matrix.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Submodule.coe_add, Matrix.add_apply]; ring)
    (fun _ _ _ => by simp only [Submodule.coe_smul, Matrix.smul_apply, smul_eq_mul]; ring)

/-- `Sp(V₂) = SL₂(ℝ)` acts on `S²V₂` by `g · M = g M gᵀ` (so `g · (v · w) = gv · gw`).
See more: fock-goncharov-moduli-local-systems, §11.2, unnumbered.
Catalogue: qt-def-the-isotropic-cone-q-and-its-identification-with-rp. -/
instance instMulActionSL : MulAction SL(2, ℝ) symmetricSquare where
  smul g M := ⟨(g : M₂) * M.1 * (g : M₂)ᵀ, by
    have hM : (M : M₂)ᵀ = M := M.2
    show (_ : M₂)ᵀ = _
    rw [transpose_mul, transpose_mul, transpose_transpose, hM, Matrix.mul_assoc]⟩
  one_smul M := Subtype.ext (by
    change (1 : M₂) * M.1 * (1 : M₂)ᵀ = M.1
    rw [transpose_one, Matrix.one_mul, Matrix.mul_one])
  mul_smul g h M := Subtype.ext (by
    change (g.1 * h.1) * M.1 * (g.1 * h.1)ᵀ = g.1 * (h.1 * M.1 * h.1ᵀ) * g.1ᵀ
    rw [transpose_mul]; simp only [Matrix.mul_assoc])

/-- `g · M = g M gᵀ`.
See more: fock-goncharov-moduli-local-systems, §11.2, unnumbered.
Catalogue: qt-def-the-isotropic-cone-q-and-its-identification-with-rp. -/
@[simp] theorem coe_smul (g : SL(2, ℝ)) (M : symmetricSquare) :
    ((g • M : symmetricSquare) : M₂) = (g : M₂) * M.1 * (g : M₂)ᵀ := rfl

/-- The half-cone `Q⁺ = {s(v) : v ≠ 0}`, the nappe `{(P, P) = 0, tr P > 0}` of the isotropic cone
containing the `s(v)`; `SL₂(ℝ)`-stable since `g · s(v) = s(gv)`.
See more: fock-goncharov-moduli-local-systems, §11.2, unnumbered.
Catalogue: qt-def-the-isotropic-cone-q-and-its-identification-with-rp. -/
def isotropicHalfCone : SubMulAction SL(2, ℝ) symmetricSquare where
  carrier := {P | ∃ v, v ≠ 0 ∧ square v = P}
  smul_mem' g P := by
    rintro ⟨v, hv, rfl⟩
    refine ⟨g • v, (smul_ne_zero_iff_ne g).2 hv, Subtype.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [square, symmetricProduct, one_div, Matrix.SpecialLinearGroup.smul_def,
        smul_eq_mulVec, mulVec_fin_two, Fin.isValue, vecMulVec_cons, smul_cons, smul_eq_mul,
        smul_empty, of_add_of, smul_of, smul_add, Fin.zero_eta, Fin.mk_one, of_apply, Pi.add_apply,
        Pi.smul_apply, cons_val_zero, cons_val_one, cons_val_fin_one, coe_smul, Matrix.mul_apply,
        Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Fin.sum_univ_two,
        transpose_apply] <;> ring

/-- `PV₂` oriented counterclockwise (by the orientation of `ℝ²`): the reverse of the order of
`P¹(ℝ)` read through Mathlib's chart `[t : 1] ↦ t`, which runs clockwise.
See more: fock-goncharov-moduli-local-systems, §11.2, unnumbered.
Catalogue: qt-def-the-isotropic-cone-q-and-its-identification-with-rp. -/
instance _root_.Projectivization.instCircularOrderRealPlane :
    CircularOrder (ℙ ℝ (Fin 2 → ℝ)) :=
  @CircularOrder.lift _ _ (CircularOrder.reverse inferInstance)
    (OnePoint.equivProjectivization ℝ).symm (OnePoint.equivProjectivization ℝ).symm.injective

/-- The projection `Q⁺ → PQ⁺ = PV₂`, `s(v) ↦ [v]`, read on the first nonzero column of `s(v) = vvᵀ`.
See more: fock-goncharov-moduli-local-systems, §11.2, unnumbered.
Catalogue: qt-def-the-isotropic-cone-q-and-its-identification-with-rp. -/
def coneProjection (q : isotropicHalfCone) : ℙ ℝ (Fin 2 → ℝ) :=
  if h : ((q : symmetricSquare) : M₂) 0 0 = 0 then
    Projectivization.mk ℝ ![0, 1] fun e => by
      have h1 := congrFun e 1
      simp only [Fin.isValue, cons_val_one, cons_val_fin_one, Pi.zero_apply, one_ne_zero] at h1
  else Projectivization.mk ℝ ![((q : symmetricSquare) : M₂) 0 0,
    ((q : symmetricSquare) : M₂) 1 0] fun e => h (by
      have h0 := congrFun e 0
      simp only [Fin.isValue, cons_val_zero, Pi.zero_apply] at h0
      exact h0)

/-- `(q₁, …, qₙ)` on `Q⁺` is positive: the `q̄ᵢ ∈ PV₂` are distinct and met in this order
counterclockwise. Degenerate cases: for `n ≤ 2` this asks only for distinct `q̄ᵢ`.
See more: fock-goncharov-moduli-local-systems, §11.2, unnumbered.
Catalogue: qt-def-positive-cyclic-configurations-of-points-on-the-cone-q. -/
def IsPositiveConeTuple {n : ℕ} (q : Fin n → isotropicHalfCone) : Prop :=
  Function.Injective (coneProjection ∘ q) ∧ ∀ i j k, i < j → j < k →
    sbtw (coneProjection (q i)) (coneProjection (q j)) (coneProjection (q k))

/-- `Conf⁺ₙ(Q⁺)`: the positive configurations, `SL₂(ℝ)`-classes of positive `n`-tuples on `Q⁺`.
See more: fock-goncharov-moduli-local-systems, §11.2, unnumbered.
Catalogue: qt-def-positive-cyclic-configurations-of-points-on-the-cone-q. -/
def positiveConeConfigurations (n : ℕ) :
    Set (configurationSpace SL(2, ℝ) isotropicHalfCone (Fin n)) :=
  configurationSpace.mk '' {q | IsPositiveConeTuple q}

/-- `CConf⁺ₙ(Q⁺)`: the positive configurations modulo cyclic relabelling.
See more: fock-goncharov-moduli-local-systems, §11.2, unnumbered.
Catalogue: qt-def-positive-cyclic-configurations-of-points-on-the-cone-q. -/
def positiveCyclicConeConfigurations (n : ℕ) :
    Set (cyclicConfigurationSpace SL(2, ℝ) isotropicHalfCone n) :=
  Quot.mk _ '' positiveConeConfigurations n

end SymplecticPlane

namespace Module.Ray

/-- The `2 : 1` cover `S¹(K) → P¹(K)` from rays to lines, `[v]₊ ↦ [v]`; its nontrivial deck
transformation is the antipodal involution `s`, Mathlib's negation of rays.
See more: fock-goncharov-cluster-ensembles, §2.8, prose (p. 30).
See more: fock-goncharov-moduli-local-systems, §8.5, unnumbered.
Catalogue: qt-con-double-cover-s-1-r-p-1-r-by-rays-its-rational-points-s-1-q-a. -/
def toProjectivization {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup V] [Module K V] : Module.Ray K V → ℙ K V :=
  Quotient.lift (fun v : RayVector K V => Projectivization.mk K v.1 v.2) fun v w h => by
    obtain ⟨r₁, r₂, h₁, h₂, e⟩ := SameRay.exists_pos (show SameRay K v.1 w.1 from h) v.2 w.2
    refine (Projectivization.mk_eq_mk_iff K _ _ v.2 w.2).2
      ⟨Units.mk0 (r₂ / r₁) (div_pos h₂ h₁).ne', ?_⟩
    rw [Units.smul_mk0, div_eq_inv_mul, mul_smul, ← e, smul_smul, inv_mul_cancel₀ h₁.ne', one_smul]

/-- `S¹(ℚ)`: the rays of `ℝ²` with rational slope, those spanned by a vector of `ℚ²`.
See more: fock-goncharov-cluster-ensembles, §2.8, prose (p. 30).
See more: fock-goncharov-moduli-local-systems, §8.5, unnumbered.
Catalogue: qt-con-double-cover-s-1-r-p-1-r-by-rays-its-rational-points-s-1-q-a. -/
def ratPoints : Set (Module.Ray ℝ (Fin 2 → ℝ)) :=
  {r | ∃ (v : Fin 2 → ℚ) (hv : (fun i => (v i : ℝ)) ≠ 0), rayOfNeZero ℝ _ hv = r}

/-- The angle `arg(v₀ + i v₁)` of a vector of `ℝ²`, measured counterclockwise (`0` for `v = 0`).
See more: fock-goncharov-cluster-ensembles, §2.8, prose (p. 30).
See more: fock-goncharov-moduli-local-systems, §8.5, unnumbered.
Catalogue: qt-con-double-cover-s-1-r-p-1-r-by-rays-its-rational-points-s-1-q-a. -/
def vectorAngle (v : Fin 2 → ℝ) : Real.Angle := (Complex.arg ⟨v 0, v 1⟩ : Real.Angle)

/-- The angle of a ray: the natural (counterclockwise) cyclic order of `S¹(ℝ)` is that of
`Real.Angle` read through this bijection.
See more: fock-goncharov-cluster-ensembles, §2.8, prose (p. 30).
See more: fock-goncharov-moduli-local-systems, §8.5, unnumbered.
Catalogue: qt-con-double-cover-s-1-r-p-1-r-by-rays-its-rational-points-s-1-q-a. -/
def ccwAngle : Module.Ray ℝ (Fin 2 → ℝ) → Real.Angle :=
  Quotient.lift (fun v : RayVector ℝ (Fin 2 → ℝ) => vectorAngle v.1) fun v w h => by
    obtain ⟨r₁, r₂, h₁, h₂, e⟩ := SameRay.exists_pos (show SameRay ℝ v.1 w.1 from h) v.2 w.2
    have key (r : ℝ) (x : Fin 2 → ℝ) (hr : 0 < r) : vectorAngle (r • x) = vectorAngle x := by
      have : (⟨(r • x) 0, (r • x) 1⟩ : ℂ) = (r : ℂ) * ⟨x 0, x 1⟩ := Complex.ext
        (by simp only [Fin.isValue, Pi.smul_apply, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero])
        (by simp only [Fin.isValue, Pi.smul_apply, smul_eq_mul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero])
      rw [vectorAngle, vectorAngle, this, Complex.arg_real_mul _ hr]
    change vectorAngle v.1 = vectorAngle w.1
    rw [← key r₁ v.1 h₁, e, key r₂ _ h₂]

end Module.Ray

namespace CircularOrder

variable {α β : Type*}

/-- The arc between `b` and `c` outside of `a`: the `d` with `(a, b, d, c)` in cyclic order (FG
write `(a, b, c, d)`). Empty unless `(a, b, c)` is cyclically ordered.
See more: fock-goncharov-moduli-local-systems, p. 109, unnumbered.
Catalogue: qt-def-arc-between-two-points-of-a-cyclic-set-outside-a-third. -/
def arcOutside [o : CircularOrder α] (a b c : α) : Set α := {d | IsCyclicQuadruple o a b d c}

/-- `φ : C → X` is semi-continuous from the left: along every sequence `c₀, c₁, …` in `C` met in
the cyclic order of `C` (`cᵢ, cⱼ, cₖ` cyclically ordered for `i < j < k`), `φ(cₙ)` converges.
See more: fock-goncharov-moduli-local-systems, Definition 7.1.
Catalogue: qt-def-semi-continuity-from-the-left-right-of-a-map-or-configuratio. -/
def IsSemicontinuousLeft [CircularOrder α] [TopologicalSpace β] (φ : α → β) : Prop :=
  ∀ c : ℕ → α, (∀ i j k, i < j → j < k → sbtw (c i) (c j) (c k)) →
    ∃ x, Tendsto (φ ∘ c) atTop (𝓝 x)

/-- Semi-continuity from the right: from the left for the opposite cyclic order.
See more: fock-goncharov-moduli-local-systems, Definition 7.1.
Catalogue: qt-def-semi-continuity-from-the-left-right-of-a-map-or-configuratio. -/
def IsSemicontinuousRight [o : CircularOrder α] [TopologicalSpace β] (φ : α → β) : Prop :=
  @IsSemicontinuousLeft α β o.reverse _ φ

/-- `f` respects the cyclic orders: it sends strictly cyclically ordered triples to such.
See more: fock-goncharov-cluster-ensembles, Definition 2.33.
Catalogue: qt-def-universal-teichmuller-space. -/
def IsCyclicMap [CircularOrder α] [CircularOrder β] (f : α → β) : Prop :=
  ∀ ⦃a b c⦄, sbtw a b c → sbtw (f a) (f b) (f c)

end CircularOrder

/-- A positive configuration `x ∈ Conf⁺_C(B(ℝ))` is semicontinuous from the left when some map
`φ` with `configurationSpace.mk φ = x` representing it is semicontinuous from the left
(`CircularOrder.IsSemicontinuousLeft`).
See more: fock-goncharov-moduli-local-systems, Definition 7.1.
Catalogue: qt-def-semi-continuity-from-the-left-right-of-a-map-or-configuratio. -/
def Matrix.SpecialLinearGroup.IsSemicontinuousLeftConfiguration (n : ℕ) {C : Type*}
    [CircularOrder C] (x : configurationSpace (SpecialLinearGroup (Fin (n + 1)) ℝ)
      (FlagVariety n ℝ) C) : Prop :=
  x ∈ positiveMapConfigurations n C ∧
    ∃ φ, configurationSpace.mk φ = x ∧ CircularOrder.IsSemicontinuousLeft φ

/-- A positive configuration `x ∈ Conf⁺_C(B(ℝ))` (positive for the cyclic order of `C` itself) is
semi-continuous from the right if a map representing it is, i.e. is semi-continuous from the left
for the opposite order of `C`. Only the semi-continuity is reversed, not the positivity.
See more: fock-goncharov-moduli-local-systems, Definition 7.1.
Catalogue: qt-def-semi-continuity-from-the-left-right-of-a-map-or-configuratio. -/
def Matrix.SpecialLinearGroup.IsSemicontinuousRightConfiguration (n : ℕ) {C : Type*}
    [CircularOrder C] (x : configurationSpace (SpecialLinearGroup (Fin (n + 1)) ℝ)
      (FlagVariety n ℝ) C) : Prop :=
  x ∈ positiveMapConfigurations n C ∧
    ∃ φ, configurationSpace.mk φ = x ∧ CircularOrder.IsSemicontinuousRight φ

/-- `M⁰_{0,n+3}(ℝ)`: the classes in `M_{0,n+3}(ℝ) = moduliSpacePointsLine n ℝ` of configurations
of distinct points of `P¹(ℝ) = PV₂` met in their cyclic order (counterclockwise; `PGL₂(ℝ)`
contains the reflections, so the other orientation gives the same set).
See more: fock-goncharov-cluster-ensembles, p. 12, prose.
Catalogue: qt-def-positive-real-component-m0-n-3-0-r. -/
def moduliSpacePointsLine.positiveRealComponent (n : ℕ) :
    Set (orbitRel.Quotient (Matrix.ProjGenLinGroup (Fin 2) ℝ) (Fin (n + 3) → ℙ ℝ (Fin 2 → ℝ))) :=
  {c | ∃ x : Fin (n + 3) → ℙ ℝ (Fin 2 → ℝ), Function.Injective x ∧ Quotient.mk'' x = c ∧
    ∀ i j k : Fin (n + 3), i < j → j < k → sbtw (x i) (x j) (x k)}

/-- The universal Teichmüller space `X⁺`: `PGL₂(ℝ)`-orbits of maps `P¹(ℚ) → P¹(ℝ)` respecting
the cyclic orders (strictly, so injective).
See more: fock-goncharov-cluster-ensembles, Definition 2.33.
Catalogue: qt-def-universal-teichmuller-space. -/
def UniversalTeichmullerSpace : Type :=
  Quotient ((orbitRel (GL (Fin 2) ℝ) (OnePoint ℚ → OnePoint ℝ)).comap
    (Subtype.val : {β : OnePoint ℚ → OnePoint ℝ // CircularOrder.IsCyclicMap β} → _))

/-- `α : S¹(ℚ) → ℝ² − 0` is decorated: `α(s p) = −α(p)`, and the rays of `α` respect the cyclic
order.
See more: fock-goncharov-cluster-ensembles, Definition 2.34.
Catalogue: qt-def-universal-decorated-teichmuller-space. -/
def IsDecoratedMap (α : Module.Ray.ratPoints → Fin 2 → ℝ) : Prop :=
  (∀ p, α p ≠ 0) ∧
    (∀ p q : Module.Ray.ratPoints, (q : Module.Ray ℝ (Fin 2 → ℝ)) = -p → α q = -α p) ∧
    ∀ p q r : Module.Ray.ratPoints, sbtw (Module.Ray.ccwAngle p) (Module.Ray.ccwAngle q)
      (Module.Ray.ccwAngle r) → sbtw (Module.Ray.vectorAngle (α p)) (Module.Ray.vectorAngle (α q))
        (Module.Ray.vectorAngle (α r))

/-- The universal decorated Teichmüller space `A⁺`: decorated maps modulo `SL₂(ℝ)`.
See more: fock-goncharov-cluster-ensembles, Definition 2.34.
Catalogue: qt-def-universal-decorated-teichmuller-space. -/
def UniversalDecoratedTeichmullerSpace : Type :=
  Quotient ((orbitRel SL(2, ℝ) (Module.Ray.ratPoints → Fin 2 → ℝ)).comap
    (Subtype.val : {α // IsDecoratedMap α} → _))
