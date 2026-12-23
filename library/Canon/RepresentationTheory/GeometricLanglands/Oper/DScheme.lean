import Canon.RepresentationTheory.GeometricLanglands.Oper.Basic
import Canon.RepresentationTheory.GeometricLanglands.Oper.Stack
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section

universe u

open TensorProduct MvPolynomial

namespace AlgebraicGeometry

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] {c : CurveCoordinate k A}

namespace DAlgCat

variable (c) in
/-- The D-scheme `Jets(V)` of jets into the trivial bundle `V = O^ι`: the free `D_X`-algebra
`A ⊗ k[x_{i,n}]` with `∇ = ∂ ⊗ 1 + 1 ⊗ D`, `D x_{i,n} = x_{i,n+1}` (`x_{i,n} = ∇ⁿ x_{i,0}`).
For `ι = PUnit` it is `Jets(a(ǧ)_ω)`, `ǧ = 𝔰𝔩₂` (`a(ǧ)_ω = ω^{⊗2}`, trivialised by `dt`).
See more: glc-ii-kac-moody-fle, 3.1.7.
Catalogue: rt-con-simply-transitive-jet-group-action-opers. -/
def jets (ι : Type u) : DAlgCat c where
  ring := CommRingCat.of (A ⊗[k] MvPolynomial (ι × ℕ) k)
  structureMap := Algebra.TensorProduct.includeLeftRingHom
  deriv := (c.deriv.toLinearMap.rTensor _ + (mkDerivation k fun v : ι × ℕ =>
    (X (v.1, v.2 + 1) : MvPolynomial (ι × ℕ) k)).toLinearMap.lTensor A).toAddMonoidHom
  deriv_mul a b := by
    let D := (mkDerivation k fun v : ι × ℕ => (X (v.1, v.2 + 1) : MvPolynomial (ι × ℕ) k))
    have hR (x y : A ⊗[k] MvPolynomial (ι × ℕ) k) :
        c.deriv.toLinearMap.rTensor _ (x * y) =
          x * c.deriv.toLinearMap.rTensor _ y + y * c.deriv.toLinearMap.rTensor _ x :=
      (curve c (MvPolynomial (ι × ℕ) k)).deriv_mul x y
    have hL (x y : A ⊗[k] MvPolynomial (ι × ℕ) k) :
        D.toLinearMap.lTensor A (x * y) =
          x * D.toLinearMap.lTensor A y + y * D.toLinearMap.lTensor A x := by
      induction x using TensorProduct.induction_on with
      | zero => simp only [zero_mul, map_zero, mul_zero, add_zero]
      | add x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add]; ring
      | tmul a r =>
        induction y using TensorProduct.induction_on with
        | zero => simp only [mul_zero, map_zero, zero_mul, add_zero]
        | add y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add]; ring
        | tmul b s =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul,
            Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, TensorProduct.tmul_add]
          rw [mul_comm b a]
    change c.deriv.toLinearMap.rTensor _ (a * b) + D.toLinearMap.lTensor A (a * b) =
      a * (c.deriv.toLinearMap.rTensor _ b + D.toLinearMap.lTensor A b) +
        b * (c.deriv.toLinearMap.rTensor _ a + D.toLinearMap.lTensor A a)
    rw [hR, hL]
    ring
  deriv_structureMap a := by
    change c.deriv.toLinearMap.rTensor (MvPolynomial (ι × ℕ) k) (a ⊗ₜ 1) +
      (mkDerivation k fun v : ι × ℕ =>
        (X (v.1, v.2 + 1) : MvPolynomial (ι × ℕ) k)).toLinearMap.lTensor A (a ⊗ₜ 1) =
        c.deriv a ⊗ₜ[k] (1 : MvPolynomial (ι × ℕ) k)
    rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, Derivation.coeFn_coe, Derivation.coeFn_coe,
      Derivation.map_one_eq_zero, TensorProduct.tmul_zero, add_zero]

/-- A `Ǧ`-oper on the D-scheme `Y = Spec Z`, `Ǧ = SL₂`, in a trivialisation of `P_B̌`
compatible with `ε` and `dt`: the connection `∇ + M` along `X` on `P_Ǧ`, `M ∈ 𝔰𝔩₂(Z)`, with
`∇ mod 𝔟̌` in `Fil^{-1}` and its `-α` component `M₁₀` equal, via `ε`, to the unit section `1`.
See more: glc-ii-kac-moody-fle, §3.1.1.
Catalogue: rt-def-oper-17. -/
structure SlTwoOper (Z : DAlgCat c) extends SlTwoOperForm Z.ring where
  form_one_zero : form 1 0 = 1

/-- The oper `∇ + f + q e` (Sturm–Liouville `∂² - q`) on `Spec Z`: the pullback of the universal
oper along the point `q` of `Op_{𝔰𝔩₂}(X)_D = Jets(ω^{⊗2})`.
See more: frenkel-gaitsgory-local-geometric-langlands, §1.2, unnumbered, equations (1.3)-(1.4).
Catalogue: rt-con-d-x-scheme-opers-op-g-d. -/
def SlTwoOper.canonical (Z : DAlgCat c) (q : Z.ring) : Z.SlTwoOper where
  form := !![0, q; 1, 0]
  trace_form := by
    simp only [Matrix.trace_fin_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, add_zero]
  isUnit_form := by
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, isUnit_one]
  form_one_zero := by
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one]

variable (c) in
/-- The universal oper `∇ + f + x₀ e` on `Op_{𝔰𝔩₂}(X)_D = Jets(ω^{⊗2})` (`jets c PUnit`),
representing `R ↦ {R-families of opers}` on `D_X`-algebras: a map `φ` of `D_X`-algebras out of
`jets c PUnit` pulls it back to `∇ + f + φ(x₀) e`.
See more: frenkel-gaitsgory-local-geometric-langlands, §1.2, unnumbered, equations (1.3)-(1.4).
Catalogue: rt-con-d-x-scheme-opers-op-g-d. -/
def universalOper : (jets c PUnit.{u + 1}).SlTwoOper :=
  SlTwoOper.canonical _ ((1 : A) ⊗ₜ X (PUnit.unit, 0))

/-- An isomorphism of classical (`ℏ = 0`) `SL₂`-opers `f + b ∈ (f + 𝔟)(Z)`, the points of
`Op^cl`: `g ∈ B(Z)` (`g₁₀ = 0`, `det g = 1`) with `M' g = g M`, without the `-∂g` term of
`RelGauge`.
See more: glc-ii-kac-moody-fle, §5.1.5, prose.
Catalogue: rt-def-oper-18. -/
structure SlTwoOper.ClassicalGauge {Z : DAlgCat c} (O O' : Z.SlTwoOper) where
  /-- The gauge transformation `g`. -/
  mat : Matrix (Fin 2) (Fin 2) Z.ring
  mat_one_zero : mat 1 0 = 0
  det_mat : mat.det = 1
  conj : O'.form * mat = mat * O.form

/-- The Chevalley map `(f + 𝔟)/N → 𝔰𝔩₂//SL₂ = A¹`, `M ↦ -det M`, the coordinate of a classical
oper in `Op^cl = Jets((𝔰𝔩₂//SL₂)_ω) = jets c PUnit` (`-det(f + q e) = q`).
See more: glc-ii-kac-moody-fle, §5.1.5, prose.
Catalogue: rt-def-oper-18. -/
def SlTwoOper.chevalley {Z : DAlgCat c} (O : Z.SlTwoOper) : Z.ring := -O.form.det

/-- `Jets(a(ǧ)_ω)(Z) = Γ(Spec Z, ω^{⊗2}) = Z` acts on opers over `Z`: `μ +ᵥ (∇ + M) =
∇ + M + μ e` (`a(ǧ) = k e`, `M₁₀ = 1`), Stack's translation; simply transitive on classes.
See more: glc-ii-kac-moody-fle, 3.1.7.
Catalogue: rt-con-simply-transitive-jet-group-action-opers. -/
instance SlTwoOper.instAddAction (Z : DAlgCat c) : AddAction Z.ring Z.SlTwoOper where
  vadd μ O := ⟨μ +ᵥ O.toSlTwoOperForm, by
    have h : (μ +ᵥ O.toSlTwoOperForm).form 1 0 = O.form 1 0 := by
      change (O.form + Matrix.single (0 : Fin 2) (1 : Fin 2) _ : Matrix (Fin 2) (Fin 2) Z.ring)
        1 0 = _
      rw [Matrix.add_apply, Matrix.single_apply_of_row_ne (by decide), add_zero]
    rw [h]
    exact O.form_one_zero⟩
  zero_vadd O := by
    obtain ⟨F, h⟩ := O
    show (⟨(0 : Z.ring) +ᵥ F, _⟩ : Z.SlTwoOper) = ⟨F, h⟩
    rw [SlTwoOper.mk.injEq]
    exact zero_vadd _ F
  add_vadd μ μ' O := by
    obtain ⟨F, h⟩ := O
    show (⟨(μ + μ') +ᵥ F, _⟩ : Z.SlTwoOper) = ⟨μ +ᵥ μ' +ᵥ F, _⟩
    rw [SlTwoOper.mk.injEq]
    exact add_vadd μ μ' F

end DAlgCat

namespace SlTwoOperForm

variable (R : Type u) [CommRing R]

/-- `V^λ_{Op^reg}` for `λ = nϖ`: `V^λ = Sym^n(std)` associated to the `Ǧ`-bundle of a family of
`SL₂`-opers over `Spec R` (trivialised `P_B̌`): the homogeneous degree-`n` part of `R[X₀, X₁]`.
See more: glc-iii-parabolic-induction, §F.4.2, unnumbered.
Catalogue: rt-con-drinfeld-pl-cker-structure-2. -/
abbrev assocBundle (n : ℕ) : Submodule R (MvPolynomial (Fin 2) R) :=
  homogeneousSubmodule (Fin 2) R n

/-- The Plücker map (F.7) `L^λ → V^λ`, `λ = nϖ`: `L^λ = R` (the `B̌`-reduction trivialised) to
`Sym^n(R²)`, `a ↦ a X₀ⁿ`, `X₀` spanning the `B̌`-stable (highest-weight) line.
In Lean the codomain is the ambient ring `MvPolynomial (Fin 2) R`, not `assocBundle R n`.
See more: glc-iii-parabolic-induction, §F.4.3, unnumbered.
Catalogue: rt-con-drinfeld-pl-cker-structure. -/
def pluckerMap (n : ℕ) : R →ₗ[R] MvPolynomial (Fin 2) R :=
  LinearMap.toSpanSingleton R _ (X 0 ^ n)

variable {R}

/-- `E_χ`: the `SL₂`-bundle with connection of a global oper `χ = ∂ + M` on the chart, in the
standard representation: `O²` with `∇_ξ v = ξ v + ξ(t) M v` (`ξ = ξ(t) ∂`).
See more: frenkel-lectures-langlands-cft, §9.2, p. 105, prose.
Catalogue: rt-not-lg-bundle-connection-e-attached-global-oper. -/
def localSystem [Module.Invertible A (Derivation k A A)] (c : CurveCoordinate k A)
    (χ : SlTwoOperForm A) : ModuleConnection k A (Fin 2 → A) where
  toFun ξ v i := ξ (v i) + ξ c.coord * (χ.form.mulVec v) i
  add_left ξ η v := by
    funext i
    simp only [Derivation.add_apply, Pi.add_apply]
    ring
  smul_left a ξ v := by
    funext i
    simp only [Derivation.smul_apply, smul_eq_mul, Pi.smul_apply]
    ring
  add_right ξ v v' := by
    funext i
    simp only [Pi.add_apply, map_add, Matrix.mulVec_add]
    ring
  leibniz ξ a v := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz, Matrix.mulVec_smul]
    ring

end SlTwoOperForm

end AlgebraicGeometry
