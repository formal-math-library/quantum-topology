/-
Tests of the hyperbolic shadow of a representation of the polynomial core.
-/
import Canon.QuantumTeichmuller.HyperbolicShadow
import Canon.Lemmas.QuantumTeichmuller.LatticeTorus
import Canon.Lemmas.QuantumTeichmuller.SphereCore
import Canon.Lemmas.QuantumTeichmuller.SquareShadow
import Canon.Lemmas.QuantumTeichmuller.TorusCore
import Mathlib.LinearAlgebra.Prod

/-!
# Tests of the hyperbolic shadow

Equivariant injective cusp maps have shear-bend parameters along every triangulation, unique and
invariant under hyperbolic isometries.  On the square the vertices `∞, -1, 0, x` give the diagonal
the parameter `x`, which may bend.  A representation of the square with value `y` has a shadow
at order `N` when `y ^ N ≠ -1`; with `y = i` and `N = 2` it has none, since the other diagonal
would shrink to a point.  On the torus with one puncture the inclusion in `PSL(2, ℂ)` is the
shadow of a cusped representation on a line, and the trivial homomorphism is a shadow of none.
A value `2` on the square is not cusped; the double on a plane is cusped without being
irreducible.  On the sphere with three
punctures at a cube root of unity a representation in which the element of the surface acts by `1`
is not cusped, since that of a puncture does not.  On the torus with one puncture it is the other
way round for the representation of a lattice.
-/

noncomputable section

namespace FareySet

namespace HyperbolicShadowSanity

open CentralFractionEval Hyperbolic Skein.QuantumTorus IdealTriangulation CoreRepresentation
open scoped MatrixGroups

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}
  {r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} {z : C → OnePoint ℂ}

/-! ### Shear-bend parameters -/

/-- Property: an enhancement determines the parameters. -/
theorem isShearBendCoordinates_unique {T : IdealTriangulation G p cusp ι}
    {x y : {i : ι // T.IsInnerEdge i} → ℂ} (hx : T.IsShearBendCoordinates r z x)
    (hy : T.IsShearBendCoordinates r z y) : x = y := by
  funext i
  obtain ⟨s, hs⟩ := T.exists_label_eq i.1
  induction s using Sym2.ind with
  | _ a c =>
    obtain ⟨d, b, hq⟩ := i.2.exists_isLiftedSquare hs
    rw [hx.2.2 i _ _ _ _ hq hs, hy.2.2 i _ _ _ _ hq hs]

/-- Property: an isometry of hyperbolic space does not change the parameters. -/
theorem isShearBendCoordinates_conj {T : IdealTriangulation G p cusp ι}
    {x : {i : ι // T.IsInnerEdge i} → ℂ} (h : T.IsShearBendCoordinates r z x)
    (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    T.IsShearBendCoordinates ((MulAut.conj A).toMonoidHom.comp r) (fun c => pslBoundary A (z c))
      x := by
  refine ⟨fun g c => ?_, fun a b hab e => h.2.1 a b hab ((pslBoundary A).injective e),
    fun i v₁ v₂ v₃ v₄ hq hl => ?_⟩
  · simp only [h.1 g c]
    change _ = pslBoundary (A * r g * A⁻¹) (pslBoundary A (z c))
    simp [map_mul, Equiv.Perm.mul_apply]
  · rw [shearBendRatio_pslBoundary]
    exact h.2.2 i v₁ v₂ v₃ v₄ hq hl

/-- Example: an equivariant injective cusp map has parameters along every triangulation. -/
theorem exists_isShearBendCoordinates (hz : ∀ g c, z (g • c) = pslBoundary (r g) (z c))
    (hinj : Function.Injective z) (T : IdealTriangulation G p cusp ι) :
    ∃ x, T.IsShearBendCoordinates r z x := by
  obtain ⟨X, hX, -⟩ := exists_squareRatio_family (p := p) (cusp := cusp) (ι := ι)
    (shearBendRatio_smul_of_equivariant hz) hinj
  exact ⟨fun i => X T i.1, hz, fun a b hab e => hab.ne (hinj e),
    fun i v₁ v₂ v₃ v₄ hq hl => hX T i.1 v₁ v₂ v₃ v₄ hq hl⟩

/-- Property: the parameters are non-zero. -/
theorem isShearBendCoordinates_ne_zero {T : IdealTriangulation G p cusp ι}
    {x : {i : ι // T.IsInnerEdge i} → ℂ} (h : T.IsShearBendCoordinates r z x)
    (i : {i : ι // T.IsInnerEdge i}) : x i ≠ 0 := by
  obtain ⟨s, hs⟩ := T.exists_label_eq i.1
  induction s using Sym2.ind with
  | _ a c =>
    obtain ⟨d, b, hq⟩ := i.2.exists_isLiftedSquare hs
    rw [h.2.2 i _ _ _ _ hq hs]
    obtain ⟨-, -, e12, e23, e34, e41, -⟩ := hq
    exact crossRatio_ne_zero (fun e => h.2.1 _ _ e41 e.symm) (fun e => h.2.1 _ _ e12 e)
      (fun e => h.2.1 _ _ e34 e) (fun e => h.2.1 _ _ e23 e.symm)

/-- Value: at finite vertices the parameter is
`-(zl - z₊) (zr - z₋) / ((zl - z₋) (zr - z₊))`. -/
theorem isShearBendCoordinates_formula {T : IdealTriangulation G p cusp ι}
    {x : {i : ι // T.IsInnerEdge i} → ℂ} (h : T.IsShearBendCoordinates r z x)
    {i : {i : ι // T.IsInnerEdge i}} {v₁ v₂ v₃ v₄ : C} (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄)
    (hl : T.label s(v₂, v₄) = some i.1) {zl zm zr zp : ℂ} (h₁ : z v₁ = zl) (h₂ : z v₂ = zm)
    (h₃ : z v₃ = zr) (h₄ : z v₄ = zp) :
    x i = -((zl - zp) * (zr - zm)) / ((zl - zm) * (zr - zp)) := by
  rw [h.2.2 i _ _ _ _ hq hl, h₁, h₂, h₃, h₄]
  simp [shearBendRatio, idealBracket, homogeneousCoord]

/-! ### Shadows -/

section Shadow

variable [Fintype ι] [DecidableEq ι] {κ : ℂˣ} {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {N : ℕ} {ρ : CoreRepresentation G p cusp ι κ V}

/-- Property: a conjugate of a shadow is a shadow. -/
theorem isHyperbolicShadow_conj (h : ρ.IsHyperbolicShadow N r z)
    (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    ρ.IsHyperbolicShadow N ((MulAut.conj A).toMonoidHom.comp r)
      (fun c => pslBoundary A (z c)) := by
  obtain ⟨hz, hT⟩ := h
  refine ⟨fun g c => ?_, fun T => ?_⟩
  · simp only [hz g c]
    change _ = pslBoundary (A * r g * A⁻¹) (pslBoundary A (z c))
    simp [map_mul, Equiv.Perm.mul_apply]
  · obtain ⟨x, hx, hρ⟩ := hT T
    exact ⟨x, isShearBendCoordinates_conj hx A, hρ⟩

/-- Property: isomorphic representations have the same shadows. -/
theorem isHyperbolicShadow_of_isIsomorphic {τ : CoreRepresentation G p cusp ι κ W}
    (hi : ρ.IsIsomorphic τ) (h : ρ.IsHyperbolicShadow N r z) : τ.IsHyperbolicShadow N r z := by
  obtain ⟨B, hB⟩ := hi
  obtain ⟨hz, hT⟩ := h
  refine ⟨hz, fun T => ?_⟩
  obtain ⟨x, hx, hρ⟩ := hT T
  refine ⟨x, hx, fun i => ?_⟩
  rw [← map_pow, hB, map_pow, hρ i, map_smul]
  exact congrArg (x i • ·) (LinearMap.ext fun v => by simp [LinearEquiv.conj_apply])

end Shadow

/-! ### The square -/

section Square

open FareySet.Polygon

attribute [local instance] sbtwDecidable

/-- Value: the vertices `∞, -1, 0, x` give the diagonal of the square the parameter `x`, and the
other diagonal `x⁻¹`. -/
theorem isShearBendCoordinates_square {x : ℂ} (h0 : x ≠ 0) (h1 : x ≠ -1) :
    ∃ a b, (square true).IsShearBendCoordinates 1 (diagonalPoints x) a ∧
      (square false).IsShearBendCoordinates 1 (diagonalPoints x) b ∧
      a ⟨4, (square_isInnerEdge_iff true 4).2 rfl⟩ = x ∧
      b ⟨4, (square_isInnerEdge_iff false 4).2 rfl⟩ = x⁻¹ := by
  obtain ⟨a, ha⟩ := exists_isShearBendCoordinates (square_equivariant _)
    (diagonalPoints_injective h0 h1) (square true)
  obtain ⟨b, hb⟩ := exists_isShearBendCoordinates (square_equivariant _)
    (diagonalPoints_injective h0 h1) (square false)
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · rw [ha.2.2 _ 3 0 1 2 square_isLiftedSquare (by rw [square_label]; decide), diagonalPoints_ratio]
  · rw [hb.2.2 _ 0 1 2 3 square_false_isLiftedSquare (by rw [square_label]; decide),
      shearBendRatio_exchange_diagonal, diagonalPoints_ratio]

/-- Value: the vertices `∞, -1, 0, 2` force the parameter `2`, so `1/2` is not one. -/
theorem eq_two_of_isShearBendCoordinates {a : {i : Fin 5 // (square true).IsInnerEdge i} → ℂ}
    (h : (square true).IsShearBendCoordinates 1 (diagonalPoints 2) a) (i) :
    a i = 2 ∧ a i ≠ 1 / 2 := by
  obtain ⟨i, hi⟩ := i
  obtain rfl := (square_isInnerEdge_iff true i).1 hi
  have := h.2.2 ⟨4, hi⟩ 3 0 1 2 square_isLiftedSquare (by rw [square_label]; rfl)
  rw [diagonalPoints_ratio] at this
  exact ⟨this, by rw [this]; norm_num⟩

/-- Example: bending: the parameter may be `i`. -/
theorem exists_isShearBendCoordinates_I : ∃ a,
    (square true).IsShearBendCoordinates 1 (diagonalPoints Complex.I) a ∧
      a ⟨4, (square_isInnerEdge_iff true 4).2 rfl⟩ = Complex.I := by
  obtain ⟨a, _, ha, -, h, -⟩ := isShearBendCoordinates_square (x := Complex.I)
    Complex.I_ne_zero (fun h => by simpa using congrArg Complex.im h)
  exact ⟨a, ha, h⟩

/-- Non-example: when the end points `-1`, `x` of the other diagonal coincide, the square with
that diagonal has no parameters, while the first one has the parameter `-1`. -/
theorem not_isShearBendCoordinates_collapsed :
    (square true).IsShearBendCoordinates 1 (diagonalPoints (-1)) (fun _ => -1) ∧
      ∀ b, ¬ (square false).IsShearBendCoordinates 1 (diagonalPoints (-1)) b := by
  refine ⟨⟨square_equivariant _, fun a b hab => ?_, fun i v₁ v₂ v₃ v₄ hq _ => ?_⟩,
    fun b hb => hb.2.1 1 3 ?_ rfl⟩
  · revert hab
    simp only [IsEdge, square_label]
    fin_cases a <;> fin_cases b <;> simp [diagonalPoints] <;> decide
  · rcases diagonalPoints_ratio_cases hq with h | h <;> rw [h]
    norm_num
  · simp only [IsEdge, square_label]
    decide

/-- Example: the representation of the square with value `y` has a shadow at order `N` as soon as
`y ^ N` is not `-1`, and the parameter of the shadow is `y ^ N`. -/
theorem isHyperbolicShadow_squareRep {y : ℂ} (h0 : y ≠ 0) (h1 : y ≠ -1) {N : ℕ}
    (hN : y ^ N ≠ -1) : ∃ ρ : CoreRepresentation (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
      (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)) (Fin 5) (1 : ℂˣ) ℂ,
      ρ.hom (square true) (InnerChekhovFock.gen 1 (square true) 4
        ((square_isInnerEdge_iff true 4).2 rfl)) = y • 1 ∧
        ρ.IsHyperbolicShadow N 1 (diagonalPoints (y ^ N)) := by
  obtain ⟨ρ, -, hρ⟩ := exists_squareRep h0 h1
  refine ⟨ρ, ?_, square_equivariant _, fun T => ?_⟩
  · rw [hρ _ _ _ 3 0 1 2 square_isLiftedSquare (by rw [square_label]; decide), diagonalPoints_ratio]
  obtain ⟨x, hx⟩ := exists_isShearBendCoordinates (square_equivariant _)
    (diagonalPoints_injective (pow_ne_zero N h0) hN) T
  refine ⟨x, hx, fun i => ?_⟩
  obtain ⟨s, hs⟩ := T.exists_label_eq i.1
  induction s using Sym2.ind with
  | _ a c =>
    obtain ⟨d, b, hq⟩ := i.2.exists_isLiftedSquare hs
    rw [hρ T i.1 i.2 _ _ _ _ hq hs, hx.2.2 i _ _ _ _ hq hs, smul_pow, one_pow]
    rcases diagonalPoints_ratio_cases hq with h | h <;> simp only [h, inv_pow]

/-- Value: at order `3` the value `2` of the generator gives the shadow the parameter `8`, and no
other. -/
theorem isHyperbolicShadow_parameter_eight : ∃ ρ : CoreRepresentation
      (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
      (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)) (Fin 5) (1 : ℂˣ) ℂ,
      (∃ z, ρ.IsHyperbolicShadow 3 1 z) ∧ ∀ z x, (square true).IsShearBendCoordinates 1 z x →
        (∀ i, ρ.hom (square true) (InnerChekhovFock.gen 1 (square true) i.1 i.2) ^ 3 =
          x i • 1) → ∀ i, x i = 8 := by
  obtain ⟨ρ, hρ, hs⟩ := isHyperbolicShadow_squareRep (y := 2) (N := 3) two_ne_zero (by norm_num)
    (by norm_num)
  refine ⟨ρ, ⟨_, hs⟩, fun z x _ h i => ?_⟩
  obtain ⟨i, hi⟩ := i
  obtain rfl := (square_isInnerEdge_iff true i).1 hi
  have := congrArg (fun f : Module.End ℂ ℂ => f 1) (h ⟨4, hi⟩)
  rw [hρ, smul_pow, one_pow] at this
  simp only [LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul, mul_one] at this
  rw [← this]
  norm_num

/-- Value: the shadow of the representation of the square with value `2` is the trivial
homomorphism with the vertices sent to `∞, -1, 0, 2`.  The same homomorphism with the vertices sent
to `∞, -1, 0, 3` is another enhanced homomorphism and is not its shadow. -/
theorem exists_shadow_enhancement : ∃ ρ : CoreRepresentation (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
      (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)) (Fin 5) (1 : ℂˣ) ℂ,
      ρ.IsHyperbolicShadow 1 1 (diagonalPoints 2) ∧
        ¬ ρ.IsHyperbolicShadow 1 1 (diagonalPoints 3) := by
  obtain ⟨ρ, hρ, hs⟩ := isHyperbolicShadow_squareRep (y := 2) (N := 1) two_ne_zero (by norm_num)
    (by norm_num)
  rw [pow_one] at hs
  refine ⟨ρ, hs, fun h => ?_⟩
  obtain ⟨x, hx, hρx⟩ := h.2 (square true)
  have h4 := hx.2.2 ⟨4, (square_isInnerEdge_iff true 4).2 rfl⟩ 3 0 1 2 square_isLiftedSquare
    (by rw [square_label]; decide)
  rw [diagonalPoints_ratio] at h4
  have := congrArg (fun f : Module.End ℂ ℂ => f 1)
    (hρx ⟨4, (square_isInnerEdge_iff true 4).2 rfl⟩)
  rw [hρ, pow_one, h4] at this
  norm_num at this

/-- Non-example: with the value `i` of the generator there is a shadow at order `1` and none at
order `2`: the square of the value is `-1`, which would shrink the other diagonal to a point. -/
theorem exists_no_shadow : ∃ ρ : CoreRepresentation (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
      (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)) (Fin 5) (1 : ℂˣ) ℂ,
      ρ.IsIrreducible ∧ (∃ z, ρ.IsHyperbolicShadow 1 1 z) ∧
        ∀ r z, ¬ ρ.IsHyperbolicShadow 2 r z := by
  have hI : Complex.I ≠ -1 := fun h => by simpa using congrArg Complex.im h
  obtain ⟨ρ, hρ, hs⟩ := isHyperbolicShadow_squareRep (N := 1) Complex.I_ne_zero hI
    (by rw [pow_one]; exact hI)
  refine ⟨ρ, ⟨inferInstance, fun U _ => eq_bot_or_eq_top U⟩, ⟨_, hs⟩, ?_⟩
  rintro r z ⟨-, hT⟩
  choose x hx hx2 using hT
  have hinj : Function.Injective z :=
    injective_of_forall_isEdge fun d => (hx (square d)).2.1
  have h := congrArg (fun f : Module.End ℂ ℂ => f 1)
    (hx2 (square true) ⟨4, (square_isInnerEdge_iff true 4).2 rfl⟩)
  rw [hρ, smul_pow, one_pow, Complex.I_sq,
    (hx (square true)).2.2 _ 3 0 1 2 square_isLiftedSquare (by rw [square_label]; decide)] at h
  simp only [LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul, mul_one] at h
  exact one_add_shearBendRatio_ne_zero (hinj.ne (by decide)) (hinj.ne (by decide))
    (hinj.ne (by decide)) (hinj.ne (by decide : (3 : Fin 4) ≠ 0))
    (show 1 + shearBendRatio (z 0) (z 2) (z 3) (z 1) = 0 by rw [← h]; norm_num)

/-- Example: with all values `1` the representation of the square is cusped at every order. -/
theorem exists_isCusped_square : ∃ ρ : CoreRepresentation (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
      (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)) (Fin 5) (1 : ℂˣ) ℂ,
      ρ.IsCusped ∧ ρ.IsIrreducible ∧ ∀ N, ∃ z, ρ.IsHyperbolicShadow N 1 z := by
  obtain ⟨ρ, hi, hρ⟩ := exists_squareRep (y := 1) one_ne_zero (by norm_num)
  have hgen : ∀ T i hi, ρ.hom T (InnerChekhovFock.gen 1 T i hi) = 1 := by
    intro T i hi
    obtain ⟨s, hs⟩ := T.exists_label_eq i
    induction s using Sym2.ind with
    | _ a c =>
      obtain ⟨d, b, hq⟩ := hi.exists_isLiftedSquare hs
      rw [hρ T i hi _ _ _ _ hq hs]
      rcases diagonalPoints_ratio_cases hq with h | h <;> simp [h]
  refine ⟨ρ, fun T => ⟨fun c => apply_e_eq_one T (ρ.hom T) (fun i => hgen T i.1 i.2) _,
      apply_e_eq_one T (ρ.hom T) (fun i => hgen T i.1 i.2) _⟩, hi,
    fun N => ⟨diagonalPoints 1, square_equivariant _, fun T => ?_⟩⟩
  obtain ⟨x, hx⟩ := exists_isShearBendCoordinates (square_equivariant _)
    (diagonalPoints_injective one_ne_zero (by norm_num)) T
  refine ⟨x, hx, fun i => ?_⟩
  obtain ⟨s, hs⟩ := T.exists_label_eq i.1
  induction s using Sym2.ind with
  | _ a c =>
    obtain ⟨d, b, hq⟩ := i.2.exists_isLiftedSquare hs
    rw [hgen, one_pow, hx.2.2 i _ _ _ _ hq hs]
    rcases diagonalPoints_ratio_cases hq with h | h <;> simp [h]

/-- Non-example: with the value `2` the representation is irreducible with a shadow and is not
cusped, as the element of the surface acts by `2`. -/
theorem exists_not_isCusped_two : ∃ ρ : CoreRepresentation (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
      (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)) (Fin 5) (1 : ℂˣ) ℂ,
      ρ.IsIrreducible ∧ (∃ z, ρ.IsHyperbolicShadow 1 1 z) ∧
      ρ.hom (square true) ((square true).surfaceElement 1) ≠ 1 ∧ ¬ ρ.IsCusped := by
  obtain ⟨ρ, hρ, hs⟩ := isHyperbolicShadow_squareRep (y := 2) (N := 1) two_ne_zero (by norm_num)
    (by norm_num)
  have h : ρ.hom (square true) ((square true).surfaceElement 1) ≠ 1 := by
    have he : (square true).surfaceElement (1 : ℂˣ) = InnerChekhovFock.gen 1 (square true) 4
        ((square_isInnerEdge_iff true 4).2 rfl) := by
      classical
      refine congrArg (e _ _) (funext fun ⟨i, hi⟩ => ?_)
      obtain rfl := (square_isInnerEdge_iff true i).1 hi
      simp
    rw [he, hρ]
    intro h
    have := congrArg (fun f : Module.End ℂ ℂ => f 1) h
    norm_num at this
  exact ⟨ρ, ⟨inferInstance, fun U _ => eq_bot_or_eq_top U⟩, ⟨_, hs⟩, h, fun hc => h (hc _).2⟩

/-- Example: the double on a plane of the cusped representation of the square is cusped and has
its shadow, and is reducible: cusped asks nothing more. -/
theorem exists_isCusped_double : ∃ τ : CoreRepresentation
      (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
      (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)) (Fin 5) (1 : ℂˣ) (ℂ × ℂ),
      (∃ z, τ.IsHyperbolicShadow 1 1 z) ∧ τ.IsCusped ∧ ¬ τ.IsIrreducible := by
  obtain ⟨ρ, hc, -, hρ⟩ := exists_isCusped_square
  obtain ⟨z, hz, hT⟩ := hρ 1
  let f : Module.End ℂ ℂ →ₐ[ℂ] Module.End ℂ (ℂ × ℂ) := (LinearMap.prodMapAlgHom ℂ ℂ ℂ).comp
    ((AlgHom.id ℂ (Module.End ℂ ℂ)).prod (AlgHom.id ℂ (Module.End ℂ ℂ)))
  obtain ⟨τ, hτ'⟩ := exists_comp_algHom ρ f
  refine ⟨τ, ⟨z, hz, fun T => ?_⟩,
    fun T => ⟨fun c => ?_, ?_⟩, fun hτ => ?_⟩
  · obtain ⟨x, hx, hρx⟩ := hT T
    refine ⟨x, hx, fun i => ?_⟩
    rw [hτ', AlgHom.comp_apply, ← map_pow, hρx i, map_smul, map_one]
  · rw [hτ', AlgHom.comp_apply, (hc T).1 c, map_one]
  · rw [hτ', AlgHom.comp_apply, (hc T).2, map_one]
  rcases hτ.2 (Submodule.prod ⊤ ⊥) (fun T X v hv => by
      simp only [Submodule.mem_prod, Submodule.mem_top, true_and, Submodule.mem_bot] at hv ⊢
      rw [hτ']
      change (ρ.hom T X) v.2 = 0
      rw [hv, map_zero]) with h1 | h1
  · have : ((1 : ℂ), (0 : ℂ)) ∈ (⊥ : Submodule ℂ (ℂ × ℂ)) := h1 ▸ ⟨trivial, rfl⟩
    simp at this
  · have : ((0 : ℂ), (1 : ℂ)) ∈ Submodule.prod ⊤ (⊥ : Submodule ℂ ℂ) := h1 ▸ Submodule.mem_top
    simp at this

/-- Property: a representation isomorphic to a cusped one is cusped. -/
theorem isCusped_of_isIsomorphic {G' C' E' : Type*} [Group G'] [CircularOrder C'] [MulAction G' C']
    [TopologicalSpace E'] [MulAction G' E'] [SimplyConnectedSpace E'] {S' : Type*}
    [TopologicalSpace S'] {p' : E' → S'} {cusp' : C' → Filter E'} {ι' : Type*} [Fintype ι']
    [DecidableEq ι'] {κ : ℂˣ} {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {ρ : CoreRepresentation G' p' cusp' ι' κ V}
    {τ : CoreRepresentation G' p' cusp' ι' κ W} (h : ρ.IsIsomorphic τ) (hρ : ρ.IsCusped) :
    τ.IsCusped := by
  obtain ⟨B, hB⟩ := h
  intro T
  have e : B.conj (1 : Module.End ℂ V) = 1 := LinearMap.ext fun w => by simp [LinearEquiv.conj_apply]
  exact ⟨fun c => by rw [hB, (hρ T).1 c, e], by rw [hB, (hρ T).2, e]⟩

end Square

/-! ### The torus with one puncture -/

section Torus

open FareySet.Modular

/-- Example: on the torus with one puncture the inclusion of its group in `PSL(2, ℂ)` is the
shadow of a representation on a line at `q = 1` with values `1` along the Farey triangulation,
which is cusped. -/
theorem exists_isCusped_torus :
    ∃ (ρ : CoreRepresentation torusGroup (modelProj torusGroup Cusp (Fin 3))
        (modelCusp torusGroup Cusp (Fin 3)) (Fin 3) (1 : ℂˣ) ℂ)
      (r : torusGroup →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      (∀ g : torusGroup, r g = QuotientGroup.mk
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) (g : SL(2, ℤ)))) ∧
      (∀ i hi, ρ.hom puncturedTorus (InnerChekhovFock.gen 1 puncturedTorus i hi) = 1) ∧
      ρ.IsCusped ∧ ρ.IsIrreducible ∧ ∃ z, ρ.IsHyperbolicShadow 1 r z := by
  obtain ⟨ρ, z, r, hr, hinj, hz, hone, hX, hPH⟩ := exists_torusRep
  refine ⟨ρ, r, hr, hone, hPH, ⟨inferInstance, fun U _ => eq_bot_or_eq_top U⟩,
    z, hz, fun T => ?_⟩
  obtain ⟨x, hx⟩ := exists_isShearBendCoordinates hz hinj T
  refine ⟨x, hx, fun i => ?_⟩
  obtain ⟨s, hs⟩ := T.exists_label_eq i.1
  induction s using Sym2.ind with
  | _ a c =>
    obtain ⟨d, b, hq⟩ := i.2.exists_isLiftedSquare hs
    rw [pow_one, hX T i.1 i.2 _ _ _ _ hq hs, hx.2.2 i _ _ _ _ hq hs]

/-- Example: on the torus with one puncture at a primitive cube root of unity, the inclusion of
its group is the shadow of a cusped representation of dimension `3`. -/
theorem exists_isCusped_cubeRoot :
    ∃ (ω : ℂˣ) (_ : IsPrimitiveRoot (ω : ℂ) 3)
      (ρ : CoreRepresentation torusGroup (modelProj torusGroup Cusp (Fin 3))
        (modelCusp torusGroup Cusp (Fin 3)) (Fin 3) ω (Fin 3 → ℂ))
      (r : torusGroup →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      (∀ g : torusGroup, r g = QuotientGroup.mk
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) (g : SL(2, ℤ)))) ∧
      Module.finrank ℂ (Fin 3 → ℂ) = 3 ∧ ρ.IsCusped ∧ ρ.IsIrreducible ∧
        ∃ z, ρ.IsHyperbolicShadow 3 r z := by
  have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  let ω : ℂˣ := Units.mk0 _ (h.ne_zero (by norm_num))
  obtain ⟨ρ, z, r, hr, hinj, hz, hirr, hX, hPH, -⟩ := exists_torusCore (ω := ω) h
  refine ⟨ω, h, ρ, r, hr, Module.finrank_fin_fun ℂ, hPH, hirr, z, hz, fun T => ?_⟩
  obtain ⟨x, hx⟩ := exists_isShearBendCoordinates hz hinj T
  refine ⟨x, hx, fun i => ?_⟩
  obtain ⟨s, hs⟩ := T.exists_label_eq i.1
  induction s using Sym2.ind with
  | _ a c =>
    obtain ⟨d, b, hq⟩ := i.2.exists_isLiftedSquare hs
    rw [hX T i.1 i.2 _ _ _ _ hq hs, hx.2.2 i _ _ _ _ hq hs]

/-- Non-example: a lattice gives a representation on a line at `q = 1` on the torus with one
puncture.  The element of the puncture acts by `1` along every triangulation, but that of the surface
acts by `-1`: it is not cusped. -/
theorem exists_not_isCusped_surface :
    ∃ ρ : CoreRepresentation torusGroup (modelProj torusGroup Cusp (Fin 3))
        (modelCusp torusGroup Cusp (Fin 3)) (Fin 3) (1 : ℂˣ) ℂ,
      (∀ T c, ρ.hom T (T.cuspElement 1 c) = 1) ∧ (∀ T, ρ.hom T (T.surfaceElement 1) = -1) ∧
        ¬ ρ.IsCusped := by
  obtain ⟨ρ, h⟩ := exists_latticeRep
  refine ⟨ρ, fun T => (h T).1, fun T => (h T).2, fun hc => ?_⟩
  have h1 := congrArg (fun f : Module.End ℂ ℂ => f 1)
    ((hc puncturedTorus).2.symm.trans (h puncturedTorus).2)
  norm_num at h1

/-- Non-example: the trivial homomorphism is not the shadow of any representation on the torus
with one puncture: an enhancement would send all cusps to one point. -/
theorem not_isHyperbolicShadow_one {κ : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V] (N : ℕ)
    (ρ : CoreRepresentation torusGroup (modelProj torusGroup Cusp (Fin 3))
      (modelCusp torusGroup Cusp (Fin 3)) (Fin 3) κ V) :
    ∀ z, ¬ ρ.IsHyperbolicShadow N 1 z := by
  · rintro z ⟨hz, hT⟩
    obtain ⟨x, hx, -⟩ := hT puncturedTorus
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq torusGroup infty (ofRat 0)
    refine hx.2.1 infty (ofRat 0) (isEdge_of_torusLabel torusLabel_infty_zero) ?_
    rw [← hg, hz g, MonoidHom.one_apply, map_one, Equiv.Perm.one_apply]

/-- Non-example: the cusp map of the torus is not equivariant for the trivial homomorphism, and
so has no parameters for it, although it separates the ends of every edge. -/
theorem not_isShearBendCoordinates_one :
    ∃ (z : Cusp → OnePoint ℂ) (r : torusGroup →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      (∃ x, puncturedTorus.IsShearBendCoordinates r z x) ∧
      ∀ x, ¬ puncturedTorus.IsShearBendCoordinates 1 z x := by
  obtain ⟨z, r, hinj, hz, -⟩ := exists_cuspMap torusGroup
  refine ⟨z, r, exists_isShearBendCoordinates hz hinj puncturedTorus, fun x hx => ?_⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq torusGroup infty (ofRat 0)
  have := hx.1 g infty
  rw [hg, MonoidHom.one_apply, map_one, Equiv.Perm.one_apply] at this
  exact ofRat_ne_infty 0 (hinj this)

end Torus

/-! ### The sphere with three punctures -/

section Sphere

open FareySet.Modular

/-- Non-example: on the sphere with three punctures at a primitive cube root of unity `ω`, an
irreducible representation has shadow the inclusion of the group, and the element of the surface
acts by `1` along every triangulation, but that of the puncture at `∞` acts by `ω`: it is not
cusped. -/
theorem exists_not_isCusped_puncture :
    ∃ (ω : ℂˣ) (_ : IsPrimitiveRoot (ω : ℂ) 3)
      (ρ : CoreRepresentation sanov (modelProj sanov Cusp (Fin 3))
        (modelCusp sanov Cusp (Fin 3)) (Fin 3) ω ℂ)
      (r : sanov →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      ρ.IsIrreducible ∧ (∃ z, ρ.IsHyperbolicShadow 3 r z) ∧
      (∀ T, ρ.hom T (T.surfaceElement ω) = 1) ∧
      ρ.hom thricePuncturedSphere (thricePuncturedSphere.cuspElement ω infty) = (ω : ℂ) • 1 ∧
      ¬ ρ.IsCusped := by
  have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  let ω : ℂˣ := Units.mk0 _ (h.ne_zero (by norm_num))
  obtain ⟨ρ, z, r, -, hinj, hz, hirr, hX, hH, hP⟩ := exists_sphereCore (ω := ω) h
  refine ⟨ω, h, ρ, r, hirr, ⟨z, hz, fun T => ?_⟩, hH, hP, fun hc => ?_⟩
  · obtain ⟨x, hx⟩ := exists_isShearBendCoordinates hz hinj T
    refine ⟨x, hx, fun i => ?_⟩
    obtain ⟨s, hs⟩ := T.exists_label_eq i.1
    induction s using Sym2.ind with
    | _ a c =>
      obtain ⟨d, b, hq⟩ := i.2.exists_isLiftedSquare hs
      rw [hX T i.1 i.2 _ _ _ _ hq hs, hx.2.2 i _ _ _ _ hq hs]
  · have h1 := congrArg (fun f : Module.End ℂ ℂ => f 1)
      (hP.symm.trans ((hc thricePuncturedSphere).1 infty))
    simp only [LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul, mul_one] at h1
    exact h.ne_one (by norm_num) h1

end Sphere

end HyperbolicShadowSanity

end FareySet

end
