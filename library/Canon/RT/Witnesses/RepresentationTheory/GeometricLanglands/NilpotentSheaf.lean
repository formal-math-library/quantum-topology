import Canon.RepresentationTheory.GeometricLanglands.NilpotentSheaf
import Canon.RepresentationTheory.GeometricLanglands.NilpotentSheaf.Sanity
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Matrix.Notation

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj AddMonObj

namespace
  RT.Witnesses.RepresentationTheory.GeometricLanglands.NilpotentSheaf

section GLOne

variable {𝒟 : Type*} [Category 𝒟]
  [CartesianMonoidalCategory 𝒟]

/-- The action of a monoid object `N` on `B` in which every element acts as the identity;
its action map is the projection to `B`. -/
abbrev trivialAction (N B : 𝒟)
    [MonObj N] : ModObj N B where
  smul := snd N B
  one_smul := by
    simp [leftUnitor_hom]
  mul_smul := by
    change μ[N] ▷ B ≫ snd N B =
      (α_ N N B).hom ≫ N ◁ snd N B ≫ snd N B
    rw [whiskerLeft_snd, whiskerRight_snd]
    simp

/-- The vector group `𝔾_a × S` over a scheme `S`, given by the projection `𝔸¹_S → S`. -/
abbrev vectorGroup (S : Scheme.{u}) :
    Over S :=
  Over.mk (𝔸(PUnit.{u + 1}; S) ↘ S)

/-- A morphism `Y → 𝔸¹_S` over `S` is the same thing as a global function on `Y`, namely
the pullback of the coordinate. -/
def vectorGroupHomEquiv {S : Scheme.{u}}
    (Y : Over S) :
    (Y ⟶ vectorGroup S) ≃ Γ(Y.left, ⊤) where
  toFun φ := φ.left.appTop (AffineSpace.coord S PUnit.unit)
  invFun a :=
    Over.homMk (AffineSpace.homOfVector Y.hom fun _ => a)
      (AffineSpace.homOfVector_over Y.hom _)
  left_inv φ := by
    ext1; apply AffineSpace.hom_ext
    · change AffineSpace.homOfVector Y.hom _ ≫ _ = _
      exact (AffineSpace.homOfVector_over Y.hom _).trans
        (Over.w φ).symm
    · intro i
      cases i
      change (AffineSpace.homOfVector Y.hom _).appTop _ = _
      rw [AffineSpace.homOfVector_appTop_coord Y.hom]
  right_inv a := by
    change (AffineSpace.homOfVector Y.hom _).appTop
      (AffineSpace.coord S PUnit.unit) = a
    rw [AffineSpace.homOfVector_appTop_coord Y.hom]

/-- The function attached to a composite `r ≫ ψ` is the pullback along `r` of the function
attached to `ψ`. -/
theorem vectorGroupHomEquiv_comp {S : Scheme.{u}}
    {Y Z : Over S} (r : Y ⟶ Z) (ψ : Z ⟶ vectorGroup S) :
    vectorGroupHomEquiv Y (r ≫ ψ) =
      r.left.appTop (vectorGroupHomEquiv Z ψ) :=
  rfl

/-- The group law of `𝔸¹_X`, defined as the morphism whose attached function is the sum of
the two coordinates. -/
def vectorGroupAdd (X : Scheme.{u}) :
    vectorGroup X ⊗ vectorGroup X ⟶ vectorGroup X :=
  (vectorGroupHomEquiv _).symm
    (vectorGroupHomEquiv _
        (fst (vectorGroup X) (vectorGroup X)) +
      vectorGroupHomEquiv _
        (snd (vectorGroup X) (vectorGroup X)))

/-- The group law of `𝔸¹_X` corresponds to the sum of functions. -/
theorem vectorGroupHomEquiv_add {X : Scheme.{u}}
    {T : Over X} (f g : T ⟶ vectorGroup X) :
    vectorGroupHomEquiv T
        (lift f g ≫ vectorGroupAdd X) =
      vectorGroupHomEquiv T f +
        vectorGroupHomEquiv T g := by
  have expand := vectorGroupHomEquiv_comp (lift f g)
    ((vectorGroupHomEquiv (vectorGroup X ⊗ vectorGroup X)).symm
      (vectorGroupHomEquiv _
          (fst (vectorGroup X) (vectorGroup X)) +
        vectorGroupHomEquiv _
          (snd (vectorGroup X) (vectorGroup X))))
  refine expand.trans ?_
  rw [Equiv.apply_symm_apply, map_add,
    ← vectorGroupHomEquiv_comp, ← vectorGroupHomEquiv_comp,
    lift_fst, lift_snd]

/-- The multiplicative monoid structure of `𝔸¹_S` corresponds to the product of
functions. -/
theorem vectorGroupHomEquiv_mul {S : Scheme.{u}}
    {Y : Over S} (p q : Y ⟶ vectorGroup S) :
    vectorGroupHomEquiv Y
        (lift p q ≫ μ[affineLineOver S]) =
      vectorGroupHomEquiv Y p *
        vectorGroupHomEquiv Y q := by
  have expand := vectorGroupHomEquiv_comp (lift p q)
    ((vectorGroupHomEquiv (vectorGroup S ⊗ vectorGroup S)).symm
      (vectorGroupHomEquiv _
          (fst (vectorGroup S) (vectorGroup S)) *
        vectorGroupHomEquiv _
          (snd (vectorGroup S) (vectorGroup S))))
  refine expand.trans ?_
  rw [Equiv.apply_symm_apply, map_mul,
    ← vectorGroupHomEquiv_comp, ← vectorGroupHomEquiv_comp,
    lift_fst, lift_snd]

/-- The rational numbers in `CommRingCat`; we work over their spectrum. -/
abbrev ringQ : CommRingCat.{0} :=
  .of ℚ

/-- The coordinate ring `ℚ[x]` of the affine line. -/
abbrev ringA1 : CommRingCat.{0} :=
  .of (Polynomial ℚ)

/-- The curve we use, `𝔸¹_ℚ`, with its map down to `Spec ℚ`. -/
abbrev affineLine :
    Spec ringA1 ⟶ Spec ringQ :=
  Spec.map <| CommRingCat.ofHom <|
    algebraMap ℚ (Polynomial ℚ)

/-- The coordinate ring `ℚ[t, t⁻¹]` of `𝔾_m`, which is a Hopf algebra. -/
abbrev ringGm : CommRingCat.{0} :=
  .of (LaurentPolynomial ℚ)

/-- The group `GL₁ = 𝔾_m` over the rational numbers. -/
abbrev gmQ :
    Over (Spec ringQ) :=
  (Spec ringGm).asOver (Spec ringQ)

instance :
    GrpObj (Over.mk gmQ.hom) :=
  inferInstanceAs (GrpObj gmQ)

/-- The constant group scheme `𝒢 = 𝔾_m × 𝔸¹` on the curve, obtained from `𝔾_m` by
pullback. -/
abbrev gmA1 :
    Over (Spec ringA1) :=
  Over.mk <| pullback.snd gmQ.hom affineLine

instance :
    GrpObj gmA1 :=
  Over.grpObjMkPullbackSnd

/-- The total space of `𝔤𝔩₁ ⊗ Ω¹_{𝔸¹/ℚ}`. The generator `dx` trivialises this line bundle,
so the total space is `𝔾_a × 𝔸¹`. -/
abbrev higgsTot :
    Over (Spec ringA1) :=
  vectorGroup (Spec ringA1)

/-- The adjoint action of `𝔾_m` on `𝔤𝔩₁ ⊗ Ω¹`, trivial because the group is abelian. -/
instance adjointAction :
    ModObj gmA1 higgsTot :=
  trivialAction gmA1 higgsTot

theorem adjointAction_smul :
    ModObj.smul (M := gmA1) (X := higgsTot) =
      snd gmA1 higgsTot :=
  rfl


/-- The locus `{θ = 0}` of `Higgs_{GL₁} = T*Bun_{GL₁}`, consisting of the pairs whose Higgs
field is zero. Here the Higgs fields have coefficients in `A`, and `z` is the zero section of
`A`. -/
def zeroSection
    {A : HiggsCoefficient affineLine gmA1}
    (z : 𝟙_ (Over (Spec ringA1)) ⟶ A.tot) :
    ObjectProperty (HiggsStack affineLine A) :=
  fun q => q.sec = toUnit _ ≫ z

/-- The zero section is stable under pullback of Higgs pairs, hence defines a substack. -/
theorem zeroSection_of_hom
    {A : HiggsCoefficient affineLine gmA1}
    {z : 𝟙_ (Over (Spec ringA1)) ⟶ A.tot}
    {a b : HiggsStack affineLine A}
    (φ : a ⟶ b) (hb : zeroSection z b) :
    zeroSection z a := by
  have vanish : b.sec = _ := hb
  rcases φ with ⟨m, hm⟩
  change a.sec = _
  rw [← hm, vanish, ← Category.assoc,
    toUnit_unique (Bun.Hom.tot m ≫ toUnit _) (toUnit _)]

/-- The constant sheaves on `Bun_{GL₁}`, where the curve is `𝔸¹_ℚ`. They form the pretriangulated
category `Shv = K(Vect_ℚ) ≃ D(Vect_ℚ)`, seen as pullbacks from the point along `Bun_{GL₁} → pt`.
The singular support is empty for `F = 0`, and for every other `F` it is the zero section
`{θ = 0}` of `Higgs_{GL₁} = T*Bun_{GL₁}`. The coefficients `A` of the Higgs fields and their zero
section `z` are part of the input. -/
def constantSheaves
    {A : HiggsCoefficient affineLine gmA1}
    (z : 𝟙_ (Over (Spec ringA1)) ⟶ A.tot) :
    Bun.Sheaves.{1, 0}
      affineLine A ⊤ :=
  Bun.Sheaves.model
    (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ))
    (zeroSection z) zeroSection_of_hom

end GLOne

section Sl2

attribute [local instance 100]
  LieRing.ofAssociativeRing

/-- Rational `2 × 2` matrices, that is `𝔤𝔩₂(ℚ)`, the ambient Lie algebra of `𝔰𝔩₂(ℚ)`. -/
abbrev Mat : Type :=
  Matrix (Fin 2) (Fin 2) ℚ

/-- Traceless upper triangular matrices, as a Lie subalgebra of `𝔤𝔩₂(ℚ)`. -/
def borelMat :
    LieSubalgebra ℚ Mat where
  carrier :=
    {A | A 1 0 = 0 ∧ A 0 0 + A 1 1 = 0}
  add_mem' {A B} hA hB := by
    simp only [Matrix.add_apply, Set.mem_ofPred_eq] at hA hB ⊢
    constructor
    · linear_combination hA.1 + hB.1
    · linear_combination hA.2 + hB.2
  zero_mem' := by
    simp
  smul_mem' r A hA := by
    simp only [smul_eq_mul, Matrix.smul_apply, Set.mem_ofPred_eq] at hA ⊢
    constructor
    · linear_combination r * hA.1
    · linear_combination r * hA.2
  lie_mem' {A B} hA hB := by
    simp only [Ring.lie_def, Matrix.mul_apply, Matrix.sub_apply,
      Set.mem_ofPred_eq, Fin.sum_univ_two] at hA hB ⊢
    constructor
    · linear_combination (B 0 0 - B 1 1) * hA.1 + (A 1 1 - A 0 0) * hB.1
    · ring

/-- The raising operator `E`, with a single entry `1` in the upper right corner. -/
def matE : Mat :=
  !![0, 1; 0, 0]

/-- The generator `H = diag(1, -1)` of the diagonal Cartan subalgebra. -/
def matH : Mat :=
  !![1, 0; 0, -1]

/-- The lowering operator `F`, with a single entry `1` in the lower left corner. -/
def matF : Mat :=
  !![0, 0; 1, 0]

/-- An sl₂-triple `(h, e, f)` of rational matrices compatible with the Borel `𝔟`: the
member `h` belongs to `𝔟`, and `e` is strictly upper triangular, so belongs to the nilradical
`𝔫`. -/
structure CompatibleTriple where
  /-- One of the members `h` (semisimple), `e` (nilpositive) and `f` (nilnegative). -/
  (h e f : Mat)
  isSl2 :
    IsSl2Triple h e f
  e_mem :
    e 0 0 = 0 ∧
      e 1 0 = 0 ∧ e 1 1 = 0
  h_mem :
    h ∈ borelMat

/-- The usual basis `(H, E, F)` is a compatible triple. -/
def standardTriple :
    CompatibleTriple :=
  ⟨matH, matE, matF,
    { h_ne_zero := by
        intro h0
        have corner := congrFun (congrFun h0 0) 0
        simp [matH] at corner
      lie_e_f := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [matE, matF, matH, Ring.lie_def]
      lie_h_e_nsmul := by
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num [matE, matH, Ring.lie_def]
      lie_h_f_nsmul := by
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num [matF, matH, Ring.lie_def] },
    by simp [matE],
    by simp [borelMat, matH]⟩

namespace CompatibleTriple

variable (t : CompatibleTriple)

theorem e_eq :
    t.e = t.e 0 1 • matE := by
  rcases t.e_mem with ⟨z00, z10, z11⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matE, z00, z10, z11]

theorem e01_ne_zero :
    t.e 0 1 ≠ 0 := by
  intro h0
  apply t.isSl2.h_ne_zero
  rw [← t.isSl2.lie_e_f, t.e_eq, h0, zero_smul, zero_lie]

theorem e_mem_borel :
    t.e ∈ borelMat := by
  refine ⟨t.e_mem.2.1, ?_⟩
  rw [t.e_mem.2.2, t.e_mem.1, add_zero]

theorem h_eq :
    t.h = matH + t.h 0 1 • matE := by
  rcases t.e_mem with ⟨z00, -, z11⟩
  rcases t.h_mem with ⟨b10, btr⟩
  -- Reading `[h, e] = 2e` in the upper right corner gives `h₀₀ - h₁₁ = 2`.
  have corner := congrFun (congrFun t.isSl2.lie_h_e_nsmul 0) 1
  simp only [Ring.lie_def, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.smul_apply,
    Fin.sum_univ_two, z00, z11] at corner
  rw [two_nsmul] at corner
  have gap : t.h 0 0 - t.h 1 1 = 2 := by
    apply mul_right_cancel₀ t.e01_ne_zero
    linear_combination corner
  have d0 : t.h 0 0 = 1 := by linarith
  have d1 : t.h 1 1 = -1 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matE, matH, d0, d1, b10]

theorem f_trace :
    t.f 0 0 + t.f 1 1 = 0 := by
  -- Take traces in `[h, f] = -2f`; the left side has trace zero.
  have traces := congrArg Matrix.trace t.isSl2.lie_h_f_nsmul
  rw [Ring.lie_def, Matrix.trace_sub,
    Matrix.trace_mul_comm, sub_self,
    Matrix.trace_neg, Matrix.trace_smul,
    Matrix.trace_fin_two, two_nsmul] at traces
  linarith

end CompatibleTriple

/-- `𝔤 = 𝔰𝔩₂(ℚ)`, the traceless rational `2 × 2` matrices. -/
abbrev Sl2 : Type :=
  LieAlgebra.SpecialLinear.sl (Fin 2) ℚ

/-- A matrix lies in `𝔰𝔩₂` if and only if its diagonal entries add up to zero. -/
theorem mem_sl2_iff (A : Mat) :
    A ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℚ ↔
      A 0 0 + A 1 1 = 0 := by
  change Matrix.traceLinearMap (Fin 2) ℚ ℚ A = 0 ↔
    A 0 0 + A 1 1 = 0
  rw [Matrix.traceLinearMap_apply,
    Matrix.trace_fin_two]

/-- The element of `𝔰𝔩₂(ℚ)` given by a traceless matrix. -/
def toSl2 (A : Mat)
    (hA : A 0 0 + A 1 1 = 0) : Sl2 :=
  ⟨A, (mem_sl2_iff A).mpr hA⟩

/-- The Borel subalgebra `𝔟` of `𝔰𝔩₂(ℚ)` formed by its upper triangular elements. -/
def borel :
    LieSubalgebra ℚ Sl2 :=
  borelMat.comap
    (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ).incl

/-- The matrix underlying an element of `𝔟`. -/
abbrev mat (b : borel) :
    Mat :=
  ((b : Sl2) : Mat)

theorem mat_mem (b : borel) :
    mat b 1 0 = 0 ∧
      mat b 0 0 + mat b 1 1 = 0 :=
  b.property

namespace CompatibleTriple

variable (t : CompatibleTriple)

/-- The semisimple member of the triple, taken in `𝔰𝔩₂(ℚ)`. -/
def hS : Sl2 :=
  toSl2 t.h t.h_mem.2

/-- The nilpositive member of the triple, taken in `𝔰𝔩₂(ℚ)`. -/
def eS : Sl2 :=
  toSl2 t.e t.e_mem_borel.2

/-- The nilnegative member of the triple, taken in `𝔰𝔩₂(ℚ)`. -/
def fS : Sl2 :=
  toSl2 t.f t.f_trace

/-- The three elements of `𝔰𝔩₂(ℚ)` obtained from a compatible triple again form an
sl₂-triple. -/
theorem isSl2S :
    IsSl2Triple t.hS t.eS t.fS :=
  { h_ne_zero := fun h0 =>
      t.isSl2.h_ne_zero (congrArg Subtype.val h0)
    lie_e_f :=
      Subtype.ext t.isSl2.lie_e_f
    lie_h_e_nsmul :=
      Subtype.ext t.isSl2.lie_h_e_nsmul
    lie_h_f_nsmul :=
      Subtype.ext t.isSl2.lie_h_f_nsmul }

theorem hS_mem :
    t.hS ∈ borel :=
  t.h_mem

theorem eS_mem :
    t.eS ∈ borel :=
  t.e_mem_borel

end CompatibleTriple

/-- The degree `i` piece `V^can_{τ,i} = 𝔟^{e} ∩ 𝔤_i`: those `x ∈ 𝔟` which commute with `e`
and satisfy `[h, x] = 2i x`. -/
def canSpace (t : CompatibleTriple)
    (n : ℤ) :
    Submodule ℚ borel where
  carrier :=
    {b | ⁅t.e, mat b⁆ = 0 ∧
      ⁅t.h, mat b⁆ = (2 * n : ℚ) • mat b}
  add_mem' {b c} hb hc := by
    change ⁅t.e, mat b + mat c⁆ = 0 ∧
      ⁅t.h, mat b + mat c⁆ = (2 * n : ℚ) • (mat b + mat c)
    constructor
    · rw [lie_add, hb.1, hc.1, add_zero]
    · rw [lie_add, hb.2, hc.2, smul_add]
  zero_mem' := by
    change ⁅t.e, (0 : Mat)⁆ = 0 ∧
      ⁅t.h, (0 : Mat)⁆ = (2 * n : ℚ) • (0 : Mat)
    constructor
    · rw [lie_zero]
    · rw [lie_zero, smul_zero]
  smul_mem' r b hb := by
    change ⁅t.e, r • mat b⁆ = 0 ∧
      ⁅t.h, r • mat b⁆ = (2 * n : ℚ) • (r • mat b)
    constructor
    · rw [lie_smul, hb.1, smul_zero]
    · rw [lie_smul, hb.2, smul_comm]

/-- The same degree `i` piece, formed with the standard elements `H` and `E`. -/
def stdSpace (n : ℤ) :
    Submodule ℚ borel where
  carrier :=
    {b | ⁅matE, mat b⁆ = 0 ∧
      ⁅matH, mat b⁆ = (2 * n : ℚ) • mat b}
  add_mem' {b c} hb hc := by
    change ⁅matE, mat b + mat c⁆ = 0 ∧
      ⁅matH, mat b + mat c⁆ = (2 * n : ℚ) • (mat b + mat c)
    constructor
    · rw [lie_add, hb.1, hc.1, add_zero]
    · rw [lie_add, hb.2, hc.2, smul_add]
  zero_mem' := by
    change ⁅matE, (0 : Mat)⁆ = 0 ∧
      ⁅matH, (0 : Mat)⁆ = (2 * n : ℚ) • (0 : Mat)
    constructor
    · rw [lie_zero]
    · rw [lie_zero, smul_zero]
  smul_mem' r b hb := by
    change ⁅matE, r • mat b⁆ = 0 ∧
      ⁅matH, r • mat b⁆ = (2 * n : ℚ) • (r • mat b)
    constructor
    · rw [lie_smul, hb.1, smul_zero]
    · rw [lie_smul, hb.2, smul_comm]

theorem canSpace_eq (t : CompatibleTriple)
    (n : ℤ) :
    canSpace t n = stdSpace n := by
  ext b
  change
    (⁅t.e, mat b⁆ = 0 ∧
      ⁅t.h, mat b⁆ = (2 * n : ℚ) • mat b) ↔
    (⁅matE, mat b⁆ = 0 ∧
      ⁅matH, mat b⁆ = (2 * n : ℚ) • mat b)
  have eForm := t.e_eq
  have hForm := t.h_eq
  have scale := t.e01_ne_zero
  rw [eForm, hForm, smul_lie, add_lie, smul_lie,
    smul_eq_zero, or_iff_right scale]
  -- once `b` commutes with `E`, the `E`-component of `h` acts on it by zero
  refine and_congr_right fun commutes => ?_
  rw [commutes, smul_zero, add_zero]

theorem stdSpace_eq_bot {n : ℤ}
    (hn : n ≠ 1) :
    stdSpace n = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 ?_
  rintro b ⟨withE, withH⟩
  obtain ⟨b10, btr⟩ := mat_mem b
  have cornerE := congrFun (congrFun withE 0) 1
  have cornerH := congrFun (congrFun withH 0) 1
  simp only [matE, matH, Ring.lie_def, smul_eq_mul,
    Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
    Matrix.of_apply, Matrix.empty_val', Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at cornerE cornerH
  have cast_ne : (n : ℚ) ≠ 1 :=
    fun h1 => hn (by exact_mod_cast h1)
  have b00 : mat b 0 0 = 0 := by linarith
  have b11 : mat b 1 1 = 0 := by linarith
  have vanish : (1 - (n : ℚ)) * mat b 0 1 = 0 := by linarith
  have b01 : mat b 0 1 = 0 :=
    (mul_eq_zero.1 vanish).resolve_left
      (sub_ne_zero.2 cast_ne.symm)
  apply Subtype.ext
  apply Subtype.ext
  change mat b = 0
  ext k l
  fin_cases k <;> fin_cases l <;> simp [b00, b01, b10, b11]

theorem iSupIndep_stdSpace :
    iSupIndep stdSpace := by
  intro n
  rcases eq_or_ne n 1 with rfl | hn
  · exact Disjoint.mono_right
      (iSup₂_le fun m hm => (stdSpace_eq_bot hm).le)
      disjoint_bot_right
  · rw [stdSpace_eq_bot hn]
    exact disjoint_bot_left

/-- The system of canonical subspaces for the Borel subalgebra `𝔟` of traceless upper triangular
matrices in `𝔤 = 𝔰𝔩₂(ℚ)`. It is indexed by the sl₂-triples `τ = (h, e, f)` with `h ∈ 𝔟` and
`e ∈ 𝔫`, and `V^can_{τ,i}` consists of the `x ∈ 𝔟^{e}` with `[h, x] = 2i x`; hence
`V^can_τ = ℚ · E`, placed in degree `1`, the exponent of `𝔰𝔩₂`.
See more: frenkel-langlands-loop-groups, §4.2.4, unnumbered, p. 116 (`G = PGL₂`). -/
theorem sl2CanonicalSubspaces_mem_iff
    (τ : CompatibleTriple) (i : ℤ) (x : borel) :
    x ∈ canSpace τ i ↔
      ⁅τ.eS, x.1⁆ = 0 ∧
        ⁅τ.hS, x.1⁆ = (2 * i : ℚ) • x.1 := by
  change
    (⁅τ.e, mat x⁆ = 0 ∧
      ⁅τ.h, mat x⁆ = (2 * i : ℚ) • mat x) ↔ _
  refine ⟨fun hx => ⟨Subtype.ext hx.1, Subtype.ext hx.2⟩, fun hx => ?_⟩
  have commutes := congrArg Subtype.val hx.1
  have weight := congrArg Subtype.val hx.2
  exact ⟨commutes, weight⟩

/-- For a fixed triple `τ`, the pieces `V^can_{τ,i}` in the various degrees `i` are independent. -/
theorem sl2CanonicalSubspaces_independent
    (τ : CompatibleTriple) :
    iSupIndep (canSpace τ) := by
  have same : canSpace τ = stdSpace :=
    funext (canSpace_eq τ)
  rw [same]
  exact iSupIndep_stdSpace

/-- The identification `V^can_τ ≅ V^can_{τ'}`. Writing `e = c(τ) E`, it is multiplication by
`c(τ')/c(τ)`, which is the effect of `Ad(b)` for an element `b ∈ B` that conjugates `τ` into
`τ'`. -/
def sl2CanonicalSubspacesIso
    (τ τ' : CompatibleTriple) (i : ℤ) :
    canSpace τ i ≃ₗ[ℚ] canSpace τ' i :=
  (LinearEquiv.ofEq _ _
    ((canSpace_eq τ i).trans
      (canSpace_eq τ' i).symm)).trans
    (LinearEquiv.smulOfNeZero ℚ
      (canSpace τ' i)
      (τ'.e 0 1 / τ.e 0 1)
      (div_ne_zero τ'.e01_ne_zero
        τ.e01_ne_zero))

/-- Going from `τ` to `τ'` and then to `τ''` identifies the canonical subspaces in the same way as
going from `τ` to `τ''` directly. -/
theorem sl2CanonicalSubspacesIso_trans
    (τ τ' τ'' : CompatibleTriple) (i : ℤ)
    (x : canSpace τ i) :
    sl2CanonicalSubspacesIso τ' τ'' i
        (sl2CanonicalSubspacesIso τ τ' i x) =
      sl2CanonicalSubspacesIso τ τ'' i x := by
  apply Subtype.ext
  simp only [sl2CanonicalSubspacesIso,
    LinearEquiv.coe_ofEq_apply,
    LinearEquiv.smulOfNeZero_apply,
    LinearEquiv.trans_apply, SetLike.val_smul]
  rw [smul_smul,
    div_mul_div_cancel₀ τ'.e01_ne_zero]


/-- The raising operator `E`, viewed as an element of `𝔟`. -/
def borelE :
    borel :=
  ⟨toSl2 matE (by simp [matE]),
    by simp [matE, toSl2, borelMat, borel]⟩

theorem mat_borelE :
    mat borelE = matE :=
  rfl

theorem mat_zero :
    mat 0 = 0 :=
  rfl

/-- Non-triviality of the canonical subspaces: for the triple `(H, E, F)`, which is compatible
with `𝔟`, the degree `1` piece contains `E` and so is non-zero
(recall `sl2CanonicalSubspaces.space = canSpace`). -/
theorem canSpace_standardTriple_ne_bot :
    canSpace standardTriple 1 ≠ ⊥ := by
  intro trivial_piece
  have member : borelE ∈ canSpace standardTriple 1 := by
    refine ⟨lie_self matE, ?_⟩
    rw [mat_borelE]
    ext k l
    fin_cases k <;> fin_cases l <;>
      norm_num [matE, matH, standardTriple, Ring.lie_def]
  rw [trivial_piece, Submodule.mem_bot] at member
  have corner : matE 0 1 = (0 : Mat) 0 1 :=
    congrArg (fun b : borel => mat b 0 1) member
  simp [matE] at corner

end Sl2

end
  RT.Witnesses.RepresentationTheory.GeometricLanglands.NilpotentSheaf
