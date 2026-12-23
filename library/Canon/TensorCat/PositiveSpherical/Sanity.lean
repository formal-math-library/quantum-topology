import Canon.FieldTheory.MaxCyclotomicReal.ToReal
import Canon.TensorCat.PositiveSpherical
import Canon.TensorCat.FPdim
import Canon.TensorCat.GaussSum
import Canon.TensorCat.GlobalDim
import Canon.TensorCat.PivotalTwist
import Canon.TensorCat.TwistPivotal
import Canon.Lemmas.QuantumSl2.PositiveSpherical
import Canon.Lemmas.TensorCat.PositiveSpherical
import Canon.Lemmas.TensorCat.PositiveSphericalTwist
import Canon.Lemmas.TensorCat.VecExtension
import Canon.Lemmas.TensorCat.VecG.PositiveSpherical

/-!
# Tests for positive spherical structures

Tests of `TensorCat.IsPositiveSpherical`, the positivity of a spherical structure of a fusion
category over `k` for an embedding `ϕ` of the real cyclotomic numbers `maxCyclotomicReal k`
into the real numbers.

* Examples: graded vector spaces of every finite group, among them fusion categories that carry
  no braiding, for every embedding; the quotient category of quantum `sl₂` at
  `s = exp(2πi/16)`, for the inclusion of the real cyclotomic complex numbers into `ℝ`.
* A spherical structure that is not positive: super vector spaces with the spherical structure
  of the trivial twist, for which the odd line has dimension `-1`, for every embedding; quantum
  `sl₂` at `s = exp(2πi 3/16)`, where the fundamental object has dimension `-√2`, for the
  inclusion.
* The scalars of the unit matter: complex vector spaces, seen over the real numbers, have no
  positive spherical structure, though their one simple object has dimension `1`.
* The embedding matters: quantum `sl₂` at `s = exp(2πi/16)` is positive exactly for the
  embeddings that send `√2` to a positive number, and at `s = exp(2πi 3/16)` exactly for those
  that send `√2` to a negative number, and there are embeddings of both kinds.
* Properties of the source: a positive spherical structure is unique; the image of the
  dimension of a simple object is its Frobenius–Perron dimension, and the image of its squared
  norm is the square of that dimension; the category is pseudo-unitary.
* The form of the source: in a braided fusion category over an algebraically closed field of
  characteristic zero the dimensions of a spherical structure are real cyclotomic numbers, and
  positivity is the positivity of their images.  Over `ℂ`, for the inclusion, positivity says
  that the dimensions of the simple objects are positive real numbers.
* The notion on ribbon structures, `TensorCat.IsPositiveTwist`: the spherical structure of a
  ribbon structure is positive exactly when the ribbon structure is, and a pivotal structure on
  a braided category is a positive spherical structure exactly when its twist is a positive
  ribbon structure.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace PositiveSphericalSanity

/-! ### Notation for the choice of the pivotal structure

Lean does not print an instance argument.  The following abbreviations keep the pivotal
structure visible in the statements that compare two of them. -/

section Notation

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]

/-- The pivotal structure `P` is a positive spherical structure for the embedding `ϕ`. -/
def IsPositiveSphericalOf (ϕ : maxCyclotomicReal k →+* ℝ) (P : PivotalCategoryB C) : Prop :=
  @IsPositiveSpherical k _ ϕ C _ _ _ _ _ P

/-- The pivotal structure `P` is spherical. -/
def IsSphericalOf (P : PivotalCategoryB C) : Prop :=
  @IsSpherical C _ _ _ P

variable (k) in
/-- The dimension of an object for the pivotal structure `P`, as a scalar. -/
noncomputable def scalarDimOf (P : PivotalCategoryB C) (X : C) : k :=
  @PivotalCategoryB.scalarDim C _ _ _ k _ _ _ P X

end Notation

/-! ### Examples -/

section Examples

open groupCohomology

/-- Graded vector spaces of a finite group `G`, commutative or not, with a 3-cocycle `ω`, over
any field: the pivotal structure is a positive spherical structure for every embedding of the
real cyclotomic numbers of the field into `ℝ`, every simple object having dimension `1`. -/
theorem isPositiveSpherical_vecG {k : Type u} [Field k] {G : Type v} [Group G] [Finite G]
    (ω : mulCocycles₃ G kˣ) (ϕ : maxCyclotomicReal k →+* ℝ) :
    IsPositiveSpherical ϕ (VecG k ω) ∧
      ∀ a : SimpleClass (VecG k ω), PivotalCategoryB.scalarDim k a.out = 1 :=
  ⟨VecG.isPositiveSpherical ω ϕ, VecG.scalarDim_simpleClass_out k ω⟩

/-- A fusion category with a positive spherical structure and no braiding at all: graded vector
spaces of the symmetric group on three letters, for any 3-cocycle.  The notion asks for no
braiding and no twist. -/
theorem isPositiveSpherical_vecG_perm (ω : mulCocycles₃ (Equiv.Perm (Fin 3)) ℂˣ) :
    IsPositiveSpherical maxCyclotomicReal.toReal (VecG ℂ ω) ∧
      IsEmpty (BraidedCategory (VecG ℂ ω)) :=
  ⟨VecG.isPositiveSpherical ω _,
    VecG.isEmpty_braidedCategory ω (g := Equiv.swap 0 1) (h := Equiv.swap 1 2) (by decide)⟩

/-- A spherical structure that is not positive.  Super vector spaces, as graded vector spaces of
`ℤ/2` with the braiding `(-1)^(a b)`, have the identity as a ribbon structure; its pivotal
structure `u ∘ 1`, with `u` the Drinfeld morphism, is spherical and gives the odd line the
dimension `-1`, so it is not positive, for any embedding.  The pivotal structure of graded
vector spaces, for which both lines have dimension `1`, is the positive one. -/
theorem not_isPositiveSpherical_sVec_refl (ϕ : maxCyclotomicReal ℂ →+* ℝ)
    (h : IsTwist (Iso.refl (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ)))))) :
    IsSphericalOf (twistPivotal _ h) ∧
      scalarDimOf ℂ (twistPivotal _ h)
        (VecG.simpleClassEquiv ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))
          (Multiplicative.ofAdd 1)).out = -1 ∧
      ¬ IsPositiveSphericalOf ϕ (twistPivotal _ h) ∧
      IsPositiveSpherical ϕ (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))) :=
  ⟨isSpherical_twistPivotal (VecG.isRibbon_refl _ VecG.sVecCocycle_pairing),
    (VecG.scalarDim_twistPivotal_refl_sVec ℂ _).trans (if_neg (by decide)),
    VecG.not_isPositiveSpherical_twistPivotal_refl_sVec ℂ ϕ, VecG.isPositiveSpherical _ ϕ⟩

open Complex QuantumSl2 in
/-- The quotient category of quantum `sl₂` at `s = exp(2πi a/16)` with `a` odd, a fusion
category with the fusion rules of the Ising categories whose simple objects have the dimensions
`1`, `2 cos(πa/4) = ±√2`, `1` for its pivotal structure: the structure is a positive spherical
structure, for the inclusion of the real cyclotomic numbers into `ℝ`, exactly when
`cos(πa/4) > 0`.  So it is positive for `a = 1` and not positive for `a = 3`. -/
theorem isPositiveSpherical_quantumSl2 {s : ℂˣ} {a : ℕ} (ha : Odd a)
    (hs : (s : ℂ) = exp (2 * Real.pi * I * a / 16)) :
    (IsPositiveSpherical maxCyclotomicReal.toReal (FundamentalQuotient s) ↔
        0 < Real.cos (Real.pi * a / 4)) ∧
      (a = 1 → IsPositiveSpherical maxCyclotomicReal.toReal (FundamentalQuotient s)) ∧
      (a = 3 → ¬ IsPositiveSpherical maxCyclotomicReal.toReal (FundamentalQuotient s)) := by
  have key := FundamentalQuotient.isPositiveSpherical_of_eq_exp_iff ha hs
  refine ⟨key, fun h1 => key.2 ?_, fun h3 hp => ?_⟩
  · rw [h1, Nat.cast_one, mul_one]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · have h2 := key.1 hp
    rw [h3] at h2
    have h4 : Real.cos (Real.pi * ((3 : ℕ) : ℝ) / 4) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by push_cast; linarith [Real.pi_pos])
        (by push_cast; linarith [Real.pi_pos])
    exact lt_asymm h2 h4

open Complex QuantumSl2 in
/-- The embedding matters.  For an embedding `ϕ` of the real cyclotomic complex numbers into
`ℝ`, the pivotal structure of the quotient category of quantum `sl₂` at `s = exp(2πi/16)`,
where the fundamental object has dimension `√2`, is `ϕ`-positive exactly when `ϕ (√2) > 0`, and
the one at `s = exp(2πi 3/16)`, where it has dimension `-√2`, exactly when `ϕ (√2) < 0`. -/
theorem isPositiveSpherical_quantumSl2_iff_map_sqrt_two {s : ℂˣ}
    (ϕ : maxCyclotomicReal ℂ →+* ℝ) :
    ((s : ℂ) = exp (2 * Real.pi * I * (1 : ℕ) / 16) →
      (IsPositiveSpherical ϕ (FundamentalQuotient s) ↔
        0 < ϕ ⟨((Real.sqrt 2 : ℝ) : ℂ), RealCyclotomic.ofReal_sqrt_two_mem⟩)) ∧
    ((s : ℂ) = exp (2 * Real.pi * I * (3 : ℕ) / 16) →
      (IsPositiveSpherical ϕ (FundamentalQuotient s) ↔
        ϕ ⟨((Real.sqrt 2 : ℝ) : ℂ), RealCyclotomic.ofReal_sqrt_two_mem⟩ < 0)) := by
  have h1 : 2 * Real.cos (Real.pi * ((1 : ℕ) : ℝ) / 4) = Real.sqrt 2 := by
    rw [Nat.cast_one, mul_one, Real.cos_pi_div_four]
    ring
  have h3 : 2 * Real.cos (Real.pi * ((3 : ℕ) : ℝ) / 4) = -Real.sqrt 2 := by
    rw [show Real.pi * ((3 : ℕ) : ℝ) / 4 = Real.pi - Real.pi / 4 by push_cast; ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]
    ring
  constructor
  · intro hs
    rw [FundamentalQuotient.isPositiveSpherical_of_eq_exp_iff_exists (by decide) hs ϕ, h1]
    constructor
    · rintro ⟨z, hz, hpos⟩
      rwa [← Subtype.ext (a1 := z)
        (a2 := ⟨((Real.sqrt 2 : ℝ) : ℂ), RealCyclotomic.ofReal_sqrt_two_mem⟩) hz]
    · intro hpos
      exact ⟨_, rfl, hpos⟩
  · intro hs
    rw [FundamentalQuotient.isPositiveSpherical_of_eq_exp_iff_exists (by decide) hs ϕ, h3]
    have hneg : ∀ z : maxCyclotomicReal ℂ, (z : ℂ) = ((-Real.sqrt 2 : ℝ) : ℂ) →
        ϕ z = -ϕ ⟨((Real.sqrt 2 : ℝ) : ℂ), RealCyclotomic.ofReal_sqrt_two_mem⟩ := by
      intro z hz
      rw [← map_neg]
      congr 1
      apply Subtype.ext
      rw [hz]
      push_cast
      rfl
    constructor
    · rintro ⟨z, hz, hpos⟩
      rw [hneg z hz] at hpos
      linarith
    · intro hpos
      refine ⟨-⟨((Real.sqrt 2 : ℝ) : ℂ), RealCyclotomic.ofReal_sqrt_two_mem⟩, ?_, ?_⟩
      · push_cast
        rfl
      · rw [map_neg]
        linarith

open Complex QuantumSl2 in
/-- Embeddings of both kinds exist.  The pivotal structure of the quotient category of quantum
`sl₂` at `s = exp(2πi 3/16)` is not positive for the inclusion of the real cyclotomic numbers
into `ℝ`, and it is positive for another embedding; that embedding makes the structure at
`s = exp(2πi/16)`, which is positive for the inclusion, not positive. -/
theorem exists_isPositiveSpherical_quantumSl2_and_not {s t : ℂˣ}
    (hs : (s : ℂ) = exp (2 * Real.pi * I * (3 : ℕ) / 16))
    (ht : (t : ℂ) = exp (2 * Real.pi * I * (1 : ℕ) / 16)) :
    ¬ IsPositiveSpherical maxCyclotomicReal.toReal (FundamentalQuotient s) ∧
      IsPositiveSpherical maxCyclotomicReal.toReal (FundamentalQuotient t) ∧
      ∃ ψ : maxCyclotomicReal ℂ →+* ℝ, IsPositiveSpherical ψ (FundamentalQuotient s) ∧
        ¬ IsPositiveSpherical ψ (FundamentalQuotient t) := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hre : maxCyclotomicReal.toReal
      ⟨((Real.sqrt 2 : ℝ) : ℂ), RealCyclotomic.ofReal_sqrt_two_mem⟩ = Real.sqrt 2 :=
    Complex.ofReal_re _
  obtain ⟨ψ, hψ⟩ := RealCyclotomic.exists_ringHom_sqrt_two_eq_neg
  refine ⟨?_, ?_, ψ, ?_, ?_⟩
  · rw [(isPositiveSpherical_quantumSl2_iff_map_sqrt_two _).2 hs, hre]
    linarith
  · rw [(isPositiveSpherical_quantumSl2_iff_map_sqrt_two _).1 ht, hre]
    exact h2
  · rw [(isPositiveSpherical_quantumSl2_iff_map_sqrt_two _).2 hs, hψ]
    linarith
  · rw [(isPositiveSpherical_quantumSl2_iff_map_sqrt_two _).1 ht, hψ]
    linarith

/-- The unit object must have only the scalars as endomorphisms.  Finite-dimensional complex
vector spaces over the real numbers are multifusion and spherical, with dimension `1` for their
simple object, yet no pivotal structure on them is positive spherical for any embedding: they
are not a fusion category over `ℝ`. -/
theorem not_isPositiveSpherical_real_complex (ϕ : maxCyclotomicReal ℝ →+* ℝ)
    [PivotalCategoryB (FGModuleCat.{0} ℂ)] :
    ¬ IsPositiveSpherical ϕ (FGModuleCat.{0} ℂ) := fun h =>
  not_surjective_algebraMap_real_complex
    ((fgModuleCat_unit_end_bijective_iff ℝ ℂ).1 h.1.unit_end).2

end Examples

/-! ### Properties -/

section Properties

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]

/-- Positivity does not depend on the chosen representatives: the spherical structure is
positive exactly when the category is a fusion category, the pivotal structure is spherical and
the dimension of every simple object is a real cyclotomic number with a positive image under
the embedding. -/
theorem isPositiveSpherical_representatives [PivotalCategoryB C]
    (ϕ : maxCyclotomicReal k →+* ℝ) :
    IsPositiveSpherical ϕ C ↔ IsFusion k C ∧ IsSpherical C ∧
      ∀ X : C, Simple X → ∃ z : maxCyclotomicReal k,
        (z : k) = PivotalCategoryB.scalarDim k X ∧ 0 < ϕ z :=
  isPositiveSpherical_iff_forall_simple ϕ

/-- The dimensions are read as scalars.  In a fusion category the dimension of every object is
the multiple of the identity of the unit by the scalar `PivotalCategoryB.scalarDim`, so the
default value of that scalar does not occur under the notion. -/
theorem scalarDim_smul_id [PivotalCategoryB C] (ϕ : maxCyclotomicReal k →+* ℝ)
    (h : IsPositiveSpherical ϕ C) (X : C) :
    PivotalCategoryB.scalarDim k X • 𝟙 (𝟙_ C) = PivotalCategoryB.dim X :=
  endScalar_smul_id_eq h.1.2 _

/-- A positive spherical structure is unique if it exists: two pivotal structures of a fusion
category over an algebraically closed field that are positive spherical structures for the same
embedding are equal. -/
theorem isPositiveSpherical_unique [IsAlgClosed k] (ϕ : maxCyclotomicReal k →+* ℝ)
    (P P' : PivotalCategoryB C) (h : IsPositiveSphericalOf ϕ P)
    (h' : IsPositiveSphericalOf ϕ P') : P = P' :=
  IsPositiveSpherical.pivotalCategory_eq P P' h h'

/-- Formulas (7), (9) and (10) of the source.  For a positive spherical structure on a fusion
category over an algebraically closed field, the square of the dimension of a simple object is
its squared norm, the image under the embedding of the dimension is the Frobenius–Perron
dimension, and the image of the squared norm is the square of the Frobenius–Perron
dimension. -/
theorem map_scalarDim_eq_FPdim [IsAlgClosed k] [PivotalCategoryB C] [IsFusion k C]
    (ϕ : maxCyclotomicReal k →+* ℝ) (h : IsPositiveSpherical ϕ C) (a : SimpleClass C) :
    PivotalCategoryB.scalarDim k a.out ^ 2 = squaredNorm k a.out ∧
      ∃ z : maxCyclotomicReal k, (z : k) = PivotalCategoryB.scalarDim k a.out ∧
        ϕ z = FPdim a.out ∧ ((z ^ 2 : maxCyclotomicReal k) : k) = squaredNorm k a.out ∧
        ϕ (z ^ 2) = FPdim a.out ^ 2 := by
  have := h.2.1
  obtain ⟨z, hz, -⟩ := h.2.2 a
  have hsq : PivotalCategoryB.scalarDim k a.out ^ 2 = squaredNorm k a.out :=
    (squaredNorm_eq_scalarDim_sq k a.out).symm
  exact ⟨hsq, z, hz, h.map_scalarDim_eq_FPdim a hz, by rw [SubmonoidClass.coe_pow, hz, hsq],
    by rw [map_pow, h.map_scalarDim_eq_FPdim a hz]⟩

/-- A fusion category with a positive spherical structure is pseudo-unitary for the embedding,
in the sense of Definition 2.13 of the source: its global dimension is a real cyclotomic number
whose image is the Frobenius–Perron dimension of the category. -/
theorem map_globalDim_eq_FPdimCat [IsAlgClosed k] [PivotalCategoryB C] [IsFusion k C]
    (ϕ : maxCyclotomicReal k →+* ℝ) (h : IsPositiveSpherical ϕ C) :
    ∃ z : maxCyclotomicReal k, (z : k) = globalDim k C ∧ ϕ z = FPdimCat k C := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  have := h.2.1
  choose d hd hpos using h.2.2
  refine ⟨∑ a, d a ^ 2, ?_, ?_⟩
  · rw [globalDim_eq_finsum, finsum_eq_sum_of_fintype]
    push_cast
    exact Finset.sum_congr rfl fun a _ => by rw [hd, squaredNorm_eq_scalarDim_sq k a.out]
  · rw [map_sum, FPdimCat, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun a _ => by rw [map_pow, h.map_scalarDim_eq_FPdim a (hd a)]

/-- Over `ℂ`, for the inclusion of the real cyclotomic numbers into `ℝ`: a pivotal structure is
a positive spherical structure exactly when the category is a fusion category, the structure
is spherical and the dimension of every simple object is a positive real number that lies in
the maximal cyclotomic subfield of `ℂ`. -/
theorem isPositiveSpherical_toReal_iff {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] :
    IsPositiveSpherical maxCyclotomicReal.toReal C ↔ IsFusion ℂ C ∧ IsSpherical C ∧
      ∀ a : SimpleClass C, PivotalCategoryB.scalarDim ℂ a.out ∈ maxCyclotomic ℂ ∧
        ∃ r : ℝ, 0 < r ∧ PivotalCategoryB.scalarDim ℂ a.out = (r : ℂ) := by
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun a => ?_
  constructor
  · rintro ⟨z, hz, hpos⟩
    rw [← hz]
    exact ⟨RealCyclotomic.le_maxCyclotomic ℂ z.2, _, hpos, (RealCyclotomic.ofReal_re z.2).symm⟩
  · rintro ⟨hmem, r, hr, hd⟩
    have hreal : PivotalCategoryB.scalarDim ℂ a.out ∈ maxCyclotomicReal ℂ :=
      RealCyclotomic.complex_mem_iff.2 ⟨hmem, by rw [hd, Complex.ofReal_im]⟩
    refine ⟨⟨_, hreal⟩, rfl, ?_⟩
    change 0 < (PivotalCategoryB.scalarDim ℂ a.out).re
    rw [hd, Complex.ofReal_re]
    exact hr

end Properties

/-! ### Braided categories and ribbon structures -/

section Ribbon

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The form of the source.  In a braided fusion category over an algebraically closed field of
characteristic zero the dimensions of the simple objects for a spherical structure are real
cyclotomic numbers, which is (6) of the source, and the structure is positive for an embedding
`ϕ` exactly when `ϕ (d(X)) > 0` for every class of simple objects. -/
theorem isPositiveSpherical_iff_forall_pos [IsAlgClosed k] [CharZero k] [PivotalCategoryB C]
    [IsSpherical C] (hC : IsFusion k C) (ϕ : maxCyclotomicReal k →+* ℝ) :
    IsPositiveSpherical ϕ C ↔ ∀ a : SimpleClass C,
      0 < ϕ ⟨PivotalCategoryB.scalarDim k a.out, scalarDim_mem_maxCyclotomicReal k hC a.out⟩ := by
  constructor
  · intro h a
    exact h.map_pos a.out rfl
  · intro h
    exact ⟨hC, inferInstance, fun a => ⟨_, rfl, h a⟩⟩

/-- The notion on ribbon structures.  Let `φ` be a homomorphism from `k` to `ℂ` whose
restriction to the real cyclotomic numbers is the embedding `ϕ`.  In a pre-modular category
with ribbon structure `θ`, the pivotal structure `u ∘ θ` of the twist is a positive spherical
structure for `ϕ` exactly when `θ` is a positive ribbon structure for `φ` in the sense of
`TensorCat.IsPositiveTwist`, that is, when every simple object has a positive real dimension
with respect to `θ`. -/
theorem isPositiveSpherical_twistPivotal_iff [IsAlgClosed k] [CharZero k]
    {ϕ : maxCyclotomicReal k →+* ℝ} {φ : k →+* ℂ}
    (hφ : ∀ z : maxCyclotomicReal k, φ z = (ϕ z : ℂ)) {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsPremodular k θ) :
    (IsPositiveSphericalOf ϕ (twistPivotal θ h.2.1) ↔ IsPositiveTwist φ θ) ∧
      (IsPositiveTwist φ θ ↔
        ∀ a : SimpleClass C, ∃ r : ℝ, 0 < r ∧ φ (ribbonScalarDim k θ a.out) = (r : ℂ)) :=
  ⟨TensorCat.isPositiveSpherical_twistPivotal_iff hφ h, fun hp => hp.2, fun hp => ⟨h, hp⟩⟩

/-- Over `ℂ`, a pivotal structure on a braided category is a positive spherical structure, for
the inclusion of the real cyclotomic numbers into `ℝ`, exactly when its twist is a positive
ribbon structure: the twist is a ribbon structure of a pre-modular category for which every
simple object has a positive real dimension. -/
theorem isPositiveSpherical_iff_pivotalTwist {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [PivotalCategoryB C] :
    IsPositiveSpherical maxCyclotomicReal.toReal C ↔
      IsPositiveTwist (RingHom.id ℂ) (pivotalTwist C pivotalIso pivotalIso_naturality) :=
  isPositiveSpherical_toReal_iff_isPositiveTwist_pivotalTwist

/-- Over `ℂ`, in a braided category, the dimensions of a spherical structure of a fusion
category are cyclotomic, and a pivotal structure is a positive spherical structure, for the
inclusion of the real cyclotomic numbers into `ℝ`, exactly when the category is a fusion
category, the structure is spherical and every simple object has a positive real dimension. -/
theorem isPositiveSpherical_toReal_iff_of_braided {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] [PivotalCategoryB C] :
    IsPositiveSpherical maxCyclotomicReal.toReal C ↔ IsFusion ℂ C ∧ IsSpherical C ∧
      ∀ a : SimpleClass C, ∃ r : ℝ, 0 < r ∧ PivotalCategoryB.scalarDim ℂ a.out = (r : ℂ) := by
  rw [isPositiveSpherical_toReal_iff]
  refine and_congr_right fun hC => and_congr_right fun hS => forall_congr' fun a =>
    ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  exact RealCyclotomic.le_maxCyclotomic ℂ (scalarDim_mem_maxCyclotomicReal ℂ hC a.out)

end Ribbon

end PositiveSphericalSanity

end TensorCat
