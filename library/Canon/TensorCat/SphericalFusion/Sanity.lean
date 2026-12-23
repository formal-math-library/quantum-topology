import Canon.TensorCat.SphericalFusion
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.Pivotal.RigidDuals
import Canon.Lemmas.QuantumSl2.GaussSum
import Canon.Lemmas.SphericalCover.Fusion
import Canon.Lemmas.SphericalCover.Pivotal
import Canon.Lemmas.StringNet.Fusion
import Canon.Lemmas.TensorCat.GlobalDimSpherical
import Canon.Lemmas.TensorCat.SemisimpleSpherical
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.Lemmas.TensorCat.SphericalDimNeZero
import Canon.Lemmas.TensorCat.SphericalOfDim
import Canon.Lemmas.TensorCat.SplittingFamily
import Canon.Lemmas.TensorCat.TracePairing
import Canon.Lemmas.TensorCat.TwistPivotalTrace
import Canon.Lemmas.TensorCat.VecExtension
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.CharacterPivotal
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.Lemmas.TensorCat.VecSpherical
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Tests for spherical fusion categories

* Over an algebraically closed field, a pivotal structure on a fusion category makes it a
  spherical fusion category exactly when the two dimensions `d₊(X) = Tr₊(𝟙 X)` and
  `d₋(X) = Tr₋(𝟙 X)` of every object agree, or of every simple object, or when every object has
  the dimension of its dual: the forms of the definition in Drinfeld, Gelaki, Nikshych and
  Ostrik.
* First properties: the unit object is simple, there are finitely many classes of simple
  objects, the dimension of a simple object is not zero and its square is the squared norm, the
  global dimension is the sum of the squares of the dimensions and is not zero in
  characteristic zero, the Drinfeld centre is modular (Müger), and over an algebraically
  closed field the category is a finite semisimple spherical category in the sense of Barrett
  and Westbury.
* Examples: finite-dimensional vector spaces; the vector spaces graded by a finite group, with
  any 3-cocycle, where every simple object has dimension `1`; those graded by the group `ℤˣ`
  with two elements with the pivotal structure twisted by the sign character, where the
  non-trivial simple object has dimension `-1`; and the spherical cover of a fusion category,
  of twice the global dimension.
* The pivotal structure of the vector spaces graded by a finite group twisted by a character
  `χ`, carried by the type `TensorCat.SphericalFusionSanity.CharacterTwist χ ω`, is spherical
  exactly when `χ` has its values in `{1, -1}`; over the complex numbers, exactly when the
  dimensions `χ g` of the simple objects are real, which is condition (6) of the source.
* A ribbon fusion category is a spherical fusion category for the pivotal structure of its
  twist, carried by the type `TensorCat.SphericalFusionSanity.TwistPivotal θ h`, and its
  dimensions are those of the twist. An example with a simple object that is not invertible:
  the quotient category of quantum `sl₂` at a sixteenth root of unity, with the fusion rules of
  the Ising category, whose fundamental object has a dimension `d` with `d ^ 2 = 2`.
* What fails: the pivotal structure on the complex vector spaces graded by the fourth roots of
  unity twisted by their inclusion into `ℂˣ`, for which the simple object of degree `i` has the
  dimensions `i` and `-i`, is not spherical; the vector spaces graded by an infinite group,
  such as `ℤ`, form a spherical tensor category with infinitely many simple objects, which is
  not fusion; and the complex vector spaces are a spherical multifusion category over `ℝ` whose
  unit object has the endomorphisms `ℂ`, which is not fusion over `ℝ`.
-/

namespace TensorCat

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace SphericalFusionSanity

universe w v u

open CategoryTheory MonoidalCategory groupCohomology

/-! ### The forms of the definition -/

section Forms

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]

/-- In a spherical fusion category the two traces of every endomorphism agree (Remark 2.9 of
Drinfeld, Gelaki, Nikshych and Ostrik). -/
theorem leftTrace_eq_rightTrace [IsSphericalFusion k C] {X : C} (f : X ⟶ X) :
    PivotalCategoryB.leftTrace f = PivotalCategoryB.rightTrace f :=
  IsSpherical.leftTrace_eq_rightTrace f

/-- The definition of the source: over an algebraically closed field, a fusion category with a
pivotal structure is a spherical fusion category exactly when `d₋(X) = d₊(X)` for every object
`X`, the two dimensions being the left and the right trace of the identity. -/
theorem isSphericalFusion_iff_forall_dim_eq [IsAlgClosed k] [hC : IsFusion k C] :
    IsSphericalFusion k C ↔
      ∀ X : C, PivotalCategoryB.leftTrace (𝟙 X) = PivotalCategoryB.rightTrace (𝟙 X) :=
  ⟨fun h X => h.leftTrace_eq_rightTrace (𝟙 X), fun h =>
    { toIsFusion := hC
      toIsSpherical := (isSpherical_iff_forall_leftTrace_id_eq k hC).2 h }⟩

/-- Over an algebraically closed field it is enough that the two dimensions agree on the simple
objects. -/
theorem isSphericalFusion_iff_forall_simple_dim_eq [IsAlgClosed k] [hC : IsFusion k C] :
    IsSphericalFusion k C ↔
      ∀ X : C, Simple X →
        PivotalCategoryB.leftTrace (𝟙 X) = PivotalCategoryB.rightTrace (𝟙 X) :=
  ⟨fun h X _ => h.leftTrace_eq_rightTrace (𝟙 X), fun h =>
    { toIsFusion := hC
      toIsSpherical := isSpherical_of_forall_simple_leftTrace_id_eq k hC h }⟩

omit [Preadditive C] in
/-- The dimension of the dual of an object of a pivotal category is the right trace of the
identity of the object. -/
theorem dim_rightDual_eq_rightTrace_id (X : C) :
    PivotalCategoryB.dim (Xᘁ : C) = PivotalCategoryB.rightTrace (𝟙 X) := by
  have h := Pivotal.RigidDuals.loop_left_rightAdjointMate
    (fun X : C => PivotalCategoryB.pivotalIso X)
    (fun f => PivotalCategoryB.pivotalIso_naturality f)
    (fun X Y => PivotalCategoryB.pivotalIso_tensor X Y) (𝟙 X)
  rw [rightAdjointMate_id] at h
  exact h

/-- The second form of the source: over an algebraically closed field, a fusion category with a
pivotal structure is a spherical fusion category exactly when every object has the dimension
of its dual, `d(X*) = d(X)`. -/
theorem isSphericalFusion_iff_forall_dim_rightDual [IsAlgClosed k] [hC : IsFusion k C] :
    IsSphericalFusion k C ↔ ∀ X : C, PivotalCategoryB.dim (Xᘁ : C) = PivotalCategoryB.dim X := by
  rw [isSphericalFusion_iff_forall_dim_eq]
  exact forall_congr' fun X => by
    rw [dim_rightDual_eq_rightTrace_id]
    exact eq_comm

end Forms

/-! ### First properties -/

section Properties

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [IsSphericalFusion k C]

include k in
/-- In a spherical fusion category an object and its dual have the same dimension. -/
theorem dim_rightDual (X : C) : PivotalCategoryB.dim (Xᘁ : C) = PivotalCategoryB.dim X :=
  (dim_rightDual_eq_rightTrace_id X).trans (IsSpherical.leftTrace_eq_rightTrace (𝟙 X)).symm

include k in
/-- The unit object of a spherical fusion category is simple. -/
theorem simple_unit : Simple (𝟙_ C) :=
  IsFusion.simple_unit k C

include k in
/-- A spherical fusion category has finitely many isomorphism classes of simple objects. -/
theorem finite_simpleClass : Finite (SimpleClass C) :=
  SimpleClass.finite_of_isFiniteAbelian k C

/-- The dimension of the unit object of a spherical fusion category is `1`. -/
theorem scalarDim_unit : PivotalCategoryB.scalarDim k (𝟙_ C) = 1 :=
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  PivotalCategoryB.scalarDim_unit k (IsFusion.unit_end (k := k) (C := C))

/-- The dimension is multiplicative on tensor products. -/
theorem scalarDim_tensor (X Y : C) :
    PivotalCategoryB.scalarDim k (X ⊗ Y) =
      PivotalCategoryB.scalarDim k X * PivotalCategoryB.scalarDim k Y :=
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  PivotalCategoryB.scalarDim_tensor k (IsFusion.unit_end (k := k) (C := C)) X Y

/-- Over an algebraically closed field, the squared norm of a simple object of a spherical
fusion category, which does not depend on the pivotal structure, is the square of its
dimension: formula (7) of the source. -/
theorem squaredNorm_eq_scalarDim_sq [IsAlgClosed k] (X : C) [Simple X] :
    squaredNorm k X = PivotalCategoryB.scalarDim k X ^ 2 :=
  TensorCat.squaredNorm_eq_scalarDim_sq k X

/-- Over an algebraically closed field, the global dimension of a spherical fusion category is
the sum of the squares of the dimensions of its simple objects, one from each class. -/
theorem globalDim_eq_categoryDim [IsAlgClosed k] :
    globalDim k C = PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) :=
  TensorCat.globalDim_eq_categoryDim k

/-- Over an algebraically closed field of characteristic zero, the sum of the squares of the
dimensions of the simple objects of a spherical fusion category is not zero. -/
theorem categoryDim_ne_zero [IsAlgClosed k] [CharZero k] :
    PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) ≠ 0 :=
  PivotalCategoryB.categoryDim_out_ne_zero k

end Properties

section Rigid

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
  [IsSphericalFusion k C]

/-- Over an algebraically closed field, the dimension of a simple object of a spherical fusion
category is not zero. -/
theorem scalarDim_ne_zero (X : C) [Simple X] : PivotalCategoryB.scalarDim k X ≠ 0 :=
  scalarDim_ne_zero_of_simple k inferInstance X

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The theorem of Müger: over an algebraically closed field of characteristic zero, the
Drinfeld centre of a spherical fusion category, with the twist of the pivotal structure that it
inherits, is a modular category. -/
theorem isModular_drinfeldCenter [CharZero k] :
    IsModular k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) :=
  DrinfeldCenter.isModular_pivotalTwist k inferInstance
    (PivotalCategoryB.categoryDim_out_ne_zero k)

/-- In a spherical fusion category over an algebraically closed field the dimension is additive:
the dimension of an object is the sum of the dimensions of the simple objects, one for each
class, each multiplied by its multiplicity in the object. With the values on the unit object
and on tensor products, the dimension is a ring homomorphism from the Grothendieck ring. -/
theorem scalarDim_eq_sum_finrank_mul [Fintype (SimpleClass C)] (X : C) :
    PivotalCategoryB.scalarDim k X = ∑ a : SimpleClass C,
      (Module.finrank k (a.out ⟶ X) : k) * PivotalCategoryB.scalarDim k a.out :=
  StringNet.scalarDim_eq_sum_finrank_mul k X

end Rigid

/-! ### Finite semisimple spherical categories -/

section BarrettWestbury

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSphericalFusion k C]

/-- Over an algebraically closed field, a spherical fusion category is a finite semisimple
spherical category in the sense of Barrett and Westbury: an additive spherical category with a
non-degenerate trace pairing that is split by representatives of its finitely many classes of
simple objects. -/
theorem isFiniteSemisimpleSpherical : IsFiniteSemisimpleSpherical k C := by
  have hC : IsFusion k C := inferInstance
  have hker : Limits.HasKernels C := IsLocallyFinite.hasKernels k C
  have hs : ∀ a : SimpleClass C, IsSimpleObject k a.out := fun a =>
    (isSimpleObject_iff_simple_of_isSemisimple k a.out).2 inferInstance
  have hinj : ∀ a b : SimpleClass C, Nonempty (a.out ≅ b.out) → a = b := fun _ _ h =>
    SimpleClass.eq_of_nonempty_out_iso h
  have hall : ∀ X : C, IsSimpleObject k X → ∃ a : SimpleClass C, Nonempty (X ≅ a.out) :=
    fun X hX => SimpleClass.exists_nonempty_iso_out X
      ((isSimpleObject_iff_simple_of_isSemisimple k X).1 hX)
  have hsplit : IsSplittingFamily k (fun a : SimpleClass C => a.out) :=
    isSplittingFamily_iff.2 ⟨hs, fun i j hij g => (SimpleClass.homOrthogonal_out hij).elim g 0,
      fun X => (nonempty_decomposition_out k X).elim fun D =>
        ⟨D.n, fun m => ⟨D.idx m, D.π m, D.ι m⟩, D.total⟩⟩
  have hnd : IsNonDegenerate C := fun X Y =>
    ⟨fun f hf => by
      by_contra hne
      obtain ⟨g, hg⟩ := exists_scalarTrace_comp_ne_zero_left k hC f hne
      apply hg
      unfold PivotalCategoryB.scalarTrace
      rw [hf g, endScalar_zero],
    fun g hg => by
      by_contra hne
      obtain ⟨f, hf⟩ := exists_scalarTrace_comp_ne_zero_right k hC g hne
      apply hf
      unfold PivotalCategoryB.scalarTrace
      rw [hg f, endScalar_zero]⟩
  refine ⟨⟨IsAdditiveSpherical.of_isFusion k, hnd, Set.range fun a : SimpleClass C => a.out,
    hsplit.of_complete ?_ ?_ ?_⟩,
    (finite_image_quotient_iff hs hinj hall).2 (SimpleClass.finite_of_isFiniteAbelian k C)⟩
  · rintro ⟨_, a, rfl⟩
    exact hs a
  · rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ h
    exact Subtype.ext (congrArg (fun c : SimpleClass C => c.out) (hinj a b h))
  · intro X hX
    obtain ⟨a, ha⟩ := hall X hX
    exact ⟨⟨a.out, a, rfl⟩, ha⟩

end BarrettWestbury

/-! ### Finite-dimensional vector spaces -/

section Vec

variable (K : Type u) [Field K]

/-- The finite-dimensional vector spaces over a field, with any pivotal structure, form a
spherical fusion category, in which the dimension of a space is its dimension as a vector
space. -/
theorem isSphericalFusion_fgModuleCat [PivotalCategoryB (FGModuleCat.{u} K)] :
    IsSphericalFusion K (FGModuleCat.{u} K) ∧
      ∀ V : FGModuleCat.{u} K, PivotalCategoryB.scalarDim K V = (Module.finrank K V : K) :=
  ⟨{ toIsFusion := fgModuleCat_isFusion
     toIsSpherical := fgModuleCat_isSpherical }, fgModuleCat_scalarDim⟩

/-- The finite-dimensional vector spaces have a pivotal structure, so they are a spherical
fusion category for some pivotal structure. -/
theorem exists_isSphericalFusion_fgModuleCat :
    ∃ _ : PivotalCategoryB (FGModuleCat.{u} K), IsSphericalFusion K (FGModuleCat.{u} K) :=
  fgModuleCat_exists_pivotalCategory.elim fun P _ =>
    ⟨P, (@isSphericalFusion_fgModuleCat K _ P).1⟩

end Vec

/-! ### Graded vector spaces -/

section Graded

variable (k : Type u) [Field k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)

/-- The vector spaces graded by a finite group `G`, with the associator of any 3-cocycle and
the canonical pivotal structure, form a spherical fusion category over any field, in which
every simple object `δ_g` has dimension `1`. -/
theorem isSphericalFusion_vecG [Finite G] :
    IsSphericalFusion k (VecG k ω) ∧
      ∀ g : G, PivotalCategoryB.scalarDim k (VecG.single k ω g) = 1 :=
  ⟨{ toIsFusion := VecG.isFusion
     toIsSpherical := VecG.instIsSpherical }, fun g => by
    rw [VecG.scalarDim_eq, Fintype.card_unique, Nat.cast_one]⟩

/-- The vector spaces graded by an infinite group, with the canonical pivotal structure, are
spherical but not a spherical fusion category: they have infinitely many classes of simple
objects. -/
theorem not_isSphericalFusion_vecG_of_infinite [Infinite G] : ¬ IsSphericalFusion k (VecG k ω) :=
  fun _ =>
    have : Finite (SimpleClass (VecG k ω)) := SimpleClass.finite_of_isFiniteAbelian k _
    have : Finite G := Finite.of_equiv _ (VecG.simpleClassEquiv k ω).symm
    not_finite G

end Graded

/-! ### Graded vector spaces with a twisted pivotal structure -/

section Twist

variable {k : Type u} [Field k] {G : Type v} [Group G]

/-- The vector spaces graded by `G` with the associator of `ω`, as a type of its own, which
carries the pivotal structure twisted by the character `χ` of `G`: its pivotal isomorphisms
are the canonical ones preceded by the multiplication of the basis vectors of degree `g` by
`χ g`. -/
def CharacterTwist (_χ : G →* kˣ) (ω : mulCocycles₃ G kˣ) : Type (max 1 v) :=
  VecG k ω

variable (χ : G →* kˣ) (ω : mulCocycles₃ G kˣ)

instance characterTwistCategory : Category.{u} (CharacterTwist χ ω) :=
  inferInstanceAs (Category.{u} (VecG k ω))

instance characterTwistPreadditive : Preadditive (CharacterTwist χ ω) :=
  inferInstanceAs (Preadditive (VecG k ω))

instance characterTwistLinear : Linear k (CharacterTwist χ ω) :=
  inferInstanceAs (Linear k (VecG k ω))

instance characterTwistMonoidal : MonoidalCategory (CharacterTwist χ ω) :=
  inferInstanceAs (MonoidalCategory (VecG k ω))

instance characterTwistRigid : RightRigidCategory (CharacterTwist χ ω) :=
  inferInstanceAs (RightRigidCategory (VecG k ω))

instance characterTwistPivotal : PivotalCategoryB (CharacterTwist χ ω) :=
  VecG.characterPivotal χ

/-- The one-dimensional object `δ_g` of degree `g` of the twisted category. -/
def CharacterTwist.single (g : G) : CharacterTwist χ ω :=
  VecG.single k ω g

/-- In the twisted category the object `δ_g` has right dimension `χ g` and left dimension
`(χ g)⁻¹`: the dimensions of the canonical structure, multiplied by the character and by its
inverse. -/
theorem characterTwist_trace_id_single (g : G) :
    PivotalCategoryB.rightTrace (𝟙 (CharacterTwist.single χ ω g)) =
        (χ g : k) • 𝟙 (𝟙_ (CharacterTwist χ ω)) ∧
      PivotalCategoryB.leftTrace (𝟙 (CharacterTwist.single χ ω g)) =
        (((χ g)⁻¹ : kˣ) : k) • 𝟙 (𝟙_ (CharacterTwist χ ω)) :=
  ⟨VecG.characterPivotal_rightTrace_id_single χ g, VecG.characterPivotal_leftTrace_id_single χ g⟩

/-- The pivotal structure twisted by a character `χ` makes the vector spaces graded by a finite
group a spherical fusion category exactly when `χ` takes its values among the square roots of
`1`: the spherical structures obtained from the canonical one are its twists by the characters
with values in `{1, -1}`. -/
theorem isSphericalFusion_characterTwist_iff [Finite G] :
    IsSphericalFusion k (CharacterTwist χ ω) ↔ ∀ g, χ g * χ g = 1 := by
  constructor
  · intro h g
    have h1 := h.leftTrace_eq_rightTrace (𝟙 (CharacterTwist.single χ ω g))
    rw [(characterTwist_trace_id_single χ ω g).1, (characterTwist_trace_id_single χ ω g).2] at h1
    have h0 : 𝟙 (𝟙_ (CharacterTwist χ ω)) ≠ 0 := VecG.id_unit_ne_zero ω
    have h2 := congrArg (endScalar k) h1
    rw [endScalar_smul_id k h0, endScalar_smul_id k h0] at h2
    have h3 : (χ g)⁻¹ = χ g := Units.ext h2
    calc χ g * χ g = (χ g)⁻¹ * χ g := by rw [h3]
      _ = 1 := inv_mul_cancel _
  · intro h
    exact { toIsFusion := VecG.isFusion
            toIsSpherical := VecG.isSpherical_characterPivotal_of_sq_eq_one χ h }

/-- When the twisted category is a spherical fusion category, the dimension of `δ_g` is the
value `χ g` of the character: twisting the pivotal structure by `χ` multiplies the dimensions
of the homogeneous objects by `χ`. -/
theorem scalarDim_characterTwist_single [IsSphericalFusion k (CharacterTwist χ ω)] (g : G) :
    PivotalCategoryB.scalarDim k (CharacterTwist.single χ ω g) = χ g := by
  have h0 : 𝟙 (𝟙_ (CharacterTwist χ ω)) ≠ 0 := VecG.id_unit_ne_zero ω
  unfold PivotalCategoryB.scalarDim PivotalCategoryB.dim
  rw [leftTrace_eq_rightTrace k, (characterTwist_trace_id_single χ ω g).1]
  exact endScalar_smul_id k h0 _

/-- The vector spaces over `ℚ` graded by the group `ℤˣ = {1, -1}`, with any 3-cocycle and with
the pivotal structure twisted by the sign character `ℤˣ → ℚˣ`, form a spherical fusion
category, in which the simple object of degree `-1` has dimension `-1`: the dimensions of a
spherical fusion category need not be positive. -/
theorem isSphericalFusion_sign (ω : mulCocycles₃ ℤˣ ℚˣ) :
    IsSphericalFusion ℚ (CharacterTwist (Units.map (Int.castRingHom ℚ : ℤ →* ℚ)) ω) ∧
      PivotalCategoryB.scalarDim ℚ
        (CharacterTwist.single (Units.map (Int.castRingHom ℚ : ℤ →* ℚ)) ω (-1)) = -1 := by
  have h : IsSphericalFusion ℚ (CharacterTwist (Units.map (Int.castRingHom ℚ : ℤ →* ℚ)) ω) :=
    (isSphericalFusion_characterTwist_iff _ ω).2 fun g => by
      rw [← map_mul, Int.units_mul_self, map_one]
  refine ⟨h, ?_⟩
  rw [scalarDim_characterTwist_single]
  norm_num

/-- A pivotal fusion category that is not spherical: on the complex vector spaces graded by the
group `μ₄` of fourth roots of unity, with any 3-cocycle, twist the pivotal structure by the
inclusion of `μ₄` into `ℂˣ`.  The simple object of degree `i` then has the two dimensions `i`
and `-i`, so this is not a spherical fusion category. -/
theorem not_isSphericalFusion_rootsOfUnity (ω : mulCocycles₃ (rootsOfUnity 4 ℂ) ℂˣ) :
    ¬ IsSphericalFusion ℂ (CharacterTwist (rootsOfUnity 4 ℂ).subtype ω) := by
  intro h
  have hI : Units.mk0 Complex.I Complex.I_ne_zero ∈ rootsOfUnity 4 ℂ := by
    rw [mem_rootsOfUnity]
    exact Units.ext Complex.I_pow_four
  have h1 := congrArg Units.val ((isSphericalFusion_characterTwist_iff _ ω).1 h ⟨_, hI⟩)
  rw [Subgroup.subtype_apply, Units.val_mul, Units.val_mk0, Complex.I_mul_I, Units.val_one] at h1
  norm_num at h1

/-- Condition (6) of the source on the twisted categories over the complex numbers: for a finite
group `G` the pivotal structure twisted by a character `χ : G → ℂˣ` makes the graded vector
spaces a spherical fusion category exactly when the dimensions `χ g` of the simple objects
`δ_g` are real numbers. -/
theorem isSphericalFusion_characterTwist_iff_real [Finite G] (χ : G →* ℂˣ)
    (ω : mulCocycles₃ G ℂˣ) :
    IsSphericalFusion ℂ (CharacterTwist χ ω) ↔ ∀ g, ((χ g : ℂˣ) : ℂ).im = 0 := by
  rw [isSphericalFusion_characterTwist_iff]
  refine forall_congr' fun g => ?_
  have hn : ‖((χ g : ℂˣ) : ℂ)‖ = 1 := by
    refine Complex.norm_eq_one_of_pow_eq_one (n := orderOf g) ?_ (orderOf_pos g).ne'
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  constructor
  · intro h
    have h1 : ((χ g : ℂˣ) : ℂ) * ((χ g : ℂˣ) : ℂ) = 1 := by
      rw [← Units.val_mul, h, Units.val_one]
    rcases mul_self_eq_one_iff.mp h1 with h2 | h2 <;> simp [h2]
  · intro h
    have hre : (((χ g : ℂˣ) : ℂ).re : ℂ) = ((χ g : ℂˣ) : ℂ) := Complex.ext rfl (by simp [h])
    have h2 : ((χ g : ℂˣ) : ℂ).re ^ 2 = 1 := by
      have h3 : ‖((χ g : ℂˣ) : ℂ)‖ = |((χ g : ℂˣ) : ℂ).re| := by
        rw [← hre, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
      rw [← sq_abs, ← h3, hn, one_pow]
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_one, ← hre, ← Complex.ofReal_mul, ← sq, h2, Complex.ofReal_one]

end Twist

/-! ### Ribbon fusion categories -/

section Ribbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- A braided monoidal category with duals and a twist `θ`, as a type of its own, which carries
the pivotal structure `u ∘ θ` of the twist, `u` being the Drinfeld isomorphism
(`TensorCat.twistPivotal`). -/
def TwistPivotal (θ : 𝟭 C ≅ 𝟭 C) (_h : IsTwist θ) : Type u :=
  C

variable (θ : 𝟭 C ≅ 𝟭 C) (h : IsTwist θ)

instance twistPivotalCategory : Category.{v} (TwistPivotal θ h) :=
  inferInstanceAs (Category.{v} C)

instance twistPivotalPreadditive [Preadditive C] : Preadditive (TwistPivotal θ h) :=
  inferInstanceAs (Preadditive C)

instance twistPivotalLinear (k : Type w) [Field k] [Preadditive C] [Linear k C] :
    Linear k (TwistPivotal θ h) :=
  inferInstanceAs (Linear k C)

instance twistPivotalMonoidal : MonoidalCategory (TwistPivotal θ h) :=
  inferInstanceAs (MonoidalCategory C)

instance twistPivotalRigid : RightRigidCategory (TwistPivotal θ h) :=
  inferInstanceAs (RightRigidCategory C)

instance twistPivotalPivotal : PivotalCategoryB (TwistPivotal θ h) :=
  (twistPivotal θ h : PivotalCategoryB C)

variable {θ} (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- A ribbon fusion category (a pre-modular category) is a spherical fusion category for the
pivotal structure of its twist. -/
theorem isSphericalFusion_twistPivotal (hθ : IsPremodular k θ) :
    IsSphericalFusion k (TwistPivotal θ hθ.2.1) :=
  { toIsFusion := hθ.1
    toIsSpherical := isSpherical_twistPivotal hθ.2 }

/-- The dimension of an object of a ribbon category for the pivotal structure of the twist is
its dimension with respect to the twist. -/
theorem scalarDim_twistPivotal (hθ : IsRibbon θ) (X : TwistPivotal θ hθ.1) :
    PivotalCategoryB.scalarDim k X = @ribbonScalarDim k _ C _ _ _ _ _ _ θ X :=
  congrArg (endScalar k)
    (IsRibbon.ribbonTrace_eq_leftTrace_twistPivotal hθ (X := (X : C)) (𝟙 _)).symm

end Ribbon

section Ising

open QuantumSl2

variable {k : Type u} [Field k] {s : kˣ}

/-- A spherical fusion category with a simple object that is not invertible. When `s ^ 4` is a
primitive fourth root of unity, the quotient category of quantum `sl₂` at `q = s ^ 2`, which has
the fusion rules of the Ising category, is a spherical fusion category for the pivotal
structure of its twist, and its fundamental object is a simple object whose dimension `d`
satisfies `d ^ 2 = 2`. -/
theorem isSphericalFusion_fundamentalQuotient (hs : IsPrimitiveRoot ((s : k) ^ 4) 4) :
    ∃ h : IsTwist (FundamentalQuotient.twist s),
      IsSphericalFusion k (TwistPivotal (FundamentalQuotient.twist s) h) ∧
        ∃ W : TwistPivotal (FundamentalQuotient.twist s) h,
          Simple W ∧ PivotalCategoryB.scalarDim k W ^ 2 = 2 := by
  have hℓ : 2 ≤ 4 := by norm_num
  have hm : IsModular k (FundamentalQuotient.twist s) := FundamentalQuotient.isModular_twist_four hs
  have hi := FundamentalQuotient.isFundamentalSummand_weylModule_of_lt hℓ hs
    (show 1 < 4 by norm_num)
  refine ⟨hm.1.2.1, isSphericalFusion_twistPivotal k hm.1, FundamentalQuotient.weylSeq hℓ hs 1,
    FundamentalQuotient.simple_weylSeq hℓ hs 1 (by norm_num), ?_⟩
  have h1 := scalarDim_twistPivotal k hm.1.2 (FundamentalQuotient.weylSeq hℓ hs 1)
  have h2 : ribbonScalarDim k (FundamentalQuotient.twist s) (FundamentalQuotient.weylSeq hℓ hs 1) =
      QuantumGroup.qInt (s ^ 2) 2 := by
    rw [FundamentalQuotient.weylSeq_eq hℓ hs (by norm_num) hi,
      FundamentalQuotient.ribbonScalarDim_twist_weyl hℓ hs hi]
    norm_num
  exact (congrArg (· ^ 2) (h1.trans h2)).trans (FundamentalQuotient.qInt_two_sq_of_four hs)

end Ising

/-! ### The spherical cover -/

section Cover

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [IsFusion k C]

/-- The example of the source: over an algebraically closed field in which `2` is invertible,
the spherical cover of a fusion category, whose objects are the objects with a two-sided dual
for which the two traces agree, is a spherical fusion category, and its global dimension is
twice the global dimension of the category. -/
theorem isSphericalFusion_sphericalCover (h2 : (2 : k) ≠ 0) :
    IsSphericalFusion k (SphericalCover C) ∧
      globalDim k (SphericalCover C) = 2 * globalDim k C :=
  ⟨{ toIsFusion := SphericalCover.isFusion k h2
     toIsSpherical := SphericalCover.instIsSpherical }, SphericalCover.globalDim_eq_two_mul k h2⟩

end Cover

/-! ### What is not fusion -/

section Fails

/-- A spherical tensor category that is not fusion: the rational vector spaces graded by the
infinite cyclic group, with any 3-cocycle and the canonical pivotal structure, are not a
spherical fusion category. -/
theorem not_isSphericalFusion_multiplicativeInt (ω : mulCocycles₃ (Multiplicative ℤ) ℚˣ) :
    ¬ IsSphericalFusion ℚ (VecG ℚ ω) :=
  not_isSphericalFusion_vecG_of_infinite ℚ ω

/-- A spherical multifusion category that is not fusion: the complex vector spaces, as a linear
category over the real numbers, with any pivotal structure, are not a spherical fusion category
over `ℝ`, since the endomorphisms of the unit object are the complex numbers. -/
theorem not_isSphericalFusion_real_complex [PivotalCategoryB (FGModuleCat.{0} ℂ)] :
    ¬ IsSphericalFusion ℝ (FGModuleCat.{0} ℂ) := fun h =>
  not_surjective_algebraMap_real_complex
    ((fgModuleCat_unit_end_bijective_iff ℝ ℂ).1 h.unit_end).2

end Fails

end SphericalFusionSanity

end TensorCat
