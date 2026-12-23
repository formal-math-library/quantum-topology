import Canon.Lemmas.Algebra.GradedShift
import Canon.Lemmas.RingTheory.BottSamelsonRealization
import Canon.RingTheory.BottSamelsonExpression
import Mathlib.Algebra.Homology.Double
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Graded bimodules, the Bott–Samelson bimodule `B_s` and the Rouquier complex `F_s`

Let `P` be a realization of a Coxeter system `(W, S)` over a field `k` in which `2` is
invertible, on the vector space `h`, and let `R` be the ring of the polynomial functions on `h`,
the symmetric algebra of the dual of `h`, graded with the linear forms in degree two; `W` acts
on `R`. For a simple reflection `s` the Bott–Samelson bimodule `B_s` is the graded bimodule
`(R ⊗ R)(1)`, the tensor product over the subring fixed by `s`, and the Rouquier complex `F_s` is
the complex `0 → B_s → R(1) → 0` of graded bimodules, with `B_s` in cohomological degree zero
and the multiplication map `f ⊗ g ↦ fg` as differential.

* `GradedBimod.IsGrading 𝒜 ℳ` says that the pieces `ℳ` are a grading of a bimodule.
* `GradedBimodCat 𝒜` is the category of graded bimodules over `R` with its grading `𝒜`: its
  morphisms are the bimodule maps of degree zero. It is preadditive and has a zero object.
* `GradedBimodCat.ofRing 𝒜 n` is the shifted bimodule `R(n)`.
* `BottSamelsonBimodule.gradedBimod P cs s` is the graded bimodule `B_s`.
* `BottSamelsonBimodule.rouquierComplex P cs s` is the complex `F_s`.
* `BottSamelsonBimodule.gradedBimod.ofGrading`, `BottSamelsonBimodule.rouquierComplex.mulMap` and
  `BottSamelsonBimodule.rouquierComplex.ofGrading` are the same constructions for any endomorphism
  of a graded commutative ring such that the parts of `R ⊗ R` of given total degree decompose it.
-/

open CategoryTheory MulOpposite

/-- The family `ℳ` of additive subgroups, indexed by the integers, is a grading of the bimodule
`M` over the ring `R` graded by the family `𝒜`: `M` is the direct sum of the pieces `ℳ d`, and
the left and the right action of an element of degree `i` send the piece of degree `j` into the
piece of degree `i + j`. -/
def GradedBimod.IsGrading {R σ M : Type*} [CommRing R] [SetLike σ R] (𝒜 : ℤ → σ)
    [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] (ℳ : ℤ → AddSubgroup M) : Prop :=
  DirectSum.IsInternal ℳ ∧
    (∀ {i j : ℤ} {r : R} {m : M}, r ∈ 𝒜 i → m ∈ ℳ j → r • m ∈ ℳ (i + j)) ∧
    ∀ {i j : ℤ} {r : R} {m : M}, r ∈ 𝒜 i → m ∈ ℳ j → op r • m ∈ ℳ (i + j)

/-- The zero bimodule is graded by its zero pieces. -/
theorem GradedBimod.isGrading_bot {R σ : Type*} [CommRing R] [SetLike σ R] (𝒜 : ℤ → σ) :
    GradedBimod.IsGrading (R := R) 𝒜 (fun _ : ℤ => (⊥ : AddSubgroup PUnit)) :=
  ⟨⟨fun _ _ _ => DFinsupp.ext fun _ => Subsingleton.elim _ _,
    fun x => ⟨(0 : Π₀ _ : ℤ, (⊥ : AddSubgroup PUnit)), Subsingleton.elim _ x⟩⟩,
    fun _ _ => AddSubgroup.mem_bot.mpr (Subsingleton.elim _ _),
    fun _ _ => AddSubgroup.mem_bot.mpr (Subsingleton.elim _ _)⟩

/-- The shifted pieces of a grading of a bimodule are a grading of it: the piece of degree `d` of
the shift by `n` is the piece of degree `d + n`. -/
theorem GradedBimod.IsGrading.shift {R σ M : Type*} [CommRing R] [SetLike σ R] {𝒜 : ℤ → σ}
    [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] {ℳ : ℤ → AddSubgroup M}
    (hℳ : GradedBimod.IsGrading 𝒜 ℳ) (n : ℤ) :
    GradedBimod.IsGrading 𝒜 (GradedBimod.shift ℳ n) := by
  classical
  let _ := hℳ.1.chooseDecomposition
  exact ⟨GradedBimod.isInternal_shift_ofClass ℳ n,
    fun {i j r m} hr hm => by
      change r • m ∈ ℳ (i + j + n)
      rw [add_assoc]
      exact hℳ.2.1 hr hm,
    fun {i j r m} hr hm => by
      change op r • m ∈ ℳ (i + j + n)
      rw [add_assoc]
      exact hℳ.2.2 hr hm⟩

/-- A graded commutative ring, as a bimodule over itself, is graded by its pieces. -/
theorem GradedBimod.isGrading_ofClass {R σ : Type*} [CommRing R] [SetLike σ R]
    [AddSubgroupClass σ R] (𝒜 : ℤ → σ) [GradedRing 𝒜] :
    GradedBimod.IsGrading 𝒜 (fun d => AddSubgroup.ofClass (𝒜 d)) := by
  have h := GradedBimod.isInternal_shift_ofClass 𝒜 0
  rw [show GradedBimod.shift (fun d => AddSubgroup.ofClass (𝒜 d)) 0 =
    fun d => AddSubgroup.ofClass (𝒜 d) from
      funext fun j => congrArg (fun d => AddSubgroup.ofClass (𝒜 d)) (add_zero j)] at h
  exact ⟨h, fun hr hm => SetLike.mul_mem_graded hr hm,
    fun {i j r m} hr hm => by
      change m * r ∈ 𝒜 (i + j)
      rw [add_comm]
      exact SetLike.mul_mem_graded hm hr⟩

/-- A graded bimodule over a commutative ring `R` graded by the family `𝒜`: an additive group
with a left action of `R` and a right action of `R`, written as an action of `Rᵐᵒᵖ`, that
commute, and a decomposition into pieces indexed by the integers such that both actions of an
element of degree `i` send the piece of degree `j` into the piece of degree `i + j`. These are
the objects of a category, whose morphisms are the additive maps that commute with both actions
and send the piece of each degree into the piece of the same degree.

See more: elias-williamson-hodge-soergel p.16
Convention: finite generation is not asked. The ring is commutative, the right action is an action of the opposite ring, and a morphism is an additive map of degree zero commuting with both actions; in the source `R` is the coordinate ring of the reflection representation, a polynomial ring. -/
structure GradedBimodCat.{u, v} {R : Type u} [CommRing R] {σ : Type v} [SetLike σ R]
    [AddSubgroupClass σ R] (𝒜 : ℤ → σ) [GradedRing 𝒜] where
  /-- The underlying type of the bimodule. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module R carrier]
  [moduleOp : Module Rᵐᵒᵖ carrier]
  [smulCommClass : SMulCommClass R Rᵐᵒᵖ carrier]
  /-- The piece of each degree. -/
  piece : ℤ → AddSubgroup carrier
  /-- The bimodule is the direct sum of its pieces, and both actions add the degrees. -/
  isGrading : GradedBimod.IsGrading 𝒜 piece

namespace GradedBimodCat

universe u

variable {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

instance (M : GradedBimodCat 𝒜) : AddCommGroup M.carrier :=
  M.addCommGroup

/-- The left action of `R` on a graded bimodule. -/
instance (M : GradedBimodCat 𝒜) : Module R M.carrier :=
  M.module

/-- The right action of `R` on a graded bimodule. -/
instance (M : GradedBimodCat 𝒜) : Module Rᵐᵒᵖ M.carrier :=
  M.moduleOp

instance (M : GradedBimodCat 𝒜) : SMulCommClass R Rᵐᵒᵖ M.carrier :=
  M.smulCommClass

/-- The category of graded bimodules: a morphism is an additive map that commutes with both
actions and sends the piece of each degree into the piece of the same degree. -/
instance : Category (GradedBimodCat 𝒜) where
  Hom M N := GradedBimod.Hom R M.piece N.piece
  id M := ⟨AddMonoidHom.id M.carrier, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h⟩
  comp f g := ⟨g.1.comp f.1,
    fun r m => (congrArg g.1 (f.2.1 r m)).trans (g.2.1 r _),
    fun r m => (congrArg g.1 (f.2.2.1 r m)).trans (g.2.2.1 r _),
    fun j m hm => g.2.2.2 j _ (f.2.2.2 j m hm)⟩

/-- Morphisms of graded bimodules are added pointwise. -/
instance : Preadditive (GradedBimodCat 𝒜) where
  homGroup M N := inferInstanceAs (AddCommGroup (GradedBimod.Hom R M.piece N.piece))
  add_comp _ _ _ f f' g := Subtype.ext (AddMonoidHom.ext fun x => map_add g.1 (f.1 x) (f'.1 x))
  comp_add _ _ _ _ _ _ := Subtype.ext (AddMonoidHom.ext fun _ => rfl)

variable (𝒜)

/-- The graded bimodule with one element. -/
def zero : GradedBimodCat 𝒜 where
  carrier := PUnit
  piece := fun _ => ⊥
  isGrading := GradedBimod.isGrading_bot 𝒜

instance : Limits.HasZeroObject (GradedBimodCat 𝒜) :=
  ⟨zero 𝒜, (Limits.IsZero.iff_id_eq_zero _).mpr
    (Subtype.ext (AddMonoidHom.ext fun _ => Subsingleton.elim (α := PUnit) _ _))⟩

/-- The graded bimodule `R(n)`: the ring `R` acting on itself by multiplication on the two sides,
with its degrees lowered by `n`, so that the piece of degree `d` of `R(n)` is the piece of degree
`d + n` of `R`. -/
def ofRing (n : ℤ) : GradedBimodCat 𝒜 where
  carrier := R
  piece := GradedBimod.shift (fun d => AddSubgroup.ofClass (𝒜 d)) n
  isGrading := (GradedBimod.isGrading_ofClass 𝒜).shift n

end GradedBimodCat

namespace BottSamelsonBimodule

universe u

section General

variable {R : Type u} [CommRing R] (s : R →+* R) {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
  (𝒜 : ℤ → σ) [GradedRing 𝒜]

/-- The pieces `BottSamelsonBimodule.piece s 𝒜` are a grading of the bimodule `R ⊗ R` as soon
as they decompose it. -/
theorem isGrading_piece (h : DirectSum.IsInternal (piece s 𝒜)) :
    GradedBimod.IsGrading 𝒜 (piece s 𝒜) :=
  ⟨h, smul_mem_piece_add s 𝒜, op_smul_mem_piece_add s 𝒜⟩

/-- The graded bimodule `(R ⊗ R)(1)`, for an endomorphism `s` of a graded commutative ring `R`:
the tensor product of `R` with itself over the subring fixed by `s`, with `R` acting on the left
through the left factor and on the right through the right factor, whose piece of degree `d` is
the part of total degree `d + 1`, given that these parts decompose it. -/
def gradedBimod.ofGrading (h : DirectSum.IsInternal (piece s 𝒜)) : GradedBimodCat 𝒜 where
  carrier := BottSamelsonBimodule s
  piece := piece s 𝒜
  isGrading := isGrading_piece s 𝒜 h

/-- The multiplication map `μ`, `f ⊗ g ↦ fg`, as a morphism of graded bimodules from `(R ⊗ R)(1)`
to `R(1)`. -/
noncomputable def rouquierComplex.mulMap (h : DirectSum.IsInternal (piece s 𝒜)) :
    gradedBimod.ofGrading s 𝒜 h ⟶ GradedBimodCat.ofRing 𝒜 1 :=
  ⟨(mu s).toAddMonoidHom, fun r m => FixedTensor.mulHom_smul r m,
    fun r m => (map_mul (FixedTensor.mulHom s)
      ((1 : R) ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] r) m).trans
        (by rw [FixedTensor.mulHom_tmul, one_mul, mul_comm]; rfl),
    fun _ _ hm => mulHom_mem_of_mem_piece s 𝒜 hm⟩

/-- The two-term complex `0 → (R ⊗ R)(1) → R(1) → 0` of graded bimodules, for an endomorphism `s`
of a graded commutative ring `R`: the cochain complex with `(R ⊗ R)(1)` in cohomological degree
`0`, the shifted bimodule `R(1)` in cohomological degree `1` and zero in all other degrees, whose
only differential that is not zero is the multiplication map `f ⊗ g ↦ fg`. -/
noncomputable def rouquierComplex.ofGrading (h : DirectSum.IsInternal (piece s 𝒜)) :
    CochainComplex (GradedBimodCat 𝒜) ℤ :=
  HomologicalComplex.double (rouquierComplex.mulMap s 𝒜 h)
    (ComplexShape.up_mk 0 1 (zero_add 1))

end General

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [Field k] [Invertible (2 : k)]
  [AddCommGroup h] [Module k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- The Bott–Samelson bimodule `B_s = (R ⊗ R)(1)` of a simple reflection `s` of a Coxeter system,
for a realization `P` over a field `k` in which `2` is invertible: `R` is the ring of the
polynomial functions on `h`, the symmetric algebra of the dual of `h`, graded with the linear
forms in degree two, and `B_s` is the graded bimodule over `R` whose underlying bimodule is the
tensor product of `R` with itself over the subring of the elements fixed by `s`, with `R` acting
on the left by multiplication on the left factor and on the right by multiplication on the right
factor, and whose piece of degree `d` is the part of total degree `d + 1`: it is generated by
the `a ⊗ b` with `a` and `b` homogeneous of degrees adding up to `d + 1`.

See more: elias-williamson-hodge-soergel p.17
See more: elias-williamson-hodge-soergel p.17
Convention: wider than the source in the realization only: any field in which 2 is invertible and any realization of the Coxeter matrix, where the source has the real numbers and a realization with independent roots and coroots, the matrix `-2 cos(π/m_st)` and the least dimension (`CoxeterMatrix.Realization.IsSoergelGeometric`). The right action is an action of the opposite ring. -/
noncomputable def gradedBimod (s : B) :
    GradedBimodCat (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h)) :=
  gradedBimod.ofGrading (simpleReflection P cs s)
    (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h))
    (isInternal_piece_simpleReflection P cs s)

/-- The Rouquier complex `F_s = (0 → B_s → R(1) → 0)` of a simple reflection `s` of a Coxeter
system, for a realization `P` over a field `k` in which `2` is invertible: the cochain complex of
graded bimodules over the ring `R` of the polynomial functions on `h`, graded with the linear
forms in degree two, with the Bott–Samelson bimodule `B_s` in cohomological degree `0`, the
shifted bimodule `R(1)` in cohomological degree `1` and zero in all other degrees, whose only
differential that is not zero is the multiplication map `f ⊗ g ↦ fg` from `B_s` to `R(1)`.

See more: elias-williamson-hodge-soergel p.32
See more: elias-williamson-hodge-soergel p.32
Convention: the complex itself, in the category of all graded bimodules, which represents the object of the homotopy category of Soergel bimodules; that `F_s` is invertible there is not part of the definition. Wider than the source in the realization only: any field in which 2 is invertible and any realization of the Coxeter matrix; the source has the real numbers and Soergel's realization. -/
noncomputable def rouquierComplex (s : B) :
    CochainComplex (GradedBimodCat (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h))) ℤ :=
  rouquierComplex.ofGrading (simpleReflection P cs s)
    (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h))
    (isInternal_piece_simpleReflection P cs s)

end BottSamelsonBimodule
